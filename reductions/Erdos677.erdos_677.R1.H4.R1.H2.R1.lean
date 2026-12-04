import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Bertrand
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

-- Reduction Erdos677.erdos_677.R1.H4.R1.H2.R1 of step Erdos677.erdos_677.R1.H4.R1.H2
-- Credit: @Ethan-prog-netizen
-- Each H becomes its own step once this file is accepted. Proving all of them closes R1.H4.R1.H2
-- (the ONLY remaining open step of R1.H4.R1, since R1.H4.R1.H1 is already proved in main).

/-!
# Erdős 677 (`k ≥ 5`, `(n + k)`-smooth case): universal `n + k + 5 ≤ m`,
  sharp `3.5×` linear ceiling `2(m+1) < 7(n+k)`, Nagura `6/5` + `7/6` pairing `5 * k < 4 * n`,
  and three-way split

This sub-reduction of the open `(n + k)`-smooth step `OMA.R_Erdos677_erdos_677_R1_H4_R1.H2`
proves unconditionally (complete elementary proof, zero extra definitions, pure `ℕ`):

1. **Universal four-hole gap elimination (`n + k + 5 ≤ m` for all `k ≥ 5`)** via
   `exists_unique_prime_pow_of_erase` + `exists_unique_prime_pow_of_erase_two` +
   `exists_unique_prime_pow_of_erase_three` + `exists_unique_prime_pow_of_erase_four_consec`
   (elementary Ramanujan `R₃ = 17` + `6m`-multinomial LCM bound + shifted product inequality).
2. **Sharp `3.5×` linear ceiling (`2 * (m + 1) < 7 * (n + k)` for all `k ≥ 5`)** via
   `2 ^ N * lcmInterval 0 N ≤ 7 ^ N`.
3. **Pure-`ℕ` Nagura `6/5` prime-interval theorem, 64-prime `7/6` ladder, pairing AM-GM ceilings,
   and `5 * k < 4 * n` (hence `k < n`) for all `k ≥ 7`**:
   for every `x ≥ 25`, there is a prime `p ∈ (x, x + x / 5]` (and `p ∈ (x, x + x / 6]` on
   `[32, 336600)`), which combines with pairing AM-GM bounds and prime-power-freeness of
   `Ioc m (m + k)` to force `5 * k < 4 * n` and `k < n`.
4. **Prime-power-free upper block**, **prime-power shift bound `p^r ≤ m - n + k - 1`**,
   and **doubled-pair exclusion `m ≠ 2 * n + 3` for `k = 5`**.

It then splits `OMA.R_Erdos677_erdos_677_R1_H4_R1.H2` into three strictly smaller hypotheses:
* `H1` (`k = 5`, `n + 10 ≤ m`, `2 * (m + 1) < 7 * (n + 5)`, `m ≠ 2 * n + 3`, `(n + 5)`-smooth),
* `H2` (`k = 6`, `n + 11 ≤ m`, `2 * (m + 1) < 7 * (n + 6)`, `(n + 6)`-smooth),
* `H3` (`k ≥ 7`, `5 * k < 4 * n`, `k < n`, `n + k + 5 ≤ m`, `2 * (m + 1) < 7 * (n + k)`, `(n + k)`-smooth).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1

open Finset Nat

-- =============================================================================
-- BASIC INTERVAL LCM & DIVISIBILITY HELPERS
-- =============================================================================

private lemma mem_lcmInterval_Ioc_pos {n k a : ℕ} (h : a ∈ Ioc n (n + k)) : 0 < a := by
  simp only [mem_Ioc] at h
  omega

private lemma Ioc_nonempty_of_pos_length (n k : ℕ) (hk : 0 < k) : (Ioc n (n + k)).Nonempty :=
  ⟨n + 1, by simp [mem_Ioc]; omega⟩

private lemma lcmInterval_pos (n k : ℕ) (_hk : 0 < k) : 0 < lcmInterval n k := by
  unfold lcmInterval
  rw [Nat.pos_iff_ne_zero]
  intro h0
  have hiff := Finset.lcm_eq_zero_iff (s := Ioc n (n + k)) (f := id)
  have : ∃ x ∈ Ioc n (n + k), id x = 0 := hiff.mp h0
  obtain ⟨x, hx, hx0⟩ := this
  have : 0 < x := mem_lcmInterval_Ioc_pos hx
  exact this.ne' (by simpa using hx0)

private lemma factorization_lcmInterval (n k p : ℕ) (hk : 0 < k) :
    (lcmInterval n k).factorization p =
      (Ioc n (n + k)).sup (fun a => a.factorization p) := by
  have hLpos : lcmInterval n k ≠ 0 := (lcmInterval_pos n k hk).ne'
  by_cases hp : p.Prime
  · apply le_antisymm
    · set M := (Ioc n (n + k)).sup (fun a => a.factorization p)
      set L := lcmInterval n k
      set q := L / p ^ (L.factorization p)
      have hord : p ^ (L.factorization p) ∣ L := Nat.ordProj_dvd L p
      have hq_mul : p ^ (L.factorization p) * q = L := Nat.mul_div_cancel' hord
      have hq_pos : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hq_mul
        exact hLpos hq_mul.symm
      have hX_pos : p ^ M * q ≠ 0 := Nat.mul_ne_zero (pow_ne_zero M hp.ne_zero) hq_pos
      have hq_fac : ∀ r, L.factorization r = (p ^ (L.factorization p)).factorization r + q.factorization r := by
        intro r
        have := congrArg (fun f => f r) (Nat.factorization_mul (pow_ne_zero (L.factorization p) hp.ne_zero) hq_pos)
        simpa [hq_mul, Finsupp.add_apply] using this
      have hL_dvd_X : L ∣ p ^ M * q := by
        unfold L lcmInterval
        refine Finset.lcm_dvd fun a ha => ?_
        have ha_pos : a ≠ 0 := (mem_lcmInterval_Ioc_pos ha).ne'
        have ha_dvd_L : a ∣ L := Finset.dvd_lcm ha
        refine (Nat.factorization_le_iff_dvd ha_pos hX_pos).mp fun r => ?_
        rw [Nat.factorization_mul (pow_ne_zero M hp.ne_zero) hq_pos, Finsupp.add_apply]
        by_cases hrp : r = p
        · subst hrp
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
          exact le_trans (Finset.le_sup (f := fun x => x.factorization r) ha) (Nat.le_add_right M _)
        · have hpr : (p ^ (L.factorization p)).factorization r = 0 := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have h0 : p.factorization r = 0 := by
              by_cases hr : r.Prime
              · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                  hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp hdvd)
              · exact Nat.factorization_eq_zero_of_not_prime p hr
            rw [h0, mul_zero]
          have ha_le_L : a.factorization r ≤ L.factorization r :=
            (Nat.factorization_le_iff_dvd ha_pos hLpos).mpr ha_dvd_L r
          have hq_eq : q.factorization r = L.factorization r := by
            have := hq_fac r; rw [hpr, zero_add] at this; exact this.symm
          omega
      have hL_le_X := (Nat.factorization_le_iff_dvd hLpos hX_pos).mpr hL_dvd_X p
      rw [Nat.factorization_mul (pow_ne_zero M hp.ne_zero) hq_pos, Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at hL_le_X
      have hqp0 : q.factorization p = 0 := by
        have := hq_fac p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at this
        omega
      omega
    · refine Finset.sup_le fun a ha => ?_
      have ha_pos : a ≠ 0 := (mem_lcmInterval_Ioc_pos ha).ne'
      have ha_dvd : a ∣ lcmInterval n k := Finset.dvd_lcm ha
      exact (Nat.factorization_le_iff_dvd ha_pos hLpos).mpr ha_dvd p
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    symm
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun a _ =>
      by rw [Nat.factorization_eq_zero_of_not_prime _ hp])

private lemma Nat_dvd_sub {q m n : ℕ} (h : n ≤ m) (hkm : q ∣ m) (hkn : q ∣ n) : q ∣ m - n := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · have hm0 : m = 0 := Nat.eq_zero_of_zero_dvd (by simpa [hq] using hkm)
    have hn0 : n = 0 := Nat.eq_zero_of_zero_dvd (by simpa [hq] using hkn)
    subst hm0; subst hn0; subst hq
    exact dvd_zero 0
  · obtain ⟨a, rfl⟩ := hkm
    obtain ⟨b, rfl⟩ := hkn
    have : b ≤ a := Nat.le_of_mul_le_mul_left h hq
    rw [← Nat.mul_sub_left_distrib]
    exact dvd_mul_right _ _

private lemma add_div_ge_div_add (x y q : ℕ) (hq : 0 < q) :
    x / q + y / q ≤ (x + y) / q := by
  have hmul : (x / q + y / q) * q ≤ x + y := by
    have hx : q * (x / q) ≤ x := Nat.mul_div_le x q
    have hy : q * (y / q) ≤ y := Nat.mul_div_le y q
    have : (x / q + y / q) * q = q * (x / q) + q * (y / q) := by ring
    omega
  exact (Nat.le_div_iff_mul_le hq).mpr hmul

private lemma factorization_lcmInterval_zero (N p : ℕ) (hN : 0 < N) (hp : p.Prime) :
    (lcmInterval 0 N).factorization p = Nat.log p N := by
  have hk : 0 < N := hN
  rw [factorization_lcmInterval 0 N p hk]
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro a ha
    have ha0 : a ≠ 0 := (mem_lcmInterval_Ioc_pos ha).ne'
    have haN : a ≤ N := by
      have := (mem_Ioc.mp ha).2
      simpa using this
    have hpow_dvd : p ^ a.factorization p ∣ a :=
      (hp.pow_dvd_iff_le_factorization ha0).mpr le_rfl
    have hpow_le : p ^ a.factorization p ≤ a :=
      Nat.le_of_dvd ha0.bot_lt hpow_dvd
    have : a.factorization p ≤ Nat.log p a :=
      Nat.le_log_of_pow_le hp.one_lt hpow_le
    exact this.trans (Nat.log_mono_right haN)
  · have hN0 : N ≠ 0 := hN.ne'
    have hpow : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p hN0
    have hmem : p ^ Nat.log p N ∈ Ioc 0 N := by
      have hpos : 0 < p ^ Nat.log p N := Nat.pow_pos hp.pos
      simp [mem_Ioc, hpos, hpow]
    have hfac : (p ^ Nat.log p N).factorization p = Nat.log p N := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self]
      exact nsmul_one _
    have hmem' : p ^ Nat.log p N ∈ Ioc 0 (0 + N) := by simpa using hmem
    exact le_sup_of_le hmem' (le_of_eq hfac.symm)

/-- Elementary strict gap `n + k < m` via the unique 2-adic midpoint between the two blocks. -/
private lemma eq_lcmInterval_implies_strict_gap {m n k : ℕ}
    (hk : 2 ≤ k) (hm : m ≥ n + k)
    (heq : lcmInterval m k = lcmInterval n k) : n + k < m := by
  have hkpos : 0 < k := by omega
  set e := (lcmInterval n k).factorization 2
  have hne1 : (Ioc n (n + k)).Nonempty := Ioc_nonempty_of_pos_length n k hkpos
  have hne2 : (Ioc m (m + k)).Nonempty := Ioc_nonempty_of_pos_length m k hkpos
  obtain ⟨a, ha, ha_val⟩ := Finset.exists_mem_eq_sup (Ioc n (n + k)) hne1
    (fun x => x.factorization 2)
  obtain ⟨b, hb, hb_val⟩ := Finset.exists_mem_eq_sup (Ioc m (m + k)) hne2
    (fun x => x.factorization 2)
  rw [← factorization_lcmInterval n k 2 hkpos] at ha_val
  rw [← factorization_lcmInterval m k 2 hkpos, heq] at hb_val
  change e = a.factorization 2 at ha_val
  change e = b.factorization 2 at hb_val
  have ha_pos : 0 < a := mem_lcmInterval_Ioc_pos ha
  have hb_pos : 0 < b := mem_lcmInterval_Ioc_pos hb
  have ha_dvd : 2 ^ e ∣ a :=
    (Nat.prime_two.pow_dvd_iff_le_factorization ha_pos.ne').mpr (le_of_eq ha_val)
  have hb_dvd : 2 ^ e ∣ b :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hb_pos.ne').mpr (le_of_eq hb_val)
  obtain ⟨u, hu⟩ := ha_dvd
  obtain ⟨v, hv⟩ := hb_dvd
  have h2e_pos : 0 < 2 ^ e := pow_pos (by omega) e
  have hu_odd : u % 2 = 1 := by
    by_contra hne
    have h2u : 2 ∣ u := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    obtain ⟨u', rfl⟩ := h2u
    have ha' : 2 ^ (e + 1) ∣ a := ⟨u', by rw [hu, pow_succ]; ring⟩
    have hle : e + 1 ≤ a.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization ha_pos.ne').mp ha'
    omega
  have hab : a < b := by
    have := mem_Ioc.mp ha; have := mem_Ioc.mp hb; omega
  have huv : u < v := by
    by_contra hge
    have : b ≤ a := by rw [hu, hv]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hv_odd : v % 2 = 1 := by
    by_contra hne
    have h2v : 2 ∣ v := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    obtain ⟨v', rfl⟩ := h2v
    have hb' : 2 ^ (e + 1) ∣ b := ⟨v', by rw [hv, pow_succ]; ring⟩
    have hle : e + 1 ≤ b.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hb_pos.ne').mp hb'
    omega
  set c := 2 ^ e * (u + 1)
  have hac : a < c := by rw [hu]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self u) h2e_pos
  have hcb : c < b := by
    have : u + 1 < v := by omega
    rw [hv]; exact Nat.mul_lt_mul_of_pos_left this h2e_pos
  have hc_dvd : 2 ^ (e + 1) ∣ c := by
    have h2u1 : 2 ∣ u + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    obtain ⟨w, hw⟩ := h2u1
    exact ⟨w, by dsimp [c]; rw [hw, pow_succ]; ring⟩
  have hno1 : ∀ x ∈ Ioc n (n + k), ¬ 2 ^ (e + 1) ∣ x := by
    intro x hx hdvd
    have hx_pos : 0 < x := mem_lcmInterval_Ioc_pos hx
    have h1 : e + 1 ≤ x.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hx_pos.ne').mp hdvd
    have h2 : x.factorization 2 ≤ e := by
      dsimp [e]; rw [factorization_lcmInterval n k 2 hkpos]
      exact Finset.le_sup (f := fun y => y.factorization 2) hx
    omega
  have hno2 : ∀ x ∈ Ioc m (m + k), ¬ 2 ^ (e + 1) ∣ x := by
    intro x hx hdvd
    have hx_pos : 0 < x := mem_lcmInterval_Ioc_pos hx
    have h1 : e + 1 ≤ x.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hx_pos.ne').mp hdvd
    have h2 : x.factorization 2 ≤ e := by
      dsimp [e]; rw [← heq, factorization_lcmInterval m k 2 hkpos]
      exact Finset.le_sup (f := fun y => y.factorization 2) hx
    omega
  have ha' := mem_Ioc.mp ha
  have hb' := mem_Ioc.mp hb
  have hc_gt : n + k < c := by
    by_contra hle
    exact hno1 c (mem_Ioc.mpr ⟨by omega, by omega⟩) hc_dvd
  have hc_le : c ≤ m := by
    by_contra hgt
    exact hno2 c (mem_Ioc.mpr ⟨by omega, by omega⟩) hc_dvd
  omega

-- =============================================================================
-- PRIME-POWER-FREE BLOCK, SHIFT BOUND, AND k = 5 DOUBLED-PAIR EXCLUSION
-- =============================================================================

theorem collision_Ioc_prime_power_free {m n k p r : ℕ} (hk : 0 < k) (hd : n + k ≤ m)
    (heq : lcmInterval m k = lcmInterval n k) (hp : p.Prime) (_hr : 1 ≤ r)
    (hmem : p ^ r ∈ Ioc m (m + k)) : False := by
  have hMpos : 0 < lcmInterval m k := lcmInterval_pos m k hk
  have hdvd : p ^ r ∣ lcmInterval m k := by
    unfold lcmInterval; exact dvd_lcm hmem
  have hfac : r ≤ (lcmInterval n k).factorization p := by
    rw [← heq]
    exact (hp.pow_dvd_iff_le_factorization hMpos.ne').mp hdvd
  have hne : (Ioc n (n + k)).Nonempty := Ioc_nonempty_of_pos_length n k hk
  obtain ⟨a, ha, hasup⟩ := Finset.exists_mem_eq_sup (Ioc n (n + k)) hne
    (fun x => x.factorization p)
  rw [factorization_lcmInterval n k p hk, hasup] at hfac
  have hdvd_a : p ^ r ∣ a :=
    (hp.pow_dvd_iff_le_factorization (mem_lcmInterval_Ioc_pos ha).ne').mpr hfac
  have hle_a : p ^ r ≤ a := Nat.le_of_dvd (mem_lcmInterval_Ioc_pos ha) hdvd_a
  have ha_le : a ≤ n + k := (mem_Ioc.mp ha).2
  have hgt_m : m < p ^ r := (mem_Ioc.mp hmem).1
  omega

/-- **Theorem T6 (Universal Prime-Power Shift Bound)**:
    Every prime power `p^r ∣ lcmInterval m k` satisfies `p^r ≤ m - n + k - 1`. -/
theorem collision_prime_power_dvd_le_shift_add {m n k p r : ℕ} (hk : 0 < k) (hd : n + k ≤ m)
    (heq : lcmInterval m k = lcmInterval n k) (hp : p.Prime) (_hr : 1 ≤ r)
    (hdvd : p ^ r ∣ lcmInterval m k) : p ^ r ≤ m - n + k - 1 := by
  have hMpos : 0 < lcmInterval m k := lcmInterval_pos m k hk
  have hfac_m : r ≤ (lcmInterval m k).factorization p :=
    (hp.pow_dvd_iff_le_factorization hMpos.ne').mp hdvd
  have hfac_n : r ≤ (lcmInterval n k).factorization p := by rwa [← heq]
  obtain ⟨b, hb, hbsup⟩ := Finset.exists_mem_eq_sup (Ioc m (m + k))
    (Ioc_nonempty_of_pos_length m k hk) (fun x => x.factorization p)
  obtain ⟨a, ha, hasup⟩ := Finset.exists_mem_eq_sup (Ioc n (n + k))
    (Ioc_nonempty_of_pos_length n k hk) (fun x => x.factorization p)
  rw [factorization_lcmInterval m k p hk, hbsup] at hfac_m
  rw [factorization_lcmInterval n k p hk, hasup] at hfac_n
  have hdb : p ^ r ∣ b := (hp.pow_dvd_iff_le_factorization (mem_lcmInterval_Ioc_pos hb).ne').mpr hfac_m
  have hda : p ^ r ∣ a := (hp.pow_dvd_iff_le_factorization (mem_lcmInterval_Ioc_pos ha).ne').mpr hfac_n
  have haI := mem_Ioc.mp ha
  have hbI := mem_Ioc.mp hb
  have hdsub : p ^ r ∣ b - a := Nat_dvd_sub (by omega) hdb hda
  have hle : p ^ r ≤ b - a := Nat.le_of_dvd (by omega) hdsub
  omega

-- =============================================================================

private lemma collision_two_adic_champion_double_not_mem {m n k u : ℕ} (hk : 0 < k)
    (heq : lcmInterval m k = lcmInterval n k)
    (hu : u ∈ Ioc n (n + k))
    (hchamp : u.factorization 2 = (lcmInterval n k).factorization 2)
    (h2u : 2 * u ∈ Ioc m (m + k)) : False := by
  have hu_pos : 0 < u := mem_lcmInterval_Ioc_pos hu
  have hval : (2 * u).factorization 2 = u.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by omega) hu_pos.ne', Finsupp.add_apply,
        Nat.prime_two.factorization_self]
    omega
  have hle : (2 * u).factorization 2 ≤ (lcmInterval m k).factorization 2 := by
    rw [factorization_lcmInterval m k 2 hk]
    exact Finset.le_sup (f := fun x => x.factorization 2) h2u
  rw [heq, ← hchamp] at hle
  omega

private lemma collision_not_two_mul_add_three_k5 (n : ℕ) :
    lcmInterval (2 * n + 3) 5 ≠ lcmInterval n 5 := by
  intro heq
  have hk5 : (0 : ℕ) < 5 := by omega
  have hne : (Ioc n (n + 5)).Nonempty := Ioc_nonempty_of_pos_length n 5 hk5
  obtain ⟨u, hu, hchamp⟩ := Finset.exists_mem_eq_sup (Ioc n (n + 5)) hne
    (fun x => x.factorization 2)
  rw [← factorization_lcmInterval n 5 2 hk5] at hchamp
  have hu_bounds : n + 1 ≤ u ∧ u ≤ n + 5 := by
    have := mem_Ioc.mp hu; omega
  have hu_end : u = n + 1 ∨ u = n + 5 := by
    by_contra hmid
    have h2u : 2 * u ∈ Ioc (2 * n + 3) (2 * n + 3 + 5) := by
      simp only [mem_Ioc]; omega
    exact collision_two_adic_champion_double_not_mem hk5 heq hu hchamp.symm h2u
  have h4_mem : ∃ x ∈ Ioc n (n + 5), 4 ∣ x := by
    refine ⟨n + 4 - n % 4, ?_, ?_⟩
    · simp only [mem_Ioc]; omega
    · rw [Nat.dvd_iff_mod_eq_zero]; omega
  obtain ⟨x4, hx4, h4x4⟩ := h4_mem
  have hx4_pos : 0 < x4 := mem_lcmInterval_Ioc_pos hx4
  have h2le : 2 ≤ (lcmInterval n 5).factorization 2 := by
    have hx4_val : 2 ≤ x4.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hx4_pos.ne').mp (show 2 ^ 2 ∣ x4 from h4x4)
    have hle : x4.factorization 2 ≤ (lcmInterval n 5).factorization 2 := by
      rw [factorization_lcmInterval n 5 2 hk5]
      exact Finset.le_sup (f := fun x => x.factorization 2) hx4
    omega
  have hu_pos : 0 < u := mem_lcmInterval_Ioc_pos hu
  have h4u : 4 ∣ u := by
    have : 2 ^ 2 ∣ u := (Nat.prime_two.pow_dvd_iff_le_factorization hu_pos.ne').mpr (by omega)
    exact this
  have hmod4 : (n + 1) % 4 = 0 := by
    rcases hu_end with rfl | rfl <;> rw [Nat.dvd_iff_mod_eq_zero] at h4u <;> omega
  have h8_mem : ∃ x ∈ Ioc n (n + 5), 8 ∣ x := by
    by_cases h8 : (n + 1) % 8 = 0
    · exact ⟨n + 1, by simp only [mem_Ioc]; omega, Nat.dvd_iff_mod_eq_zero.mpr h8⟩
    · exact ⟨n + 5, by simp only [mem_Ioc]; omega, Nat.dvd_iff_mod_eq_zero.mpr (by omega)⟩
  obtain ⟨x8, hx8, h8x8⟩ := h8_mem
  have hx8_pos : 0 < x8 := mem_lcmInterval_Ioc_pos hx8
  have h3le : 3 ≤ (lcmInterval n 5).factorization 2 := by
    have hx8_val : 3 ≤ x8.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hx8_pos.ne').mp (show 2 ^ 3 ∣ x8 from h8x8)
    have hle : x8.factorization 2 ≤ (lcmInterval n 5).factorization 2 := by
      rw [factorization_lcmInterval n 5 2 hk5]
      exact Finset.le_sup (f := fun x => x.factorization 2) hx8
    omega
  have hno8 : ∀ y ∈ Ioc (2 * n + 3) (2 * n + 3 + 5), y.factorization 2 ≤ 2 := by
    intro y hy
    have hy_b : 2 * n + 4 ≤ y ∧ y ≤ 2 * n + 8 := by
      have := mem_Ioc.mp hy; omega
    have hndvd : ¬ 8 ∣ y := by
      rw [Nat.dvd_iff_mod_eq_zero]; omega
    by_contra hgt
    have hy_pos : 0 < y := mem_lcmInterval_Ioc_pos hy
    have : 2 ^ 3 ∣ y := (Nat.prime_two.pow_dvd_iff_le_factorization hy_pos.ne').mpr (by omega)
    exact hndvd this
  have hle2 : (lcmInterval (2 * n + 3) 5).factorization 2 ≤ 2 := by
    rw [factorization_lcmInterval (2 * n + 3) 5 2 hk5]
    exact Finset.sup_le hno8
  rw [heq] at hle2
  omega

-- =============================================================================
-- UNIVERSAL ELEMENTARY ONE-HOLE (`n + k + 2 ≤ m`) & TWO-HOLE (`n + k + 3 ≤ m`)
-- =============================================================================

section OneHoleUniversal

private lemma two_mul_choose_two_mul_add_one_le (m : ℕ) :
    Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
    congr 1
    omega
  have hmem1 : m ∈ range (2 * m + 2) := mem_range.mpr (by omega)
  have hmem2 : m + 1 ∈ range (2 * m + 2) := mem_range.mpr (by omega)
  have hpair :
      Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
        ∑ j ∈ range (2 * m + 2), Nat.choose (2 * m + 1) j := by
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ range (2 * m + 2) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset (f := fun j => Nat.choose (2 * m + 1) j) hsub
    rwa [Finset.sum_pair (by omega : m ≠ m + 1)] at hsum
  have hbin : ∑ j ∈ range (2 * m + 2), Nat.choose (2 * m + 1) j = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  omega

private lemma four_pow_le_two_mul_add_one_mul_choose (L : ℕ) :
    4 ^ L ≤ (2 * L + 1) * Nat.choose (2 * L) L := by
  have hmax : ∀ j ∈ range (2 * L + 1), Nat.choose (2 * L) j ≤ Nat.choose (2 * L) L := by
    intro j _
    simpa [Nat.mul_div_cancel_left L (by omega : 0 < 2)] using Nat.choose_le_middle j (2 * L)
  calc 4 ^ L = 2 ^ (2 * L) := by rw [pow_mul]; norm_num
    _ = ∑ j ∈ range (2 * L + 1), Nat.choose (2 * L) j := (Nat.sum_range_choose (2 * L)).symm
    _ ≤ ∑ _j ∈ range (2 * L + 1), Nat.choose (2 * L) L := Finset.sum_le_sum hmax
    _ = (2 * L + 1) * Nat.choose (2 * L) L := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma lcmInterval_zero_even_dvd (m : ℕ) (hm : 1 ≤ m) :
    lcmInterval 0 (2 * m) ∣ 2 * lcmInterval 0 (2 * m - 1) := by
  have hpos1 : lcmInterval 0 (2 * m) ≠ 0 := (lcmInterval_pos 0 (2 * m) (by omega)).ne'
  have hpos2 : 2 * lcmInterval 0 (2 * m - 1) ≠ 0 := by
    have := lcmInterval_pos 0 (2 * m - 1) (by omega)
    omega
  refine (Nat.factorization_le_iff_dvd hpos1 hpos2).mp fun p => ?_
  by_cases hp : p.Prime
  · rw [factorization_lcmInterval_zero (2 * m) p (by omega) hp]
    rw [Nat.factorization_mul (by omega) (lcmInterval_pos 0 (2 * m - 1) (by omega)).ne']
    rw [Finsupp.add_apply, factorization_lcmInterval_zero (2 * m - 1) p (by omega) hp]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [Nat.Prime.factorization_self Nat.prime_two]
      have hlt : 2 * m < 2 ^ (Nat.log 2 (2 * m - 1) + 2) := by
        have h1 : 2 * m - 1 < 2 ^ (Nat.log 2 (2 * m - 1) + 1) :=
          Nat.lt_pow_succ_log_self (by omega) (2 * m - 1)
        rw [pow_succ]
        omega
      have hlog : Nat.log 2 (2 * m) < Nat.log 2 (2 * m - 1) + 2 :=
        (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
      omega
    · have hzero : (2 : ℕ).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by
          intro hdvd
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
          exact hp2 this)
      rw [hzero, zero_add]
      by_contra hgt
      have hle : Nat.log p (2 * m - 1) + 1 ≤ Nat.log p (2 * m) := by omega
      have hp1 : p ^ (Nat.log p (2 * m - 1) + 1) ≤ p ^ Nat.log p (2 * m) :=
        Nat.pow_le_pow_right hp.pos hle
      have hp2' : p ^ Nat.log p (2 * m) ≤ 2 * m := Nat.pow_log_le_self p (by omega)
      have hp3 : 2 * m - 1 < p ^ (Nat.log p (2 * m - 1) + 1) :=
        Nat.lt_pow_succ_log_self hp.one_lt (2 * m - 1)
      have heq : p ^ Nat.log p (2 * m) = 2 * m := by omega
      have hdvd2 : 2 ∣ p ^ Nat.log p (2 * m) := ⟨m, by omega⟩
      have hdvd_p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd2
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd_p
      exact hp2 this.symm
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma lcmInterval_zero_odd_dvd (m : ℕ) (hm : 1 ≤ m) :
    lcmInterval 0 (2 * m + 1) ∣ lcmInterval 0 (m + 1) * Nat.choose (2 * m + 1) m := by
  have hpos1 : lcmInterval 0 (2 * m + 1) ≠ 0 := (lcmInterval_pos 0 (2 * m + 1) (by omega)).ne'
  have hch_pos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
  have hpos2 : lcmInterval 0 (m + 1) * Nat.choose (2 * m + 1) m ≠ 0 :=
    Nat.mul_ne_zero (lcmInterval_pos 0 (m + 1) (by omega)).ne' hch_pos.ne'
  refine (Nat.factorization_le_iff_dvd hpos1 hpos2).mp fun p => ?_
  by_cases hp : p.Prime
  · rw [factorization_lcmInterval_zero (2 * m + 1) p (by omega) hp]
    rw [Nat.factorization_mul (lcmInterval_pos 0 (m + 1) (by omega)).ne' hch_pos.ne']
    rw [Finsupp.add_apply, factorization_lcmInterval_zero (m + 1) p (by omega) hp]
    set r := Nat.log p (2 * m + 1)
    set s := Nat.log p (m + 1)
    by_cases hrs : r ≤ s
    · omega
    · have hsr : s < r := by omega
      set K := r + 1
      have hK_big : Nat.log p (2 * m + 1) < K := Nat.lt_succ_self r
      have hK_m : Nat.log p m < K :=
        Nat.lt_of_le_of_lt (Nat.log_mono_right (by omega : m ≤ 2 * m + 1)) hK_big
      have hK_m1 : Nat.log p (m + 1) < K :=
        Nat.lt_of_le_of_lt (Nat.log_mono_right (by omega : m + 1 ≤ 2 * m + 1)) hK_big
      have hfact_id :
          Nat.choose (2 * m + 1) m * m.factorial * (m + 1).factorial = (2 * m + 1).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
        rwa [show 2 * m + 1 - m = m + 1 by omega] at this
      have hfac_eq :
          (Nat.choose (2 * m + 1) m).factorization p +
              m.factorial.factorization p + (m + 1).factorial.factorization p =
            (2 * m + 1).factorial.factorization p := by
        have hmul1 :
            (Nat.choose (2 * m + 1) m * m.factorial * (m + 1).factorial).factorization p =
              (Nat.choose (2 * m + 1) m).factorization p +
                m.factorial.factorization p + (m + 1).factorial.factorization p := by
          rw [Nat.factorization_mul (Nat.mul_ne_zero hch_pos.ne' (Nat.factorial_pos m).ne')
              (Nat.factorial_pos (m + 1)).ne']
          rw [Nat.factorization_mul hch_pos.ne' (Nat.factorial_pos m).ne']
          simp [Finsupp.add_apply]
        rw [← hmul1, hfact_id]
      rw [Nat.factorization_factorial hp hK_m, Nat.factorization_factorial hp hK_m1,
          Nat.factorization_factorial hp hK_big] at hfac_eq
      have hsplit1 :
          ∑ j ∈ Ico 1 K, (2 * m + 1) / p ^ j =
            ∑ j ∈ Ico 1 (s + 1), (2 * m + 1) / p ^ j +
              ∑ j ∈ Ico (s + 1) K, (2 * m + 1) / p ^ j :=
        (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ K)).symm
      have hsplit2 :
          ∑ j ∈ Ico 1 K, m / p ^ j =
            ∑ j ∈ Ico 1 (s + 1), m / p ^ j + ∑ j ∈ Ico (s + 1) K, m / p ^ j :=
        (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ K)).symm
      have hsplit3 :
          ∑ j ∈ Ico 1 K, (m + 1) / p ^ j =
            ∑ j ∈ Ico 1 (s + 1), (m + 1) / p ^ j + ∑ j ∈ Ico (s + 1) K, (m + 1) / p ^ j :=
        (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ K)).symm
      have hlow :
          ∑ j ∈ Ico 1 (s + 1), (m / p ^ j + (m + 1) / p ^ j) ≤
            ∑ j ∈ Ico 1 (s + 1), (2 * m + 1) / p ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa [show m + (m + 1) = 2 * m + 1 by omega] using
          add_div_ge_div_add m (m + 1) (p ^ j) (pow_pos hp.pos j)
      have hlow' :
          ∑ j ∈ Ico 1 (s + 1), m / p ^ j + ∑ j ∈ Ico 1 (s + 1), (m + 1) / p ^ j ≤
            ∑ j ∈ Ico 1 (s + 1), (2 * m + 1) / p ^ j := by
        rwa [← Finset.sum_add_distrib]
      have hzero_m : ∑ j ∈ Ico (s + 1) K, m / p ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := (mem_Ico.mp hj).1
        have hlt : m + 1 < p ^ j :=
          lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt (m + 1))
            (Nat.pow_le_pow_right hp.pos hj')
        exact Nat.div_eq_of_lt (by omega)
      have hzero_m1 : ∑ j ∈ Ico (s + 1) K, (m + 1) / p ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := (mem_Ico.mp hj).1
        have hlt : m + 1 < p ^ j :=
          lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt (m + 1))
            (Nat.pow_le_pow_right hp.pos hj')
        exact Nat.div_eq_of_lt hlt
      have hone_top : r - s ≤ ∑ j ∈ Ico (s + 1) K, (2 * m + 1) / p ^ j := by
        have hge1 : ∀ j ∈ Ico (s + 1) K, 1 ≤ (2 * m + 1) / p ^ j := by
          intro j hj
          have hj_lt : j ≤ r := by have := (mem_Ico.mp hj).2; omega
          have hle : p ^ j ≤ 2 * m + 1 :=
            le_trans (Nat.pow_le_pow_right hp.pos hj_lt) (Nat.pow_log_le_self p (by omega))
          exact (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr (by simpa using hle)
        calc r - s = (Ico (s + 1) K).card := by rw [Nat.card_Ico]; dsimp [K]; omega
          _ = ∑ _j ∈ Ico (s + 1) K, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ j ∈ Ico (s + 1) K, (2 * m + 1) / p ^ j := Finset.sum_le_sum hge1
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Universal elementary LCM bound: `lcm(1..N) ≤ 4 ^ (N - 1)` for all `1 ≤ N`,
    proved with zero `decide` and zero prime estimates. -/
theorem lcmInterval_zero_le_four_pow_sub_one (N : ℕ) (hN : 1 ≤ N) :
    lcmInterval 0 N ≤ 4 ^ (N - 1) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
      by_cases hN1 : N = 1
      · subst hN1
        have h1 : lcmInterval 0 1 = 1 := by
          unfold lcmInterval
          have : Ioc 0 1 = {1} := by ext x; simp only [mem_Ioc, mem_singleton]; omega
          rw [this]; simp
        rw [h1]; norm_num
      · rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm1 : 1 ≤ m := by omega
          have hN_eq : N = 2 * m := by omega
          rw [hN_eq]
          have hdvd := lcmInterval_zero_even_dvd m hm1
          have hpos : 0 < 2 * lcmInterval 0 (2 * m - 1) :=
            Nat.mul_pos (by omega) (lcmInterval_pos 0 (2 * m - 1) (by omega))
          have hle1 : lcmInterval 0 (2 * m) ≤ 2 * lcmInterval 0 (2 * m - 1) :=
            Nat.le_of_dvd hpos hdvd
          have hih := ih (2 * m - 1) (by omega) (by omega)
          have hpow : 2 * 4 ^ (2 * m - 1 - 1) ≤ 4 ^ (2 * m - 1) := by
            have hsub : 2 * m - 1 = (2 * m - 1 - 1) + 1 := by omega
            conv_rhs => rw [hsub, pow_succ']
            omega
          exact le_trans hle1 (le_trans (Nat.mul_le_mul_left 2 hih) hpow)
        · have hm1 : 1 ≤ m := by omega
          have hN_eq : N = 2 * m + 1 := by omega
          rw [hN_eq]
          have hdvd := lcmInterval_zero_odd_dvd m hm1
          have hpos : 0 < lcmInterval 0 (m + 1) * Nat.choose (2 * m + 1) m :=
            Nat.mul_pos (lcmInterval_pos 0 (m + 1) (by omega)) (Nat.choose_pos (by omega))
          have hle1 : lcmInterval 0 (2 * m + 1) ≤ lcmInterval 0 (m + 1) * Nat.choose (2 * m + 1) m :=
            Nat.le_of_dvd hpos hdvd
          have hih := ih (m + 1) (by omega) (by omega)
          have hch := two_mul_choose_two_mul_add_one_le m
          calc lcmInterval 0 (2 * m + 1)
              ≤ lcmInterval 0 (m + 1) * Nat.choose (2 * m + 1) m := hle1
            _ ≤ 4 ^ m * 4 ^ m := by
                simpa [show m + 1 - 1 = m by omega] using Nat.mul_le_mul hih hch
            _ = 4 ^ (2 * m + 1 - 1) := by
                rw [show 2 * m + 1 - 1 = m + m by omega, pow_add]

private lemma two_adic_unique_max_in_Icc {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ x₂ ∈ Icc a b, 1 ≤ x₂.factorization 2 ∧
      ∀ y ∈ Icc a b, y ≠ x₂ → ¬ 2 ^ (x₂.factorization 2) ∣ y := by
  have hne : (Icc a b).Nonempty := ⟨a, mem_Icc.mpr ⟨le_rfl, hab.le⟩⟩
  set M := (Icc a b).sup (fun x => x.factorization 2)
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := exists_mem_eq_sup (Icc a b) hne (fun x => x.factorization 2)
  have hx₂_eq : x₂.factorization 2 = M := hx₂_eq.symm
  have hM1 : 1 ≤ M := by
    have ha1 : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl, hab.le⟩
    have ha2 : a + 1 ∈ Icc a b := mem_Icc.mpr ⟨by omega, by omega⟩
    rcases Nat.even_or_odd a with heven | hodd
    · have hdvd : 2 ∣ a := even_iff_two_dvd.mp heven
      have h1 : 1 ≤ a.factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
      exact le_trans h1 (le_sup_of_le ha1 le_rfl)
    · have heven : Even (a + 1) := by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr hodd
      have hdvd : 2 ∣ a + 1 := even_iff_two_dvd.mp heven
      have h1 : 1 ≤ (a + 1).factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
      exact le_trans h1 (le_sup_of_le ha2 le_rfl)
  refine ⟨x₂, hx₂, by rw [hx₂_eq]; exact hM1, ?_⟩
  intro y hy hne_y hdvd_y
  have hy_pos : y ≠ 0 := by have := (mem_Icc.mp hy).1; omega
  have hx₂_pos : x₂ ≠ 0 := by have := (mem_Icc.mp hx₂).1; omega
  have hy_le : y.factorization 2 ≤ M := le_sup_of_le hy le_rfl
  have hy_ge : M ≤ y.factorization 2 := by
    rw [← hx₂_eq]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hy_pos).mp hdvd_y
  have hy_eq : y.factorization 2 = M := le_antisymm hy_le hy_ge
  have hx₂_dvd : 2 ^ M ∣ x₂ :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hx₂_pos).mpr hx₂_eq.ge
  have huniq : ∀ x₁ y₁, x₁ ∈ Icc a b → y₁ ∈ Icc a b →
      x₁.factorization 2 = M → y₁.factorization 2 = M → x₁ < y₁ → False := by
    intro x₁ y₁ hx₁ hy₁ hx₁_eq hy₁_eq hlt
    have hx₁_pos : x₁ ≠ 0 := by have := (mem_Icc.mp hx₁).1; omega
    have hy₁_pos : y₁ ≠ 0 := by have := (mem_Icc.mp hy₁).1; omega
    obtain ⟨u, hu⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hx₁_pos).mpr hx₁_eq.ge
    obtain ⟨v, hv⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hy₁_pos).mpr hy₁_eq.ge
    have h2M_pos : 0 < 2 ^ M := pow_pos (by omega) M
    have huv : u < v := by
      by_contra hle
      have : v ≤ u := by omega
      have : 2 ^ M * v ≤ 2 ^ M * u := Nat.mul_le_mul_left _ this
      omega
    have hu_odd : ¬ 2 ∣ u := by
      intro ⟨k, hk⟩
      have hdvd : 2 ^ (M + 1) ∣ x₁ := ⟨k, by rw [hu, hk, pow_succ]; ring⟩
      have hge : M + 1 ≤ x₁.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hx₁_pos).mp hdvd
      omega
    have hv_odd : ¬ 2 ∣ v := by
      intro ⟨k, hk⟩
      have hdvd : 2 ^ (M + 1) ∣ y₁ := ⟨k, by rw [hv, hk, pow_succ]; ring⟩
      have hge : M + 1 ≤ y₁.factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hy₁_pos).mp hdvd
      omega
    have huv1 : u + 1 < v := by
      by_contra hle
      have : v = u + 1 := by omega
      have heven_v : 2 ∣ u + 1 := by
        rcases Nat.even_or_odd u with he | ho
        · exact absurd (even_iff_two_dvd.mp he) hu_odd
        · exact even_iff_two_dvd.mp (by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr ho)
      exact hv_odd (this ▸ heven_v)
    set w := 2 ^ M * (u + 1)
    have hw_mem : w ∈ Icc a b := by
      have hx₁m := mem_Icc.mp hx₁
      have hy₁m := mem_Icc.mp hy₁
      have hxw : x₁ < w := by rw [hu]; dsimp [w]; nlinarith
      have hwy : w < y₁ := by rw [hv]; dsimp [w]; nlinarith
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have heven_u1 : 2 ∣ u + 1 := by
      rcases Nat.even_or_odd u with he | ho
      · exact absurd (even_iff_two_dvd.mp he) hu_odd
      · exact even_iff_two_dvd.mp (by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr ho)
    obtain ⟨k, hk⟩ := heven_u1
    have hdvd_w : 2 ^ (M + 1) ∣ w := ⟨k, by dsimp [w]; rw [hk, pow_succ]; ring⟩
    have hw_pos : w ≠ 0 := by have := (mem_Icc.mp hw_mem).1; omega
    have hge_w : M + 1 ≤ w.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hw_pos).mp hdvd_w
    have hle_w : w.factorization 2 ≤ M := le_sup_of_le hw_mem le_rfl
    omega
  rcases lt_or_gt_of_ne hne_y with hlt | hlt
  · exact huniq y x₂ hy hx₂ hy_eq hx₂_eq hlt
  · exact huniq x₂ y hx₂ hy hx₂_eq hy_eq hlt

private lemma sum_factorization_Ioc_zero (N p : ℕ) (hp : p.Prime) :
    ∑ d ∈ Ioc 0 N, d.factorization p = N.factorial.factorization p := by
  induction N with
  | zero => simp
  | succ k ih =>
      have hset : Ioc 0 (k + 1) = insert (k + 1) (Ioc 0 k) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hnot : k + 1 ∉ Ioc 0 k := by simp [mem_Ioc]
      rw [hset, Finset.sum_insert hnot, ih, Nat.factorial_succ,
          Nat.factorization_mul (by omega) (Nat.factorial_pos k).ne', Finsupp.add_apply]

private lemma sum_factorization_erase_max_le_factorial {a b xp p : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hp : p.Prime) (hxp : xp ∈ Icc a b)
    (hmax : ∀ y ∈ Icc a b, y.factorization p ≤ xp.factorization p) :
    ∑ x ∈ (Icc a b).erase xp, x.factorization p ≤ (b - a).factorial.factorization p := by
  have hsplit : (Icc a b).erase xp = Ico a xp ∪ Ioc xp b := by
    have hxp' := mem_Icc.mp hxp
    ext x
    simp only [mem_erase, mem_Icc, mem_union, mem_Ico, mem_Ioc]
    omega
  have hdisj : Disjoint (Ico a xp) (Ioc xp b) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    simp only [mem_Ico, mem_Ioc] at hx hy
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hxp_mem := mem_Icc.mp hxp
  have hleft : ∑ x ∈ Ico a xp, x.factorization p ≤ (xp - a).factorial.factorization p := by
    rw [← sum_factorization_Ioc_zero (xp - a) p hp]
    have hbij :
        ∑ x ∈ Ico a xp, x.factorization p ≤ ∑ x ∈ Ico a xp, (xp - x).factorization p := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := mem_Ico.mp hx
      have hx_mem : x ∈ Icc a b := mem_Icc.mpr ⟨hx'.1, by omega⟩
      have hle : x.factorization p ≤ xp.factorization p := hmax x hx_mem
      have hdvd1 : p ^ (x.factorization p) ∣ x := Nat.ordProj_dvd x p
      have hdvd2 : p ^ (x.factorization p) ∣ xp :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr hle
      have hdvd_sub : p ^ (x.factorization p) ∣ xp - x :=
        Nat_dvd_sub hx'.2.le hdvd2 hdvd1
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd_sub
    refine le_trans hbij ?_
    have heq : ∑ x ∈ Ico a xp, (xp - x).factorization p = ∑ d ∈ Ioc 0 (xp - a), d.factorization p := by
      refine Finset.sum_bij (fun x _ => xp - x) ?_ ?_ ?_ ?_
      · intro x hx; have hx' := mem_Ico.mp hx; simp [mem_Ioc]; omega
      · intro x₁ hx₁ x₂ hx₂ h; have hx₁' := mem_Ico.mp hx₁; have hx₂' := mem_Ico.mp hx₂; omega
      · intro d hd; have hd' := mem_Ioc.mp hd
        exact ⟨xp - d, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    exact heq.le
  have hright : ∑ x ∈ Ioc xp b, x.factorization p ≤ (b - xp).factorial.factorization p := by
    rw [← sum_factorization_Ioc_zero (b - xp) p hp]
    have hbij :
        ∑ x ∈ Ioc xp b, x.factorization p ≤ ∑ x ∈ Ioc xp b, (x - xp).factorization p := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := mem_Ioc.mp hx
      have hx_mem : x ∈ Icc a b := mem_Icc.mpr ⟨by omega, hx'.2⟩
      have hle : x.factorization p ≤ xp.factorization p := hmax x hx_mem
      have hdvd1 : p ^ (x.factorization p) ∣ x := Nat.ordProj_dvd x p
      have hdvd2 : p ^ (x.factorization p) ∣ xp :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr hle
      have hdvd_sub : p ^ (x.factorization p) ∣ x - xp :=
        Nat_dvd_sub hx'.1.le hdvd1 hdvd2
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd_sub
    refine le_trans hbij ?_
    have heq : ∑ x ∈ Ioc xp b, (x - xp).factorization p = ∑ d ∈ Ioc 0 (b - xp), d.factorization p := by
      refine Finset.sum_bij (fun x _ => x - xp) ?_ ?_ ?_ ?_
      · intro x hx; have hx' := mem_Ioc.mp hx; simp [mem_Ioc]; omega
      · intro x₁ hx₁ x₂ hx₂ h; have hx₁' := mem_Ioc.mp hx₁; have hx₂' := mem_Ioc.mp hx₂; omega
      · intro d hd; have hd' := mem_Ioc.mp hd
        exact ⟨xp + d, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    exact heq.le
  have hdvd_fact : (xp - a).factorial * (b - xp).factorial ∣ (b - a).factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial (show xp - a ≤ b - a by omega)
    rw [show b - a - (xp - a) = b - xp by omega] at hch
    exact ⟨Nat.choose (b - a) (xp - a), by rw [← hch]; ring⟩
  have hfac_le :
      (xp - a).factorial.factorization p + (b - xp).factorial.factorization p ≤
        (b - a).factorial.factorization p := by
    rw [← Finsupp.add_apply,
        ← Nat.factorization_mul (Nat.factorial_pos _).ne' (Nat.factorial_pos _).ne']
    exact (Nat.factorization_le_iff_dvd
      (Nat.mul_ne_zero (Nat.factorial_pos _).ne' (Nat.factorial_pos _).ne')
      (Nat.factorial_pos _).ne').mpr hdvd_fact p
  omega

private lemma prod_erase_ge_factorial_mul_choose {a b z L : ℕ}
    (ha : 1 ≤ a) (hL_eq : L = b - a) (hL_le : L + 1 ≤ a) (hz : z ∈ Icc a b) :
    L.factorial * Nat.choose (2 * L) L ≤ ∏ x ∈ (Icc a b).erase z, x := by
  have hz_mem := mem_Icc.mp hz
  have h1 : ∏ x ∈ Icc a (b - 1), x ≤ ∏ x ∈ (Icc a b).erase z, x := by
    have heq :
        ∏ x ∈ Icc a (b - 1), x =
          ∏ x ∈ (Icc a b).erase z, (if x < z then x else x - 1) := by
      symm
      refine Finset.prod_bij (fun x _ => if x < z then x else x - 1) ?_ ?_ ?_ ?_
      · intro x hx
        have hx' := mem_erase.mp hx
        have hx_mem := mem_Icc.mp hx'.2
        split_ifs with hlt <;> simp only [mem_Icc] <;> omega
      · intro x₁ hx₁ x₂ hx₂ h
        have hx₁' := mem_erase.mp hx₁
        have hx₂' := mem_erase.mp hx₂
        split_ifs at h with h1 h2 h2 <;> omega
      · intro y hy
        have hy' := mem_Icc.mp hy
        by_cases hyz : y < z
        · exact ⟨y, mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨hy'.1, by omega⟩⟩, if_pos hyz⟩
        · exact ⟨y + 1, mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
            by rw [if_neg (by omega)]; omega⟩
      · intro _ _; rfl
    rw [heq]
    refine Finset.prod_le_prod' fun x _ => ?_
    split_ifs <;> omega
  have h2 : ∏ x ∈ Icc (L + 1) (2 * L), x ≤ ∏ x ∈ Icc a (b - 1), x := by
    have heq :
        ∏ x ∈ Icc (L + 1) (2 * L), x =
          ∏ x ∈ Icc a (b - 1), (x - (a - (L + 1))) := by
      symm
      refine Finset.prod_bij (fun x _ => x - (a - (L + 1))) ?_ ?_ ?_ ?_
      · intro x hx; have hx' := mem_Icc.mp hx; simp only [mem_Icc]; omega
      · intro x₁ hx₁ x₂ hx₂ h; have hx₁' := mem_Icc.mp hx₁; have hx₂' := mem_Icc.mp hx₂; omega
      · intro y hy; have hy' := mem_Icc.mp hy
        exact ⟨y + (a - (L + 1)), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [heq]
    refine Finset.prod_le_prod' fun x _ => Nat.sub_le x _
  have h3 : ∏ x ∈ Icc (L + 1) (2 * L), x = L.factorial * Nat.choose (2 * L) L := by
    have hmul : (∏ x ∈ Ioc 0 L, x) * (∏ x ∈ Icc (L + 1) (2 * L), x) = ∏ x ∈ Ioc 0 (2 * L), x := by
      have hsplit : Ioc 0 (2 * L) = Ioc 0 L ∪ Icc (L + 1) (2 * L) := by
        ext x; simp only [mem_Ioc, mem_union, mem_Icc]; omega
      have hdisj : Disjoint (Ioc 0 L) (Icc (L + 1) (2 * L)) := by
        refine disjoint_left.mpr ?_
        intro x hx hy; simp only [mem_Ioc, mem_Icc] at hx hy; omega
      rw [hsplit, Finset.prod_union hdisj]
    have hIoc_fact : ∀ N, ∏ x ∈ Ioc 0 N, x = N.factorial := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
          have hset : Ioc 0 (k + 1) = insert (k + 1) (Ioc 0 k) := by
            ext x; simp only [mem_Ioc, mem_insert]; omega
          have hnot : k + 1 ∉ Ioc 0 k := by simp [mem_Ioc]
          rw [hset, Finset.prod_insert hnot, ih, Nat.factorial_succ]
    rw [hIoc_fact L, hIoc_fact (2 * L)] at hmul
    have hch := Nat.choose_mul_factorial_mul_factorial (show L ≤ 2 * L by omega)
    rw [show 2 * L - L = L by omega] at hch
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos L)
    rw [hmul, ← hch]
    ring
  omega

/-- **Core Combinatorial Lemma**: After deleting any one member `z` of an interval
    `Icc a b` of at least 3 consecutive positive integers (`1 ≤ a`, `a + 2 ≤ b`),
    some surviving member `x ∈ Icc a b \ {z}` is the unique multiple in `Icc a b`
    of a prime power `p ^ r` (`p.Prime`, `1 ≤ r`). -/
theorem exists_unique_prime_pow_of_erase {a b z : ℕ} (ha : 1 ≤ a) (hab : a + 2 ≤ b) :
    ∃ x ∈ Icc a b, x ≠ z ∧ ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ p ^ r ∣ x ∧
      ∀ y ∈ Icc a b, y ≠ x → ¬ p ^ r ∣ y := by
  by_cases hb3 : b = 3
  · subst hb3
    have ha1 : a = 1 := by omega
    subst ha1
    by_cases hz2 : z = 2
    · refine ⟨3, mem_Icc.mpr ⟨by omega, by omega⟩, by omega, 3, 1, Nat.prime_three, le_rfl,
        by simp, fun y hy hne hdvd => ?_⟩
      have hy' := mem_Icc.mp hy
      simp only [pow_one] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      omega
    · refine ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩, Ne.symm hz2, 2, 1, Nat.prime_two, le_rfl,
        by simp, fun y hy hne hdvd => ?_⟩
      have hy' := mem_Icc.mp hy
      simp only [pow_one] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      omega
  · have hb4 : 4 ≤ b := by omega
    by_cases h2ab : 2 * a ≤ b
    · obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (b / 2) (by omega)
      have hp_mem : p ∈ Icc a b := mem_Icc.mpr ⟨by omega, by omega⟩
      have hp_uniq : ∀ y ∈ Icc a b, y ≠ p → ¬ p ^ 1 ∣ y := by
        intro y hy hne hdvd
        have hy' := mem_Icc.mp hy
        simp only [pow_one] at hdvd
        obtain ⟨q, rfl⟩ := hdvd
        rcases q with _ | _ | q
        · omega
        · exact hne (by ring)
        · have : 2 * p ≤ p * (q + 1 + 1) := by nlinarith
          omega
      set r := Nat.log 2 b
      have hr1 : 1 ≤ r := by
        have : Nat.log 2 4 ≤ r := Nat.log_mono_right hb4
        have hlog4 : Nat.log 2 4 = 2 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.log_pow (by omega)]
        omega
      have h2r_le : 2 ^ r ≤ b := Nat.pow_log_le_self 2 (by omega)
      have hb_lt : b < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) b
      have h2r_mem : 2 ^ r ∈ Icc a b := mem_Icc.mpr ⟨by rw [pow_succ] at hb_lt; omega, h2r_le⟩
      have h2r_uniq : ∀ y ∈ Icc a b, y ≠ 2 ^ r → ¬ 2 ^ r ∣ y := by
        intro y hy hne ⟨q, hq⟩
        have hy' := mem_Icc.mp hy
        rw [pow_succ] at hb_lt
        rcases q with _ | _ | q
        · omega
        · exact hne (by rw [hq]; ring)
        · have : 2 ^ r * 2 ≤ 2 ^ r * (q + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      have hp_ne : p ≠ 2 ^ r := by
        intro heq
        have hp2 : 2 < p := by omega
        have hdvd2 : p ∣ 2 ^ r := ⟨1, by rw [heq]; ring⟩
        have := Nat.Prime.dvd_of_dvd_pow hp hdvd2
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
        omega
      by_cases hpz : p = z
      · exact ⟨2 ^ r, h2r_mem, by omega, 2, r, Nat.prime_two, hr1, dvd_rfl, h2r_uniq⟩
      · exact ⟨p, hp_mem, hpz, p, 1, hp, le_rfl, by simp, hp_uniq⟩
    · have hb_lt_2a : b < 2 * a := by omega
      set L := b - a
      have hL2 : 2 ≤ L := by omega
      have ha_ge : L + 1 ≤ a := by omega
      by_contra hnone
      push_neg at hnone
      obtain ⟨x₂, hx₂_mem, hx₂_pos_val, hx₂_uniq⟩ := two_adic_unique_max_in_Icc ha (by omega : a < b)
      have hz_eq_x₂ : x₂ = z := by
        by_contra hne
        obtain ⟨y, hy_mem, hy_ne, hy_dvd⟩ :=
          hnone x₂ hx₂_mem hne 2 (x₂.factorization 2) Nat.prime_two hx₂_pos_val
            (Nat.ordProj_dvd x₂ 2)
        exact hx₂_uniq y hy_mem hy_ne hy_dvd
      subst hz_eq_x₂
      set P := ∏ x ∈ (Icc a b).erase x₂, x
      have hP_pos : 0 < P :=
        Finset.prod_pos fun x hx => by have := (mem_Icc.mp (mem_erase.mp hx).2).1; omega
      have hP_lower : L.factorial * Nat.choose (2 * L) L ≤ P :=
        prod_erase_ge_factorial_mul_choose ha rfl ha_ge hx₂_mem
      have h2L_pos : 0 < 2 ^ Nat.log 2 L := pow_pos (by omega) _
      have hL_fact_pos : 0 < L.factorial := Nat.factorial_pos L
      have hL_lcm_pos : 0 < lcmInterval 0 L := lcmInterval_pos 0 L (by omega)
      have hP_dvd : 2 ^ Nat.log 2 L * P ∣ L.factorial * lcmInterval 0 L := by
        refine (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero h2L_pos.ne' hP_pos.ne')
            (Nat.mul_ne_zero hL_fact_pos.ne' hL_lcm_pos.ne')).mp fun p => ?_
        by_cases hp : p.Prime
        · rw [Nat.factorization_mul h2L_pos.ne' hP_pos.ne', Finsupp.add_apply]
          rw [Nat.factorization_mul hL_fact_pos.ne' hL_lcm_pos.ne', Finsupp.add_apply]
          have hP_fac : P.factorization p = ∑ x ∈ (Icc a b).erase x₂, x.factorization p := by
            have h := Nat.factorization_prod (S := (Icc a b).erase x₂) (g := id)
              (fun x hx => by have := (mem_Icc.mp (mem_erase.mp hx).2).1; change x ≠ 0; omega)
            simpa [P, Finsupp.finsetSum_apply] using congrArg (fun f => f p) h
          rw [hP_fac, factorization_lcmInterval_zero L p (by omega) hp]
          by_cases hp2 : p = 2
          · subst hp2
            have h2_pow : (2 ^ Nat.log 2 L).factorization 2 = Nat.log 2 L := by
              rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  Nat.Prime.factorization_self Nat.prime_two, mul_one]
            rw [h2_pow]
            have hmax2 : ∀ y ∈ Icc a b, y.factorization 2 ≤ x₂.factorization 2 := by
              intro y hy
              by_contra hgt
              have hle : x₂.factorization 2 + 1 ≤ y.factorization 2 := by omega
              have hdvd_y : 2 ^ (x₂.factorization 2) ∣ y :=
                (Nat.prime_two.pow_dvd_iff_le_factorization
                  (by have := (mem_Icc.mp hy).1; omega)).mpr (by omega)
              have hne_yx : y ≠ x₂ := by intro heq; subst heq; omega
              exact hx₂_uniq y hy hne_yx hdvd_y
            have hsum2 := sum_factorization_erase_max_le_factorial ha (by omega : a ≤ b)
              Nat.prime_two hx₂_mem hmax2
            change ∑ x ∈ (Icc a b).erase x₂, x.factorization 2 ≤ L.factorial.factorization 2 at hsum2
            omega
          · have h2_zero : (2 ^ Nat.log 2 L).factorization p = 0 := by
              rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
              have : (2 : ℕ).factorization p = 0 :=
                Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                  hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
              rw [this, mul_zero]
            rw [h2_zero, zero_add]
            have hne_nonempty : (Icc a b).Nonempty := ⟨a, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
            obtain ⟨xp, hxp_mem, hxp_eq⟩ :=
              exists_mem_eq_sup (Icc a b) hne_nonempty (fun x => x.factorization p)
            have hmax_p : ∀ y ∈ Icc a b, y.factorization p ≤ xp.factorization p :=
              fun y hy => by rw [← hxp_eq]; exact le_sup_of_le hy le_rfl
            have hsum_p := sum_factorization_erase_max_le_factorial ha (by omega : a ≤ b)
              hp hxp_mem hmax_p
            change ∑ x ∈ (Icc a b).erase xp, x.factorization p ≤ L.factorial.factorization p at hsum_p
            by_cases hxp_x₂ : xp = x₂
            · subst hxp_x₂; omega
            · have hle_log : xp.factorization p ≤ Nat.log p L := by
                by_cases hxp0 : xp.factorization p = 0
                · rw [hxp0]; exact Nat.zero_le _
                · have h1 : 1 ≤ xp.factorization p := by omega
                  obtain ⟨y, hy_mem, hy_ne, hy_dvd⟩ :=
                    hnone xp hxp_mem hxp_x₂ p (xp.factorization p) hp h1 (Nat.ordProj_dvd xp p)
                  have hxp_dvd : p ^ (xp.factorization p) ∣ xp := Nat.ordProj_dvd xp p
                  have hdiff_le : p ^ (xp.factorization p) ≤ L := by
                    have hxp_m := mem_Icc.mp hxp_mem
                    have hy_m := mem_Icc.mp hy_mem
                    rcases lt_or_gt_of_ne hy_ne with hlt | hlt
                    · have hdvd_sub := Nat_dvd_sub hlt.le hxp_dvd hy_dvd
                      have := Nat.le_of_dvd (by omega) hdvd_sub
                      omega
                    · have hdvd_sub := Nat_dvd_sub hlt.le hy_dvd hxp_dvd
                      have := Nat.le_of_dvd (by omega) hdvd_sub
                      omega
                  exact (Nat.le_log_iff_pow_le hp.one_lt (by omega : L ≠ 0)).mpr hdiff_le
              have hsub_sum :
                  ∑ x ∈ (Icc a b).erase x₂, x.factorization p ≤
                    xp.factorization p + ∑ x ∈ (Icc a b).erase xp, x.factorization p := by
                have hsub : (Icc a b).erase x₂ ⊆ insert xp ((Icc a b).erase xp) := by
                  intro x hx
                  simp only [mem_erase, mem_insert] at hx ⊢
                  by_cases h : x = xp
                  · exact Or.inl h
                  · exact Or.inr ⟨h, hx.2⟩
                have h1 := Finset.sum_le_sum_of_subset (f := fun x => x.factorization p) hsub
                rwa [Finset.sum_insert (by simp)] at h1
              omega
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
      have hP_upper : 2 ^ Nat.log 2 L * P ≤ L.factorial * lcmInterval 0 L :=
        Nat.le_of_dvd (Nat.mul_pos hL_fact_pos hL_lcm_pos) hP_dvd
      have hlcm_le := lcmInterval_zero_le_four_pow_sub_one L (by omega)
      have hch_lower := four_pow_le_two_mul_add_one_mul_choose L
      have hlog_upper : L + 1 ≤ 2 * 2 ^ Nat.log 2 L := by
        have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) L
        rw [Nat.pow_succ] at hlt
        omega
      have hmain : L.factorial * (4 * (L + 1) * 4 ^ (L - 1)) ≤ L.factorial * (2 * (2 * L + 1) * 4 ^ (L - 1)) := by
        calc L.factorial * (4 * (L + 1) * 4 ^ (L - 1))
            = (L + 1) * (L.factorial * 4 ^ L) := by
                have h4L : 4 ^ L = 4 * 4 ^ (L - 1) := by
                  calc 4 ^ L = 4 ^ (L - 1 + 1) := by congr 1; omega
                    _ = 4 ^ (L - 1) * 4 := Nat.pow_succ 4 (L - 1)
                    _ = 4 * 4 ^ (L - 1) := mul_comm _ _
                rw [h4L]
                ring
          _ ≤ (2 * 2 ^ Nat.log 2 L) * (L.factorial * 4 ^ L) :=
                Nat.mul_le_mul_right _ hlog_upper
          _ = 2 * 2 ^ Nat.log 2 L * (L.factorial * 4 ^ L) := by ring
          _ ≤ 2 * 2 ^ Nat.log 2 L * (L.factorial * ((2 * L + 1) * Nat.choose (2 * L) L)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hch_lower)
          _ = 2 * (2 * L + 1) * (2 ^ Nat.log 2 L * (L.factorial * Nat.choose (2 * L) L)) := by ring
          _ ≤ 2 * (2 * L + 1) * (2 ^ Nat.log 2 L * P) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP_lower)
          _ ≤ 2 * (2 * L + 1) * (L.factorial * lcmInterval 0 L) :=
                Nat.mul_le_mul_left _ hP_upper
          _ ≤ 2 * (2 * L + 1) * (L.factorial * 4 ^ (L - 1)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlcm_le)
          _ = L.factorial * (2 * (2 * L + 1) * 4 ^ (L - 1)) := by ring
      have hmain2 : 4 * (L + 1) * 4 ^ (L - 1) ≤ 2 * (2 * L + 1) * 4 ^ (L - 1) :=
        Nat.le_of_mul_le_mul_left hmain hL_fact_pos
      have hmain3 : 4 * (L + 1) ≤ 2 * (2 * L + 1) :=
        Nat.le_of_mul_le_mul_right hmain2 (pow_pos (by omega) _)
      omega

private lemma exists_mem_Ioc_pow_dvd_of_pow_dvd_lcmInterval
    {m k p r : ℕ} (hk : 0 < k) (hp : p.Prime) (hr : 1 ≤ r)
    (hdvd : p ^ r ∣ lcmInterval m k) :
    ∃ y ∈ Ioc m (m + k), p ^ r ∣ y := by
  have hpos : lcmInterval m k ≠ 0 := (lcmInterval_pos m k hk).ne'
  have hle : r ≤ (lcmInterval m k).factorization p :=
    (hp.pow_dvd_iff_le_factorization hpos).mp hdvd
  rw [factorization_lcmInterval m k p hk] at hle
  obtain ⟨y, hy, hy_eq⟩ :=
    exists_mem_eq_sup (Ioc m (m + k)) (Ioc_nonempty_of_pos_length m k hk) (fun a => a.factorization p)
  have hy_pos : y ≠ 0 := (mem_lcmInterval_Ioc_pos hy).ne'
  exact ⟨y, hy, (hp.pow_dvd_iff_le_factorization hy_pos).mpr (by rw [← hy_eq]; exact hle)⟩

/-- **Universal Elementary One-Hole Gap Elimination**:
    For ALL `k ≥ 3`, every disjoint LCM collision `lcmInterval m k = lcmInterval n k`
    with `n + k ≤ m` satisfies `n + k + 2 ≤ m`. -/
theorem collision_gap_ge_add_two_all {m n k : ℕ} (hk : 3 ≤ k) (hm : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) : n + k + 2 ≤ m := by
  have hstrict : n + k + 1 ≤ m := eq_lcmInterval_implies_strict_gap (by omega) hm heq
  by_contra hlt
  have hm_eq : m = n + k + 1 := by omega
  subst hm_eq
  obtain ⟨x, hx_mem, hx_ne, p, r, hp, hr, hpx, huniq⟩ :=
    exists_unique_prime_pow_of_erase (a := n + 1) (b := n + k + 1 + k) (z := n + k + 1)
      (by omega) (by omega)
  have hx' := mem_Icc.mp hx_mem
  by_cases hxn : x ≤ n + k
  · have hx_ioc : x ∈ Ioc n (n + k) := mem_Ioc.mpr ⟨by omega, hxn⟩
    have hdvd_n : p ^ r ∣ Finset.lcmInterval n k :=
      dvd_trans hpx (Finset.dvd_lcm hx_ioc)
    rw [← heq] at hdvd_n
    obtain ⟨y, hy_ioc, hpy⟩ :=
      exists_mem_Ioc_pow_dvd_of_pow_dvd_lcmInterval (by omega : 0 < k) hp hr hdvd_n
    have hy' := mem_Ioc.mp hy_ioc
    have hy_icc : y ∈ Icc (n + 1) (n + k + 1 + k) := mem_Icc.mpr ⟨by omega, hy'.2⟩
    exact huniq y hy_icc (by omega) hpy
  · have hx_ioc : x ∈ Ioc (n + k + 1) (n + k + 1 + k) :=
      mem_Ioc.mpr ⟨by omega, hx'.2⟩
    have hdvd_m : p ^ r ∣ Finset.lcmInterval (n + k + 1) k :=
      dvd_trans hpx (Finset.dvd_lcm hx_ioc)
    rw [heq] at hdvd_m
    obtain ⟨y, hy_ioc, hpy⟩ :=
      exists_mem_Ioc_pow_dvd_of_pow_dvd_lcmInterval (by omega : 0 < k) hp hr hdvd_m
    have hy' := mem_Ioc.mp hy_ioc
    have hy_icc : y ∈ Icc (n + 1) (n + k + 1 + k) := mem_Icc.mpr ⟨by omega, by omega⟩
    exact huniq y hy_icc (by omega) hpy

end OneHoleUniversal

section TwoHoleUniversal

-- =============================================================================
-- PART A: ELEMENTARY MONOTONICITY AND 6m-MULTINOMIAL BOUND ON `lcmInterval 0 N`
-- =============================================================================

private lemma lcmInterval_zero_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    lcmInterval 0 a ≤ lcmInterval 0 b := by
  have hpos : 0 < lcmInterval 0 b := lcmInterval_pos 0 b (by omega)
  refine Nat.le_of_dvd hpos ?_
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => Finset.dvd_lcm ?_
  have hx' := mem_Ioc.mp hx
  exact mem_Ioc.mpr ⟨hx'.1, by omega⟩

private lemma multinomial_six_mul_factorial (m : ℕ) :
    Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m *
      (3 * m).factorial * (2 * m).factorial * m.factorial = (6 * m).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 * m ≤ 6 * m by omega)
  rw [show 6 * m - 3 * m = 3 * m by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
  rw [show 3 * m - m = 2 * m by omega] at h2
  calc Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m *
          (3 * m).factorial * (2 * m).factorial * m.factorial
      = Nat.choose (6 * m) (3 * m) *
          (Nat.choose (3 * m) m * m.factorial * (2 * m).factorial) * (3 * m).factorial := by ring
    _ = Nat.choose (6 * m) (3 * m) * (3 * m).factorial * (3 * m).factorial := by rw [h2]
    _ = (6 * m).factorial := h1

private lemma multinomial_six_le (m : ℕ) :
    Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m ≤ 432 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
      have hpos : 0 < (3 * (k + 1)).factorial * (2 * (k + 1)).factorial * (k + 1).factorial :=
        Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
      apply Nat.le_of_mul_le_mul_right _ hpos
      have hL : Nat.choose (6 * (k + 1)) (3 * (k + 1)) * Nat.choose (3 * (k + 1)) (k + 1) *
          ((3 * (k + 1)).factorial * (2 * (k + 1)).factorial * (k + 1).factorial) =
          (6 * (k + 1)).factorial := by
        calc _ = Nat.choose (6 * (k + 1)) (3 * (k + 1)) * Nat.choose (3 * (k + 1)) (k + 1) *
              (3 * (k + 1)).factorial * (2 * (k + 1)).factorial * (k + 1).factorial := by ring
          _ = (6 * (k + 1)).factorial := multinomial_six_mul_factorial (k + 1)
      rw [hL]
      have hf6 : (6 * (k + 1)).factorial =
          (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) *
            (6 * k).factorial := by
        rw [show 6 * (k + 1) = 6 * k + 5 + 1 by omega, Nat.factorial_succ,
            show 6 * k + 5 = 6 * k + 4 + 1 by omega, Nat.factorial_succ,
            show 6 * k + 4 = 6 * k + 3 + 1 by omega, Nat.factorial_succ,
            show 6 * k + 3 = 6 * k + 2 + 1 by omega, Nat.factorial_succ,
            show 6 * k + 2 = 6 * k + 1 + 1 by omega, Nat.factorial_succ,
            show 6 * k + 1 = 6 * k + 1 by rfl, Nat.factorial_succ]
        ring
      have hf3 : (3 * (k + 1)).factorial =
          (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := by
        rw [show 3 * (k + 1) = 3 * k + 2 + 1 by omega, Nat.factorial_succ,
            show 3 * k + 2 = 3 * k + 1 + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ]
        ring
      have hf2 : (2 * (k + 1)).factorial =
          (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ]
        ring
      have hf1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have hpoly :
          (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) +
            (4464 + 38664 * k + 128160 * k ^ 2 + 204120 * k ^ 3 + 156816 * k ^ 4 + 46656 * k ^ 5) =
          432 * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1) := by
        ring
      have hcoef :
          (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) ≤
          432 * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1) := by
        omega
      have hstep1 :
          (6 * k).factorial ≤
            432 ^ k * ((3 * k).factorial * (2 * k).factorial * k.factorial) := by
        rw [← multinomial_six_mul_factorial k]
        calc Nat.choose (6 * k) (3 * k) * Nat.choose (3 * k) k *
              (3 * k).factorial * (2 * k).factorial * k.factorial
            = (Nat.choose (6 * k) (3 * k) * Nat.choose (3 * k) k) *
              ((3 * k).factorial * (2 * k).factorial * k.factorial) := by ring
          _ ≤ 432 ^ k * ((3 * k).factorial * (2 * k).factorial * k.factorial) :=
              Nat.mul_le_mul_right _ ih
      rw [hf6, hf3, hf2, hf1, pow_succ]
      calc (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) *
              (6 * k).factorial
          ≤ (432 * (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (2 * k + 2) * (2 * k + 1) * (k + 1)) *
              (432 ^ k * ((3 * k).factorial * (2 * k).factorial * k.factorial)) :=
            Nat.mul_le_mul hcoef hstep1
        _ = 432 ^ k * 432 *
              ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial *
                ((2 * k + 2) * (2 * k + 1) * (2 * k).factorial) * ((k + 1) * k.factorial)) := by
            ring

private lemma six_div_ge_three_add_two_add_one {m q : ℕ} (hm : m < q) (hq : q ≤ 6 * m) :
    3 * m / q + 2 * m / q + 1 ≤ 6 * m / q := by
  have hqpos : 0 < q := by omega
  set a := 3 * m / q
  set b := 2 * m / q
  have ha_le : q * a ≤ 3 * m := Nat.mul_div_le (3 * m) q
  have hb_le : q * b ≤ 2 * m := Nat.mul_div_le (2 * m) q
  have ha_lt : 3 * m < q * (a + 1) := by
    rw [mul_add, mul_one]
    exact Nat.lt_mul_div_succ (3 * m) hqpos
  have hb_lt : 2 * m < q * (b + 1) := by
    rw [mul_add, mul_one]
    exact Nat.lt_mul_div_succ (2 * m) hqpos
  have ha_bound : a ≤ 2 := by
    by_contra hgt
    have : 3 ≤ a := by omega
    have : 3 * q ≤ q * a := by nlinarith
    omega
  have hb_bound : b ≤ 1 := by
    by_contra hgt
    have : 2 ≤ b := by omega
    have : 2 * q ≤ q * b := by nlinarith
    omega
  have hmul : q * (a + b + 1) ≤ 6 * m := by
    have ha_cases : ∀ x : ℕ, x ≤ 2 → x = 0 ∨ x = 1 ∨ x = 2 := fun x hx => by omega
    have hb_cases : ∀ x : ℕ, x ≤ 1 → x = 0 ∨ x = 1 := fun x hx => by omega
    rcases ha_cases a ha_bound with ha | ha | ha <;>
    rcases hb_cases b hb_bound with hb | hb <;>
    (simp only [ha, hb] at ha_le hb_le ⊢; linarith)
  exact (Nat.le_div_iff_mul_le hqpos).mpr (by rw [mul_comm]; exact hmul)

private lemma lcmInterval_zero_six_mul_dvd (m : ℕ) (hm : 1 ≤ m) :
    lcmInterval 0 (6 * m) ∣
      lcmInterval 0 m * (Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m) := by
  set M := Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m
  have hM_pos : 0 < M := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hpos1 : lcmInterval 0 (6 * m) ≠ 0 := (lcmInterval_pos 0 (6 * m) (by omega)).ne'
  have hpos2 : lcmInterval 0 m * M ≠ 0 :=
    Nat.mul_ne_zero (lcmInterval_pos 0 m (by omega)).ne' hM_pos.ne'
  refine (Nat.factorization_le_iff_dvd hpos1 hpos2).mp fun p => ?_
  by_cases hp : p.Prime
  · rw [factorization_lcmInterval_zero (6 * m) p (by omega) hp]
    rw [Nat.factorization_mul (lcmInterval_pos 0 m (by omega)).ne' hM_pos.ne', Finsupp.add_apply]
    rw [factorization_lcmInterval_zero m p (by omega) hp]
    set r := Nat.log p (6 * m)
    set s := Nat.log p m
    by_cases hrs : r ≤ s
    · omega
    · have hsr : s < r := by omega
      set K := r + 1
      have hK6 : Nat.log p (6 * m) < K := Nat.lt_succ_self r
      have hK3 : Nat.log p (3 * m) < K :=
        lt_of_le_of_lt (Nat.log_mono_right (by omega : 3 * m ≤ 6 * m)) hK6
      have hK2 : Nat.log p (2 * m) < K :=
        lt_of_le_of_lt (Nat.log_mono_right (by omega : 2 * m ≤ 6 * m)) hK6
      have hK1 : Nat.log p m < K :=
        lt_of_le_of_lt (Nat.log_mono_right (by omega : m ≤ 6 * m)) hK6
      have hfac_eq :
          M.factorization p + (3 * m).factorial.factorization p +
            (2 * m).factorial.factorization p + m.factorial.factorization p =
          (6 * m).factorial.factorization p := by
        have hmul1 :
            (M * (3 * m).factorial * (2 * m).factorial * m.factorial).factorization p =
              M.factorization p + (3 * m).factorial.factorization p +
                (2 * m).factorial.factorization p + m.factorial.factorization p := by
          rw [Nat.factorization_mul
                (Nat.mul_ne_zero (Nat.mul_ne_zero hM_pos.ne' (Nat.factorial_pos _).ne')
                  (Nat.factorial_pos _).ne')
                (Nat.factorial_pos _).ne']
          rw [Nat.factorization_mul
                (Nat.mul_ne_zero hM_pos.ne' (Nat.factorial_pos _).ne')
                (Nat.factorial_pos _).ne']
          rw [Nat.factorization_mul hM_pos.ne' (Nat.factorial_pos _).ne']
          simp [Finsupp.add_apply]
        rw [← hmul1, multinomial_six_mul_factorial m]
      rw [Nat.factorization_factorial hp hK3, Nat.factorization_factorial hp hK2,
          Nat.factorization_factorial hp hK1, Nat.factorization_factorial hp hK6] at hfac_eq
      have hsplit6 := (Finset.sum_Ico_consecutive (fun j => 6 * m / p ^ j)
        (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ K)).symm
      have hsplit3 := (Finset.sum_Ico_consecutive (fun j => 3 * m / p ^ j)
        (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ K)).symm
      have hsplit2 := (Finset.sum_Ico_consecutive (fun j => 2 * m / p ^ j)
        (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ K)).symm
      have hsplit1 := (Finset.sum_Ico_consecutive (fun j => m / p ^ j)
        (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ K)).symm
      have hlow :
          ∑ j ∈ Ico 1 (s + 1), 3 * m / p ^ j + ∑ j ∈ Ico 1 (s + 1), 2 * m / p ^ j +
            ∑ j ∈ Ico 1 (s + 1), m / p ^ j ≤
          ∑ j ∈ Ico 1 (s + 1), 6 * m / p ^ j := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hq : 0 < p ^ j := pow_pos hp.pos j
        have h1 := add_div_ge_div_add (3 * m) (2 * m) (p ^ j) hq
        have h2 := add_div_ge_div_add (5 * m) m (p ^ j) hq
        rw [show 3 * m + 2 * m = 5 * m by omega] at h1
        rw [show 5 * m + m = 6 * m by omega] at h2
        omega
      have hzero_m : ∑ j ∈ Ico (s + 1) K, m / p ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := (mem_Ico.mp hj).1
        have hlt : m < p ^ j :=
          lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt m)
            (Nat.pow_le_pow_right hp.pos hj')
        exact Nat.div_eq_of_lt hlt
      have htop :
          ∑ j ∈ Ico (s + 1) K, 3 * m / p ^ j + ∑ j ∈ Ico (s + 1) K, 2 * m / p ^ j + (r - s) ≤
          ∑ j ∈ Ico (s + 1) K, 6 * m / p ^ j := by
        have hcard : r - s = ∑ _j ∈ Ico (s + 1) K, 1 := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
          dsimp [K]; omega
        rw [hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 := (mem_Ico.mp hj).1
        have hj2 := (mem_Ico.mp hj).2
        have hlt : m < p ^ j :=
          lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt m)
            (Nat.pow_le_pow_right hp.pos hj1)
        have hle : p ^ j ≤ 6 * m :=
          le_trans (Nat.pow_le_pow_right hp.pos (by omega : j ≤ r))
            (Nat.pow_log_le_self p (by omega))
        exact six_div_ge_three_add_two_add_one hlt hle
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma lcmInterval_zero_six_mul_le (m : ℕ) (hm : 1 ≤ m) :
    lcmInterval 0 (6 * m) ≤ lcmInterval 0 m * 432 ^ m := by
  have hdvd := lcmInterval_zero_six_mul_dvd m hm
  have hM_pos : 0 < Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hle1 : lcmInterval 0 (6 * m) ≤
      lcmInterval 0 m * (Nat.choose (6 * m) (3 * m) * Nat.choose (3 * m) m) :=
    Nat.le_of_dvd (Nat.mul_pos (lcmInterval_pos 0 m (by omega)) hM_pos) hdvd
  exact le_trans hle1 (Nat.mul_le_mul_left _ (multinomial_six_le m))

-- =============================================================================
-- PART B: TWO-HOLE PRODUCT INEQUALITY `2 * L * lcm(1..L) < C(2L, L) * 2^(log 2 L)`
-- =============================================================================

private lemma lcmInterval_zero_6_le : lcmInterval 0 6 ≤ 60 := by
  refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]

private lemma lcmInterval_zero_8_le : lcmInterval 0 8 ≤ 840 := by
  refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]

private lemma lcmInterval_zero_10_le : lcmInterval 0 10 ≤ 2520 := by
  refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]

private lemma lcmInterval_zero_12_le : lcmInterval 0 12 ≤ 27720 := by
  refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]

private lemma lcmInterval_zero_13_le : lcmInterval 0 13 ≤ 360360 := by
  refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]

private lemma lcmInterval_zero_16_le : lcmInterval 0 16 ≤ 720720 := by
  refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]

private lemma lcmInterval_zero_18_le : lcmInterval 0 18 ≤ 12252240 := by
  refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]

private lemma lcmInterval_zero_22_le : lcmInterval 0 22 ≤ 232792560 := by
  refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]

private lemma lcmInterval_zero_28_le : lcmInterval 0 28 ≤ 80313433200 := by
  refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]

private lemma lcmInterval_zero_40_le : lcmInterval 0 40 ≤ 5342931457063200 := by
  refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]

private lemma lcmInterval_zero_52_le : lcmInterval 0 52 ≤ 3099044504245996706400 := by
  refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]

private lemma two_mul_lcm_lt_of_four_pow_bound {L : ℕ} (hL : 1 ≤ L)
    (hstrict : 4 * L * (2 * L + 1) * lcmInterval 0 L < (L + 1) * 4 ^ L) :
    2 * L * lcmInterval 0 L < Nat.choose (2 * L) L * 2 ^ Nat.log 2 L := by
  have hch := four_pow_le_two_mul_add_one_mul_choose L
  have hlog : L + 1 ≤ 2 * 2 ^ Nat.log 2 L := by
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) L
    rw [pow_succ'] at hlt
    omega
  have hmul :
      2 * (2 * L + 1) * (2 * L * lcmInterval 0 L) <
        2 * (2 * L + 1) * (Nat.choose (2 * L) L * 2 ^ Nat.log 2 L) := by
    calc 2 * (2 * L + 1) * (2 * L * lcmInterval 0 L)
        = 4 * L * (2 * L + 1) * lcmInterval 0 L := by ring
      _ < (L + 1) * 4 ^ L := hstrict
      _ ≤ (2 * 2 ^ Nat.log 2 L) * ((2 * L + 1) * Nat.choose (2 * L) L) :=
            Nat.mul_le_mul hlog hch
      _ = 2 * (2 * L + 1) * (Nat.choose (2 * L) L * 2 ^ Nat.log 2 L) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma two_mul_lcm_lt_on_Icc {L A B U : ℕ} (hLA : A ≤ L) (hLB : L ≤ B) (hA : 1 ≤ A)
    (hlcm : lcmInterval 0 B ≤ U)
    (hnum : 4 * B * (2 * B + 1) * U < (A + 1) * 4 ^ A) :
    2 * L * lcmInterval 0 L < Nat.choose (2 * L) L * 2 ^ Nat.log 2 L := by
  refine two_mul_lcm_lt_of_four_pow_bound (by omega) ?_
  have h1 : lcmInterval 0 L ≤ U := le_trans (lcmInterval_zero_mono (by omega) hLB) hlcm
  have h2 : 4 * L * (2 * L + 1) ≤ 4 * B * (2 * B + 1) := by nlinarith
  have h3 : (A + 1) * 4 ^ A ≤ (L + 1) * 4 ^ L :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hLA)
  exact lt_of_le_of_lt (Nat.mul_le_mul h2 h1) (lt_of_lt_of_le hnum h3)

private lemma asympt_six_mul_bound {m : ℕ} (hm : 16 ≤ m) :
    (12 * m + 1) * 1728 ^ m ≤ 4096 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 15
      · subst hk; norm_num
      · have hk16 : 16 ≤ k := by omega
        have hih := ih hk16
        have hrat : (12 * (k + 1) + 1) * 1728 ≤ 4096 * (12 * k + 1) := by omega
        have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [hsub, pow_succ, pow_succ]
        calc (12 * (k + 1) + 1) * (1728 ^ k * 1728)
            = ((12 * (k + 1) + 1) * 1728) * 1728 ^ k := by ring
          _ ≤ (4096 * (12 * k + 1)) * 1728 ^ k := Nat.mul_le_mul_right _ hrat
          _ = ((12 * k + 1) * 1728 ^ k) * 4096 := by ring
          _ ≤ 4096 ^ (k - 1) * 4096 := Nat.mul_le_mul_right _ hih

private lemma two_mul_lcm_lt_choose_mul_pow_log {L : ℕ} (hL : 2 ≤ L) :
    2 * L * lcmInterval 0 L < Nat.choose (2 * L) L * 2 ^ Nat.log 2 L := by
  by_cases hbig : 91 ≤ L
  · refine two_mul_lcm_lt_of_four_pow_bound (by omega) ?_
    set m := (L + 5) / 6
    have hm16 : 16 ≤ m := by omega
    have hL_le : L ≤ 6 * m := by omega
    have hL_ge : 6 * m - 5 ≤ L := by omega
    have hlcm1 : lcmInterval 0 L ≤ lcmInterval 0 (6 * m) := lcmInterval_zero_mono (by omega) hL_le
    have hlcm2 : lcmInterval 0 (6 * m) ≤ lcmInterval 0 m * 432 ^ m :=
      lcmInterval_zero_six_mul_le m (by omega)
    have hlcm3 : lcmInterval 0 m ≤ 4 ^ (m - 1) := lcmInterval_zero_le_four_pow_sub_one m (by omega)
    have hlcm_ub : lcmInterval 0 L ≤ 4 ^ (m - 1) * 432 ^ m :=
      le_trans hlcm1 (le_trans hlcm2 (Nat.mul_le_mul_right _ hlcm3))
    have hpow_L : 4 ^ (6 * m - 5) ≤ 4 ^ L := Nat.pow_le_pow_right (by omega) hL_ge
    have hmain : (2 * L + 1) * (4 * (4 ^ (m - 1) * 432 ^ m)) ≤ 4 ^ (6 * m - 5) := by
      have h1 : 2 * L + 1 ≤ 12 * m + 1 := by omega
      have h2 : 4 * (4 ^ (m - 1) * 432 ^ m) = 1728 ^ m := by
        have h4m : 4 * 4 ^ (m - 1) = 4 ^ m := by
          calc 4 * 4 ^ (m - 1) = 4 ^ (m - 1) * 4 := mul_comm _ _
            _ = 4 ^ (m - 1 + 1) := (Nat.pow_succ 4 (m - 1)).symm
            _ = 4 ^ m := by congr 1; omega
        calc 4 * (4 ^ (m - 1) * 432 ^ m)
            = (4 * 4 ^ (m - 1)) * 432 ^ m := by ring
          _ = 4 ^ m * 432 ^ m := by rw [h4m]
          _ = (4 * 432) ^ m := (Nat.mul_pow 4 432 m).symm
          _ = 1728 ^ m := by norm_num
      have h3 : 4096 ^ (m - 1) ≤ 4 ^ (6 * m - 5) := by
        have h4096 : 4096 ^ (m - 1) = 4 ^ (6 * (m - 1)) := by
          rw [show (4096 : ℕ) = 4 ^ 6 by norm_num, ← pow_mul]
        rw [h4096]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      calc (2 * L + 1) * (4 * (4 ^ (m - 1) * 432 ^ m))
          = (2 * L + 1) * 1728 ^ m := by rw [h2]
        _ ≤ (12 * m + 1) * 1728 ^ m := Nat.mul_le_mul_right _ h1
        _ ≤ 4096 ^ (m - 1) := asympt_six_mul_bound hm16
        _ ≤ 4 ^ (6 * m - 5) := h3
    calc 4 * L * (2 * L + 1) * lcmInterval 0 L
        ≤ 4 * L * (2 * L + 1) * (4 ^ (m - 1) * 432 ^ m) := Nat.mul_le_mul_left _ hlcm_ub
      _ = L * ((2 * L + 1) * (4 * (4 ^ (m - 1) * 432 ^ m))) := by ring
      _ ≤ L * 4 ^ (6 * m - 5) := Nat.mul_le_mul_left _ hmain
      _ ≤ L * 4 ^ L := Nat.mul_le_mul_left _ hpow_L
      _ < (L + 1) * 4 ^ L := by
            have h4pos : 0 < 4 ^ L := pow_pos (by omega) L
            nlinarith
  · have hL90 : L ≤ 90 := by omega
    by_cases h2 : L = 2
    · subst h2
      have hlog : Nat.log 2 2 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
      have hlcm : lcmInterval 0 2 ≤ 2 := by
        refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
        obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]
      have hch : Nat.choose 4 2 = 6 := by decide
      rw [hlog, show 2 * 2 = 4 by rfl, hch]; omega
    · by_cases h3 : L = 3
      · subst h3
        have hlog : 1 ≤ Nat.log 2 3 := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by norm_num)
        have hpow : 2 ≤ 2 ^ Nat.log 2 3 :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hlog)
        have hlcm : lcmInterval 0 3 ≤ 6 := by
          refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
          obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]
        have hch : Nat.choose 6 3 = 20 := by decide
        rw [show 2 * 3 = 6 by rfl, hch]; nlinarith
      · by_cases h4 : L = 4
        · subst h4
          have hlog : Nat.log 2 4 = 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.log_pow (by omega)]
          have hlcm : lcmInterval 0 4 ≤ 12 := by
            refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
            obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]
          have hch : Nat.choose 8 4 = 70 := by decide
          rw [hlog, show 2 * 4 = 8 by rfl, hch]; omega
        · by_cases h5 : L = 5
          · subst h5
            have hlog : 2 ≤ Nat.log 2 5 :=
              (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by norm_num)
            have hpow : 4 ≤ 2 ^ Nat.log 2 5 :=
              le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hlog)
            have hlcm : lcmInterval 0 5 ≤ 60 :=
              le_trans (lcmInterval_zero_mono (by omega) (by omega : 5 ≤ 6)) lcmInterval_zero_6_le
            have hch : Nat.choose 10 5 = 252 := by decide
            rw [show 2 * 5 = 10 by rfl, hch]; nlinarith
          · by_cases h6 : L = 6
            · subst h6
              exact two_mul_lcm_lt_on_Icc (A := 6) (B := 6) le_rfl le_rfl (by omega)
                lcmInterval_zero_6_le (by norm_num)
            · by_cases h7 : L = 7
              · subst h7
                have hlog : 2 ≤ Nat.log 2 7 :=
                  (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by norm_num)
                have hpow : 4 ≤ 2 ^ Nat.log 2 7 :=
                  le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hlog)
                have hlcm : lcmInterval 0 7 ≤ 420 := by
                  refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
                  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]
                have hch : Nat.choose 14 7 = 3432 := by decide
                rw [show 2 * 7 = 14 by rfl, hch]; nlinarith
              · by_cases h8 : L = 8
                · subst h8
                  exact two_mul_lcm_lt_on_Icc (A := 8) (B := 8) le_rfl le_rfl (by omega)
                    lcmInterval_zero_8_le (by norm_num)
                · by_cases h10 : L ≤ 10
                  · exact two_mul_lcm_lt_on_Icc (A := 9) (B := 10) (by omega) h10 (by omega)
                      lcmInterval_zero_10_le (by norm_num)
                  · by_cases h12 : L ≤ 12
                    · exact two_mul_lcm_lt_on_Icc (A := 11) (B := 12) (by omega) h12 (by omega)
                        lcmInterval_zero_12_le (by norm_num)
                    · by_cases h13 : L = 13
                      · subst h13
                        exact two_mul_lcm_lt_on_Icc (A := 13) (B := 13) le_rfl le_rfl (by omega)
                          lcmInterval_zero_13_le (by norm_num)
                      · by_cases h16 : L ≤ 16
                        · exact two_mul_lcm_lt_on_Icc (A := 14) (B := 16) (by omega) h16 (by omega)
                            lcmInterval_zero_16_le (by norm_num)
                        · by_cases h18 : L ≤ 18
                          · exact two_mul_lcm_lt_on_Icc (A := 17) (B := 18) (by omega) h18 (by omega)
                              lcmInterval_zero_18_le (by norm_num)
                          · by_cases h22 : L ≤ 22
                            · exact two_mul_lcm_lt_on_Icc (A := 19) (B := 22) (by omega) h22 (by omega)
                                lcmInterval_zero_22_le (by norm_num)
                            · by_cases h28 : L ≤ 28
                              · exact two_mul_lcm_lt_on_Icc (A := 23) (B := 28) (by omega) h28 (by omega)
                                  lcmInterval_zero_28_le (by norm_num)
                              · by_cases h30 : L ≤ 30
                                · have h30_le : lcmInterval 0 30 ≤ 60 * 432 ^ 5 :=
                                    le_trans (lcmInterval_zero_six_mul_le 5 (by omega))
                                      (Nat.mul_le_mul_right _
                                        (le_trans (lcmInterval_zero_mono (by omega) (by omega : 5 ≤ 6))
                                          lcmInterval_zero_6_le))
                                  exact two_mul_lcm_lt_on_Icc (A := 29) (B := 30) (by omega) h30
                                    (by omega) h30_le (by norm_num)
                                · by_cases h40 : L ≤ 40
                                  · exact two_mul_lcm_lt_on_Icc (A := 31) (B := 40) (by omega) h40
                                      (by omega) lcmInterval_zero_40_le (by norm_num)
                                  · by_cases h42 : L ≤ 42
                                    · have h42_le : lcmInterval 0 42 ≤ 840 * 432 ^ 7 :=
                                        le_trans (lcmInterval_zero_six_mul_le 7 (by omega))
                                          (Nat.mul_le_mul_right _
                                            (le_trans (lcmInterval_zero_mono (by omega) (by omega : 7 ≤ 8))
                                              lcmInterval_zero_8_le))
                                      exact two_mul_lcm_lt_on_Icc (A := 41) (B := 42) (by omega) h42
                                        (by omega) h42_le (by norm_num)
                                    · by_cases h52 : L ≤ 52
                                      · exact two_mul_lcm_lt_on_Icc (A := 43) (B := 52) (by omega) h52
                                          (by omega) lcmInterval_zero_52_le (by norm_num)
                                      · by_cases h54 : L ≤ 54
                                        · have h54_le : lcmInterval 0 54 ≤ 2520 * 432 ^ 9 :=
                                            le_trans (lcmInterval_zero_six_mul_le 9 (by omega))
                                              (Nat.mul_le_mul_right _
                                                (le_trans (lcmInterval_zero_mono (by omega) (by omega : 9 ≤ 10))
                                                  lcmInterval_zero_10_le))
                                          exact two_mul_lcm_lt_on_Icc (A := 53) (B := 54) (by omega) h54
                                            (by omega) h54_le (by norm_num)
                                        · by_cases h60 : L ≤ 60
                                          · have h60_le : lcmInterval 0 60 ≤ 2520 * 432 ^ 10 :=
                                              le_trans (lcmInterval_zero_six_mul_le 10 (by omega))
                                                (Nat.mul_le_mul_right _ lcmInterval_zero_10_le)
                                            exact two_mul_lcm_lt_on_Icc (A := 55) (B := 60) (by omega) h60
                                              (by omega) h60_le (by norm_num)
                                          · by_cases h66 : L ≤ 66
                                            · have h66_le : lcmInterval 0 66 ≤ 27720 * 432 ^ 11 :=
                                                le_trans (lcmInterval_zero_six_mul_le 11 (by omega))
                                                  (Nat.mul_le_mul_right _
                                                    (le_trans (lcmInterval_zero_mono (by omega) (by omega : 11 ≤ 12))
                                                      lcmInterval_zero_12_le))
                                              exact two_mul_lcm_lt_on_Icc (A := 61) (B := 66) (by omega) h66
                                                (by omega) h66_le (by norm_num)
                                            · by_cases h72 : L ≤ 72
                                              · have h72_le : lcmInterval 0 72 ≤ 27720 * 432 ^ 12 :=
                                                  le_trans (lcmInterval_zero_six_mul_le 12 (by omega))
                                                    (Nat.mul_le_mul_right _ lcmInterval_zero_12_le)
                                                exact two_mul_lcm_lt_on_Icc (A := 67) (B := 72) (by omega) h72
                                                  (by omega) h72_le (by norm_num)
                                              · by_cases h78 : L ≤ 78
                                                · have h78_le : lcmInterval 0 78 ≤ 360360 * 432 ^ 13 :=
                                                    le_trans (lcmInterval_zero_six_mul_le 13 (by omega))
                                                      (Nat.mul_le_mul_right _ lcmInterval_zero_13_le)
                                                  exact two_mul_lcm_lt_on_Icc (A := 73) (B := 78) (by omega) h78
                                                    (by omega) h78_le (by norm_num)
                                                · by_cases h82 : L ≤ 82
                                                  · have h82_le : lcmInterval 0 82 ≤ 4 ^ 13 * 432 ^ 14 :=
                                                      le_trans (lcmInterval_zero_mono (by omega) (by omega : 82 ≤ 84))
                                                        (le_trans (lcmInterval_zero_six_mul_le 14 (by omega))
                                                          (Nat.mul_le_mul_right _
                                                            (lcmInterval_zero_le_four_pow_sub_one 14 (by omega))))
                                                    exact two_mul_lcm_lt_on_Icc (A := 79) (B := 82) (by omega) h82
                                                      (by omega) h82_le (by norm_num)
                                                  · by_cases h84 : L ≤ 84
                                                    · have h84_le : lcmInterval 0 84 ≤ 4 ^ 13 * 432 ^ 14 :=
                                                        le_trans (lcmInterval_zero_six_mul_le 14 (by omega))
                                                          (Nat.mul_le_mul_right _
                                                            (lcmInterval_zero_le_four_pow_sub_one 14 (by omega)))
                                                      exact two_mul_lcm_lt_on_Icc (A := 83) (B := 84) (by omega) h84
                                                        (by omega) h84_le (by norm_num)
                                                    · have h90_le : lcmInterval 0 90 ≤ 4 ^ 14 * 432 ^ 15 :=
                                                        le_trans (lcmInterval_zero_six_mul_le 15 (by omega))
                                                          (Nat.mul_le_mul_right _
                                                            (lcmInterval_zero_le_four_pow_sub_one 15 (by omega)))
                                                      exact two_mul_lcm_lt_on_Icc (A := 85) (B := 90) (by omega) hL90
                                                        (by omega) h90_le (by norm_num)

-- =============================================================================
-- PART C: ELEMENTARY TWO-PRIME EXISTENCE IN `(b / 2, b]` FOR ALL `b ≥ 11`
-- =============================================================================

private lemma choose_two_mul_dvd_lcm_prod {n : ℕ} (hn : 48 ≤ n) :
    Nat.choose (2 * n) n ∣
      2 * lcmInterval 0 (2 * n / 3) * lcmInterval 0 (Nat.sqrt (2 * n)) *
        ∏ q ∈ (Ioc n (2 * n)).filter Nat.Prime, q := by
  set S := (Ioc n (2 * n)).filter Nat.Prime
  have hS_pos : 0 < ∏ q ∈ S, q :=
    Finset.prod_pos fun q hq => (mem_filter.mp hq).2.pos
  have hL1_pos : 0 < lcmInterval 0 (2 * n / 3) := lcmInterval_pos 0 (2 * n / 3) (by omega)
  have hsqrt_pos : 0 < Nat.sqrt (2 * n) := by rw [Nat.sqrt_pos]; omega
  have hL2_pos : 0 < lcmInterval 0 (Nat.sqrt (2 * n)) := lcmInterval_pos 0 (Nat.sqrt (2 * n)) hsqrt_pos
  have hch_pos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  have hR_pos : 0 < 2 * lcmInterval 0 (2 * n / 3) * lcmInterval 0 (Nat.sqrt (2 * n)) * ∏ q ∈ S, q :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hL1_pos) hL2_pos) hS_pos
  refine (Nat.factorization_le_iff_dvd hch_pos.ne' hR_pos.ne').mp fun p => ?_
  by_cases hp : p.Prime
  · set r := (Nat.choose (2 * n) n).factorization p
    by_cases hr0 : r = 0
    · omega
    · have hr1 : 1 ≤ r := by omega
      have hfac_R :
          (2 * lcmInterval 0 (2 * n / 3) * lcmInterval 0 (Nat.sqrt (2 * n)) *
              ∏ q ∈ S, q).factorization p =
            (2 : ℕ).factorization p + Nat.log p (2 * n / 3) +
              Nat.log p (Nat.sqrt (2 * n)) + (∏ q ∈ S, q).factorization p := by
        rw [Nat.factorization_mul
              (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hL1_pos.ne') hL2_pos.ne') hS_pos.ne']
        rw [Nat.factorization_mul (Nat.mul_ne_zero (by omega) hL1_pos.ne') hL2_pos.ne']
        rw [Nat.factorization_mul (by omega) hL1_pos.ne']
        simp only [Finsupp.add_apply]
        rw [factorization_lcmInterval_zero (2 * n / 3) p (by omega) hp,
            factorization_lcmInterval_zero (Nat.sqrt (2 * n)) p hsqrt_pos hp]
      rw [hfac_R]
      -- Legendre formula for `Nat.choose (2 * n) n`
      set K := Nat.log p (2 * n) + 1
      have hK_2n : Nat.log p (2 * n) < K := Nat.lt_succ_self _
      have hK_n : Nat.log p n < K :=
        lt_of_le_of_lt (Nat.log_mono_right (by omega : n ≤ 2 * n)) hK_2n
      have hfact_id : Nat.choose (2 * n) n * n.factorial * n.factorial = (2 * n).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
        rwa [show 2 * n - n = n by omega] at this
      have hfac_eq :
          r + n.factorial.factorization p + n.factorial.factorization p =
            (2 * n).factorial.factorization p := by
        have hmul1 :
            (Nat.choose (2 * n) n * n.factorial * n.factorial).factorization p =
              r + n.factorial.factorization p + n.factorial.factorization p := by
          rw [Nat.factorization_mul (Nat.mul_ne_zero hch_pos.ne' (Nat.factorial_pos n).ne')
                (Nat.factorial_pos n).ne']
          rw [Nat.factorization_mul hch_pos.ne' (Nat.factorial_pos n).ne']
          simp [Finsupp.add_apply, r]
        rw [← hmul1, hfact_id]
      rw [Nat.factorization_factorial hp hK_n, Nat.factorization_factorial hp hK_2n] at hfac_eq
      have hterm_le : ∀ j ∈ Ico 1 K, 2 * n / p ^ j ≤ 2 * (n / p ^ j) + 1 := by
        intro j _
        have hq : 0 < p ^ j := pow_pos hp.pos j
        have hlt : n < p ^ j * (n / p ^ j + 1) := by
          rw [mul_add, mul_one]; exact Nat.lt_mul_div_succ n hq
        have hlt2 : 2 * n < p ^ j * (2 * (n / p ^ j) + 2) := by linarith
        have hdiv_lt : 2 * n / p ^ j < 2 * (n / p ^ j) + 2 :=
          (Nat.div_lt_iff_lt_mul hq).mpr (by rw [mul_comm _ (p ^ j)]; exact hlt2)
        omega
      have hsum_le :
          ∑ j ∈ Ico 1 K, 2 * n / p ^ j ≤
            ∑ j ∈ Ico 1 K, (2 * (n / p ^ j) + 1) := Finset.sum_le_sum hterm_le
      have hsum_rhs :
          ∑ j ∈ Ico 1 K, (2 * (n / p ^ j) + 1) =
            2 * ∑ j ∈ Ico 1 K, n / p ^ j + Nat.log p (2 * n) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
            smul_eq_mul, mul_one]
        dsimp [K]
      have hr_le_log : r ≤ Nat.log p (2 * n) := by omega
      have hpr_le : p ^ r ≤ 2 * n :=
        le_trans (Nat.pow_le_pow_right hp.pos hr_le_log) (Nat.pow_log_le_self p (by omega))
      have hp_le_2n : p ≤ 2 * n :=
        le_trans (by simpa using Nat.pow_le_pow_right hp.pos hr1) hpr_le
      by_cases hp_gt_n : n < p
      · have hp_sq : 2 * n < p ^ 2 := by nlinarith
        have hlog1 : Nat.log p (2 * n) < 2 :=
          (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr hp_sq
        have hr_eq1 : r = 1 := by omega
        have hp_mem : p ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp_gt_n, hp_le_2n⟩, hp⟩
        have hp_dvd : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ hp_mem
        have h1_le : 1 ≤ (∏ q ∈ S, q).factorization p :=
          (hp.dvd_iff_one_le_factorization hS_pos.ne').mp hp_dvd
        omega
      · by_cases hp_mid : 2 * n / 3 < p
        · exfalso
          have h3p : 2 * n < 3 * p := by omega
          have hp4 : 4 ≤ p := by omega
          have hp_sq : 2 * n < p ^ 2 := by nlinarith
          have hlog_eq1 : Nat.log p (2 * n) = 1 := by
            have h1 : 1 ≤ Nat.log p (2 * n) :=
              (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr (by simpa using hp_le_2n)
            have h2 : Nat.log p (2 * n) < 2 :=
              (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr hp_sq
            omega
          have hK_eq2 : K = 2 := by dsimp [K]; omega
          rw [hK_eq2] at hfac_eq
          have hIco : Ico 1 2 = {1} := by ext x; simp only [mem_Ico, mem_singleton]; omega
          rw [hIco, Finset.sum_singleton, Finset.sum_singleton, pow_one] at hfac_eq
          have hdiv_n : n / p = 1 := by
            have h1 : 1 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
            have h2 : n / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
            omega
          have hdiv_2n : 2 * n / p = 2 := by
            have h1 : 2 ≤ 2 * n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
            have h2 : 2 * n / p < 3 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
            omega
          rw [hdiv_n, hdiv_2n] at hfac_eq
          omega
        · have hp_le_third : p ≤ 2 * n / 3 := by omega
          by_cases hr_eq1 : r = 1
          · have hlog1 : 1 ≤ Nat.log p (2 * n / 3) :=
              (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr (by simpa using hp_le_third)
            omega
          · have hr2 : 2 ≤ r := by omega
            have hp2_le : p * p ≤ 2 * n := by
              have := Nat.pow_le_pow_right hp.pos hr2
              rw [sq] at this
              exact le_trans this hpr_le
            have hp_le_sqrt : p ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.mpr hp2_le
            have hlog_sqrt : 1 ≤ Nat.log p (Nat.sqrt (2 * n)) :=
              (Nat.le_log_iff_pow_le hp.one_lt hsqrt_pos.ne').mpr (by simpa using hp_le_sqrt)
            by_cases hp2 : p = 2
            · subst hp2
              have hfac2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
              have hpow_sub : 2 ^ (r - 2) ≤ 2 * n / 3 := by
                have h4mul : 4 * 2 ^ (r - 2) = 2 ^ r := by
                  have hsub : r = (r - 2) + 2 := by omega
                  conv_rhs => rw [hsub, pow_add]
                  ring
                omega
              have hlog_third : r - 2 ≤ Nat.log 2 (2 * n / 3) :=
                (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hpow_sub
              omega
            · have hp3 : 3 ≤ p := by have := hp.two_le; omega
              have hpow_sub : p ^ (r - 1) ≤ 2 * n / 3 := by
                have hpmul : p * p ^ (r - 1) = p ^ r := by
                  calc p * p ^ (r - 1) = p ^ (r - 1) * p := mul_comm _ _
                    _ = p ^ (r - 1 + 1) := (Nat.pow_succ p (r - 1)).symm
                    _ = p ^ r := by congr 1; omega
                have h3mul : 3 * p ^ (r - 1) ≤ p ^ r := by
                  rw [← hpmul]
                  exact Nat.mul_le_mul_right _ hp3
                omega
              have hlog_third : r - 1 ≤ Nat.log p (2 * n / 3) :=
                (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hpow_sub
              omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma four_mul_quad_lt_four_pow {q : ℕ} (hq : 12 ≤ q) :
    4 * (4 * q + 3) * (8 * q + 7) < 4 ^ (q - 4) := by
  induction q with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 11
      · subst hk; norm_num
      · have hk12 : 12 ≤ k := by omega
        have hih := ih hk12
        have hstep : 4 * (4 * (k + 1) + 3) * (8 * (k + 1) + 7) ≤
            4 * (4 * (4 * k + 3) * (8 * k + 7)) := by nlinarith
        have hsub : k + 1 - 4 = (k - 4) + 1 := by omega
        rw [hsub, pow_succ']
        exact lt_of_le_of_lt hstep (Nat.mul_lt_mul_of_pos_left hih (by omega))

private lemma exists_two_primes_in_Ioc_half {b : ℕ} (hb : 11 ≤ b) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ b / 2 < p₁ ∧ p₁ < p₂ ∧ p₂ ≤ b := by
  by_cases h95 : b ≤ 95
  · by_cases h13 : b ≤ 13
    · exact ⟨7, 11, by norm_num, by norm_num, by omega, by omega, by omega⟩
    · by_cases h21 : b ≤ 21
      · exact ⟨11, 13, by norm_num, by norm_num, by omega, by omega, by omega⟩
      · by_cases h33 : b ≤ 33
        · exact ⟨17, 19, by norm_num, by norm_num, by omega, by omega, by omega⟩
        · by_cases h57 : b ≤ 57
          · exact ⟨29, 31, by norm_num, by norm_num, by omega, by omega, by omega⟩
          · by_cases h93 : b ≤ 93
            · exact ⟨47, 53, by norm_num, by norm_num, by omega, by omega, by omega⟩
            · exact ⟨83, 89, by norm_num, by norm_num, by omega, by omega, by omega⟩
  · set n := b / 2
    have hn48 : 48 ≤ n := by omega
    have h2n_le : 2 * n ≤ b := by omega
    by_contra hnone
    push_neg at hnone
    set S := (Ioc n (2 * n)).filter Nat.Prime
    have hS_uniq : ∀ x ∈ S, ∀ y ∈ S, x = y := by
      intro x hx y hy
      have hx' := mem_filter.mp hx
      have hy' := mem_filter.mp hy
      have hxm := mem_Ioc.mp hx'.1
      have hym := mem_Ioc.mp hy'.1
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · have := hnone x y hx'.2 hy'.2 hxm.1 hlt
        omega
      · rfl
      · have := hnone y x hy'.2 hx'.2 hym.1 hgt
        omega
    have hS_prod_le : ∏ q ∈ S, q ≤ 2 * n := by
      rcases Finset.eq_empty_or_nonempty S with hempty | ⟨p, hp⟩
      · rw [hempty, Finset.prod_empty]; omega
      · have hS_eq : S = {p} := by
          ext q
          simp only [mem_singleton]
          exact ⟨fun hq => hS_uniq q hq p hp, fun hq => hq ▸ hp⟩
        rw [hS_eq, Finset.prod_singleton]
        exact (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hsqrt_pos : 0 < Nat.sqrt (2 * n) := by rw [Nat.sqrt_pos]; omega
    have hR_pos : 0 < 2 * lcmInterval 0 (2 * n / 3) * lcmInterval 0 (Nat.sqrt (2 * n)) * ∏ q ∈ S, q :=
      Nat.mul_pos
        (Nat.mul_pos
          (Nat.mul_pos (by omega) (lcmInterval_pos 0 (2 * n / 3) (by omega)))
          (lcmInterval_pos 0 (Nat.sqrt (2 * n)) hsqrt_pos))
        (Finset.prod_pos fun q hq => (mem_filter.mp hq).2.pos)
    have hch_le : Nat.choose (2 * n) n ≤
        2 * lcmInterval 0 (2 * n / 3) * lcmInterval 0 (Nat.sqrt (2 * n)) * ∏ q ∈ S, q :=
      Nat.le_of_dvd hR_pos (choose_two_mul_dvd_lcm_prod hn48)
    have hL1_le : lcmInterval 0 (2 * n / 3) ≤ 4 ^ (2 * n / 3 - 1) :=
      lcmInterval_zero_le_four_pow_sub_one (2 * n / 3) (by omega)
    have hL2_le : lcmInterval 0 (Nat.sqrt (2 * n)) ≤ 4 ^ (Nat.sqrt (2 * n) - 1) :=
      lcmInterval_zero_le_four_pow_sub_one (Nat.sqrt (2 * n)) hsqrt_pos
    have hsqrt_lin : 12 * Nat.sqrt (2 * n) ≤ n + 72 := by
      have hsq : Nat.sqrt (2 * n) * Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le (2 * n)
      zify at hsq ⊢
      nlinarith [sq_nonneg ((Nat.sqrt (2 * n) : ℤ) - 12)]
    have hexp_le : (2 * n / 3 - 1) + (Nat.sqrt (2 * n) - 1) + (n / 4 - 4) ≤ n := by omega
    have hq_lt : 4 * n * (2 * n + 1) < 4 ^ (n / 4 - 4) := by
      set q := n / 4
      have hq12 : 12 ≤ q := by omega
      have hn_le : n ≤ 4 * q + 3 := by omega
      have hquad : 4 * n * (2 * n + 1) ≤ 4 * (4 * q + 3) * (8 * q + 7) := by nlinarith
      exact lt_of_le_of_lt hquad (four_mul_quad_lt_four_pow hq12)
    have h4n_le : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n :=
      four_pow_le_two_mul_add_one_mul_choose n
    have hchain : 4 ^ n < 4 ^ n := by
      calc 4 ^ n
          ≤ (2 * n + 1) * Nat.choose (2 * n) n := h4n_le
        _ ≤ (2 * n + 1) * (2 * lcmInterval 0 (2 * n / 3) * lcmInterval 0 (Nat.sqrt (2 * n)) * ∏ q ∈ S, q) :=
              Nat.mul_le_mul_left _ hch_le
        _ ≤ (2 * n + 1) * (2 * 4 ^ (2 * n / 3 - 1) * 4 ^ (Nat.sqrt (2 * n) - 1) * (2 * n)) := by
              refine Nat.mul_le_mul_left _ ?_
              exact Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL1_le) hL2_le)
                hS_prod_le
        _ = 4 * n * (2 * n + 1) * (4 ^ (2 * n / 3 - 1) * 4 ^ (Nat.sqrt (2 * n) - 1)) := by ring
        _ < 4 ^ (n / 4 - 4) * (4 ^ (2 * n / 3 - 1) * 4 ^ (Nat.sqrt (2 * n) - 1)) :=
              Nat.mul_lt_mul_of_pos_right hq_lt (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))
        _ = 4 ^ ((2 * n / 3 - 1) + (Nat.sqrt (2 * n) - 1) + (n / 4 - 4)) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 4 ^ n := Nat.pow_le_pow_right (by omega) hexp_le
    exact lt_irrefl _ hchain

-- =============================================================================
-- PART D: TWO-HOLE PRODUCT LOWER BOUND & CORE COMBINATORIAL THEOREM
-- =============================================================================

private lemma prod_Icc_erase_two_ge_of_lt {a b z₁ z₂ L : ℕ}
    (ha : 1 ≤ a) (hL_eq : L = b - a) (hL2 : 2 ≤ L) (hL_le : L + 1 ≤ a)
    (hz₁ : z₁ ∈ Icc a b) (hz₂ : z₂ ∈ Icc a b) (hz_lt : z₁ < z₂) :
    L.factorial * Nat.choose (2 * L) L ≤ 2 * L * ∏ x ∈ ((Icc a b).erase z₁).erase z₂, x := by
  have hz₁m := mem_Icc.mp hz₁
  have hz₂m := mem_Icc.mp hz₂
  have h1 : ∏ x ∈ Icc a (b - 2), x ≤ ∏ x ∈ ((Icc a b).erase z₁).erase z₂, x := by
    have heq :
        ∏ x ∈ Icc a (b - 2), x =
          ∏ x ∈ ((Icc a b).erase z₁).erase z₂,
            (if x < z₁ then x else if x < z₂ then x - 1 else x - 2) := by
      symm
      refine Finset.prod_bij (fun x _ => if x < z₁ then x else if x < z₂ then x - 1 else x - 2)
        ?_ ?_ ?_ ?_
      · intro x hx
        have hx1 := mem_erase.mp hx
        have hx2 := mem_erase.mp hx1.2
        have hxm := mem_Icc.mp hx2.2
        split_ifs <;> simp only [mem_Icc] <;> omega
      · intro x₁ hx₁ x₂ hx₂ h
        have hx₁' := mem_erase.mp hx₁
        have hx₁'' := mem_erase.mp hx₁'.2
        have hx₂' := mem_erase.mp hx₂
        have hx₂'' := mem_erase.mp hx₂'.2
        split_ifs at h <;> omega
      · intro y hy
        have hym := mem_Icc.mp hy
        by_cases hy1 : y < z₁
        · refine ⟨y, mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨hym.1, by omega⟩⟩⟩,
            if_pos hy1⟩
        · by_cases hy2 : y + 1 < z₂
          · refine ⟨y + 1, mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩, ?_⟩
            rw [if_neg (by omega), if_pos hy2]; omega
          · refine ⟨y + 2, mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩, ?_⟩
            rw [if_neg (by omega), if_neg (by omega)]; omega
      · intro _ _; rfl
    rw [heq]
    refine Finset.prod_le_prod' fun x _ => ?_
    split_ifs <;> omega
  have h2 : ∏ x ∈ Icc (L + 1) (2 * L - 1), x ≤ ∏ x ∈ Icc a (b - 2), x := by
    have heq :
        ∏ x ∈ Icc (L + 1) (2 * L - 1), x =
          ∏ x ∈ Icc a (b - 2), (x - (a - (L + 1))) := by
      symm
      refine Finset.prod_bij (fun x _ => x - (a - (L + 1))) ?_ ?_ ?_ ?_
      · intro x hx; have hxm := mem_Icc.mp hx; simp only [mem_Icc]; omega
      · intro x₁ hx₁ x₂ hx₂ h; have h1' := mem_Icc.mp hx₁; have h2' := mem_Icc.mp hx₂; omega
      · intro y hy; have hym := mem_Icc.mp hy
        exact ⟨y + (a - (L + 1)), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [heq]
    refine Finset.prod_le_prod' fun x _ => Nat.sub_le x _
  have h3 : 2 * L * ∏ x ∈ Icc (L + 1) (2 * L - 1), x = ∏ x ∈ Icc (L + 1) (2 * L), x := by
    have hset : Icc (L + 1) (2 * L) = insert (2 * L) (Icc (L + 1) (2 * L - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : 2 * L ∉ Icc (L + 1) (2 * L - 1) := by simp only [mem_Icc]; omega
    rw [hset, Finset.prod_insert hnot]
  have h4 : ∏ x ∈ Icc (L + 1) (2 * L), x = L.factorial * Nat.choose (2 * L) L := by
    have hmul : (∏ x ∈ Ioc 0 L, x) * (∏ x ∈ Icc (L + 1) (2 * L), x) = ∏ x ∈ Ioc 0 (2 * L), x := by
      have hsplit : Ioc 0 (2 * L) = Ioc 0 L ∪ Icc (L + 1) (2 * L) := by
        ext x; simp only [mem_Ioc, mem_union, mem_Icc]; omega
      have hdisj : Disjoint (Ioc 0 L) (Icc (L + 1) (2 * L)) := by
        refine disjoint_left.mpr ?_
        intro x hx hy; simp only [mem_Ioc, mem_Icc] at hx hy; omega
      rw [hsplit, Finset.prod_union hdisj]
    have hIoc_fact : ∀ N, ∏ x ∈ Ioc 0 N, x = N.factorial := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
          have hset : Ioc 0 (k + 1) = insert (k + 1) (Ioc 0 k) := by
            ext x; simp only [mem_Ioc, mem_insert]; omega
          have hnot : k + 1 ∉ Ioc 0 k := by simp [mem_Ioc]
          rw [hset, Finset.prod_insert hnot, ih, Nat.factorial_succ]
    rw [hIoc_fact L, hIoc_fact (2 * L)] at hmul
    have hch := Nat.choose_mul_factorial_mul_factorial (show L ≤ 2 * L by omega)
    rw [show 2 * L - L = L by omega] at hch
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos L)
    rw [hmul, ← hch]
    ring
  calc L.factorial * Nat.choose (2 * L) L
      = ∏ x ∈ Icc (L + 1) (2 * L), x := h4.symm
    _ = 2 * L * ∏ x ∈ Icc (L + 1) (2 * L - 1), x := h3.symm
    _ ≤ 2 * L * ∏ x ∈ Icc a (b - 2), x := Nat.mul_le_mul_left _ h2
    _ ≤ 2 * L * ∏ x ∈ ((Icc a b).erase z₁).erase z₂, x := Nat.mul_le_mul_left _ h1

private lemma prod_Icc_erase_two_ge {a b z₁ z₂ L : ℕ}
    (ha : 1 ≤ a) (hL_eq : L = b - a) (hL2 : 2 ≤ L) (hL_le : L + 1 ≤ a) :
    L.factorial * Nat.choose (2 * L) L ≤ 2 * L * ∏ x ∈ ((Icc a b).erase z₁).erase z₂, x := by
  by_cases hz₁ : z₁ ∈ Icc a b
  · by_cases hz₂ : z₂ ∈ Icc a b
    · rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
      · exact prod_Icc_erase_two_ge_of_lt ha hL_eq hL2 hL_le hz₁ hz₂ hlt
      · have heq : ((Icc a b).erase z₁).erase z₁ = (Icc a b).erase z₁ := by
          ext x; simp only [mem_erase]; tauto
        rw [heq]
        have h1 := prod_erase_ge_factorial_mul_choose ha hL_eq hL_le hz₁
        exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
      · rw [Finset.erase_right_comm]
        exact prod_Icc_erase_two_ge_of_lt ha hL_eq hL2 hL_le hz₂ hz₁ hgt
    · have heq : ((Icc a b).erase z₁).erase z₂ = (Icc a b).erase z₁ := by
        ext x; simp only [mem_erase]
        exact ⟨fun h => h.2, fun h => ⟨fun hxz => hz₂ (hxz ▸ h.2), h⟩⟩
      rw [heq]
      have h1 := prod_erase_ge_factorial_mul_choose ha hL_eq hL_le hz₁
      exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
  · have heq1 : (Icc a b).erase z₁ = Icc a b := by
      ext x; simp only [mem_erase]
      exact ⟨fun h => h.2, fun h => ⟨fun hxz => hz₁ (hxz ▸ h), h⟩⟩
    rw [heq1]
    by_cases hz₂ : z₂ ∈ Icc a b
    · have h1 := prod_erase_ge_factorial_mul_choose ha hL_eq hL_le hz₂
      exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
    · have heq2 : (Icc a b).erase z₂ = Icc a b := by
        ext x; simp only [mem_erase]
        exact ⟨fun h => h.2, fun h => ⟨fun hxz => hz₂ (hxz ▸ h), h⟩⟩
      rw [heq2]
      have ha_mem : a ∈ Icc a b := mem_Icc.mpr ⟨le_rfl, by omega⟩
      have h1 := prod_erase_ge_factorial_mul_choose ha hL_eq hL_le ha_mem
      have hmul_a : a * ∏ x ∈ (Icc a b).erase a, x = ∏ x ∈ Icc a b, x :=
        Finset.mul_prod_erase (Icc a b) id ha_mem
      have h2 : ∏ x ∈ (Icc a b).erase a, x ≤ ∏ x ∈ Icc a b, x := by
        rw [← hmul_a]
        exact Nat.le_mul_of_pos_left _ ha
      exact le_trans (le_trans h1 h2) (Nat.le_mul_of_pos_left _ (by omega))

private lemma unique_prime_pow_of_three_witnesses {a b z₁ z₂ : ℕ}
    {x₁ p₁ r₁ x₂ p₂ r₂ x₃ p₃ r₃ : ℕ}
    (hne12 : x₁ ≠ x₂) (hne13 : x₁ ≠ x₃) (hne23 : x₂ ≠ x₃)
    (hw1 : x₁ ∈ Icc a b ∧ p₁.Prime ∧ 1 ≤ r₁ ∧ p₁ ^ r₁ ∣ x₁ ∧
      ∀ y ∈ Icc a b, y ≠ x₁ → ¬ p₁ ^ r₁ ∣ y)
    (hw2 : x₂ ∈ Icc a b ∧ p₂.Prime ∧ 1 ≤ r₂ ∧ p₂ ^ r₂ ∣ x₂ ∧
      ∀ y ∈ Icc a b, y ≠ x₂ → ¬ p₂ ^ r₂ ∣ y)
    (hw3 : x₃ ∈ Icc a b ∧ p₃.Prime ∧ 1 ≤ r₃ ∧ p₃ ^ r₃ ∣ x₃ ∧
      ∀ y ∈ Icc a b, y ≠ x₃ → ¬ p₃ ^ r₃ ∣ y) :
    ∃ x ∈ Icc a b, x ≠ z₁ ∧ x ≠ z₂ ∧ ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ p ^ r ∣ x ∧
      ∀ y ∈ Icc a b, y ≠ x → ¬ p ^ r ∣ y := by
  by_cases h1 : x₁ ≠ z₁ ∧ x₁ ≠ z₂
  · exact ⟨x₁, hw1.1, h1.1, h1.2, p₁, r₁, hw1.2.1, hw1.2.2.1, hw1.2.2.2.1, hw1.2.2.2.2⟩
  · by_cases h2 : x₂ ≠ z₁ ∧ x₂ ≠ z₂
    · exact ⟨x₂, hw2.1, h2.1, h2.2, p₂, r₂, hw2.2.1, hw2.2.2.1, hw2.2.2.2.1, hw2.2.2.2.2⟩
    · refine ⟨x₃, hw3.1, ?_, ?_, p₃, r₃, hw3.2.1, hw3.2.2.1, hw3.2.2.2.1, hw3.2.2.2.2⟩ <;> omega

/-- **Core Two-Hole Combinatorial Theorem**: After deleting ANY two integers `z₁, z₂`
    (not even required to be consecutive) from an interval `Icc a b` with `1 ≤ a`,
    `a + 2 ≤ b`, and `7 ≤ b`, some surviving member `x ∈ Icc a b \ {z₁, z₂}` is the
    unique multiple in `Icc a b` of a prime power `p ^ r` (`p.Prime`, `1 ≤ r`). -/
theorem exists_unique_prime_pow_of_erase_two {a b z₁ z₂ : ℕ}
    (ha : 1 ≤ a) (hab : a + 2 ≤ b) (hb7 : 7 ≤ b) :
    ∃ x ∈ Icc a b, x ≠ z₁ ∧ x ≠ z₂ ∧ ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ p ^ r ∣ x ∧
      ∀ y ∈ Icc a b, y ≠ x → ¬ p ^ r ∣ y := by
  by_cases h2ab : 2 * a ≤ b
  · by_cases hb7_eq : b = 7
    · subst hb7_eq
      refine unique_prime_pow_of_three_witnesses (x₁ := 4) (p₁ := 2) (r₁ := 2)
        (x₂ := 5) (p₂ := 5) (r₂ := 1) (x₃ := 7) (p₃ := 7) (r₃ := 1)
        (by omega) (by omega) (by omega) ?_ ?_ ?_
      · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two, by omega, by norm_num, ?_⟩
        intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
      · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, by omega, by norm_num, ?_⟩
        intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
      · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, by omega, by norm_num, ?_⟩
        intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
    · by_cases hb9 : b ≤ 9
      · refine unique_prime_pow_of_three_witnesses (x₁ := 5) (p₁ := 5) (r₁ := 1)
          (x₂ := 7) (p₂ := 7) (r₂ := 1) (x₃ := 8) (p₃ := 2) (r₃ := 3)
          (by omega) (by omega) (by omega) ?_ ?_ ?_
        · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, by omega, by norm_num, ?_⟩
          intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
        · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, by omega, by norm_num, ?_⟩
          intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
        · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two, by omega, by norm_num, ?_⟩
          intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
      · by_cases hb10 : b = 10
        · subst hb10
          refine unique_prime_pow_of_three_witnesses (x₁ := 7) (p₁ := 7) (r₁ := 1)
            (x₂ := 8) (p₂ := 2) (r₂ := 3) (x₃ := 9) (p₃ := 3) (r₃ := 2)
            (by omega) (by omega) (by omega) ?_ ?_ ?_
          · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, by omega, by norm_num, ?_⟩
            intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
          · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two, by omega, by norm_num, ?_⟩
            intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
          · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_three, by omega, by norm_num, ?_⟩
            intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
        · have hb11 : 11 ≤ b := by omega
          obtain ⟨p₁, p₂, hp₁, hp₂, hp₁_gt, hp_lt, hp₂_le⟩ := exists_two_primes_in_Ioc_half hb11
          set r := Nat.log 2 b
          have hr1 : 1 ≤ r := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
          have h2r_le : 2 ^ r ≤ b := Nat.pow_log_le_self 2 (by omega)
          have hb_lt : b < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) b
          have hp₁_ne_2r : p₁ ≠ 2 ^ r := by
            intro heq
            have hdvd : p₁ ∣ 2 ^ r := ⟨1, by rw [heq]; ring⟩
            have := (Nat.prime_dvd_prime_iff_eq hp₁ Nat.prime_two).mp (Nat.Prime.dvd_of_dvd_pow hp₁ hdvd)
            omega
          have hp₂_ne_2r : p₂ ≠ 2 ^ r := by
            intro heq
            have hdvd : p₂ ∣ 2 ^ r := ⟨1, by rw [heq]; ring⟩
            have := (Nat.prime_dvd_prime_iff_eq hp₂ Nat.prime_two).mp (Nat.Prime.dvd_of_dvd_pow hp₂ hdvd)
            omega
          refine unique_prime_pow_of_three_witnesses (x₁ := p₁) (p₁ := p₁) (r₁ := 1)
            (x₂ := p₂) (p₂ := p₂) (r₂ := 1) (x₃ := 2 ^ r) (p₃ := 2) (r₃ := r)
            (by omega) hp₁_ne_2r hp₂_ne_2r ?_ ?_ ?_
          · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp₁, le_rfl, by simp, ?_⟩
            intro y hy hne hdvd
            have hy' := mem_Icc.mp hy
            simp only [pow_one] at hdvd
            obtain ⟨q, rfl⟩ := hdvd
            rcases q with _ | _ | q
            · omega
            · exact hne (by ring)
            · have : 2 * p₁ ≤ p₁ * (q + 1 + 1) := by nlinarith
              omega
          · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp₂, le_rfl, by simp, ?_⟩
            intro y hy hne hdvd
            have hy' := mem_Icc.mp hy
            simp only [pow_one] at hdvd
            obtain ⟨q, rfl⟩ := hdvd
            rcases q with _ | _ | q
            · omega
            · exact hne (by ring)
            · have : 2 * p₂ ≤ p₂ * (q + 1 + 1) := by nlinarith
              omega
          · refine ⟨mem_Icc.mpr ⟨by rw [pow_succ] at hb_lt; omega, h2r_le⟩,
              Nat.prime_two, hr1, dvd_rfl, ?_⟩
            intro y hy hne ⟨q, hq⟩
            have hy' := mem_Icc.mp hy
            rw [pow_succ] at hb_lt
            rcases q with _ | _ | q
            · omega
            · exact hne (by rw [hq]; ring)
            · have : 2 ^ r * 2 ≤ 2 ^ r * (q + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
              omega
  · have hb_lt_2a : b < 2 * a := by omega
    set L := b - a
    have hL2 : 2 ≤ L := by omega
    have ha_ge : L + 1 ≤ a := by omega
    by_contra hnone
    push_neg at hnone
    set S := ((Icc a b).erase z₁).erase z₂
    obtain ⟨x₂, hx₂_mem, hx₂_pos_val, hx₂_uniq⟩ := two_adic_unique_max_in_Icc ha (by omega : a < b)
    have hx₂_not_mem : x₂ ∉ S := by
      intro hmem
      have h1 := mem_erase.mp hmem
      have h2 := mem_erase.mp h1.2
      obtain ⟨y, hy_mem, hy_ne, hy_dvd⟩ :=
        hnone x₂ hx₂_mem h2.1 h1.1 2 (x₂.factorization 2) Nat.prime_two hx₂_pos_val
          (Nat.ordProj_dvd x₂ 2)
      exact hx₂_uniq y hy_mem hy_ne hy_dvd
    have hS_sub_x₂ : S ⊆ (Icc a b).erase x₂ := by
      intro x hx
      have h1 := mem_erase.mp hx
      have h2 := mem_erase.mp h1.2
      exact mem_erase.mpr ⟨fun heq => hx₂_not_mem (heq ▸ hx), h2.2⟩
    set P := ∏ x ∈ S, x
    have hP_pos : 0 < P :=
      Finset.prod_pos fun x hx => by
        have := (mem_Icc.mp (mem_erase.mp (mem_erase.mp hx).2).2).1; omega
    have hP_lower : L.factorial * Nat.choose (2 * L) L ≤ 2 * L * P :=
      prod_Icc_erase_two_ge ha rfl hL2 ha_ge
    have h2L_pos : 0 < 2 ^ Nat.log 2 L := pow_pos (by omega) _
    have hL_fact_pos : 0 < L.factorial := Nat.factorial_pos L
    have hL_lcm_pos : 0 < lcmInterval 0 L := lcmInterval_pos 0 L (by omega)
    have hP_dvd : 2 ^ Nat.log 2 L * P ∣ L.factorial * lcmInterval 0 L := by
      refine (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero h2L_pos.ne' hP_pos.ne')
            (Nat.mul_ne_zero hL_fact_pos.ne' hL_lcm_pos.ne')).mp fun p => ?_
      by_cases hp : p.Prime
      · rw [Nat.factorization_mul h2L_pos.ne' hP_pos.ne', Finsupp.add_apply]
        rw [Nat.factorization_mul hL_fact_pos.ne' hL_lcm_pos.ne', Finsupp.add_apply]
        have hP_fac : P.factorization p = ∑ x ∈ S, x.factorization p := by
          have h := Nat.factorization_prod (S := S) (g := id)
            (fun x hx => by
              have := (mem_Icc.mp (mem_erase.mp (mem_erase.mp hx).2).2).1; change x ≠ 0; omega)
          simpa [P, Finsupp.finsetSum_apply] using congrArg (fun f => f p) h
        rw [hP_fac, factorization_lcmInterval_zero L p (by omega) hp]
        by_cases hp2 : p = 2
        · subst hp2
          have h2_pow : (2 ^ Nat.log 2 L).factorization 2 = Nat.log 2 L := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.Prime.factorization_self Nat.prime_two, mul_one]
          rw [h2_pow]
          have hmax2 : ∀ y ∈ Icc a b, y.factorization 2 ≤ x₂.factorization 2 := by
            intro y hy
            by_contra hgt
            have hdvd_y : 2 ^ (x₂.factorization 2) ∣ y :=
              (Nat.prime_two.pow_dvd_iff_le_factorization
                (by have := (mem_Icc.mp hy).1; omega)).mpr (by omega)
            have hne_yx : y ≠ x₂ := by intro heq; subst heq; omega
            exact hx₂_uniq y hy hne_yx hdvd_y
          have hsum_sub : ∑ x ∈ S, x.factorization 2 ≤ ∑ x ∈ (Icc a b).erase x₂, x.factorization 2 :=
            Finset.sum_le_sum_of_subset hS_sub_x₂
          have hsum2 := sum_factorization_erase_max_le_factorial ha (by omega : a ≤ b)
            Nat.prime_two hx₂_mem hmax2
          change ∑ x ∈ (Icc a b).erase x₂, x.factorization 2 ≤ L.factorial.factorization 2 at hsum2
          omega
        · have h2_zero : (2 ^ Nat.log 2 L).factorization p = 0 := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have : (2 : ℕ).factorization p = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
            rw [this, mul_zero]
          rw [h2_zero, zero_add]
          have hne_nonempty : (Icc a b).Nonempty := ⟨a, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          obtain ⟨xp, hxp_mem, hxp_eq⟩ :=
            exists_mem_eq_sup (Icc a b) hne_nonempty (fun x => x.factorization p)
          have hmax_p : ∀ y ∈ Icc a b, y.factorization p ≤ xp.factorization p :=
            fun y hy => by rw [← hxp_eq]; exact le_sup_of_le hy le_rfl
          have hsum_p := sum_factorization_erase_max_le_factorial ha (by omega : a ≤ b)
            hp hxp_mem hmax_p
          change ∑ x ∈ (Icc a b).erase xp, x.factorization p ≤ L.factorial.factorization p at hsum_p
          by_cases hxp_S : xp ∈ S
          · have hxp1 := mem_erase.mp hxp_S
            have hxp2 := mem_erase.mp hxp1.2
            have hle_log : xp.factorization p ≤ Nat.log p L := by
              by_cases hxp0 : xp.factorization p = 0
              · rw [hxp0]; exact Nat.zero_le _
              · have h1 : 1 ≤ xp.factorization p := by omega
                obtain ⟨y, hy_mem, hy_ne, hy_dvd⟩ :=
                  hnone xp hxp_mem hxp2.1 hxp1.1 p (xp.factorization p) hp h1 (Nat.ordProj_dvd xp p)
                have hxp_dvd : p ^ (xp.factorization p) ∣ xp := Nat.ordProj_dvd xp p
                have hdiff_le : p ^ (xp.factorization p) ≤ L := by
                  have hxp_m := mem_Icc.mp hxp_mem
                  have hy_m := mem_Icc.mp hy_mem
                  rcases lt_or_gt_of_ne hy_ne with hlt | hlt
                  · have hdvd_sub := Nat_dvd_sub hlt.le hxp_dvd hy_dvd
                    have := Nat.le_of_dvd (by omega) hdvd_sub
                    omega
                  · have hdvd_sub := Nat_dvd_sub hlt.le hy_dvd hxp_dvd
                    have := Nat.le_of_dvd (by omega) hdvd_sub
                    omega
                exact (Nat.le_log_iff_pow_le hp.one_lt (by omega : L ≠ 0)).mpr hdiff_le
            have hsub_sum :
                ∑ x ∈ S, x.factorization p ≤
                  xp.factorization p + ∑ x ∈ (Icc a b).erase xp, x.factorization p := by
              have hsub : S ⊆ insert xp ((Icc a b).erase xp) := by
                intro x hx
                have hx1 := mem_erase.mp hx
                have hx2 := mem_erase.mp hx1.2
                simp only [mem_insert, mem_erase]
                by_cases h : x = xp
                · exact Or.inl h
                · exact Or.inr ⟨h, hx2.2⟩
              have h1 := Finset.sum_le_sum_of_subset (f := fun x => x.factorization p) hsub
              rwa [Finset.sum_insert (by simp)] at h1
            omega
          · have hS_sub_xp : S ⊆ (Icc a b).erase xp := by
              intro x hx
              have hx1 := mem_erase.mp hx
              have hx2 := mem_erase.mp hx1.2
              exact mem_erase.mpr ⟨fun heq => hxp_S (heq ▸ hx), hx2.2⟩
            have hsum_sub : ∑ x ∈ S, x.factorization p ≤ ∑ x ∈ (Icc a b).erase xp, x.factorization p :=
              Finset.sum_le_sum_of_subset hS_sub_xp
            omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hP_upper : 2 ^ Nat.log 2 L * P ≤ L.factorial * lcmInterval 0 L :=
      Nat.le_of_dvd (Nat.mul_pos hL_fact_pos hL_lcm_pos) hP_dvd
    have hle_prod :
        L.factorial * (Nat.choose (2 * L) L * 2 ^ Nat.log 2 L) ≤
          L.factorial * (2 * L * lcmInterval 0 L) := by
      calc L.factorial * (Nat.choose (2 * L) L * 2 ^ Nat.log 2 L)
          = (L.factorial * Nat.choose (2 * L) L) * 2 ^ Nat.log 2 L := by ring
        _ ≤ (2 * L * P) * 2 ^ Nat.log 2 L := Nat.mul_le_mul_right _ hP_lower
        _ = 2 * L * (2 ^ Nat.log 2 L * P) := by ring
        _ ≤ 2 * L * (L.factorial * lcmInterval 0 L) := Nat.mul_le_mul_left _ hP_upper
        _ = L.factorial * (2 * L * lcmInterval 0 L) := by ring
    have hle_cancel : Nat.choose (2 * L) L * 2 ^ Nat.log 2 L ≤ 2 * L * lcmInterval 0 L :=
      Nat.le_of_mul_le_mul_left hle_prod hL_fact_pos
    have hlt := two_mul_lcm_lt_choose_mul_pow_log hL2
    omega

-- =============================================================================
-- PART E: UNIVERSAL TWO-HOLE COLLISION GAP ELIMINATION (`n + k + 3 ≤ m`)
-- =============================================================================

/-- **Universal Elementary Two-Hole Gap Elimination**:
    For ALL `k ≥ 3`, every disjoint LCM collision `lcmInterval m k = lcmInterval n k`
    with `n + k ≤ m` satisfies `n + k + 3 ≤ m`. -/
theorem collision_gap_ge_add_three_all {m n k : ℕ} (hk : 3 ≤ k) (hm : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) : n + k + 3 ≤ m := by
  have htwo : n + k + 2 ≤ m := collision_gap_ge_add_two_all hk hm heq
  by_contra hlt
  have hm_eq : m = n + k + 2 := by omega
  subst hm_eq
  obtain ⟨x, hx_mem, hx_ne1, hx_ne2, p, r, hp, hr, hpx, huniq⟩ :=
    exists_unique_prime_pow_of_erase_two
      (a := n + 1) (b := n + k + 2 + k) (z₁ := n + k + 1) (z₂ := n + k + 2)
      (by omega) (by omega) (by omega)
  have hx' := mem_Icc.mp hx_mem
  by_cases hxn : x ≤ n + k
  · have hx_ioc : x ∈ Ioc n (n + k) := mem_Ioc.mpr ⟨by omega, hxn⟩
    have hdvd_n : p ^ r ∣ Finset.lcmInterval n k :=
      dvd_trans hpx (Finset.dvd_lcm hx_ioc)
    rw [← heq] at hdvd_n
    obtain ⟨y, hy_ioc, hpy⟩ :=
      exists_mem_Ioc_pow_dvd_of_pow_dvd_lcmInterval (by omega : 0 < k) hp hr hdvd_n
    have hy' := mem_Ioc.mp hy_ioc
    have hy_icc : y ∈ Icc (n + 1) (n + k + 2 + k) := mem_Icc.mpr ⟨by omega, hy'.2⟩
    exact huniq y hy_icc (by omega) hpy
  · have hx_ioc : x ∈ Ioc (n + k + 2) (n + k + 2 + k) :=
      mem_Ioc.mpr ⟨by omega, hx'.2⟩
    have hdvd_m : p ^ r ∣ Finset.lcmInterval (n + k + 2) k :=
      dvd_trans hpx (Finset.dvd_lcm hx_ioc)
    rw [heq] at hdvd_m
    obtain ⟨y, hy_ioc, hpy⟩ :=
      exists_mem_Ioc_pow_dvd_of_pow_dvd_lcmInterval (by omega : 0 < k) hp hr hdvd_m
    have hy' := mem_Ioc.mp hy_ioc
    have hy_icc : y ∈ Icc (n + 1) (n + k + 2 + k) := mem_Icc.mpr ⟨by omega, by omega⟩
    exact huniq y hy_icc (by omega) hpy

end TwoHoleUniversal

/-!
# Universal Elementary Three-Hole Gap Elimination (`n + k + 4 ≤ m` for ALL `k ≥ 4`)

Universal three-hole gap elimination (`n + k + 4 ≤ m` for all `k ≥ 4`).
Reuses `lcmInterval_zero_mono`, `lcmInterval_zero_six_mul_le`, `lcmInterval_zero_*_le`,
`choose_two_mul_dvd_lcm_prod`, and `prod_Icc_erase_two_ge` from `TwoHoleUniversal`.
-/

section ThreeHoleUniversal

-- =============================================================================
-- PART A: THREE-HOLE PRODUCT INEQUALITY
-- `2 * L * (2 * L - 1) * lcm(1..L) < C(2L, L) * 2^(log 2 L)`
-- =============================================================================

private lemma lcmInterval_zero_step_dvd {A B U₁ U₂ : ℕ} (hAB : A ≤ B)
    (hA : lcmInterval 0 A ∣ U₁) (hU : U₁ ∣ U₂)
    (hstep : ∀ x ∈ Ioc A B, x ∣ U₂) : lcmInterval 0 B ∣ U₂ := by
  refine Finset.lcm_dvd fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx
  rw [zero_add] at hhi
  by_cases hle : x ≤ A
  · have hxA : x ∈ Ioc 0 (0 + A) := mem_Ioc.mpr ⟨hlo, by omega⟩
    exact dvd_trans (dvd_trans (Finset.dvd_lcm (f := id) hxA) hA) hU
  · exact hstep x (mem_Ioc.mpr ⟨by omega, hhi⟩)

private lemma lcmInterval_zero_15_le : lcmInterval 0 15 ≤ 360360 := by
  refine Nat.le_of_dvd (by norm_num) (Finset.lcm_dvd fun x hx => ?_)
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]

private lemma lcmInterval_zero_22_dvd : lcmInterval 0 22 ∣ 232792560 := by
  refine Finset.lcm_dvd fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; rw [zero_add] at hhi; interval_cases x <;> norm_num [id_eq]

private lemma lcmInterval_zero_24_dvd : lcmInterval 0 24 ∣ 5354228880 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_22_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_28_dvd : lcmInterval 0 28 ∣ 80313433200 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_24_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_30_dvd : lcmInterval 0 30 ∣ 2329089562800 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_28_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_36_dvd : lcmInterval 0 36 ∣ 144403552893600 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_30_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_42_dvd : lcmInterval 0 42 ∣ 219060189739591200 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_36_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_48_dvd : lcmInterval 0 48 ∣ 442720643463713815200 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_42_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_58_dvd : lcmInterval 0 58 ∣ 164249358725037825439200 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_48_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_70_dvd : lcmInterval 0 70 ∣ 79211881234889091923261227200 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_58_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_84_dvd :
    lcmInterval 0 84 ∣ 8076030954443701744994070304101969600 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_70_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma three_hole_lcm_lt_of_factorial_bound {L U C k : ℕ}
    (hL : 1 ≤ L) (hlcm : lcmInterval 0 L ≤ U)
    (hlog : 2 ^ k ≤ L)
    (hch : C * L.factorial * L.factorial ≤ (2 * L).factorial)
    (hnum : 2 * L * (2 * L - 1) * U < C * 2 ^ k) :
    2 * L * (2 * L - 1) * lcmInterval 0 L < Nat.choose (2 * L) L * 2 ^ Nat.log 2 L := by
  have hk_le : k ≤ Nat.log 2 L :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hlog
  have hpow_le : 2 ^ k ≤ 2 ^ Nat.log 2 L := Nat.pow_le_pow_right (by omega) hk_le
  have hch_eq := Nat.choose_mul_factorial_mul_factorial (show L ≤ 2 * L by omega)
  rw [show 2 * L - L = L by omega] at hch_eq
  have hC_le : C ≤ Nat.choose (2 * L) L := by
    have hmul : C * L.factorial * L.factorial ≤ Nat.choose (2 * L) L * L.factorial * L.factorial := by
      rw [hch_eq]; exact hch
    exact Nat.le_of_mul_le_mul_right
      (Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos L)) (Nat.factorial_pos L)
  have hlhs : 2 * L * (2 * L - 1) * lcmInterval 0 L ≤ 2 * L * (2 * L - 1) * U :=
    Nat.mul_le_mul_left _ hlcm
  have hrhs : C * 2 ^ k ≤ Nat.choose (2 * L) L * 2 ^ Nat.log 2 L :=
    Nat.mul_le_mul hC_le hpow_le
  exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hnum hrhs)

private lemma three_hole_lcm_lt_of_four_pow_bound {L : ℕ} (hL : 1 ≤ L)
    (hstrict : 4 * L * (2 * L - 1) * (2 * L + 1) * lcmInterval 0 L < (L + 1) * 4 ^ L) :
    2 * L * (2 * L - 1) * lcmInterval 0 L < Nat.choose (2 * L) L * 2 ^ Nat.log 2 L := by
  have hch := four_pow_le_two_mul_add_one_mul_choose L
  have hlog : L + 1 ≤ 2 * 2 ^ Nat.log 2 L := by
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) L
    rw [pow_succ'] at hlt
    omega
  have hmul :
      2 * (2 * L + 1) * (2 * L * (2 * L - 1) * lcmInterval 0 L) <
        2 * (2 * L + 1) * (Nat.choose (2 * L) L * 2 ^ Nat.log 2 L) := by
    calc 2 * (2 * L + 1) * (2 * L * (2 * L - 1) * lcmInterval 0 L)
        = 4 * L * (2 * L - 1) * (2 * L + 1) * lcmInterval 0 L := by ring
      _ < (L + 1) * 4 ^ L := hstrict
      _ ≤ (2 * 2 ^ Nat.log 2 L) * ((2 * L + 1) * Nat.choose (2 * L) L) :=
            Nat.mul_le_mul hlog hch
      _ = 2 * (2 * L + 1) * (Nat.choose (2 * L) L * 2 ^ Nat.log 2 L) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma three_hole_lcm_lt_on_Icc {L A B U : ℕ} (hLA : A ≤ L) (hLB : L ≤ B) (hA : 1 ≤ A)
    (hlcm : lcmInterval 0 B ≤ U)
    (hnum : 4 * B * (2 * B - 1) * (2 * B + 1) * U < (A + 1) * 4 ^ A) :
    2 * L * (2 * L - 1) * lcmInterval 0 L < Nat.choose (2 * L) L * 2 ^ Nat.log 2 L := by
  refine three_hole_lcm_lt_of_four_pow_bound (by omega) ?_
  have h1 : lcmInterval 0 L ≤ U := le_trans (lcmInterval_zero_mono (by omega) hLB) hlcm
  have h2a : 4 * L * (2 * L - 1) ≤ 4 * B * (2 * B - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : 4 * L * (2 * L - 1) * (2 * L + 1) ≤ 4 * B * (2 * B - 1) * (2 * B + 1) :=
    Nat.mul_le_mul h2a (by omega)
  have h3 : (A + 1) * 4 ^ A ≤ (L + 1) * 4 ^ L :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hLA)
  exact lt_of_le_of_lt (Nat.mul_le_mul h2 h1) (lt_of_lt_of_le hnum h3)

private lemma asympt_three_hole_six_mul_bound {m : ℕ} (hm : 21 ≤ m) :
    (12 * m - 1) * (12 * m + 1) * 1728 ^ m ≤ 4 * 4096 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 20
      · subst hk; norm_num
      · have hk21 : 21 ≤ k := by omega
        have hih := ih hk21
        have hrat : (12 * (k + 1) - 1) * (12 * (k + 1) + 1) * 1728 ≤
            4096 * ((12 * k - 1) * (12 * k + 1)) := by
          set t := 12 * k - 1
          have ht : 251 ≤ t := by omega
          have h1 : 12 * (k + 1) - 1 = t + 12 := by omega
          have h2 : 12 * (k + 1) + 1 = t + 14 := by omega
          have h3 : 12 * k + 1 = t + 2 := by omega
          rw [h1, h2, h3]
          nlinarith
        have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [hsub, pow_succ, pow_succ]
        calc (12 * (k + 1) - 1) * (12 * (k + 1) + 1) * (1728 ^ k * 1728)
            = ((12 * (k + 1) - 1) * (12 * (k + 1) + 1) * 1728) * 1728 ^ k := by ring
          _ ≤ (4096 * ((12 * k - 1) * (12 * k + 1))) * 1728 ^ k := Nat.mul_le_mul_right _ hrat
          _ = ((12 * k - 1) * (12 * k + 1) * 1728 ^ k) * 4096 := by ring
          _ ≤ (4 * 4096 ^ (k - 1)) * 4096 := Nat.mul_le_mul_right _ hih
          _ = 4 * (4096 ^ (k - 1) * 4096) := by ring

private lemma three_hole_lcm_lt_choose_mul_pow_log {L : ℕ}
    (hL : L = 10 ∨ L = 12 ∨ 14 ≤ L) :
    2 * L * (2 * L - 1) * lcmInterval 0 L < Nat.choose (2 * L) L * 2 ^ Nat.log 2 L := by
  by_cases hbig : 121 ≤ L
  · refine three_hole_lcm_lt_of_four_pow_bound (by omega) ?_
    set m := (L + 5) / 6
    have hm21 : 21 ≤ m := by omega
    have hL_le : L ≤ 6 * m := by omega
    have hL_ge : 6 * m - 5 ≤ L := by omega
    have hlcm1 : lcmInterval 0 L ≤ lcmInterval 0 (6 * m) := lcmInterval_zero_mono (by omega) hL_le
    have hlcm2 : lcmInterval 0 (6 * m) ≤ lcmInterval 0 m * 432 ^ m :=
      lcmInterval_zero_six_mul_le m (by omega)
    have hlcm3 : lcmInterval 0 m ≤ 4 ^ (m - 1) := lcmInterval_zero_le_four_pow_sub_one m (by omega)
    have hlcm_ub : lcmInterval 0 L ≤ 4 ^ (m - 1) * 432 ^ m :=
      le_trans hlcm1 (le_trans hlcm2 (Nat.mul_le_mul_right _ hlcm3))
    have hpow_L : 4 ^ (6 * m - 5) ≤ 4 ^ L := Nat.pow_le_pow_right (by omega) hL_ge
    have hmain : (2 * L - 1) * (2 * L + 1) * (4 * (4 ^ (m - 1) * 432 ^ m)) ≤ 4 ^ (6 * m - 5) := by
      have h1 : (2 * L - 1) * (2 * L + 1) ≤ (12 * m - 1) * (12 * m + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : 4 * (4 ^ (m - 1) * 432 ^ m) = 1728 ^ m := by
        have h4m : 4 * 4 ^ (m - 1) = 4 ^ m := by
          calc 4 * 4 ^ (m - 1) = 4 ^ (m - 1) * 4 := mul_comm _ _
            _ = 4 ^ (m - 1 + 1) := (Nat.pow_succ 4 (m - 1)).symm
            _ = 4 ^ m := by congr 1; omega
        calc 4 * (4 ^ (m - 1) * 432 ^ m)
            = (4 * 4 ^ (m - 1)) * 432 ^ m := by ring
          _ = 4 ^ m * 432 ^ m := by rw [h4m]
          _ = (4 * 432) ^ m := (Nat.mul_pow 4 432 m).symm
          _ = 1728 ^ m := by norm_num
      have h3 : 4 * 4096 ^ (m - 1) = 4 ^ (6 * m - 5) := by
        have h4096 : 4096 ^ (m - 1) = 4 ^ (6 * (m - 1)) := by
          rw [show (4096 : ℕ) = 4 ^ 6 by norm_num, ← pow_mul]
        calc 4 * 4096 ^ (m - 1) = 4 * 4 ^ (6 * (m - 1)) := by rw [h4096]
          _ = 4 ^ (6 * (m - 1)) * 4 := mul_comm _ _
          _ = 4 ^ (6 * (m - 1) + 1) := (Nat.pow_succ 4 (6 * (m - 1))).symm
          _ = 4 ^ (6 * m - 5) := by congr 1; omega
      calc (2 * L - 1) * (2 * L + 1) * (4 * (4 ^ (m - 1) * 432 ^ m))
          = (2 * L - 1) * (2 * L + 1) * 1728 ^ m := by rw [h2]
        _ ≤ (12 * m - 1) * (12 * m + 1) * 1728 ^ m := Nat.mul_le_mul_right _ h1
        _ ≤ 4 * 4096 ^ (m - 1) := asympt_three_hole_six_mul_bound hm21
        _ = 4 ^ (6 * m - 5) := h3
    calc 4 * L * (2 * L - 1) * (2 * L + 1) * lcmInterval 0 L
        ≤ 4 * L * (2 * L - 1) * (2 * L + 1) * (4 ^ (m - 1) * 432 ^ m) :=
            Nat.mul_le_mul_left _ hlcm_ub
      _ = L * ((2 * L - 1) * (2 * L + 1) * (4 * (4 ^ (m - 1) * 432 ^ m))) := by ring
      _ ≤ L * 4 ^ (6 * m - 5) := Nat.mul_le_mul_left _ hmain
      _ ≤ L * 4 ^ L := Nat.mul_le_mul_left _ hpow_L
      _ < (L + 1) * 4 ^ L := by
            have h4pos : 0 < 4 ^ L := pow_pos (by omega) L
            nlinarith
  · have hL120 : L ≤ 120 := by omega
    by_cases h10 : L = 10
    · subst h10
      exact three_hole_lcm_lt_of_factorial_bound (U := 2520) (C := 184756) (k := 3)
        (by omega) lcmInterval_zero_10_le (by norm_num) (by decide) (by norm_num)
    · by_cases h12 : L = 12
      · subst h12
        exact three_hole_lcm_lt_of_factorial_bound (U := 27720) (C := 2704156) (k := 3)
          (by omega) lcmInterval_zero_12_le (by norm_num) (by decide) (by norm_num)
      · by_cases h14 : L = 14
        · subst h14
          exact three_hole_lcm_lt_of_factorial_bound (U := 360360) (C := 40116600) (k := 3)
            (by omega) (le_trans (lcmInterval_zero_mono (by omega) (by omega : 14 ≤ 15))
              lcmInterval_zero_15_le) (by norm_num) (by decide) (by norm_num)
        · by_cases h15 : L = 15
          · subst h15
            exact three_hole_lcm_lt_of_factorial_bound (U := 360360) (C := 155117520) (k := 3)
              (by omega) lcmInterval_zero_15_le (by norm_num)
              (by decide) (by norm_num)
          · by_cases h16 : L = 16
            · subst h16
              exact three_hole_lcm_lt_on_Icc (A := 16) (B := 16) le_rfl le_rfl (by omega)
                lcmInterval_zero_16_le (by norm_num)
            · by_cases h17 : L = 17
              · subst h17
                exact three_hole_lcm_lt_of_factorial_bound (U := 12252240) (C := 2333606220) (k := 4)
                  (by omega) (le_trans (lcmInterval_zero_mono (by omega) (by omega : 17 ≤ 18))
                    lcmInterval_zero_18_le) (by norm_num) (by decide) (by norm_num)
              · by_cases h18 : L = 18
                · subst h18
                  exact three_hole_lcm_lt_on_Icc (A := 18) (B := 18) le_rfl le_rfl (by omega)
                    lcmInterval_zero_18_le (by norm_num)
                · by_cases h19 : L = 19
                  · subst h19
                    exact three_hole_lcm_lt_of_factorial_bound (U := 232792560) (C := 35345263800)
                      (k := 4) (by omega)
                      (le_trans (lcmInterval_zero_mono (by omega) (by omega : 19 ≤ 22))
                        lcmInterval_zero_22_le) (by norm_num)
                      (by decide) (by norm_num)
                  · by_cases h20 : L = 20
                    · subst h20
                      exact three_hole_lcm_lt_of_factorial_bound (U := 232792560)
                        (C := 137846528820) (k := 4) (by omega)
                        (le_trans (lcmInterval_zero_mono (by omega) (by omega : 20 ≤ 22))
                          lcmInterval_zero_22_le) (by norm_num)
                        (by decide) (by norm_num)
                    · by_cases h22 : L ≤ 22
                      · exact three_hole_lcm_lt_on_Icc (A := 21) (B := 22) (by omega) h22
                          (by omega) lcmInterval_zero_22_le (by norm_num)
                      · by_cases h24 : L ≤ 24
                        · exact three_hole_lcm_lt_on_Icc (A := 23) (B := 24) (by omega) h24
                            (by omega) (Nat.le_of_dvd (by norm_num) lcmInterval_zero_24_dvd)
                            (by norm_num)
                        · by_cases h28 : L ≤ 28
                          · exact three_hole_lcm_lt_on_Icc (A := 25) (B := 28) (by omega) h28
                              (by omega) (Nat.le_of_dvd (by norm_num) lcmInterval_zero_28_dvd)
                              (by norm_num)
                          · by_cases h30 : L ≤ 30
                            · exact three_hole_lcm_lt_on_Icc (A := 29) (B := 30) (by omega) h30
                                (by omega) (Nat.le_of_dvd (by norm_num) lcmInterval_zero_30_dvd)
                                (by norm_num)
                            · by_cases h36 : L ≤ 36
                              · exact three_hole_lcm_lt_on_Icc (A := 31) (B := 36) (by omega) h36
                                  (by omega) (Nat.le_of_dvd (by norm_num) lcmInterval_zero_36_dvd)
                                  (by norm_num)
                              · by_cases h42 : L ≤ 42
                                · exact three_hole_lcm_lt_on_Icc (A := 37) (B := 42) (by omega) h42
                                    (by omega) (Nat.le_of_dvd (by norm_num) lcmInterval_zero_42_dvd)
                                    (by norm_num)
                                · by_cases h48 : L ≤ 48
                                  · exact three_hole_lcm_lt_on_Icc (A := 43) (B := 48) (by omega) h48
                                      (by omega) (Nat.le_of_dvd (by norm_num) lcmInterval_zero_48_dvd)
                                      (by norm_num)
                                  · by_cases h58 : L ≤ 58
                                    · exact three_hole_lcm_lt_on_Icc (A := 49) (B := 58) (by omega) h58
                                        (by omega)
                                        (Nat.le_of_dvd (by norm_num) lcmInterval_zero_58_dvd)
                                        (by norm_num)
                                    · by_cases h70 : L ≤ 70
                                      · exact three_hole_lcm_lt_on_Icc (A := 59) (B := 70) (by omega)
                                          h70 (by omega)
                                          (Nat.le_of_dvd (by norm_num) lcmInterval_zero_70_dvd)
                                          (by norm_num)
                                      · by_cases h84 : L ≤ 84
                                        · exact three_hole_lcm_lt_on_Icc (A := 71) (B := 84)
                                            (by omega) h84 (by omega)
                                            (Nat.le_of_dvd (by norm_num) lcmInterval_zero_84_dvd)
                                            (by norm_num)
                                        · by_cases h90 : L ≤ 90
                                          · have h90_le : lcmInterval 0 90 ≤ 720720 * 432 ^ 15 :=
                                              le_trans (lcmInterval_zero_six_mul_le 15 (by omega))
                                                (Nat.mul_le_mul_right _
                                                  (le_trans
                                                    (lcmInterval_zero_mono (by omega)
                                                      (by omega : 15 ≤ 16))
                                                    lcmInterval_zero_16_le))
                                            exact three_hole_lcm_lt_on_Icc (A := 85) (B := 90)
                                              (by omega) h90 (by omega) h90_le (by norm_num)
                                          · by_cases h96 : L ≤ 96
                                            · have h96_le : lcmInterval 0 96 ≤ 720720 * 432 ^ 16 :=
                                                le_trans (lcmInterval_zero_six_mul_le 16 (by omega))
                                                  (Nat.mul_le_mul_right _ lcmInterval_zero_16_le)
                                              exact three_hole_lcm_lt_on_Icc (A := 91) (B := 96)
                                                (by omega) h96 (by omega) h96_le (by norm_num)
                                            · by_cases h102 : L ≤ 102
                                              · have h102_le :
                                                    lcmInterval 0 102 ≤ 12252240 * 432 ^ 17 :=
                                                  le_trans (lcmInterval_zero_six_mul_le 17 (by omega))
                                                    (Nat.mul_le_mul_right _
                                                      (le_trans
                                                        (lcmInterval_zero_mono (by omega)
                                                          (by omega : 17 ≤ 18))
                                                        lcmInterval_zero_18_le))
                                                exact three_hole_lcm_lt_on_Icc (A := 97) (B := 102)
                                                  (by omega) h102 (by omega) h102_le (by norm_num)
                                              · by_cases h108 : L ≤ 108
                                                · have h108_le :
                                                      lcmInterval 0 108 ≤ 12252240 * 432 ^ 18 :=
                                                    le_trans
                                                      (lcmInterval_zero_six_mul_le 18 (by omega))
                                                      (Nat.mul_le_mul_right _ lcmInterval_zero_18_le)
                                                  exact three_hole_lcm_lt_on_Icc (A := 103) (B := 108)
                                                    (by omega) h108 (by omega) h108_le (by norm_num)
                                                · by_cases h114 : L ≤ 114
                                                  · have h114_le :
                                                        lcmInterval 0 114 ≤ 232792560 * 432 ^ 19 :=
                                                      le_trans
                                                        (lcmInterval_zero_six_mul_le 19 (by omega))
                                                        (Nat.mul_le_mul_right _
                                                          (le_trans
                                                            (lcmInterval_zero_mono (by omega)
                                                              (by omega : 19 ≤ 22))
                                                            lcmInterval_zero_22_le))
                                                    exact three_hole_lcm_lt_on_Icc (A := 109)
                                                      (B := 114) (by omega) h114 (by omega) h114_le
                                                      (by norm_num)
                                                  · have h120_le :
                                                        lcmInterval 0 120 ≤ 232792560 * 432 ^ 20 :=
                                                      le_trans
                                                        (lcmInterval_zero_six_mul_le 20 (by omega))
                                                        (Nat.mul_le_mul_right _
                                                          (le_trans
                                                            (lcmInterval_zero_mono (by omega)
                                                              (by omega : 20 ≤ 22))
                                                            lcmInterval_zero_22_le))
                                                    exact three_hole_lcm_lt_on_Icc (A := 115)
                                                      (B := 120) (by omega) hL120 (by omega) h120_le
                                                      (by norm_num)

-- =============================================================================
-- PART B: ELEMENTARY THREE-PRIME EXISTENCE IN `(b / 2, b]` FOR ALL `b ≥ 17`
-- =============================================================================

private lemma eight_mul_cube_lt_four_pow {q : ℕ} (hq : 15 ≤ q) :
    8 * (4 * q + 3) ^ 2 * (8 * q + 7) < 4 ^ (q - 4) := by
  induction q with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 14
      · subst hk; norm_num
      · have hk15 : 15 ≤ k := by omega
        have hih := ih hk15
        have hstep : 8 * (4 * (k + 1) + 3) ^ 2 * (8 * (k + 1) + 7) ≤
            4 * (8 * (4 * k + 3) ^ 2 * (8 * k + 7)) := by
          have h1 : (4 * (k + 1) + 3) ^ 2 ≤ 2 * (4 * k + 3) ^ 2 := by nlinarith
          have h2 : 8 * (k + 1) + 7 ≤ 2 * (8 * k + 7) := by omega
          have h3 : (4 * (k + 1) + 3) ^ 2 * (8 * (k + 1) + 7) ≤
              (2 * (4 * k + 3) ^ 2) * (2 * (8 * k + 7)) := Nat.mul_le_mul h1 h2
          calc 8 * (4 * (k + 1) + 3) ^ 2 * (8 * (k + 1) + 7)
              = 8 * ((4 * (k + 1) + 3) ^ 2 * (8 * (k + 1) + 7)) := by ring
            _ ≤ 8 * ((2 * (4 * k + 3) ^ 2) * (2 * (8 * k + 7))) := Nat.mul_le_mul_left 8 h3
            _ = 4 * (8 * (4 * k + 3) ^ 2 * (8 * k + 7)) := by ring
        have hsub : k + 1 - 4 = (k - 4) + 1 := by omega
        calc 8 * (4 * (k + 1) + 3) ^ 2 * (8 * (k + 1) + 7)
            ≤ 4 * (8 * (4 * k + 3) ^ 2 * (8 * k + 7)) := hstep
          _ < 4 * 4 ^ (k - 4) := Nat.mul_lt_mul_of_pos_left hih (by norm_num)
          _ = 4 ^ (k - 4) * 4 := by ring
          _ = 4 ^ (k + 1 - 4) := by rw [hsub, Nat.pow_succ]

private lemma exists_three_primes_in_Ioc_half {b : ℕ} (hb : 17 ≤ b) :
    ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      b / 2 < p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ ≤ b := by
  by_cases h119 : b ≤ 119
  · by_cases h21 : b ≤ 21
    · exact ⟨11, 13, 17, by norm_num, by norm_num, by norm_num,
        by omega, by omega, by omega, by omega⟩
    · by_cases h25 : b ≤ 25
      · exact ⟨13, 17, 19, by norm_num, by norm_num, by norm_num,
          by omega, by omega, by omega, by omega⟩
      · by_cases h33 : b ≤ 33
        · exact ⟨17, 19, 23, by norm_num, by norm_num, by norm_num,
            by omega, by omega, by omega, by omega⟩
        · by_cases h45 : b ≤ 45
          · exact ⟨23, 29, 31, by norm_num, by norm_num, by norm_num,
              by omega, by omega, by omega, by omega⟩
          · by_cases h73 : b ≤ 73
            · exact ⟨37, 41, 43, by norm_num, by norm_num, by norm_num,
                by omega, by omega, by omega, by omega⟩
            · exact ⟨67, 71, 73, by norm_num, by norm_num, by norm_num,
                by omega, by omega, by omega, by omega⟩
  · set n := b / 2
    have hn60 : 60 ≤ n := by omega
    have h2n_le : 2 * n ≤ b := by omega
    by_contra hnone
    push_neg at hnone
    set S := (Ioc n (2 * n)).filter Nat.Prime
    have hno_three : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x = y ∨ x = z ∨ y = z := by
      intro x hx y hy z hz
      by_contra hne
      push_neg at hne
      have hx' := mem_filter.mp hx
      have hy' := mem_filter.mp hy
      have hz' := mem_filter.mp hz
      have hxm := mem_Ioc.mp hx'.1
      have hym := mem_Ioc.mp hy'.1
      have hzm := mem_Ioc.mp hz'.1
      rcases lt_or_gt_of_ne hne.1 with hxy | hyx
      · rcases lt_or_gt_of_ne hne.2.1 with hxz | hzx
        · rcases lt_or_gt_of_ne hne.2.2 with hyz | hzy
          · have := hnone x y z hx'.2 hy'.2 hz'.2 hxm.1 hxy hyz; omega
          · have := hnone x z y hx'.2 hz'.2 hy'.2 hxm.1 hxz hzy; omega
        · have := hnone z x y hz'.2 hx'.2 hy'.2 hzm.1 hzx hxy; omega
      · rcases lt_or_gt_of_ne hne.2.2 with hyz | hzy
        · rcases lt_or_gt_of_ne hne.2.1 with hxz | hzx
          · have := hnone y x z hy'.2 hx'.2 hz'.2 hym.1 hyx hxz; omega
          · have := hnone y z x hy'.2 hz'.2 hx'.2 hym.1 hyz hzx; omega
        · have := hnone z y x hz'.2 hy'.2 hx'.2 hzm.1 hzy hyx; omega
    have hS_prod_le : ∏ q ∈ S, q ≤ (2 * n) ^ 2 := by
      rcases Finset.eq_empty_or_nonempty S with hempty | ⟨p₁, hp₁⟩
      · rw [hempty, Finset.prod_empty]; nlinarith
      · rcases Finset.eq_empty_or_nonempty (S.erase p₁) with hempty2 | ⟨p₂, hp₂⟩
        · have hS_eq : S = {p₁} := by
            ext q
            simp only [mem_singleton]
            refine ⟨fun hq => ?_, fun hq => hq ▸ hp₁⟩
            by_contra hne
            have : q ∈ S.erase p₁ := mem_erase.mpr ⟨hne, hq⟩
            rw [hempty2] at this
            exact notMem_empty q this
          rw [hS_eq, Finset.prod_singleton]
          have hp₁_le : p₁ ≤ 2 * n := (mem_Ioc.mp (mem_filter.mp hp₁).1).2
          nlinarith
        · have hp₂_ne : p₂ ≠ p₁ := (mem_erase.mp hp₂).1
          have hp₂_mem : p₂ ∈ S := (mem_erase.mp hp₂).2
          have hS_eq : S = insert p₁ {p₂} := by
            ext q
            simp only [mem_insert, mem_singleton]
            refine ⟨fun hq => ?_, fun hq => by rcases hq with rfl | rfl <;> assumption⟩
            rcases hno_three q hq p₁ hp₁ p₂ hp₂_mem with rfl | rfl | heq
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd heq.symm hp₂_ne
          have hnot : p₁ ∉ ({p₂} : Finset ℕ) := by simp [hp₂_ne.symm]
          rw [hS_eq, Finset.prod_insert hnot, Finset.prod_singleton]
          have hp₁_le : p₁ ≤ 2 * n := (mem_Ioc.mp (mem_filter.mp hp₁).1).2
          have hp₂_le : p₂ ≤ 2 * n := (mem_Ioc.mp (mem_filter.mp hp₂_mem).1).2
          have hmul : p₁ * p₂ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hp₁_le hp₂_le
          simpa [sq] using hmul
    have hsqrt_pos : 0 < Nat.sqrt (2 * n) := by rw [Nat.sqrt_pos]; omega
    have hR_pos :
        0 < 2 * lcmInterval 0 (2 * n / 3) * lcmInterval 0 (Nat.sqrt (2 * n)) * ∏ q ∈ S, q :=
      Nat.mul_pos
        (Nat.mul_pos
          (Nat.mul_pos (by omega) (lcmInterval_pos 0 (2 * n / 3) (by omega)))
          (lcmInterval_pos 0 (Nat.sqrt (2 * n)) hsqrt_pos))
        (Finset.prod_pos fun q hq => (mem_filter.mp hq).2.pos)
    have hch_le : Nat.choose (2 * n) n ≤
        2 * lcmInterval 0 (2 * n / 3) * lcmInterval 0 (Nat.sqrt (2 * n)) * ∏ q ∈ S, q :=
      Nat.le_of_dvd hR_pos (choose_two_mul_dvd_lcm_prod (by omega))
    have hL1_le : lcmInterval 0 (2 * n / 3) ≤ 4 ^ (2 * n / 3 - 1) :=
      lcmInterval_zero_le_four_pow_sub_one (2 * n / 3) (by omega)
    have hL2_le : lcmInterval 0 (Nat.sqrt (2 * n)) ≤ 4 ^ (Nat.sqrt (2 * n) - 1) :=
      lcmInterval_zero_le_four_pow_sub_one (Nat.sqrt (2 * n)) hsqrt_pos
    have hsqrt_lin : 12 * Nat.sqrt (2 * n) ≤ n + 72 := by
      have hsq : Nat.sqrt (2 * n) * Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le (2 * n)
      zify at hsq ⊢
      nlinarith [sq_nonneg ((Nat.sqrt (2 * n) : ℤ) - 12)]
    have hexp_le : (2 * n / 3 - 1) + (Nat.sqrt (2 * n) - 1) + (n / 4 - 4) ≤ n := by omega
    have hq_lt : 8 * n ^ 2 * (2 * n + 1) < 4 ^ (n / 4 - 4) := by
      set q := n / 4
      have hq15 : 15 ≤ q := by omega
      have hquad1 : 8 * n ^ 2 ≤ 8 * (4 * q + 3) ^ 2 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)
      have hquad : 8 * n ^ 2 * (2 * n + 1) ≤ 8 * (4 * q + 3) ^ 2 * (8 * q + 7) :=
        Nat.mul_le_mul hquad1 (by omega)
      exact lt_of_le_of_lt hquad (eight_mul_cube_lt_four_pow hq15)
    have h4n_le : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n :=
      four_pow_le_two_mul_add_one_mul_choose n
    have hchain : 4 ^ n < 4 ^ n := by
      calc 4 ^ n
          ≤ (2 * n + 1) * Nat.choose (2 * n) n := h4n_le
        _ ≤ (2 * n + 1) *
              (2 * lcmInterval 0 (2 * n / 3) * lcmInterval 0 (Nat.sqrt (2 * n)) * ∏ q ∈ S, q) :=
              Nat.mul_le_mul_left _ hch_le
        _ ≤ (2 * n + 1) *
              (2 * 4 ^ (2 * n / 3 - 1) * 4 ^ (Nat.sqrt (2 * n) - 1) * (2 * n) ^ 2) := by
              refine Nat.mul_le_mul_left _ ?_
              exact Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL1_le) hL2_le)
                hS_prod_le
        _ = 8 * n ^ 2 * (2 * n + 1) * (4 ^ (2 * n / 3 - 1) * 4 ^ (Nat.sqrt (2 * n) - 1)) := by
              ring
        _ < 4 ^ (n / 4 - 4) * (4 ^ (2 * n / 3 - 1) * 4 ^ (Nat.sqrt (2 * n) - 1)) :=
              Nat.mul_lt_mul_of_pos_right hq_lt
                (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))
        _ = 4 ^ ((2 * n / 3 - 1) + (Nat.sqrt (2 * n) - 1) + (n / 4 - 4)) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 4 ^ n := Nat.pow_le_pow_right (by omega) hexp_le
    exact lt_irrefl _ hchain

-- =============================================================================
-- PART C: THREE-HOLE PRODUCT LOWER BOUND & CORE COMBINATORIAL THEOREM
-- =============================================================================

private lemma prod_Icc_erase_three_ge_of_lt {a b z₁ z₂ z₃ L : ℕ}
    (ha : 1 ≤ a) (hL_eq : L = b - a) (hL3 : 3 ≤ L) (hL_le : L + 1 ≤ a)
    (hz₁ : z₁ ∈ Icc a b) (hz₂ : z₂ ∈ Icc a b) (hz₃ : z₃ ∈ Icc a b)
    (hz12 : z₁ < z₂) (hz23 : z₂ < z₃) :
    L.factorial * Nat.choose (2 * L) L ≤
      2 * L * (2 * L - 1) * ∏ x ∈ (((Icc a b).erase z₁).erase z₂).erase z₃, x := by
  have hz₁m := mem_Icc.mp hz₁
  have hz₂m := mem_Icc.mp hz₂
  have hz₃m := mem_Icc.mp hz₃
  have h1 : ∏ x ∈ Icc a (b - 3), x ≤ ∏ x ∈ (((Icc a b).erase z₁).erase z₂).erase z₃, x := by
    have heq :
        ∏ x ∈ Icc a (b - 3), x =
          ∏ x ∈ (((Icc a b).erase z₁).erase z₂).erase z₃,
            (if x < z₁ then x else if x < z₂ then x - 1 else if x < z₃ then x - 2 else x - 3) := by
      symm
      refine Finset.prod_bij
        (fun x _ => if x < z₁ then x else if x < z₂ then x - 1 else if x < z₃ then x - 2 else x - 3)
        ?_ ?_ ?_ ?_
      · intro x hx
        have hx1 := mem_erase.mp hx
        have hx2 := mem_erase.mp hx1.2
        have hx3 := mem_erase.mp hx2.2
        have hxm := mem_Icc.mp hx3.2
        split_ifs <;> simp only [mem_Icc] <;> omega
      · intro x₁ hx₁ x₂ hx₂ h
        have hx₁' := mem_erase.mp hx₁
        have hx₁'' := mem_erase.mp hx₁'.2
        have hx₁''' := mem_erase.mp hx₁''.2
        have hx₂' := mem_erase.mp hx₂
        have hx₂'' := mem_erase.mp hx₂'.2
        have hx₂''' := mem_erase.mp hx₂''.2
        split_ifs at h <;> omega
      · intro y hy
        have hym := mem_Icc.mp hy
        by_cases hy1 : y < z₁
        · refine ⟨y, mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega,
            mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨hym.1, by omega⟩⟩⟩⟩, if_pos hy1⟩
        · by_cases hy2 : y + 1 < z₂
          · refine ⟨y + 1, mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega,
              mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩⟩, ?_⟩
            rw [if_neg (by omega), if_pos hy2]; omega
          · by_cases hy3 : y + 2 < z₃
            · refine ⟨y + 2, mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega,
                mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩⟩, ?_⟩
              rw [if_neg (by omega), if_neg (by omega), if_pos hy3]; omega
            · refine ⟨y + 3, mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega,
                mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩⟩, ?_⟩
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
      · intro _ _; rfl
    rw [heq]
    refine Finset.prod_le_prod' fun x _ => ?_
    split_ifs <;> omega
  have h2 : ∏ x ∈ Icc (L + 1) (2 * L - 2), x ≤ ∏ x ∈ Icc a (b - 3), x := by
    have heq :
        ∏ x ∈ Icc (L + 1) (2 * L - 2), x =
          ∏ x ∈ Icc a (b - 3), (x - (a - (L + 1))) := by
      symm
      refine Finset.prod_bij (fun x _ => x - (a - (L + 1))) ?_ ?_ ?_ ?_
      · intro x hx; have hxm := mem_Icc.mp hx; simp only [mem_Icc]; omega
      · intro x₁ hx₁ x₂ hx₂ h; have h1' := mem_Icc.mp hx₁; have h2' := mem_Icc.mp hx₂; omega
      · intro y hy; have hym := mem_Icc.mp hy
        exact ⟨y + (a - (L + 1)), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [heq]
    refine Finset.prod_le_prod' fun x _ => Nat.sub_le x _
  have h3a : (2 * L - 1) * ∏ x ∈ Icc (L + 1) (2 * L - 2), x = ∏ x ∈ Icc (L + 1) (2 * L - 1), x := by
    have hset : Icc (L + 1) (2 * L - 1) = insert (2 * L - 1) (Icc (L + 1) (2 * L - 2)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : 2 * L - 1 ∉ Icc (L + 1) (2 * L - 2) := by simp only [mem_Icc]; omega
    rw [hset, Finset.prod_insert hnot]
  have h3b : 2 * L * ∏ x ∈ Icc (L + 1) (2 * L - 1), x = ∏ x ∈ Icc (L + 1) (2 * L), x := by
    have hset : Icc (L + 1) (2 * L) = insert (2 * L) (Icc (L + 1) (2 * L - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : 2 * L ∉ Icc (L + 1) (2 * L - 1) := by simp only [mem_Icc]; omega
    rw [hset, Finset.prod_insert hnot]
  have h4 : ∏ x ∈ Icc (L + 1) (2 * L), x = L.factorial * Nat.choose (2 * L) L := by
    have hmul : (∏ x ∈ Ioc 0 L, x) * (∏ x ∈ Icc (L + 1) (2 * L), x) = ∏ x ∈ Ioc 0 (2 * L), x := by
      have hsplit : Ioc 0 (2 * L) = Ioc 0 L ∪ Icc (L + 1) (2 * L) := by
        ext x; simp only [mem_Ioc, mem_union, mem_Icc]; omega
      have hdisj : Disjoint (Ioc 0 L) (Icc (L + 1) (2 * L)) := by
        refine disjoint_left.mpr ?_
        intro x hx hy; simp only [mem_Ioc, mem_Icc] at hx hy; omega
      rw [hsplit, Finset.prod_union hdisj]
    have hIoc_fact : ∀ N, ∏ x ∈ Ioc 0 N, x = N.factorial := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
          have hset : Ioc 0 (k + 1) = insert (k + 1) (Ioc 0 k) := by
            ext x; simp only [mem_Ioc, mem_insert]; omega
          have hnot : k + 1 ∉ Ioc 0 k := by simp [mem_Ioc]
          rw [hset, Finset.prod_insert hnot, ih, Nat.factorial_succ]
    rw [hIoc_fact L, hIoc_fact (2 * L)] at hmul
    have hch := Nat.choose_mul_factorial_mul_factorial (show L ≤ 2 * L by omega)
    rw [show 2 * L - L = L by omega] at hch
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos L)
    rw [hmul, ← hch]
    ring
  calc L.factorial * Nat.choose (2 * L) L
      = ∏ x ∈ Icc (L + 1) (2 * L), x := h4.symm
    _ = 2 * L * ∏ x ∈ Icc (L + 1) (2 * L - 1), x := h3b.symm
    _ = 2 * L * ((2 * L - 1) * ∏ x ∈ Icc (L + 1) (2 * L - 2), x) := by rw [← h3a]
    _ = 2 * L * (2 * L - 1) * ∏ x ∈ Icc (L + 1) (2 * L - 2), x := by ring
    _ ≤ 2 * L * (2 * L - 1) * ∏ x ∈ Icc a (b - 3), x := Nat.mul_le_mul_left _ h2
    _ ≤ 2 * L * (2 * L - 1) * ∏ x ∈ (((Icc a b).erase z₁).erase z₂).erase z₃, x :=
          Nat.mul_le_mul_left _ h1

private lemma prod_Icc_erase_three_ge_of_two {a b w₁ w₂ L : ℕ}
    (ha : 1 ≤ a) (hL_eq : L = b - a) (hL3 : 3 ≤ L) (hL_le : L + 1 ≤ a) :
    L.factorial * Nat.choose (2 * L) L ≤
      2 * L * (2 * L - 1) * ∏ x ∈ ((Icc a b).erase w₁).erase w₂, x := by
  have h1 := prod_Icc_erase_two_ge (z₁ := w₁) (z₂ := w₂) ha hL_eq (by omega) hL_le
  have h2 : 1 ≤ 2 * L - 1 := by omega
  calc L.factorial * Nat.choose (2 * L) L
      ≤ 2 * L * ∏ x ∈ ((Icc a b).erase w₁).erase w₂, x := h1
    _ = (2 * L * 1) * ∏ x ∈ ((Icc a b).erase w₁).erase w₂, x := by ring
    _ ≤ (2 * L * (2 * L - 1)) * ∏ x ∈ ((Icc a b).erase w₁).erase w₂, x :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)

private lemma prod_Icc_erase_three_ge {a b z₁ z₂ z₃ L : ℕ}
    (ha : 1 ≤ a) (hL_eq : L = b - a) (hL3 : 3 ≤ L) (hL_le : L + 1 ≤ a) :
    L.factorial * Nat.choose (2 * L) L ≤
      2 * L * (2 * L - 1) * ∏ x ∈ (((Icc a b).erase z₁).erase z₂).erase z₃, x := by
  by_cases hmem : z₁ ∈ Icc a b ∧ z₂ ∈ Icc a b ∧ z₃ ∈ Icc a b ∧ z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃
  · obtain ⟨hz₁, hz₂, hz₃, h12, h13, h23⟩ := hmem
    rcases lt_or_gt_of_ne h12 with hlt12 | hgt12
    · rcases lt_or_gt_of_ne h23 with hlt23 | hgt23
      · exact prod_Icc_erase_three_ge_of_lt ha hL_eq hL3 hL_le hz₁ hz₂ hz₃ hlt12 hlt23
      · rcases lt_or_gt_of_ne h13 with hlt13 | hgt13
        · have heq : (((Icc a b).erase z₁).erase z₂).erase z₃ =
              (((Icc a b).erase z₁).erase z₃).erase z₂ := by ext x; simp only [mem_erase]; tauto
          rw [heq]
          exact prod_Icc_erase_three_ge_of_lt ha hL_eq hL3 hL_le hz₁ hz₃ hz₂ hlt13 hgt23
        · have heq : (((Icc a b).erase z₁).erase z₂).erase z₃ =
              (((Icc a b).erase z₃).erase z₁).erase z₂ := by ext x; simp only [mem_erase]; tauto
          rw [heq]
          exact prod_Icc_erase_three_ge_of_lt ha hL_eq hL3 hL_le hz₃ hz₁ hz₂ hgt13 hlt12
    · rcases lt_or_gt_of_ne h13 with hlt13 | hgt13
      · have heq : (((Icc a b).erase z₁).erase z₂).erase z₃ =
            (((Icc a b).erase z₂).erase z₁).erase z₃ := by ext x; simp only [mem_erase]; tauto
        rw [heq]
        exact prod_Icc_erase_three_ge_of_lt ha hL_eq hL3 hL_le hz₂ hz₁ hz₃ hgt12 hlt13
      · rcases lt_or_gt_of_ne h23 with hlt23 | hgt23
        · have heq : (((Icc a b).erase z₁).erase z₂).erase z₃ =
              (((Icc a b).erase z₂).erase z₃).erase z₁ := by ext x; simp only [mem_erase]; tauto
          rw [heq]
          exact prod_Icc_erase_three_ge_of_lt ha hL_eq hL3 hL_le hz₂ hz₃ hz₁ hlt23 hgt13
        · have heq : (((Icc a b).erase z₁).erase z₂).erase z₃ =
              (((Icc a b).erase z₃).erase z₂).erase z₁ := by ext x; simp only [mem_erase]; tauto
          rw [heq]
          exact prod_Icc_erase_three_ge_of_lt ha hL_eq hL3 hL_le hz₃ hz₂ hz₁ hgt23 hgt12
  · by_cases hz₁ : z₁ ∉ Icc a b
    · have heq : (((Icc a b).erase z₁).erase z₂).erase z₃ = ((Icc a b).erase z₂).erase z₃ := by
        ext x; simp only [mem_erase]
        exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩,
          fun h => ⟨h.1, h.2.1, fun hxz => hz₁ (hxz ▸ h.2.2), h.2.2⟩⟩
      rw [heq]; exact prod_Icc_erase_three_ge_of_two ha hL_eq hL3 hL_le
    · by_cases hz₂ : z₂ ∉ Icc a b
      · have heq : (((Icc a b).erase z₁).erase z₂).erase z₃ = ((Icc a b).erase z₁).erase z₃ := by
          ext x; simp only [mem_erase]
          exact ⟨fun h => ⟨h.1, h.2.2⟩,
            fun h => ⟨h.1, fun hxz => hz₂ (hxz ▸ h.2.2), h.2⟩⟩
        rw [heq]; exact prod_Icc_erase_three_ge_of_two ha hL_eq hL3 hL_le
      · by_cases hz₃ : z₃ ∉ Icc a b
        · have heq : (((Icc a b).erase z₁).erase z₂).erase z₃ = ((Icc a b).erase z₁).erase z₂ := by
            ext x; simp only [mem_erase]
            exact ⟨fun h => h.2,
              fun h => ⟨fun hxz => hz₃ (hxz ▸ h.2.2), h⟩⟩
          rw [heq]; exact prod_Icc_erase_three_ge_of_two ha hL_eq hL3 hL_le
        · by_cases h12 : z₁ = z₂
          · subst h12
            have heq : (((Icc a b).erase z₁).erase z₁).erase z₃ = ((Icc a b).erase z₁).erase z₃ := by
              ext x; simp only [mem_erase]; tauto
            rw [heq]; exact prod_Icc_erase_three_ge_of_two ha hL_eq hL3 hL_le
          · by_cases h13 : z₁ = z₃
            · subst h13
              have heq : (((Icc a b).erase z₁).erase z₂).erase z₁ =
                  ((Icc a b).erase z₁).erase z₂ := by
                ext x; simp only [mem_erase]; tauto
              rw [heq]; exact prod_Icc_erase_three_ge_of_two ha hL_eq hL3 hL_le
            · have h23 : z₂ = z₃ := by tauto
              subst h23
              have heq : (((Icc a b).erase z₁).erase z₂).erase z₂ =
                  ((Icc a b).erase z₁).erase z₂ := by
                ext x; simp only [mem_erase]; tauto
              rw [heq]; exact prod_Icc_erase_three_ge_of_two ha hL_eq hL3 hL_le

private lemma unique_prime_pow_of_four_witnesses {a b z₁ z₂ z₃ : ℕ}
    {x₁ p₁ r₁ x₂ p₂ r₂ x₃ p₃ r₃ x₄ p₄ r₄ : ℕ}
    (hne12 : x₁ ≠ x₂) (hne13 : x₁ ≠ x₃) (hne14 : x₁ ≠ x₄)
    (hne23 : x₂ ≠ x₃) (hne24 : x₂ ≠ x₄) (hne34 : x₃ ≠ x₄)
    (hw1 : x₁ ∈ Icc a b ∧ p₁.Prime ∧ 1 ≤ r₁ ∧ p₁ ^ r₁ ∣ x₁ ∧
      ∀ y ∈ Icc a b, y ≠ x₁ → ¬ p₁ ^ r₁ ∣ y)
    (hw2 : x₂ ∈ Icc a b ∧ p₂.Prime ∧ 1 ≤ r₂ ∧ p₂ ^ r₂ ∣ x₂ ∧
      ∀ y ∈ Icc a b, y ≠ x₂ → ¬ p₂ ^ r₂ ∣ y)
    (hw3 : x₃ ∈ Icc a b ∧ p₃.Prime ∧ 1 ≤ r₃ ∧ p₃ ^ r₃ ∣ x₃ ∧
      ∀ y ∈ Icc a b, y ≠ x₃ → ¬ p₃ ^ r₃ ∣ y)
    (hw4 : x₄ ∈ Icc a b ∧ p₄.Prime ∧ 1 ≤ r₄ ∧ p₄ ^ r₄ ∣ x₄ ∧
      ∀ y ∈ Icc a b, y ≠ x₄ → ¬ p₄ ^ r₄ ∣ y) :
    ∃ x ∈ Icc a b, x ≠ z₁ ∧ x ≠ z₂ ∧ x ≠ z₃ ∧ ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ p ^ r ∣ x ∧
      ∀ y ∈ Icc a b, y ≠ x → ¬ p ^ r ∣ y := by
  by_cases h1 : x₁ ≠ z₁ ∧ x₁ ≠ z₂ ∧ x₁ ≠ z₃
  · exact ⟨x₁, hw1.1, h1.1, h1.2.1, h1.2.2, p₁, r₁,
      hw1.2.1, hw1.2.2.1, hw1.2.2.2.1, hw1.2.2.2.2⟩
  · by_cases h2 : x₂ ≠ z₁ ∧ x₂ ≠ z₂ ∧ x₂ ≠ z₃
    · exact ⟨x₂, hw2.1, h2.1, h2.2.1, h2.2.2, p₂, r₂,
        hw2.2.1, hw2.2.2.1, hw2.2.2.2.1, hw2.2.2.2.2⟩
    · by_cases h3 : x₃ ≠ z₁ ∧ x₃ ≠ z₂ ∧ x₃ ≠ z₃
      · exact ⟨x₃, hw3.1, h3.1, h3.2.1, h3.2.2, p₃, r₃,
          hw3.2.1, hw3.2.2.1, hw3.2.2.2.1, hw3.2.2.2.2⟩
      · refine ⟨x₄, hw4.1, ?_, ?_, ?_, p₄, r₄,
          hw4.2.1, hw4.2.2.1, hw4.2.2.2.1, hw4.2.2.2.2⟩ <;> omega

/-- **Core Three-Hole Combinatorial Theorem**: After deleting ANY three integers `z₁, z₂, z₃`
    (not even required to be consecutive) from an interval `Icc a b` with `1 ≤ a`, `11 ≤ b`,
    and `(b < 2 * a → b - a = 10 ∨ b - a = 12 ∨ 14 ≤ b - a)`, some surviving member
    `x ∈ Icc a b \ {z₁, z₂, z₃}` is the unique multiple in `Icc a b` of a prime power `p ^ r`. -/
theorem exists_unique_prime_pow_of_erase_three {a b z₁ z₂ z₃ : ℕ}
    (ha : 1 ≤ a) (hb11 : 11 ≤ b)
    (hL : b < 2 * a → b - a = 10 ∨ b - a = 12 ∨ 14 ≤ b - a) :
    ∃ x ∈ Icc a b, x ≠ z₁ ∧ x ≠ z₂ ∧ x ≠ z₃ ∧ ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ p ^ r ∣ x ∧
      ∀ y ∈ Icc a b, y ≠ x → ¬ p ^ r ∣ y := by
  by_cases h2ab : 2 * a ≤ b
  · by_cases hb13 : b ≤ 13
    · refine unique_prime_pow_of_four_witnesses
        (x₁ := 7) (p₁ := 7) (r₁ := 1) (x₂ := 8) (p₂ := 2) (r₂ := 3)
        (x₃ := 9) (p₃ := 3) (r₃ := 2) (x₄ := 11) (p₄ := 11) (r₄ := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
      · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, by omega, by norm_num, ?_⟩
        intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
      · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two, by omega, by norm_num, ?_⟩
        intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
      · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_three, by omega, by norm_num, ?_⟩
        intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
      · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, by omega, by norm_num, ?_⟩
        intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
    · by_cases hb15 : b ≤ 15
      · refine unique_prime_pow_of_four_witnesses
          (x₁ := 8) (p₁ := 2) (r₁ := 3) (x₂ := 9) (p₂ := 3) (r₂ := 2)
          (x₃ := 11) (p₃ := 11) (r₃ := 1) (x₄ := 13) (p₄ := 13) (r₄ := 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
        · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two, by omega, by norm_num, ?_⟩
          intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
        · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_three, by omega, by norm_num, ?_⟩
          intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
        · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, by omega, by norm_num, ?_⟩
          intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
        · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, by omega, by norm_num, ?_⟩
          intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
      · by_cases hb16 : b = 16
        · subst hb16
          refine unique_prime_pow_of_four_witnesses
            (x₁ := 9) (p₁ := 3) (r₁ := 2) (x₂ := 11) (p₂ := 11) (r₂ := 1)
            (x₃ := 13) (p₃ := 13) (r₃ := 1) (x₄ := 16) (p₄ := 2) (r₄ := 4)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
          · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_three, by omega, by norm_num, ?_⟩
            intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
          · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, by omega, by norm_num, ?_⟩
            intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
          · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by norm_num, by omega, by norm_num, ?_⟩
            intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
          · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two, by omega, by norm_num, ?_⟩
            intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
        · have hb17 : 17 ≤ b := by omega
          obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hp₁_gt, hp12, hp23, hp₃_le⟩ :=
            exists_three_primes_in_Ioc_half hb17
          set r := Nat.log 2 b
          have hr1 : 1 ≤ r := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
          have h2r_le : 2 ^ r ≤ b := Nat.pow_log_le_self 2 (by omega)
          have hb_lt : b < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) b
          have hp₁_ne_2r : p₁ ≠ 2 ^ r := by
            intro heq
            have hdvd : p₁ ∣ 2 ^ r := ⟨1, by rw [heq]; ring⟩
            have := (Nat.prime_dvd_prime_iff_eq hp₁ Nat.prime_two).mp
              (Nat.Prime.dvd_of_dvd_pow hp₁ hdvd)
            omega
          have hp₂_ne_2r : p₂ ≠ 2 ^ r := by
            intro heq
            have hdvd : p₂ ∣ 2 ^ r := ⟨1, by rw [heq]; ring⟩
            have := (Nat.prime_dvd_prime_iff_eq hp₂ Nat.prime_two).mp
              (Nat.Prime.dvd_of_dvd_pow hp₂ hdvd)
            omega
          have hp₃_ne_2r : p₃ ≠ 2 ^ r := by
            intro heq
            have hdvd : p₃ ∣ 2 ^ r := ⟨1, by rw [heq]; ring⟩
            have := (Nat.prime_dvd_prime_iff_eq hp₃ Nat.prime_two).mp
              (Nat.Prime.dvd_of_dvd_pow hp₃ hdvd)
            omega
          refine unique_prime_pow_of_four_witnesses
            (x₁ := p₁) (p₁ := p₁) (r₁ := 1) (x₂ := p₂) (p₂ := p₂) (r₂ := 1)
            (x₃ := p₃) (p₃ := p₃) (r₃ := 1) (x₄ := 2 ^ r) (p₄ := 2) (r₄ := r)
            (by omega) (by omega) hp₁_ne_2r (by omega) hp₂_ne_2r hp₃_ne_2r ?_ ?_ ?_ ?_
          · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp₁, le_rfl, by simp, ?_⟩
            intro y hy hne hdvd
            have hy' := mem_Icc.mp hy
            simp only [pow_one] at hdvd
            obtain ⟨q, rfl⟩ := hdvd
            rcases q with _ | _ | q
            · omega
            · exact hne (by ring)
            · have : 2 * p₁ ≤ p₁ * (q + 1 + 1) := by nlinarith
              omega
          · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp₂, le_rfl, by simp, ?_⟩
            intro y hy hne hdvd
            have hy' := mem_Icc.mp hy
            simp only [pow_one] at hdvd
            obtain ⟨q, rfl⟩ := hdvd
            rcases q with _ | _ | q
            · omega
            · exact hne (by ring)
            · have : 2 * p₂ ≤ p₂ * (q + 1 + 1) := by nlinarith
              omega
          · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp₃, le_rfl, by simp, ?_⟩
            intro y hy hne hdvd
            have hy' := mem_Icc.mp hy
            simp only [pow_one] at hdvd
            obtain ⟨q, rfl⟩ := hdvd
            rcases q with _ | _ | q
            · omega
            · exact hne (by ring)
            · have : 2 * p₃ ≤ p₃ * (q + 1 + 1) := by nlinarith
              omega
          · refine ⟨mem_Icc.mpr ⟨by rw [pow_succ] at hb_lt; omega, h2r_le⟩,
              Nat.prime_two, hr1, dvd_rfl, ?_⟩
            intro y hy hne ⟨q, hq⟩
            have hy' := mem_Icc.mp hy
            rw [pow_succ] at hb_lt
            rcases q with _ | _ | q
            · omega
            · exact hne (by rw [hq]; ring)
            · have : 2 ^ r * 2 ≤ 2 ^ r * (q + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
              omega
  · have hb_lt_2a : b < 2 * a := by omega
    have hL_cases : b - a = 10 ∨ b - a = 12 ∨ 14 ≤ b - a := hL hb_lt_2a
    set L := b - a
    have hL3 : 3 ≤ L := by omega
    have ha_ge : L + 1 ≤ a := by omega
    by_contra hnone
    push_neg at hnone
    set S := (((Icc a b).erase z₁).erase z₂).erase z₃
    obtain ⟨x₂, hx₂_mem, hx₂_pos_val, hx₂_uniq⟩ := two_adic_unique_max_in_Icc ha (by omega : a < b)
    have hx₂_not_mem : x₂ ∉ S := by
      intro hmem
      have h1 := mem_erase.mp hmem
      have h2 := mem_erase.mp h1.2
      have h3 := mem_erase.mp h2.2
      obtain ⟨y, hy_mem, hy_ne, hy_dvd⟩ :=
        hnone x₂ hx₂_mem h3.1 h2.1 h1.1 2 (x₂.factorization 2) Nat.prime_two hx₂_pos_val
          (Nat.ordProj_dvd x₂ 2)
      exact hx₂_uniq y hy_mem hy_ne hy_dvd
    have hS_sub_x₂ : S ⊆ (Icc a b).erase x₂ := by
      intro x hx
      have h1 := mem_erase.mp hx
      have h2 := mem_erase.mp h1.2
      have h3 := mem_erase.mp h2.2
      exact mem_erase.mpr ⟨fun heq => hx₂_not_mem (heq ▸ hx), h3.2⟩
    set P := ∏ x ∈ S, x
    have hP_pos : 0 < P :=
      Finset.prod_pos fun x hx => by
        have := (mem_Icc.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).2).1; omega
    have hP_lower : L.factorial * Nat.choose (2 * L) L ≤ 2 * L * (2 * L - 1) * P :=
      prod_Icc_erase_three_ge ha rfl hL3 ha_ge
    have h2L_pos : 0 < 2 ^ Nat.log 2 L := pow_pos (by omega) _
    have hL_fact_pos : 0 < L.factorial := Nat.factorial_pos L
    have hL_lcm_pos : 0 < lcmInterval 0 L := lcmInterval_pos 0 L (by omega)
    have hP_dvd : 2 ^ Nat.log 2 L * P ∣ L.factorial * lcmInterval 0 L := by
      refine (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero h2L_pos.ne' hP_pos.ne')
            (Nat.mul_ne_zero hL_fact_pos.ne' hL_lcm_pos.ne')).mp fun p => ?_
      by_cases hp : p.Prime
      · rw [Nat.factorization_mul h2L_pos.ne' hP_pos.ne', Finsupp.add_apply]
        rw [Nat.factorization_mul hL_fact_pos.ne' hL_lcm_pos.ne', Finsupp.add_apply]
        have hP_fac : P.factorization p = ∑ x ∈ S, x.factorization p := by
          have h := Nat.factorization_prod (S := S) (g := id)
            (fun x hx => by
              have := (mem_Icc.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).2).1; change x ≠ 0; omega)
          simpa [P, Finsupp.finsetSum_apply] using congrArg (fun f => f p) h
        rw [hP_fac, factorization_lcmInterval_zero L p (by omega) hp]
        by_cases hp2 : p = 2
        · subst hp2
          have h2_pow : (2 ^ Nat.log 2 L).factorization 2 = Nat.log 2 L := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.Prime.factorization_self Nat.prime_two, mul_one]
          rw [h2_pow]
          have hmax2 : ∀ y ∈ Icc a b, y.factorization 2 ≤ x₂.factorization 2 := by
            intro y hy
            by_contra hgt
            have hdvd_y : 2 ^ (x₂.factorization 2) ∣ y :=
              (Nat.prime_two.pow_dvd_iff_le_factorization
                (by have := (mem_Icc.mp hy).1; omega)).mpr (by omega)
            have hne_yx : y ≠ x₂ := by intro heq; subst heq; omega
            exact hx₂_uniq y hy hne_yx hdvd_y
          have hsum_sub :
              ∑ x ∈ S, x.factorization 2 ≤ ∑ x ∈ (Icc a b).erase x₂, x.factorization 2 :=
            Finset.sum_le_sum_of_subset hS_sub_x₂
          have hsum2 := sum_factorization_erase_max_le_factorial ha (by omega : a ≤ b)
            Nat.prime_two hx₂_mem hmax2
          change ∑ x ∈ (Icc a b).erase x₂, x.factorization 2 ≤ L.factorial.factorization 2 at hsum2
          omega
        · have h2_zero : (2 ^ Nat.log 2 L).factorization p = 0 := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have : (2 : ℕ).factorization p = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
            rw [this, mul_zero]
          rw [h2_zero, zero_add]
          have hne_nonempty : (Icc a b).Nonempty := ⟨a, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          obtain ⟨xp, hxp_mem, hxp_eq⟩ :=
            exists_mem_eq_sup (Icc a b) hne_nonempty (fun x => x.factorization p)
          have hmax_p : ∀ y ∈ Icc a b, y.factorization p ≤ xp.factorization p :=
            fun y hy => by rw [← hxp_eq]; exact le_sup_of_le hy le_rfl
          have hsum_p := sum_factorization_erase_max_le_factorial ha (by omega : a ≤ b)
            hp hxp_mem hmax_p
          change ∑ x ∈ (Icc a b).erase xp, x.factorization p ≤ L.factorial.factorization p at hsum_p
          by_cases hxp_S : xp ∈ S
          · have hxp1 := mem_erase.mp hxp_S
            have hxp2 := mem_erase.mp hxp1.2
            have hxp3 := mem_erase.mp hxp2.2
            have hle_log : xp.factorization p ≤ Nat.log p L := by
              by_cases hxp0 : xp.factorization p = 0
              · rw [hxp0]; exact Nat.zero_le _
              · have h1 : 1 ≤ xp.factorization p := by omega
                obtain ⟨y, hy_mem, hy_ne, hy_dvd⟩ :=
                  hnone xp hxp_mem hxp3.1 hxp2.1 hxp1.1 p (xp.factorization p) hp h1
                    (Nat.ordProj_dvd xp p)
                have hxp_dvd : p ^ (xp.factorization p) ∣ xp := Nat.ordProj_dvd xp p
                have hdiff_le : p ^ (xp.factorization p) ≤ L := by
                  have hxp_m := mem_Icc.mp hxp_mem
                  have hy_m := mem_Icc.mp hy_mem
                  rcases lt_or_gt_of_ne hy_ne with hlt | hlt
                  · have hdvd_sub := Nat_dvd_sub hlt.le hxp_dvd hy_dvd
                    have := Nat.le_of_dvd (by omega) hdvd_sub
                    omega
                  · have hdvd_sub := Nat_dvd_sub hlt.le hy_dvd hxp_dvd
                    have := Nat.le_of_dvd (by omega) hdvd_sub
                    omega
                exact (Nat.le_log_iff_pow_le hp.one_lt (by omega : L ≠ 0)).mpr hdiff_le
            have hsub_sum :
                ∑ x ∈ S, x.factorization p ≤
                  xp.factorization p + ∑ x ∈ (Icc a b).erase xp, x.factorization p := by
              have hsub : S ⊆ insert xp ((Icc a b).erase xp) := by
                intro x hx
                have hx1 := mem_erase.mp hx
                have hx2 := mem_erase.mp hx1.2
                have hx3 := mem_erase.mp hx2.2
                simp only [mem_insert, mem_erase]
                by_cases h : x = xp
                · exact Or.inl h
                · exact Or.inr ⟨h, hx3.2⟩
              have h1 := Finset.sum_le_sum_of_subset (f := fun x => x.factorization p) hsub
              rwa [Finset.sum_insert (by simp)] at h1
            omega
          · have hS_sub_xp : S ⊆ (Icc a b).erase xp := by
              intro x hx
              have hx1 := mem_erase.mp hx
              have hx2 := mem_erase.mp hx1.2
              have hx3 := mem_erase.mp hx2.2
              exact mem_erase.mpr ⟨fun heq => hxp_S (heq ▸ hx), hx3.2⟩
            have hsum_sub :
                ∑ x ∈ S, x.factorization p ≤ ∑ x ∈ (Icc a b).erase xp, x.factorization p :=
              Finset.sum_le_sum_of_subset hS_sub_xp
            omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hP_upper : 2 ^ Nat.log 2 L * P ≤ L.factorial * lcmInterval 0 L :=
      Nat.le_of_dvd (Nat.mul_pos hL_fact_pos hL_lcm_pos) hP_dvd
    have hle_prod :
        L.factorial * (Nat.choose (2 * L) L * 2 ^ Nat.log 2 L) ≤
          L.factorial * (2 * L * (2 * L - 1) * lcmInterval 0 L) := by
      calc L.factorial * (Nat.choose (2 * L) L * 2 ^ Nat.log 2 L)
          = (L.factorial * Nat.choose (2 * L) L) * 2 ^ Nat.log 2 L := by ring
        _ ≤ (2 * L * (2 * L - 1) * P) * 2 ^ Nat.log 2 L := Nat.mul_le_mul_right _ hP_lower
        _ = 2 * L * (2 * L - 1) * (2 ^ Nat.log 2 L * P) := by ring
        _ ≤ 2 * L * (2 * L - 1) * (L.factorial * lcmInterval 0 L) := Nat.mul_le_mul_left _ hP_upper
        _ = L.factorial * (2 * L * (2 * L - 1) * lcmInterval 0 L) := by ring
    have hle_cancel : Nat.choose (2 * L) L * 2 ^ Nat.log 2 L ≤ 2 * L * (2 * L - 1) * lcmInterval 0 L :=
      Nat.le_of_mul_le_mul_left hle_prod hL_fact_pos
    have hlt := three_hole_lcm_lt_choose_mul_pow_log hL_cases
    omega

-- =============================================================================
-- PART D: UNIVERSAL THREE-HOLE COLLISION GAP ELIMINATION (`n + k + 4 ≤ m`)
-- =============================================================================

/-- **Universal Elementary Three-Hole Gap Elimination**:
    For ALL `k ≥ 4`, every disjoint LCM collision `lcmInterval m k = lcmInterval n k`
    with `n + k ≤ m` satisfies `n + k + 4 ≤ m`. -/
theorem collision_gap_ge_add_four_all {m n k : ℕ} (hk : 4 ≤ k) (hm : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) : n + k + 4 ≤ m := by
  have hthree : n + k + 3 ≤ m := collision_gap_ge_add_three_all (by omega) hm heq
  by_contra hlt
  have hm_eq : m = n + k + 3 := by omega
  subst hm_eq
  obtain ⟨x, hx_mem, hx_ne1, hx_ne2, hx_ne3, p, r, hp, hr, hpx, huniq⟩ :=
    exists_unique_prime_pow_of_erase_three
      (a := n + 1) (b := n + k + 3 + k)
      (z₁ := n + k + 1) (z₂ := n + k + 2) (z₃ := n + k + 3)
      (by omega) (by omega) (fun _ => by omega)
  have hx' := mem_Icc.mp hx_mem
  by_cases hxn : x ≤ n + k
  · have hx_ioc : x ∈ Ioc n (n + k) := mem_Ioc.mpr ⟨by omega, hxn⟩
    have hdvd_n : p ^ r ∣ Finset.lcmInterval n k :=
      dvd_trans hpx (Finset.dvd_lcm hx_ioc)
    rw [← heq] at hdvd_n
    obtain ⟨y, hy_ioc, hpy⟩ :=
      exists_mem_Ioc_pow_dvd_of_pow_dvd_lcmInterval (by omega : 0 < k) hp hr hdvd_n
    have hy' := mem_Ioc.mp hy_ioc
    have hy_icc : y ∈ Icc (n + 1) (n + k + 3 + k) := mem_Icc.mpr ⟨by omega, hy'.2⟩
    exact huniq y hy_icc (by omega) hpy
  · have hx_ioc : x ∈ Ioc (n + k + 3) (n + k + 3 + k) :=
      mem_Ioc.mpr ⟨by omega, hx'.2⟩
    have hdvd_m : p ^ r ∣ Finset.lcmInterval (n + k + 3) k :=
      dvd_trans hpx (Finset.dvd_lcm hx_ioc)
    rw [heq] at hdvd_m
    obtain ⟨y, hy_ioc, hpy⟩ :=
      exists_mem_Ioc_pow_dvd_of_pow_dvd_lcmInterval (by omega : 0 < k) hp hr hdvd_m
    have hy' := mem_Ioc.mp hy_ioc
    have hy_icc : y ∈ Icc (n + 1) (n + k + 3 + k) := mem_Icc.mpr ⟨by omega, by omega⟩
    exact huniq y hy_icc (by omega) hpy

end ThreeHoleUniversal

/-!
# Universal Elementary Four-Hole Gap Elimination (`n + k + 5 ≤ m` for ALL `k ≥ 5`)

Universal elementary four-consecutive-hole section (`n + k + 5 ≤ m` for ALL `k ≥ 5`),
patched with all 4 Wave v16 Agent 9 Lean 4.33.1 forensic fixes.
Reuses `lcmInterval_zero_mono`, `lcmInterval_zero_six_mul_le`, `lcmInterval_zero_*_le`,
`lcmInterval_zero_step_dvd`, `lcmInterval_zero_*_dvd`, `exists_three_primes_in_Ioc_half`,
`two_adic_unique_max_in_Icc`, `sum_factorization_erase_max_le_factorial`,
`four_pow_le_two_mul_add_one_mul_choose`, `exists_mem_Ioc_pow_dvd_of_pow_dvd_lcmInterval`,
and `collision_gap_ge_add_four_all`.
-/

section FourHoleUniversal

-- =============================================================================
-- PART A: STEP-UP LCM BOUNDS & EXACT CENTRAL BINOMIAL LADDER
-- =============================================================================

private lemma lcmInterval_zero_25_dvd : lcmInterval 0 25 ∣ 26771144400 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_24_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_31_dvd : lcmInterval 0 31 ∣ 72201776446800 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_30_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_44_dvd : lcmInterval 0 44 ∣ 9419588158802421600 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_42_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_59_dvd : lcmInterval 0 59 ∣ 9690712164777231700912800 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_58_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_72_dvd : lcmInterval 0 72 ∣ 5624043567677125526551547131200 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_70_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_96_dvd :
    lcmInterval 0 96 ∣ 718766754945489455304472257065075294400 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_84_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_102_dvd :
    lcmInterval 0 102 ∣ 7041757898200960193617914702466542659236800 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_96_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma lcmInterval_zero_109_dvd :
    lcmInterval 0 109 ∣ 8459186303771933270031071135011330564571916235200 := by
  refine lcmInterval_zero_step_dvd (by omega) lcmInterval_zero_102_dvd (by norm_num) fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx; interval_cases x <;> norm_num

private lemma choose_two_mul_step {L a b : ℕ} (hL : 1 ≤ L)
    (ha : a ≤ Nat.choose (2 * (L - 1)) (L - 1))
    (hb : L * b ≤ 2 * (2 * L - 1) * a) :
    b ≤ Nat.choose (2 * L) L := by
  have heq : L * Nat.choose (2 * L) L = 2 * (2 * L - 1) * Nat.choose (2 * (L - 1)) (L - 1) := by
    cases L with
    | zero => omega
    | succ m =>
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]
        have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
        rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at h1
        have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        rw [show 2 * m - m = m by omega] at h2
        have hfac_m1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
        have hfac_2m1 : (2 * (m + 1)).factorial =
            ((2 * m + 1) + 1) * ((2 * m + 1) * (2 * m).factorial) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        have hpos : 0 < (m + 1).factorial * (m + 1).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        apply Nat.eq_of_mul_eq_mul_right hpos
        calc (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) * ((m + 1).factorial * (m + 1).factorial)
            = (m + 1) * (Nat.choose (2 * (m + 1)) (m + 1) * (m + 1).factorial * (m + 1).factorial) := by ring
          _ = (m + 1) * (2 * (m + 1)).factorial := by rw [h1]
          _ = (m + 1) * (((2 * m + 1) + 1) * ((2 * m + 1) * (2 * m).factorial)) := by rw [hfac_2m1]
          _ = (m + 1) * (((2 * m + 1) + 1) *
                ((2 * m + 1) * (Nat.choose (2 * m) m * m.factorial * m.factorial))) := by rw [← h2]
          _ = 2 * (2 * (m + 1) - 1) * Nat.choose (2 * m) m *
                (((m + 1) * m.factorial) * ((m + 1) * m.factorial)) := by
                rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring
          _ = 2 * (2 * (m + 1) - 1) * Nat.choose (2 * m) m *
                ((m + 1).factorial * (m + 1).factorial) := by rw [← hfac_m1]
  have hmul : L * b ≤ L * Nat.choose (2 * L) L := by
    rw [heq]
    exact le_trans hb (Nat.mul_le_mul_left _ ha)
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma choose_two_mul_ge_13 : 10400600 ≤ Nat.choose (2 * 13) 13 := by
  have h0 : 1 ≤ Nat.choose (2 * 0) 0 := by simp
  have h1 : 2 ≤ Nat.choose (2 * 1) 1 := choose_two_mul_step (by omega) h0 (by norm_num)
  have h2 : 6 ≤ Nat.choose (2 * 2) 2 := choose_two_mul_step (by omega) h1 (by norm_num)
  have h3 : 20 ≤ Nat.choose (2 * 3) 3 := choose_two_mul_step (by omega) h2 (by norm_num)
  have h4 : 70 ≤ Nat.choose (2 * 4) 4 := choose_two_mul_step (by omega) h3 (by norm_num)
  have h5 : 252 ≤ Nat.choose (2 * 5) 5 := choose_two_mul_step (by omega) h4 (by norm_num)
  have h6 : 924 ≤ Nat.choose (2 * 6) 6 := choose_two_mul_step (by omega) h5 (by norm_num)
  have h7 : 3432 ≤ Nat.choose (2 * 7) 7 := choose_two_mul_step (by omega) h6 (by norm_num)
  have h8 : 12870 ≤ Nat.choose (2 * 8) 8 := choose_two_mul_step (by omega) h7 (by norm_num)
  have h9 : 48620 ≤ Nat.choose (2 * 9) 9 := choose_two_mul_step (by omega) h8 (by norm_num)
  have h10 : 184756 ≤ Nat.choose (2 * 10) 10 := choose_two_mul_step (by omega) h9 (by norm_num)
  have h11 : 705432 ≤ Nat.choose (2 * 11) 11 := choose_two_mul_step (by omega) h10 (by norm_num)
  have h12 : 2704156 ≤ Nat.choose (2 * 12) 12 := choose_two_mul_step (by omega) h11 (by norm_num)
  exact choose_two_mul_step (by omega) h12 (by norm_num)

private lemma choose_two_mul_ge_15 : 155117520 ≤ Nat.choose (2 * 15) 15 := by
  have h14 : 40116600 ≤ Nat.choose (2 * 14) 14 :=
    choose_two_mul_step (by omega) choose_two_mul_ge_13 (by norm_num)
  exact choose_two_mul_step (by omega) h14 (by norm_num)

private lemma choose_two_mul_ge_17 : 2333606220 ≤ Nat.choose (2 * 17) 17 := by
  have h16 : 601080390 ≤ Nat.choose (2 * 16) 16 :=
    choose_two_mul_step (by omega) choose_two_mul_ge_15 (by norm_num)
  exact choose_two_mul_step (by omega) h16 (by norm_num)

private lemma choose_two_mul_ge_19 : 35345263800 ≤ Nat.choose (2 * 19) 19 := by
  have h18 : 9075135300 ≤ Nat.choose (2 * 18) 18 :=
    choose_two_mul_step (by omega) choose_two_mul_ge_17 (by norm_num)
  exact choose_two_mul_step (by omega) h18 (by norm_num)

private lemma choose_two_mul_ge_21 : 538257874440 ≤ Nat.choose (2 * 21) 21 := by
  have h20 : 137846528820 ≤ Nat.choose (2 * 20) 20 :=
    choose_two_mul_step (by omega) choose_two_mul_ge_19 (by norm_num)
  exact choose_two_mul_step (by omega) h20 (by norm_num)

private lemma choose_two_mul_ge_22 : 2104098963720 ≤ Nat.choose (2 * 22) 22 :=
  choose_two_mul_step (by omega) choose_two_mul_ge_21 (by norm_num)

private lemma choose_two_mul_ge_23 : 8233430727600 ≤ Nat.choose (2 * 23) 23 :=
  choose_two_mul_step (by omega) choose_two_mul_ge_22 (by norm_num)

private lemma choose_two_mul_ge_24 : 32247603683100 ≤ Nat.choose (2 * 24) 24 :=
  choose_two_mul_step (by omega) choose_two_mul_ge_23 (by norm_num)

private lemma choose_two_mul_ge_25 : 126410606437752 ≤ Nat.choose (2 * 25) 25 :=
  choose_two_mul_step (by omega) choose_two_mul_ge_24 (by norm_num)

private lemma choose_two_mul_ge_26 : 495918532948104 ≤ Nat.choose (2 * 26) 26 :=
  choose_two_mul_step (by omega) choose_two_mul_ge_25 (by norm_num)

private lemma choose_two_mul_ge_27 : 1946939425648112 ≤ Nat.choose (2 * 27) 27 :=
  choose_two_mul_step (by omega) choose_two_mul_ge_26 (by norm_num)

private lemma choose_two_mul_ge_28 : 7648690600760440 ≤ Nat.choose (2 * 28) 28 :=
  choose_two_mul_step (by omega) choose_two_mul_ge_27 (by norm_num)

private lemma choose_two_mul_ge_29 : 30067266499541040 ≤ Nat.choose (2 * 29) 29 :=
  choose_two_mul_step (by omega) choose_two_mul_ge_28 (by norm_num)

private lemma choose_two_mul_ge_30 : 118264581564861424 ≤ Nat.choose (2 * 30) 30 :=
  choose_two_mul_step (by omega) choose_two_mul_ge_29 (by norm_num)

private lemma choose_two_mul_ge_31 : 465428353255261088 ≤ Nat.choose (2 * 31) 31 :=
  choose_two_mul_step (by omega) choose_two_mul_ge_30 (by norm_num)

private lemma choose_two_mul_ge_32 : 1832624140942590534 ≤ Nat.choose (2 * 32) 32 :=
  choose_two_mul_step (by omega) choose_two_mul_ge_31 (by norm_num)

private lemma choose_two_mul_ge_33 : 7219428434016265740 ≤ Nat.choose (2 * 33) 33 :=
  choose_two_mul_step (by omega) choose_two_mul_ge_32 (by norm_num)

-- =============================================================================
-- PART B: FOUR-HOLE PRODUCT INEQUALITY
-- `2 * L * (2 * L - 1) * (2 * L - 2) * lcm(1..L) < C(2L, L) * 2^(log 2 L + 1)`
-- =============================================================================

private lemma four_hole_lcm_lt_of_choose_bound {L U C k : ℕ}
    (hL : 1 ≤ L) (hlcm : lcmInterval 0 L ≤ U)
    (hlog : 2 ^ k ≤ L) (hch : C ≤ Nat.choose (2 * L) L)
    (hnum : 2 * L * (2 * L - 1) * (2 * L - 2) * U < C * 2 ^ (k + 1)) :
    2 * L * (2 * L - 1) * (2 * L - 2) * lcmInterval 0 L <
      Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1) := by
  have hk_le : k ≤ Nat.log 2 L :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hlog
  have hpow_le : 2 ^ (k + 1) ≤ 2 ^ (Nat.log 2 L + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hlhs : 2 * L * (2 * L - 1) * (2 * L - 2) * lcmInterval 0 L ≤
      2 * L * (2 * L - 1) * (2 * L - 2) * U :=
    Nat.mul_le_mul_left _ hlcm
  have hrhs : C * 2 ^ (k + 1) ≤ Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1) :=
    Nat.mul_le_mul hch hpow_le
  exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hnum hrhs)

private lemma four_hole_lcm_lt_of_four_pow_bound {L : ℕ} (hL : 1 ≤ L)
    (hstrict : 2 * L * (2 * L - 1) * (2 * L - 2) * (2 * L + 1) * lcmInterval 0 L < (L + 1) * 4 ^ L) :
    2 * L * (2 * L - 1) * (2 * L - 2) * lcmInterval 0 L <
      Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1) := by
  have hch := four_pow_le_two_mul_add_one_mul_choose L
  have hlog : L + 1 ≤ 2 ^ (Nat.log 2 L + 1) := by
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) L
    omega
  have hmul :
      (2 * L + 1) * (2 * L * (2 * L - 1) * (2 * L - 2) * lcmInterval 0 L) <
        (2 * L + 1) * (Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1)) := by
    calc (2 * L + 1) * (2 * L * (2 * L - 1) * (2 * L - 2) * lcmInterval 0 L)
        = 2 * L * (2 * L - 1) * (2 * L - 2) * (2 * L + 1) * lcmInterval 0 L := by ring
      _ < (L + 1) * 4 ^ L := hstrict
      _ ≤ 2 ^ (Nat.log 2 L + 1) * ((2 * L + 1) * Nat.choose (2 * L) L) :=
            Nat.mul_le_mul hlog hch
      _ = (2 * L + 1) * (Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma four_hole_lcm_lt_on_Icc {L A B U : ℕ} (hLA : A ≤ L) (hLB : L ≤ B) (hA : 1 ≤ A)
    (hlcm : lcmInterval 0 B ≤ U)
    (hnum : 2 * B * (2 * B - 1) * (2 * B - 2) * (2 * B + 1) * U < (A + 1) * 4 ^ A) :
    2 * L * (2 * L - 1) * (2 * L - 2) * lcmInterval 0 L <
      Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1) := by
  refine four_hole_lcm_lt_of_four_pow_bound (by omega) ?_
  have h1 : lcmInterval 0 L ≤ U := le_trans (lcmInterval_zero_mono (by omega) hLB) hlcm
  have h2a : 2 * L * (2 * L - 1) ≤ 2 * B * (2 * B - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2b : 2 * L * (2 * L - 1) * (2 * L - 2) ≤ 2 * B * (2 * B - 1) * (2 * B - 2) :=
    Nat.mul_le_mul h2a (by omega)
  have h2 : 2 * L * (2 * L - 1) * (2 * L - 2) * (2 * L + 1) ≤
      2 * B * (2 * B - 1) * (2 * B - 2) * (2 * B + 1) :=
    Nat.mul_le_mul h2b (by omega)
  have h3 : (A + 1) * 4 ^ A ≤ (L + 1) * 4 ^ L :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hLA)
  exact lt_of_le_of_lt (Nat.mul_le_mul h2 h1) (lt_of_lt_of_le hnum h3)

private lemma asympt_four_hole_six_mul_bound {m : ℕ} (hm : 28 ≤ m) :
    (6 * m - 1) * (12 * m - 1) * (12 * m + 1) * 1728 ^ m ≤ 4 * 4096 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 27
      · subst hk; norm_num
      · have hk28 : 28 ≤ k := by omega
        have hih := ih hk28
        have hrat : (6 * (k + 1) - 1) * (12 * (k + 1) - 1) * (12 * (k + 1) + 1) * 1728 ≤
            4096 * ((6 * k - 1) * (12 * k - 1) * (12 * k + 1)) := by
          have h1 : 5 * (6 * (k + 1) - 1) ≤ 6 * (6 * k - 1) := by omega
          have h2 : 5 * (12 * (k + 1) - 1) ≤ 6 * (12 * k - 1) := by omega
          have h3 : 5 * (12 * (k + 1) + 1) ≤ 6 * (12 * k + 1) := by omega
          have h12 : (5 * (6 * (k + 1) - 1)) * (5 * (12 * (k + 1) - 1)) ≤
              (6 * (6 * k - 1)) * (6 * (12 * k - 1)) := Nat.mul_le_mul h1 h2
          have h123 :
              (5 * (6 * (k + 1) - 1)) * (5 * (12 * (k + 1) - 1)) * (5 * (12 * (k + 1) + 1)) ≤
                (6 * (6 * k - 1)) * (6 * (12 * k - 1)) * (6 * (12 * k + 1)) :=
            Nat.mul_le_mul h12 h3
          have hmul :
              125 * ((6 * (k + 1) - 1) * (12 * (k + 1) - 1) * (12 * (k + 1) + 1) * 1728) ≤
                125 * (4096 * ((6 * k - 1) * (12 * k - 1) * (12 * k + 1))) := by
            calc 125 * ((6 * (k + 1) - 1) * (12 * (k + 1) - 1) * (12 * (k + 1) + 1) * 1728)
                = ((5 * (6 * (k + 1) - 1)) * (5 * (12 * (k + 1) - 1)) *
                    (5 * (12 * (k + 1) + 1))) * 1728 := by ring
              _ ≤ ((6 * (6 * k - 1)) * (6 * (12 * k - 1)) * (6 * (12 * k + 1))) * 1728 :=
                    Nat.mul_le_mul_right 1728 h123
              _ = (216 * 1728) * ((6 * k - 1) * (12 * k - 1) * (12 * k + 1)) := by ring
              _ ≤ (125 * 4096) * ((6 * k - 1) * (12 * k - 1) * (12 * k + 1)) :=
                    Nat.mul_le_mul_right _ (by norm_num)
              _ = 125 * (4096 * ((6 * k - 1) * (12 * k - 1) * (12 * k + 1))) := by ring
          exact Nat.le_of_mul_le_mul_left hmul (by omega)
        have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [hsub, pow_succ, pow_succ]
        calc (6 * (k + 1) - 1) * (12 * (k + 1) - 1) * (12 * (k + 1) + 1) * (1728 ^ k * 1728)
            = ((6 * (k + 1) - 1) * (12 * (k + 1) - 1) * (12 * (k + 1) + 1) * 1728) * 1728 ^ k := by ring
          _ ≤ (4096 * ((6 * k - 1) * (12 * k - 1) * (12 * k + 1))) * 1728 ^ k :=
                Nat.mul_le_mul_right _ hrat
          _ = ((6 * k - 1) * (12 * k - 1) * (12 * k + 1) * 1728 ^ k) * 4096 := by ring
          _ ≤ (4 * 4096 ^ (k - 1)) * 4096 := Nat.mul_le_mul_right _ hih
          _ = 4 * (4096 ^ (k - 1) * 4096) := by ring

private lemma four_hole_lcm_lt_choose_mul_pow_log {L : ℕ}
    (hL : L = 21 ∨ L = 22 ∨ (24 ≤ L ∧ L ≠ 31)) :
    2 * L * (2 * L - 1) * (2 * L - 2) * lcmInterval 0 L <
      Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1) := by
  have hL_info : 21 ≤ L ∧ L ≠ 23 ∧ L ≠ 31 := by
    rcases hL with rfl | rfl | ⟨h1, h2⟩ <;> omega
  by_cases hbig : 163 ≤ L
  · refine four_hole_lcm_lt_of_four_pow_bound (by omega) ?_
    set m := (L + 5) / 6
    have hm28 : 28 ≤ m := by omega
    have hL_le : L ≤ 6 * m := by omega
    have hL_ge : 6 * m - 5 ≤ L := by omega
    have hlcm1 : lcmInterval 0 L ≤ lcmInterval 0 (6 * m) := lcmInterval_zero_mono (by omega) hL_le
    have hlcm2 : lcmInterval 0 (6 * m) ≤ lcmInterval 0 m * 432 ^ m :=
      lcmInterval_zero_six_mul_le m (by omega)
    have hlcm3 : lcmInterval 0 m ≤ 4 ^ (m - 1) := lcmInterval_zero_le_four_pow_sub_one m (by omega)
    have hlcm_ub : lcmInterval 0 L ≤ 4 ^ (m - 1) * 432 ^ m :=
      le_trans hlcm1 (le_trans hlcm2 (Nat.mul_le_mul_right _ hlcm3))
    have hpow_L : 4 ^ (6 * m - 5) ≤ 4 ^ L := Nat.pow_le_pow_right (by omega) hL_ge
    have h2L2 : 2 * L - 2 = 2 * (L - 1) := by omega
    have hmain :
        (L - 1) * (2 * L - 1) * (2 * L + 1) * (4 * (4 ^ (m - 1) * 432 ^ m)) ≤ 4 ^ (6 * m - 5) := by
      have h1a : (L - 1) * (2 * L - 1) ≤ (6 * m - 1) * (12 * m - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h1 : (L - 1) * (2 * L - 1) * (2 * L + 1) ≤ (6 * m - 1) * (12 * m - 1) * (12 * m + 1) :=
        Nat.mul_le_mul h1a (by omega)
      have h2 : 4 * (4 ^ (m - 1) * 432 ^ m) = 1728 ^ m := by
        have h4m : 4 * 4 ^ (m - 1) = 4 ^ m := by
          calc 4 * 4 ^ (m - 1) = 4 ^ (m - 1) * 4 := mul_comm _ _
            _ = 4 ^ (m - 1 + 1) := (Nat.pow_succ 4 (m - 1)).symm
            _ = 4 ^ m := by congr 1; omega
        calc 4 * (4 ^ (m - 1) * 432 ^ m)
            = (4 * 4 ^ (m - 1)) * 432 ^ m := by ring
          _ = 4 ^ m * 432 ^ m := by rw [h4m]
          _ = (4 * 432) ^ m := (Nat.mul_pow 4 432 m).symm
          _ = 1728 ^ m := by norm_num
      have h3 : 4 * 4096 ^ (m - 1) = 4 ^ (6 * m - 5) := by
        have h4096 : 4096 ^ (m - 1) = 4 ^ (6 * (m - 1)) := by
          rw [show (4096 : ℕ) = 4 ^ 6 by norm_num, ← pow_mul]
        calc 4 * 4096 ^ (m - 1) = 4 * 4 ^ (6 * (m - 1)) := by rw [h4096]
          _ = 4 ^ (6 * (m - 1)) * 4 := mul_comm _ _
          _ = 4 ^ (6 * (m - 1) + 1) := (Nat.pow_succ 4 (6 * (m - 1))).symm
          _ = 4 ^ (6 * m - 5) := by congr 1; omega
      calc (L - 1) * (2 * L - 1) * (2 * L + 1) * (4 * (4 ^ (m - 1) * 432 ^ m))
          = (L - 1) * (2 * L - 1) * (2 * L + 1) * 1728 ^ m := by rw [h2]
        _ ≤ (6 * m - 1) * (12 * m - 1) * (12 * m + 1) * 1728 ^ m := Nat.mul_le_mul_right _ h1
        _ ≤ 4 * 4096 ^ (m - 1) := asympt_four_hole_six_mul_bound hm28
        _ = 4 ^ (6 * m - 5) := h3
    calc 2 * L * (2 * L - 1) * (2 * L - 2) * (2 * L + 1) * lcmInterval 0 L
        ≤ 2 * L * (2 * L - 1) * (2 * L - 2) * (2 * L + 1) * (4 ^ (m - 1) * 432 ^ m) :=
            Nat.mul_le_mul_left _ hlcm_ub
      _ = 2 * L * (2 * L - 1) * (2 * (L - 1)) * (2 * L + 1) * (4 ^ (m - 1) * 432 ^ m) := by
            rw [h2L2]
      _ = L * ((L - 1) * (2 * L - 1) * (2 * L + 1) * (4 * (4 ^ (m - 1) * 432 ^ m))) := by ring
      _ ≤ L * 4 ^ (6 * m - 5) := Nat.mul_le_mul_left _ hmain
      _ ≤ L * 4 ^ L := Nat.mul_le_mul_left _ hpow_L
      _ < (L + 1) * 4 ^ L := by
            have h4pos : 0 < 4 ^ L := pow_pos (by omega) L
            nlinarith
  · have hL162 : L ≤ 162 := by omega
    by_cases h21 : L = 21
    · subst h21
      exact four_hole_lcm_lt_of_choose_bound (U := 232792560) (C := 538257874440) (k := 4)
        (by omega) (le_trans (lcmInterval_zero_mono (by omega) (by omega : 21 ≤ 22))
          lcmInterval_zero_22_le) (by norm_num) choose_two_mul_ge_21 (by norm_num)
    · by_cases h22 : L = 22
      · subst h22
        exact four_hole_lcm_lt_of_choose_bound (U := 232792560) (C := 2104098963720) (k := 4)
          (by omega) lcmInterval_zero_22_le (by norm_num) choose_two_mul_ge_22 (by norm_num)
      · by_cases h24 : L = 24
        · subst h24
          exact four_hole_lcm_lt_of_choose_bound (U := 5354228880) (C := 32247603683100) (k := 4)
            (by omega) (Nat.le_of_dvd (by norm_num) lcmInterval_zero_24_dvd) (by norm_num)
            choose_two_mul_ge_24 (by norm_num)
        · by_cases h25 : L = 25
          · subst h25
            exact four_hole_lcm_lt_of_choose_bound (U := 26771144400) (C := 126410606437752)
              (k := 4) (by omega) (Nat.le_of_dvd (by norm_num) lcmInterval_zero_25_dvd)
              (by norm_num) choose_two_mul_ge_25 (by norm_num)
          · by_cases h26 : L = 26
            · subst h26
              exact four_hole_lcm_lt_of_choose_bound (U := 80313433200) (C := 495918532948104)
                (k := 4) (by omega) (le_trans (lcmInterval_zero_mono (by omega) (by omega : 26 ≤ 28))
                  (Nat.le_of_dvd (by norm_num) lcmInterval_zero_28_dvd)) (by norm_num)
                choose_two_mul_ge_26 (by norm_num)
            · by_cases h27 : L = 27
              · subst h27
                exact four_hole_lcm_lt_of_choose_bound (U := 80313433200) (C := 1946939425648112)
                  (k := 4) (by omega)
                  (le_trans (lcmInterval_zero_mono (by omega) (by omega : 27 ≤ 28))
                    (Nat.le_of_dvd (by norm_num) lcmInterval_zero_28_dvd)) (by norm_num)
                  choose_two_mul_ge_27 (by norm_num)
              · by_cases h28 : L = 28
                · subst h28
                  exact four_hole_lcm_lt_of_choose_bound (U := 80313433200) (C := 7648690600760440)
                    (k := 4) (by omega) (Nat.le_of_dvd (by norm_num) lcmInterval_zero_28_dvd)
                    (by norm_num) choose_two_mul_ge_28 (by norm_num)
                · by_cases h29 : L = 29
                  · subst h29
                    exact four_hole_lcm_lt_of_choose_bound (U := 2329089562800)
                      (C := 30067266499541040) (k := 4) (by omega)
                      (le_trans (lcmInterval_zero_mono (by omega) (by omega : 29 ≤ 30))
                        (Nat.le_of_dvd (by norm_num) lcmInterval_zero_30_dvd)) (by norm_num)
                      choose_two_mul_ge_29 (by norm_num)
                  · by_cases h30 : L = 30
                    · subst h30
                      exact four_hole_lcm_lt_of_choose_bound (U := 2329089562800)
                        (C := 118264581564861424) (k := 4) (by omega)
                        (Nat.le_of_dvd (by norm_num) lcmInterval_zero_30_dvd) (by norm_num)
                        choose_two_mul_ge_30 (by norm_num)
                    · by_cases h32 : L = 32
                      · subst h32
                        exact four_hole_lcm_lt_of_choose_bound (U := 144403552893600)
                          (C := 1832624140942590534) (k := 5) (by omega)
                          (le_trans (lcmInterval_zero_mono (by omega) (by omega : 32 ≤ 36))
                            (Nat.le_of_dvd (by norm_num) lcmInterval_zero_36_dvd)) (by norm_num)
                          choose_two_mul_ge_32 (by norm_num)
                      · by_cases h33 : L = 33
                        · subst h33
                          exact four_hole_lcm_lt_of_choose_bound (U := 144403552893600)
                            (C := 7219428434016265740) (k := 5) (by omega)
                            (le_trans (lcmInterval_zero_mono (by omega) (by omega : 33 ≤ 36))
                              (Nat.le_of_dvd (by norm_num) lcmInterval_zero_36_dvd)) (by norm_num)
                            choose_two_mul_ge_33 (by norm_num)
                        · by_cases h36 : L ≤ 36
                          · exact four_hole_lcm_lt_on_Icc (A := 34) (B := 36) (by omega) h36
                              (by omega) (Nat.le_of_dvd (by norm_num) lcmInterval_zero_36_dvd)
                              (by norm_num)
                          · by_cases h40 : L ≤ 40
                            · exact four_hole_lcm_lt_on_Icc (A := 37) (B := 40) (by omega) h40
                                (by omega) lcmInterval_zero_40_le (by norm_num)
                            · by_cases h42 : L ≤ 42
                              · exact four_hole_lcm_lt_on_Icc (A := 41) (B := 42) (by omega) h42
                                  (by omega) (Nat.le_of_dvd (by norm_num) lcmInterval_zero_42_dvd)
                                  (by norm_num)
                              · by_cases h44 : L ≤ 44
                                · exact four_hole_lcm_lt_on_Icc (A := 43) (B := 44) (by omega) h44
                                    (by omega) (Nat.le_of_dvd (by norm_num) lcmInterval_zero_44_dvd)
                                    (by norm_num)
                                · by_cases h48 : L ≤ 48
                                  · exact four_hole_lcm_lt_on_Icc (A := 45) (B := 48) (by omega) h48
                                      (by omega)
                                      (Nat.le_of_dvd (by norm_num) lcmInterval_zero_48_dvd)
                                      (by norm_num)
                                  · by_cases h52 : L ≤ 52
                                    · exact four_hole_lcm_lt_on_Icc (A := 49) (B := 52) (by omega)
                                        h52 (by omega) lcmInterval_zero_52_le (by norm_num)
                                    · by_cases h58 : L ≤ 58
                                      · exact four_hole_lcm_lt_on_Icc (A := 53) (B := 58) (by omega)
                                          h58 (by omega)
                                          (Nat.le_of_dvd (by norm_num) lcmInterval_zero_58_dvd)
                                          (by norm_num)
                                      · by_cases h59 : L ≤ 59
                                        · exact four_hole_lcm_lt_on_Icc (A := 59) (B := 59)
                                            (by omega) h59 (by omega)
                                            (Nat.le_of_dvd (by norm_num) lcmInterval_zero_59_dvd)
                                            (by norm_num)
                                        · by_cases h70 : L ≤ 70
                                          · exact four_hole_lcm_lt_on_Icc (A := 60) (B := 70)
                                              (by omega) h70 (by omega)
                                              (Nat.le_of_dvd (by norm_num) lcmInterval_zero_70_dvd)
                                              (by norm_num)
                                          · by_cases h72 : L ≤ 72
                                            · exact four_hole_lcm_lt_on_Icc (A := 71) (B := 72)
                                                (by omega) h72 (by omega)
                                                (Nat.le_of_dvd (by norm_num)
                                                  lcmInterval_zero_72_dvd)
                                                (by norm_num)
                                            · by_cases h84 : L ≤ 84
                                              · exact four_hole_lcm_lt_on_Icc (A := 73) (B := 84)
                                                  (by omega) h84 (by omega)
                                                  (Nat.le_of_dvd (by norm_num)
                                                    lcmInterval_zero_84_dvd)
                                                  (by norm_num)
                                              · by_cases h90 : L ≤ 90
                                                · have h90_le :
                                                      lcmInterval 0 90 ≤
                                                        718766754945489455304472257065075294400 :=
                                                    le_trans
                                                      (lcmInterval_zero_mono (by omega)
                                                        (by omega : 90 ≤ 96))
                                                      (Nat.le_of_dvd (by norm_num)
                                                        lcmInterval_zero_96_dvd)
                                                  exact four_hole_lcm_lt_on_Icc (A := 85) (B := 90)
                                                    (by omega) h90 (by omega) h90_le (by norm_num)
                                                · by_cases h96 : L ≤ 96
                                                  · exact four_hole_lcm_lt_on_Icc (A := 91)
                                                      (B := 96) (by omega) h96 (by omega)
                                                      (Nat.le_of_dvd (by norm_num)
                                                        lcmInterval_zero_96_dvd)
                                                      (by norm_num)
                                                  · by_cases h102 : L ≤ 102
                                                    · exact four_hole_lcm_lt_on_Icc (A := 97)
                                                        (B := 102) (by omega) h102 (by omega)
                                                        (Nat.le_of_dvd (by norm_num)
                                                          lcmInterval_zero_102_dvd)
                                                        (by norm_num)
                                                    · by_cases h109 : L ≤ 109
                                                      · exact four_hole_lcm_lt_on_Icc (A := 103)
                                                          (B := 109) (by omega) h109 (by omega)
                                                          (Nat.le_of_dvd (by norm_num)
                                                            lcmInterval_zero_109_dvd)
                                                          (by norm_num)
                                                      · by_cases h114 : L ≤ 114
                                                        · have h114_le :
                                                              lcmInterval 0 114 ≤
                                                                232792560 * 432 ^ 19 :=
                                                            le_trans
                                                              (lcmInterval_zero_six_mul_le 19
                                                                (by omega))
                                                              (Nat.mul_le_mul_right _
                                                                (le_trans
                                                                  (lcmInterval_zero_mono (by omega)
                                                                    (by omega : 19 ≤ 22))
                                                                  lcmInterval_zero_22_le))
                                                          exact four_hole_lcm_lt_on_Icc (A := 110)
                                                            (B := 114) (by omega) h114 (by omega)
                                                            h114_le (by norm_num)
                                                        · by_cases h120 : L ≤ 120
                                                          · have h120_le :
                                                                lcmInterval 0 120 ≤
                                                                  232792560 * 432 ^ 20 :=
                                                              le_trans
                                                                (lcmInterval_zero_six_mul_le 20
                                                                  (by omega))
                                                                (Nat.mul_le_mul_right _
                                                                  (le_trans
                                                                    (lcmInterval_zero_mono
                                                                      (by omega)
                                                                      (by omega : 20 ≤ 22))
                                                                    lcmInterval_zero_22_le))
                                                            exact four_hole_lcm_lt_on_Icc (A := 115)
                                                              (B := 120) (by omega) h120 (by omega)
                                                              h120_le (by norm_num)
                                                          · by_cases h126 : L ≤ 126
                                                            · have h126_le :
                                                                  lcmInterval 0 126 ≤
                                                                    232792560 * 432 ^ 21 :=
                                                                le_trans
                                                                  (lcmInterval_zero_six_mul_le 21
                                                                    (by omega))
                                                                  (Nat.mul_le_mul_right _
                                                                    (le_trans
                                                                      (lcmInterval_zero_mono
                                                                        (by omega)
                                                                        (by omega : 21 ≤ 22))
                                                                      lcmInterval_zero_22_le))
                                                              exact four_hole_lcm_lt_on_Icc
                                                                (A := 121) (B := 126) (by omega)
                                                                h126 (by omega) h126_le
                                                                (by norm_num)
                                                            · by_cases h132 : L ≤ 132
                                                              · have h132_le :
                                                                    lcmInterval 0 132 ≤
                                                                      232792560 * 432 ^ 22 :=
                                                                  le_trans
                                                                    (lcmInterval_zero_six_mul_le 22
                                                                      (by omega))
                                                                    (Nat.mul_le_mul_right _
                                                                      lcmInterval_zero_22_le)
                                                                exact four_hole_lcm_lt_on_Icc
                                                                  (A := 127) (B := 132) (by omega)
                                                                  h132 (by omega) h132_le
                                                                  (by norm_num)
                                                              · by_cases h138 : L ≤ 138
                                                                · have h138_le :
                                                                      lcmInterval 0 138 ≤
                                                                        5354228880 * 432 ^ 23 :=
                                                                    le_trans
                                                                      (lcmInterval_zero_six_mul_le
                                                                        23 (by omega))
                                                                      (Nat.mul_le_mul_right _
                                                                        (le_trans
                                                                          (lcmInterval_zero_mono
                                                                            (by omega)
                                                                            (by omega : 23 ≤ 24))
                                                                          (Nat.le_of_dvd
                                                                            (by norm_num)
                                                                            lcmInterval_zero_24_dvd)))
                                                                  exact four_hole_lcm_lt_on_Icc
                                                                    (A := 133) (B := 138)
                                                                    (by omega) h138 (by omega)
                                                                    h138_le (by norm_num)
                                                                · by_cases h144 : L ≤ 144
                                                                  · have h144_le :
                                                                        lcmInterval 0 144 ≤
                                                                          5354228880 * 432 ^ 24 :=
                                                                      le_trans
                                                                        (lcmInterval_zero_six_mul_le
                                                                          24 (by omega))
                                                                        (Nat.mul_le_mul_right _
                                                                          (Nat.le_of_dvd
                                                                            (by norm_num)
                                                                            lcmInterval_zero_24_dvd))
                                                                    exact four_hole_lcm_lt_on_Icc
                                                                      (A := 139) (B := 144)
                                                                      (by omega) h144 (by omega)
                                                                      h144_le (by norm_num)
                                                                  · by_cases h150 : L ≤ 150
                                                                    · have h150_le :
                                                                          lcmInterval 0 150 ≤
                                                                            80313433200 *
                                                                              432 ^ 25 :=
                                                                        le_trans
                                                                          (lcmInterval_zero_six_mul_le
                                                                            25 (by omega))
                                                                          (Nat.mul_le_mul_right _
                                                                            (le_trans
                                                                              (lcmInterval_zero_mono
                                                                                (by omega)
                                                                                (by omega : 25 ≤ 28))
                                                                              (Nat.le_of_dvd
                                                                                (by norm_num)
                                                                                lcmInterval_zero_28_dvd)))
                                                                      exact four_hole_lcm_lt_on_Icc
                                                                        (A := 145) (B := 150)
                                                                        (by omega) h150 (by omega)
                                                                        h150_le (by norm_num)
                                                                    · by_cases h156 : L ≤ 156
                                                                      · have h156_le :
                                                                            lcmInterval 0 156 ≤
                                                                              80313433200 *
                                                                                432 ^ 26 :=
                                                                          le_trans
                                                                            (lcmInterval_zero_six_mul_le
                                                                              26 (by omega))
                                                                            (Nat.mul_le_mul_right _
                                                                              (le_trans
                                                                                (lcmInterval_zero_mono
                                                                                  (by omega)
                                                                                  (by omega :
                                                                                    26 ≤ 28))
                                                                                (Nat.le_of_dvd
                                                                                  (by norm_num)
                                                                                  lcmInterval_zero_28_dvd)))
                                                                        exact
                                                                          four_hole_lcm_lt_on_Icc
                                                                            (A := 151) (B := 156)
                                                                            (by omega) h156
                                                                            (by omega) h156_le
                                                                            (by norm_num)
                                                                      · have h162_le :
                                                                            lcmInterval 0 162 ≤
                                                                              80313433200 *
                                                                                432 ^ 27 :=
                                                                          le_trans
                                                                            (lcmInterval_zero_six_mul_le
                                                                              27 (by omega))
                                                                            (Nat.mul_le_mul_right _
                                                                              (le_trans
                                                                                (lcmInterval_zero_mono
                                                                                  (by omega)
                                                                                  (by omega :
                                                                                    27 ≤ 28))
                                                                                (Nat.le_of_dvd
                                                                                  (by norm_num)
                                                                                  lcmInterval_zero_28_dvd)))
                                                                        exact
                                                                          four_hole_lcm_lt_on_Icc
                                                                            (A := 157) (B := 162)
                                                                            (by omega) hL162
                                                                            (by omega) h162_le
                                                                            (by norm_num)

-- =============================================================================
-- PART C: FOUR-CONSECUTIVE-HOLE PRODUCT LOWER BOUND & SHIFTED CONTRADICTION
-- =============================================================================

private lemma prod_Icc_self (a : ℕ) : ∏ x ∈ Icc a a, x = a := by
  have hset : Icc a a = {a} := by ext x; simp only [mem_Icc, mem_singleton]; omega
  rw [hset, Finset.prod_singleton]

private lemma prod_Icc_succ_right {a b : ℕ} (h : a ≤ b + 1) :
    ∏ x ∈ Icc a (b + 1), x = (b + 1) * ∏ x ∈ Icc a b, x := by
  have hset : Icc a (b + 1) = insert (b + 1) (Icc a b) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have hnot : b + 1 ∉ Icc a b := by simp only [mem_Icc]; omega
  rw [hset, Finset.prod_insert hnot]

private lemma prod_Icc_eq_mul {a b b' v : ℕ}
    (hv : ∏ x ∈ Icc a b', x = v) (hab : a ≤ b) (hb : b = b' + 1) :
    ∏ x ∈ Icc a b, x = b * v := by
  subst hb
  rw [prod_Icc_succ_right (by omega), hv]

private lemma prod_Icc_shift_mul {A B d : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (∏ x ∈ Icc A (A + d - 1), x) * (∏ x ∈ Icc (A + d) (B + d), x) =
      (∏ x ∈ Icc A B, x) * (∏ x ∈ Icc (B + 1) (B + d), x) := by
  by_cases hd : d = 0
  · subst hd
    have he1 : Icc A (A + 0 - 1) = ∅ := by ext x; simp; omega
    have he2 : Icc (B + 1) (B + 0) = ∅ := by ext x; simp
    rw [he1, he2]
    simp only [Finset.prod_empty, add_zero, one_mul, mul_one]
  · have hsplit1 : Icc A (B + d) = Icc A (A + d - 1) ∪ Icc (A + d) (B + d) := by
      ext x; simp only [mem_Icc, mem_union]; omega
    have hdisj1 : Disjoint (Icc A (A + d - 1)) (Icc (A + d) (B + d)) := by
      refine disjoint_left.mpr ?_
      intro x hx hy; simp only [mem_Icc] at hx hy; omega
    have hsplit2 : Icc A (B + d) = Icc A B ∪ Icc (B + 1) (B + d) := by
      ext x; simp only [mem_Icc, mem_union]; omega
    have hdisj2 : Disjoint (Icc A B) (Icc (B + 1) (B + d)) := by
      refine disjoint_left.mpr ?_
      intro x hx hy; simp only [mem_Icc] at hx hy; omega
    rw [← Finset.prod_union hdisj1, ← hsplit1, hsplit2, Finset.prod_union hdisj2]

private lemma prod_Icc_erase_four_consec_shift_ge {a b z L d : ℕ}
    (ha : 1 ≤ a) (hL_eq : L = b - a) (hL4 : 4 ≤ L) (hL_le : L + 1 + d ≤ a)
    (hz_lo : a ≤ z) (hz_hi : z + 3 ≤ b) :
    (∏ x ∈ Icc (2 * L - 2) (2 * L - 3 + d), x) * (L.factorial * Nat.choose (2 * L) L) ≤
      2 * L * (2 * L - 1) * (2 * L - 2) * (∏ x ∈ Icc (L + 1) (L + d), x) *
        ∏ x ∈ ((((Icc a b).erase z).erase (z + 1)).erase (z + 2)).erase (z + 3), x := by
  have h1 :
      ∏ x ∈ Icc a (b - 4), x ≤
        ∏ x ∈ ((((Icc a b).erase z).erase (z + 1)).erase (z + 2)).erase (z + 3), x := by
    have heq :
        ∏ x ∈ Icc a (b - 4), x =
          ∏ x ∈ ((((Icc a b).erase z).erase (z + 1)).erase (z + 2)).erase (z + 3),
            (if x < z then x else x - 4) := by
      symm
      refine Finset.prod_bij (fun x _ => if x < z then x else x - 4) ?_ ?_ ?_ ?_
      · intro x hx
        have hx1 := mem_erase.mp hx
        have hx2 := mem_erase.mp hx1.2
        have hx3 := mem_erase.mp hx2.2
        have hx4 := mem_erase.mp hx3.2
        have hxm := mem_Icc.mp hx4.2
        split_ifs <;> simp only [mem_Icc] <;> omega
      · intro x₁ hx₁ x₂ hx₂ h
        have hx₁' := mem_erase.mp hx₁
        have hx₁'' := mem_erase.mp hx₁'.2
        have hx₁''' := mem_erase.mp hx₁''.2
        have hx₁'''' := mem_erase.mp hx₁'''.2
        have hx₂' := mem_erase.mp hx₂
        have hx₂'' := mem_erase.mp hx₂'.2
        have hx₂''' := mem_erase.mp hx₂''.2
        have hx₂'''' := mem_erase.mp hx₂'''.2
        split_ifs at h <;> omega
      · intro y hy
        have hym := mem_Icc.mp hy
        by_cases hyz : y < z
        · refine ⟨y, mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega,
            mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega,
              mem_Icc.mpr ⟨hym.1, by omega⟩⟩⟩⟩⟩, if_pos hyz⟩
        · refine ⟨y + 4, mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega,
            mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega,
              mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩⟩⟩, ?_⟩
          rw [if_neg (by omega)]; omega
      · intro _ _; rfl
    rw [heq]
    refine Finset.prod_le_prod' fun x _ => ?_
    split_ifs <;> omega
  have h2 : ∏ x ∈ Icc (L + 1 + d) (2 * L - 3 + d), x ≤ ∏ x ∈ Icc a (b - 4), x := by
    have heq :
        ∏ x ∈ Icc (L + 1 + d) (2 * L - 3 + d), x =
          ∏ x ∈ Icc a (b - 4), (x - (a - (L + 1 + d))) := by
      symm
      refine Finset.prod_bij (fun x _ => x - (a - (L + 1 + d))) ?_ ?_ ?_ ?_
      · intro x hx; have hxm := mem_Icc.mp hx; simp only [mem_Icc]; omega
      · intro x₁ hx₁ x₂ hx₂ h; have h1' := mem_Icc.mp hx₁; have h2' := mem_Icc.mp hx₂; omega
      · intro y hy; have hym := mem_Icc.mp hy
        exact ⟨y + (a - (L + 1 + d)), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [heq]
    refine Finset.prod_le_prod' fun x _ => Nat.sub_le x _
  have hshift := prod_Icc_shift_mul (A := L + 1) (B := 2 * L - 3) (d := d) (by omega) (by omega)
  rw [show L + 1 + d - 1 = L + d by omega, show 2 * L - 3 + 1 = 2 * L - 2 by omega] at hshift
  have h3a : (2 * L - 2) * ∏ x ∈ Icc (L + 1) (2 * L - 3), x = ∏ x ∈ Icc (L + 1) (2 * L - 2), x := by
    rw [show 2 * L - 2 = (2 * L - 3) + 1 by omega, prod_Icc_succ_right (by omega)]
  have h3b : (2 * L - 1) * ∏ x ∈ Icc (L + 1) (2 * L - 2), x = ∏ x ∈ Icc (L + 1) (2 * L - 1), x := by
    rw [show 2 * L - 1 = (2 * L - 2) + 1 by omega, prod_Icc_succ_right (by omega)]
  have h3c : 2 * L * ∏ x ∈ Icc (L + 1) (2 * L - 1), x = ∏ x ∈ Icc (L + 1) (2 * L), x := by
    conv_rhs => rw [show 2 * L = (2 * L - 1) + 1 by omega, prod_Icc_succ_right (by omega)]
    rw [show (2 * L - 1) + 1 = 2 * L by omega]
  have h4 : ∏ x ∈ Icc (L + 1) (2 * L), x = L.factorial * Nat.choose (2 * L) L := by
    have hmul : (∏ x ∈ Ioc 0 L, x) * (∏ x ∈ Icc (L + 1) (2 * L), x) = ∏ x ∈ Ioc 0 (2 * L), x := by
      have hsplit : Ioc 0 (2 * L) = Ioc 0 L ∪ Icc (L + 1) (2 * L) := by
        ext x; simp only [mem_Ioc, mem_union, mem_Icc]; omega
      have hdisj : Disjoint (Ioc 0 L) (Icc (L + 1) (2 * L)) := by
        refine disjoint_left.mpr ?_
        intro x hx hy; simp only [mem_Ioc, mem_Icc] at hx hy; omega
      rw [hsplit, Finset.prod_union hdisj]
    have hIoc_fact : ∀ N, ∏ x ∈ Ioc 0 N, x = N.factorial := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
          have hset : Ioc 0 (k + 1) = insert (k + 1) (Ioc 0 k) := by
            ext x; simp only [mem_Ioc, mem_insert]; omega
          have hnot : k + 1 ∉ Ioc 0 k := by simp [mem_Ioc]
          rw [hset, Finset.prod_insert hnot, ih, Nat.factorial_succ]
    rw [hIoc_fact L, hIoc_fact (2 * L)] at hmul
    have hch := Nat.choose_mul_factorial_mul_factorial (show L ≤ 2 * L by omega)
    rw [show 2 * L - L = L by omega] at hch
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos L)
    rw [hmul, ← hch]
    ring
  calc (∏ x ∈ Icc (2 * L - 2) (2 * L - 3 + d), x) * (L.factorial * Nat.choose (2 * L) L)
      = (∏ x ∈ Icc (2 * L - 2) (2 * L - 3 + d), x) * ∏ x ∈ Icc (L + 1) (2 * L), x := by
          rw [h4]
    _ = (∏ x ∈ Icc (2 * L - 2) (2 * L - 3 + d), x) *
          (2 * L * ((2 * L - 1) * ((2 * L - 2) * ∏ x ∈ Icc (L + 1) (2 * L - 3), x))) := by
          rw [← h3c, ← h3b, ← h3a]
    _ = 2 * L * (2 * L - 1) * (2 * L - 2) *
          ((∏ x ∈ Icc (L + 1) (2 * L - 3), x) * (∏ x ∈ Icc (2 * L - 2) (2 * L - 3 + d), x)) := by
          ring
    _ = 2 * L * (2 * L - 1) * (2 * L - 2) *
          ((∏ x ∈ Icc (L + 1) (L + d), x) * (∏ x ∈ Icc (L + 1 + d) (2 * L - 3 + d), x)) := by
          rw [← hshift]
    _ = 2 * L * (2 * L - 1) * (2 * L - 2) * (∏ x ∈ Icc (L + 1) (L + d), x) *
          ∏ x ∈ Icc (L + 1 + d) (2 * L - 3 + d), x := by ring
    _ ≤ 2 * L * (2 * L - 1) * (2 * L - 2) * (∏ x ∈ Icc (L + 1) (L + d), x) *
          ∏ x ∈ Icc a (b - 4), x := Nat.mul_le_mul_left _ h2
    _ ≤ 2 * L * (2 * L - 1) * (2 * L - 2) * (∏ x ∈ Icc (L + 1) (L + d), x) *
          ∏ x ∈ ((((Icc a b).erase z).erase (z + 1)).erase (z + 2)).erase (z + 3), x :=
          Nat.mul_le_mul_left _ h1

private lemma four_hole_shifted_contradiction {L P p_lo p_hi U C k : ℕ}
    (hP_upper : 2 ^ (Nat.log 2 L + 1) * P ≤ L.factorial * lcmInterval 0 L)
    (hP_shift : p_hi * (L.factorial * Nat.choose (2 * L) L) ≤
      2 * L * (2 * L - 1) * (2 * L - 2) * p_lo * P)
    (hL : 1 ≤ L)
    (hU : lcmInterval 0 L ≤ U)
    (hC : C ≤ Nat.choose (2 * L) L)
    (hlog : 2 ^ k ≤ L)
    (hnum : 2 * L * (2 * L - 1) * (2 * L - 2) * p_lo * U < p_hi * C * 2 ^ (k + 1)) :
    False := by
  have hk_le : k ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hlog
  have hpow_le : 2 ^ (k + 1) ≤ 2 ^ (Nat.log 2 L + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hle_prod :
      L.factorial * (p_hi * Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1)) ≤
        L.factorial * (2 * L * (2 * L - 1) * (2 * L - 2) * p_lo * lcmInterval 0 L) := by
    calc L.factorial * (p_hi * Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1))
        = (p_hi * (L.factorial * Nat.choose (2 * L) L)) * 2 ^ (Nat.log 2 L + 1) := by ring
      _ ≤ (2 * L * (2 * L - 1) * (2 * L - 2) * p_lo * P) * 2 ^ (Nat.log 2 L + 1) :=
            Nat.mul_le_mul_right _ hP_shift
      _ = 2 * L * (2 * L - 1) * (2 * L - 2) * p_lo * (2 ^ (Nat.log 2 L + 1) * P) := by ring
      _ ≤ 2 * L * (2 * L - 1) * (2 * L - 2) * p_lo * (L.factorial * lcmInterval 0 L) :=
            Nat.mul_le_mul_left _ hP_upper
      _ = L.factorial * (2 * L * (2 * L - 1) * (2 * L - 2) * p_lo * lcmInterval 0 L) := by ring
  have hle_cancel :
      p_hi * Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1) ≤
        2 * L * (2 * L - 1) * (2 * L - 2) * p_lo * lcmInterval 0 L :=
    Nat.le_of_mul_le_mul_left hle_prod (Nat.factorial_pos L)
  have h1 : p_hi * C * 2 ^ (k + 1) ≤ p_hi * Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hC) hpow_le
  have h2 : 2 * L * (2 * L - 1) * (2 * L - 2) * p_lo * lcmInterval 0 L ≤
      2 * L * (2 * L - 1) * (2 * L - 2) * p_lo * U :=
    Nat.mul_le_mul_left _ hU
  omega

-- =============================================================================
-- PART D: CORE FOUR-CONSECUTIVE-HOLE COMBINATORIAL THEOREM
-- =============================================================================

private lemma prime_mod_two_eq_one {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : p % 2 = 1 := by
  by_contra h
  have h2dvd : 2 ∣ p := ⟨p / 2, by omega⟩
  have heq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd
  omega

private lemma unique_prime_witness_of_erase_four_consec {a b z p : ℕ}
    (hp : p.Prime) (hap : a ≤ p) (hpb : p ≤ b) (h2p : b < 2 * p)
    (hne0 : p ≠ z) (hne1 : p ≠ z + 1) (hne2 : p ≠ z + 2) (hne3 : p ≠ z + 3)
    (ha : 1 ≤ a := by omega) :
    ∃ x ∈ Icc a b, x ≠ z ∧ x ≠ z + 1 ∧ x ≠ z + 2 ∧ x ≠ z + 3 ∧
      ∃ q r : ℕ, q.Prime ∧ 1 ≤ r ∧ q ^ r ∣ x ∧
        ∀ y ∈ Icc a b, y ≠ x → ¬ q ^ r ∣ y := by
  refine ⟨p, mem_Icc.mpr ⟨hap, hpb⟩, hne0, hne1, hne2, hne3, p, 1, hp, le_rfl, by simp, ?_⟩
  intro y hy hne hdvd
  have hy' := mem_Icc.mp hy
  simp only [pow_one] at hdvd
  obtain ⟨q, rfl⟩ := hdvd
  rcases q with _ | _ | q
  · omega
  · exact hne (by ring)
  · have : 2 * p ≤ p * (q + 1 + 1) := by nlinarith
    omega

/-- **Core Four-Consecutive-Hole Combinatorial Theorem**: After deleting ANY four consecutive
    integers `{z, z + 1, z + 2, z + 3} ⊆ Icc a b` with `1 ≤ a`, `14 ≤ b`, and the explicit
    `(L = b - a, a)` threshold condition for `b < 2 * a`, some surviving member
    `x ∈ Icc a b \ {z, z + 1, z + 2, z + 3}` is the unique multiple in `Icc a b` of a
    prime power `p ^ r`. -/
theorem exists_unique_prime_pow_of_erase_four_consec {a b z : ℕ}
    (ha : 1 ≤ a) (hb14 : 14 ≤ b)
    (hz_lo : a ≤ z) (hz_hi : z + 3 ≤ b)
    (hL : b < 2 * a →
      (b - a = 21 ∨ b - a = 22 ∨ (24 ≤ b - a ∧ b - a ≠ 31)) ∨
      (b - a = 13 ∧ 22 ≤ a) ∨
      (b - a = 15 ∧ 19 ≤ a) ∨
      (b - a = 17 ∧ 22 ≤ a) ∨
      (b - a = 19 ∧ 25 ≤ a) ∨
      (b - a = 23 ∧ 26 ≤ a) ∨
      (b - a = 31 ∧ 33 ≤ a)) :
    ∃ x ∈ Icc a b, x ≠ z ∧ x ≠ z + 1 ∧ x ≠ z + 2 ∧ x ≠ z + 3 ∧
      ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ p ^ r ∣ x ∧
        ∀ y ∈ Icc a b, y ≠ x → ¬ p ^ r ∣ y := by
  by_cases h2ab : 2 * a ≤ b
  · by_cases hb15 : b ≤ 15
    · by_cases h8 : 8 ≠ z ∧ 8 ≠ z + 1 ∧ 8 ≠ z + 2 ∧ 8 ≠ z + 3
      · refine ⟨8, mem_Icc.mpr ⟨by omega, by omega⟩, h8.1, h8.2.1, h8.2.2.1, h8.2.2.2,
          2, 3, Nat.prime_two, by omega, by norm_num, ?_⟩
        intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
      · exact unique_prime_witness_of_erase_four_consec (p := 13) (by norm_num)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hb16 : b = 16
      · subst hb16
        by_cases h9 : 9 ≠ z ∧ 9 ≠ z + 1 ∧ 9 ≠ z + 2 ∧ 9 ≠ z + 3
        · refine ⟨9, mem_Icc.mpr ⟨by omega, by omega⟩, h9.1, h9.2.1, h9.2.2.1, h9.2.2.2,
            3, 2, Nat.prime_three, by omega, by norm_num, ?_⟩
          intro y hy hne ⟨q, hq⟩; have := mem_Icc.mp hy; omega
        · exact unique_prime_witness_of_erase_four_consec (p := 13) (by norm_num)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have hb17 : 17 ≤ b := by omega
        obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hp₁_gt, hp12, hp23, hp₃_le⟩ :=
          exists_three_primes_in_Ioc_half hb17
        have hodd1 : p₁ % 2 = 1 := prime_mod_two_eq_one hp₁ (by omega)
        have hodd2 : p₂ % 2 = 1 := prime_mod_two_eq_one hp₂ (by omega)
        have hodd3 : p₃ % 2 = 1 := prime_mod_two_eq_one hp₃ (by omega)
        by_cases h1 : p₁ ≠ z ∧ p₁ ≠ z + 1 ∧ p₁ ≠ z + 2 ∧ p₁ ≠ z + 3
        · exact unique_prime_witness_of_erase_four_consec hp₁
            (by omega) (by omega) (by omega) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
        · by_cases h2 : p₂ ≠ z ∧ p₂ ≠ z + 1 ∧ p₂ ≠ z + 2 ∧ p₂ ≠ z + 3
          · exact unique_prime_witness_of_erase_four_consec hp₂
              (by omega) (by omega) (by omega) h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
          · exact unique_prime_witness_of_erase_four_consec hp₃
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hb_lt_2a : b < 2 * a := by omega
    have hL_cases := hL hb_lt_2a
    set L := b - a
    have hL13 : 13 ≤ L := by
      rcases hL_cases with (h | h | ⟨h, _⟩) | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        omega
    have ha_ge : L + 1 ≤ a := by omega
    by_contra hnone
    push_neg at hnone
    set S := ((((Icc a b).erase z).erase (z + 1)).erase (z + 2)).erase (z + 3)
    obtain ⟨x₂, hx₂_mem, hx₂_pos_val, hx₂_uniq⟩ := two_adic_unique_max_in_Icc ha (by omega : a < b)
    have hx₂_not_mem : x₂ ∉ S := by
      intro hmem
      have h1 := mem_erase.mp hmem
      have h2 := mem_erase.mp h1.2
      have h3 := mem_erase.mp h2.2
      have h4 := mem_erase.mp h3.2
      obtain ⟨y, hy_mem, hy_ne, hy_dvd⟩ :=
        hnone x₂ hx₂_mem h4.1 h3.1 h2.1 h1.1 2 (x₂.factorization 2) Nat.prime_two hx₂_pos_val
          (Nat.ordProj_dvd x₂ 2)
      exact hx₂_uniq y hy_mem hy_ne hy_dvd
    have hS_sub_x₂ : S ⊆ (Icc a b).erase x₂ := by
      intro x hx
      have h1 := mem_erase.mp hx
      have h2 := mem_erase.mp h1.2
      have h3 := mem_erase.mp h2.2
      have h4 := mem_erase.mp h3.2
      exact mem_erase.mpr ⟨fun heq => hx₂_not_mem (heq ▸ hx), h4.2⟩
    set P := ∏ x ∈ S, x
    have hP_pos : 0 < P :=
      Finset.prod_pos fun x hx => by
        have := (mem_Icc.mp
          (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).2).2).1
        omega
    have h2L_pos : 0 < 2 ^ (Nat.log 2 L + 1) := pow_pos (by omega) _
    have hL_fact_pos : 0 < L.factorial := Nat.factorial_pos L
    have hL_lcm_pos : 0 < lcmInterval 0 L := lcmInterval_pos 0 L (by omega)
    have hP_dvd : 2 ^ (Nat.log 2 L + 1) * P ∣ L.factorial * lcmInterval 0 L := by
      refine (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero h2L_pos.ne' hP_pos.ne')
            (Nat.mul_ne_zero hL_fact_pos.ne' hL_lcm_pos.ne')).mp fun p => ?_
      by_cases hp : p.Prime
      · rw [Nat.factorization_mul h2L_pos.ne' hP_pos.ne', Finsupp.add_apply]
        rw [Nat.factorization_mul hL_fact_pos.ne' hL_lcm_pos.ne', Finsupp.add_apply]
        have hP_fac : P.factorization p = ∑ x ∈ S, x.factorization p := by
          have h := Nat.factorization_prod (S := S) (g := id)
            (fun x hx => by
              have := (mem_Icc.mp
                (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).2).2).1
              change x ≠ 0; omega)
          simpa [P, Finsupp.finsetSum_apply] using congrArg (fun f => f p) h
        rw [hP_fac, factorization_lcmInterval_zero L p (by omega) hp]
        by_cases hp2 : p = 2
        · subst hp2
          have h2_pow : (2 ^ (Nat.log 2 L + 1)).factorization 2 = Nat.log 2 L + 1 := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.Prime.factorization_self Nat.prime_two, mul_one]
          rw [h2_pow]
          have hmax2 : ∀ y ∈ Icc a b, y.factorization 2 ≤ x₂.factorization 2 := by
            intro y hy
            by_contra hgt
            have hdvd_y : 2 ^ (x₂.factorization 2) ∣ y :=
              (Nat.prime_two.pow_dvd_iff_le_factorization
                (by have := (mem_Icc.mp hy).1; omega)).mpr (by omega)
            have hne_yx : y ≠ x₂ := by intro heq; subst heq; omega
            exact hx₂_uniq y hy hne_yx hdvd_y
          have hy₂_ex : ∃ y₂ ∈ (Icc a b).erase x₂, y₂ ∉ S ∧ 1 ≤ y₂.factorization 2 := by
            by_cases hz_even : z % 2 = 0
            · by_cases hxz : x₂ = z
              · refine ⟨z + 2, mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩
                · intro hmem; exact (mem_erase.mp (mem_erase.mp hmem).2).1 rfl
                · exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
                    (by rw [pow_one]; exact ⟨(z + 2) / 2, by omega⟩)
              · refine ⟨z, mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩
                · intro hmem
                  exact (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hmem).2).2).2).1 rfl
                · exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
                    (by rw [pow_one]; exact ⟨z / 2, by omega⟩)
            · by_cases hxz1 : x₂ = z + 1
              · refine ⟨z + 3, mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩
                · intro hmem; exact (mem_erase.mp hmem).1 rfl
                · exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
                    (by rw [pow_one]; exact ⟨(z + 3) / 2, by omega⟩)
              · refine ⟨z + 1, mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩
                · intro hmem
                  exact (mem_erase.mp (mem_erase.mp (mem_erase.mp hmem).2).2).1 rfl
                · exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
                    (by rw [pow_one]; exact ⟨(z + 1) / 2, by omega⟩)
          obtain ⟨y₂, hy₂_mem, hy₂_not_S, hy₂_val⟩ := hy₂_ex
          have hS_sub_y₂ : S ⊆ ((Icc a b).erase x₂).erase y₂ := by
            intro x hx
            exact mem_erase.mpr ⟨fun heq => hy₂_not_S (heq ▸ hx), hS_sub_x₂ hx⟩
          have hsum_sub :
              ∑ x ∈ S, x.factorization 2 + y₂.factorization 2 ≤
                ∑ x ∈ (Icc a b).erase x₂, x.factorization 2 := by
            have hle := Finset.sum_le_sum_of_subset (f := fun x => x.factorization 2) hS_sub_y₂
            have hadd := Finset.add_sum_erase ((Icc a b).erase x₂) (fun x => x.factorization 2) hy₂_mem
            omega
          have hsum2 := sum_factorization_erase_max_le_factorial ha (by omega : a ≤ b)
            Nat.prime_two hx₂_mem hmax2
          change ∑ x ∈ (Icc a b).erase x₂, x.factorization 2 ≤ L.factorial.factorization 2 at hsum2
          omega
        · have h2_zero : (2 ^ (Nat.log 2 L + 1)).factorization p = 0 := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have : (2 : ℕ).factorization p = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
            rw [this, mul_zero]
          rw [h2_zero, zero_add]
          have hne_nonempty : (Icc a b).Nonempty := ⟨a, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          obtain ⟨xp, hxp_mem, hxp_eq⟩ :=
            exists_mem_eq_sup (Icc a b) hne_nonempty (fun x => x.factorization p)
          have hmax_p : ∀ y ∈ Icc a b, y.factorization p ≤ xp.factorization p :=
            fun y hy => by rw [← hxp_eq]; exact le_sup_of_le hy le_rfl
          have hsum_p := sum_factorization_erase_max_le_factorial ha (by omega : a ≤ b)
            hp hxp_mem hmax_p
          change ∑ x ∈ (Icc a b).erase xp, x.factorization p ≤ L.factorial.factorization p at hsum_p
          by_cases hxp_S : xp ∈ S
          · have hxp1 := mem_erase.mp hxp_S
            have hxp2 := mem_erase.mp hxp1.2
            have hxp3 := mem_erase.mp hxp2.2
            have hxp4 := mem_erase.mp hxp3.2
            have hle_log : xp.factorization p ≤ Nat.log p L := by
              by_cases hxp0 : xp.factorization p = 0
              · rw [hxp0]; exact Nat.zero_le _
              · have h1 : 1 ≤ xp.factorization p := by omega
                obtain ⟨y, hy_mem, hy_ne, hy_dvd⟩ :=
                  hnone xp hxp_mem hxp4.1 hxp3.1 hxp2.1 hxp1.1 p (xp.factorization p) hp h1
                    (Nat.ordProj_dvd xp p)
                have hxp_dvd : p ^ (xp.factorization p) ∣ xp := Nat.ordProj_dvd xp p
                have hdiff_le : p ^ (xp.factorization p) ≤ L := by
                  have hxp_m := mem_Icc.mp hxp_mem
                  have hy_m := mem_Icc.mp hy_mem
                  rcases lt_or_gt_of_ne hy_ne with hlt | hlt
                  · have hdvd_sub := Nat_dvd_sub hlt.le hxp_dvd hy_dvd
                    have := Nat.le_of_dvd (by omega) hdvd_sub
                    omega
                  · have hdvd_sub := Nat_dvd_sub hlt.le hy_dvd hxp_dvd
                    have := Nat.le_of_dvd (by omega) hdvd_sub
                    omega
                exact (Nat.le_log_iff_pow_le hp.one_lt (by omega : L ≠ 0)).mpr hdiff_le
            have hsub_sum :
                ∑ x ∈ S, x.factorization p ≤
                  xp.factorization p + ∑ x ∈ (Icc a b).erase xp, x.factorization p := by
              have hsub : S ⊆ insert xp ((Icc a b).erase xp) := by
                intro x hx
                have hx1 := mem_erase.mp hx
                have hx2 := mem_erase.mp hx1.2
                have hx3 := mem_erase.mp hx2.2
                have hx4 := mem_erase.mp hx3.2
                simp only [mem_insert, mem_erase]
                by_cases h : x = xp
                · exact Or.inl h
                · exact Or.inr ⟨h, hx4.2⟩
              have h1 := Finset.sum_le_sum_of_subset (f := fun x => x.factorization p) hsub
              rwa [Finset.sum_insert (by simp)] at h1
            omega
          · have hS_sub_xp : S ⊆ (Icc a b).erase xp := by
              intro x hx
              have hx1 := mem_erase.mp hx
              have hx2 := mem_erase.mp hx1.2
              have hx3 := mem_erase.mp hx2.2
              have hx4 := mem_erase.mp hx3.2
              exact mem_erase.mpr ⟨fun heq => hxp_S (heq ▸ hx), hx4.2⟩
            have hsum_sub :
                ∑ x ∈ S, x.factorization p ≤ ∑ x ∈ (Icc a b).erase xp, x.factorization p :=
              Finset.sum_le_sum_of_subset hS_sub_xp
            omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hP_upper : 2 ^ (Nat.log 2 L + 1) * P ≤ L.factorial * lcmInterval 0 L :=
      Nat.le_of_dvd (Nat.mul_pos hL_fact_pos hL_lcm_pos) hP_dvd
    rcases hL_cases with hmain | ⟨hL13_eq, ha22⟩ | ⟨hL15_eq, ha19⟩ | ⟨hL17_eq, ha22⟩ |
        ⟨hL19_eq, ha25⟩ | ⟨hL23_eq, ha26⟩ | ⟨hL31_eq, ha33⟩
    · have hP_shift := prod_Icc_erase_four_consec_shift_ge (b := b) (L := L) (d := 0) ha rfl (by omega)
        (by omega) hz_lo hz_hi
      have he1 : Icc (2 * L - 2) (2 * L - 3 + 0) = ∅ := by
        ext x; simp; omega
      have he2 : Icc (L + 1) (L + 0) = ∅ := by
        ext x; simp
      rw [he1, he2, Finset.prod_empty, one_mul, mul_one] at hP_shift
      have hle_prod :
          L.factorial * (Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1)) ≤
            L.factorial * (2 * L * (2 * L - 1) * (2 * L - 2) * lcmInterval 0 L) := by
        calc L.factorial * (Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1))
            = (L.factorial * Nat.choose (2 * L) L) * 2 ^ (Nat.log 2 L + 1) := by ring
          _ ≤ (2 * L * (2 * L - 1) * (2 * L - 2) * P) * 2 ^ (Nat.log 2 L + 1) :=
                Nat.mul_le_mul_right _ hP_shift
          _ = 2 * L * (2 * L - 1) * (2 * L - 2) * (2 ^ (Nat.log 2 L + 1) * P) := by ring
          _ ≤ 2 * L * (2 * L - 1) * (2 * L - 2) * (L.factorial * lcmInterval 0 L) :=
                Nat.mul_le_mul_left _ hP_upper
          _ = L.factorial * (2 * L * (2 * L - 1) * (2 * L - 2) * lcmInterval 0 L) := by ring
      have hle_cancel :
          Nat.choose (2 * L) L * 2 ^ (Nat.log 2 L + 1) ≤
            2 * L * (2 * L - 1) * (2 * L - 2) * lcmInterval 0 L :=
        Nat.le_of_mul_le_mul_left hle_prod hL_fact_pos
      have hlt := four_hole_lcm_lt_choose_mul_pow_log hmain
      omega
    · have hP_shift := prod_Icc_erase_four_consec_shift_ge (b := b) (L := L) (d := 8) ha rfl (by omega)
        (by omega) hz_lo hz_hi
      rw [hL13_eq] at hP_shift hP_upper
      have hlo : ∏ x ∈ Icc (13 + 1) (13 + 8), x = 8204716800 := by
        rw [show 13 + 1 = 14 by norm_num, show 13 + 8 = 21 by norm_num]
        have p0 : ∏ x ∈ Icc 14 14, x = 14 := prod_Icc_self 14
        have p1 := prod_Icc_eq_mul p0 (b := 15) (by omega) (by norm_num)
        have p2 := prod_Icc_eq_mul p1 (b := 16) (by omega) (by norm_num)
        have p3 := prod_Icc_eq_mul p2 (b := 17) (by omega) (by norm_num)
        have p4 := prod_Icc_eq_mul p3 (b := 18) (by omega) (by norm_num)
        have p5 := prod_Icc_eq_mul p4 (b := 19) (by omega) (by norm_num)
        have p6 := prod_Icc_eq_mul p5 (b := 20) (by omega) (by norm_num)
        have p7 := prod_Icc_eq_mul p6 (b := 21) (by omega) (by norm_num)
        rw [p7]
      have hhi : ∏ x ∈ Icc (2 * 13 - 2) (2 * 13 - 3 + 8), x = 318073392000 := by
        rw [show 2 * 13 - 2 = 24 by norm_num, show 2 * 13 - 3 + 8 = 31 by norm_num]
        have p0 : ∏ x ∈ Icc 24 24, x = 24 := prod_Icc_self 24
        have p1 := prod_Icc_eq_mul p0 (b := 25) (by omega) (by norm_num)
        have p2 := prod_Icc_eq_mul p1 (b := 26) (by omega) (by norm_num)
        have p3 := prod_Icc_eq_mul p2 (b := 27) (by omega) (by norm_num)
        have p4 := prod_Icc_eq_mul p3 (b := 28) (by omega) (by norm_num)
        have p5 := prod_Icc_eq_mul p4 (b := 29) (by omega) (by norm_num)
        have p6 := prod_Icc_eq_mul p5 (b := 30) (by omega) (by norm_num)
        have p7 := prod_Icc_eq_mul p6 (b := 31) (by omega) (by norm_num)
        rw [p7]
      rw [hlo, hhi] at hP_shift
      exact four_hole_shifted_contradiction (L := 13) (U := 360360) (C := 10400600) (k := 3)
        hP_upper hP_shift (by omega) lcmInterval_zero_13_le choose_two_mul_ge_13
        (by norm_num) (by norm_num)
    · have hP_shift := prod_Icc_erase_four_consec_shift_ge (b := b) (L := L) (d := 3) ha rfl (by omega)
        (by omega) hz_lo hz_hi
      rw [hL15_eq] at hP_shift hP_upper
      have hlo : ∏ x ∈ Icc (15 + 1) (15 + 3), x = 4896 := by
        rw [show 15 + 1 = 16 by norm_num, show 15 + 3 = 18 by norm_num]
        have p0 : ∏ x ∈ Icc 16 16, x = 16 := prod_Icc_self 16
        have p1 := prod_Icc_eq_mul p0 (b := 17) (by omega) (by norm_num)
        have p2 := prod_Icc_eq_mul p1 (b := 18) (by omega) (by norm_num)
        rw [p2]
      have hhi : ∏ x ∈ Icc (2 * 15 - 2) (2 * 15 - 3 + 3), x = 24360 := by
        rw [show 2 * 15 - 2 = 28 by norm_num, show 2 * 15 - 3 + 3 = 30 by norm_num]
        have p0 : ∏ x ∈ Icc 28 28, x = 28 := prod_Icc_self 28
        have p1 := prod_Icc_eq_mul p0 (b := 29) (by omega) (by norm_num)
        have p2 := prod_Icc_eq_mul p1 (b := 30) (by omega) (by norm_num)
        rw [p2]
      rw [hlo, hhi] at hP_shift
      exact four_hole_shifted_contradiction (L := 15) (U := 360360) (C := 155117520) (k := 3)
        hP_upper hP_shift (by omega) lcmInterval_zero_15_le choose_two_mul_ge_15
        (by norm_num) (by norm_num)
    · have hP_shift := prod_Icc_erase_four_consec_shift_ge (b := b) (L := L) (d := 4) ha rfl (by omega)
        (by omega) hz_lo hz_hi
      rw [hL17_eq] at hP_shift hP_upper
      have hlo : ∏ x ∈ Icc (17 + 1) (17 + 4), x = 143640 := by
        rw [show 17 + 1 = 18 by norm_num, show 17 + 4 = 21 by norm_num]
        have p0 : ∏ x ∈ Icc 18 18, x = 18 := prod_Icc_self 18
        have p1 := prod_Icc_eq_mul p0 (b := 19) (by omega) (by norm_num)
        have p2 := prod_Icc_eq_mul p1 (b := 20) (by omega) (by norm_num)
        have p3 := prod_Icc_eq_mul p2 (b := 21) (by omega) (by norm_num)
        rw [p3]
      have hhi : ∏ x ∈ Icc (2 * 17 - 2) (2 * 17 - 3 + 4), x = 1256640 := by
        rw [show 2 * 17 - 2 = 32 by norm_num, show 2 * 17 - 3 + 4 = 35 by norm_num]
        have p0 : ∏ x ∈ Icc 32 32, x = 32 := prod_Icc_self 32
        have p1 := prod_Icc_eq_mul p0 (b := 33) (by omega) (by norm_num)
        have p2 := prod_Icc_eq_mul p1 (b := 34) (by omega) (by norm_num)
        have p3 := prod_Icc_eq_mul p2 (b := 35) (by omega) (by norm_num)
        rw [p3]
      rw [hlo, hhi] at hP_shift
      exact four_hole_shifted_contradiction (L := 17) (U := 12252240) (C := 2333606220) (k := 4)
        hP_upper hP_shift (by omega)
        (le_trans (lcmInterval_zero_mono (by omega) (by omega : 17 ≤ 18)) lcmInterval_zero_18_le)
        choose_two_mul_ge_17 (by norm_num) (by norm_num)
    · have hP_shift := prod_Icc_erase_four_consec_shift_ge (b := b) (L := L) (d := 5) ha rfl (by omega)
        (by omega) hz_lo hz_hi
      rw [hL19_eq] at hP_shift hP_upper
      have hlo : ∏ x ∈ Icc (19 + 1) (19 + 5), x = 5100480 := by
        rw [show 19 + 1 = 20 by norm_num, show 19 + 5 = 24 by norm_num]
        have p0 : ∏ x ∈ Icc 20 20, x = 20 := prod_Icc_self 20
        have p1 := prod_Icc_eq_mul p0 (b := 21) (by omega) (by norm_num)
        have p2 := prod_Icc_eq_mul p1 (b := 22) (by omega) (by norm_num)
        have p3 := prod_Icc_eq_mul p2 (b := 23) (by omega) (by norm_num)
        have p4 := prod_Icc_eq_mul p3 (b := 24) (by omega) (by norm_num)
        rw [p4]
      have hhi : ∏ x ∈ Icc (2 * 19 - 2) (2 * 19 - 3 + 5), x = 78960960 := by
        rw [show 2 * 19 - 2 = 36 by norm_num, show 2 * 19 - 3 + 5 = 40 by norm_num]
        have p0 : ∏ x ∈ Icc 36 36, x = 36 := prod_Icc_self 36
        have p1 := prod_Icc_eq_mul p0 (b := 37) (by omega) (by norm_num)
        have p2 := prod_Icc_eq_mul p1 (b := 38) (by omega) (by norm_num)
        have p3 := prod_Icc_eq_mul p2 (b := 39) (by omega) (by norm_num)
        have p4 := prod_Icc_eq_mul p3 (b := 40) (by omega) (by norm_num)
        rw [p4]
      rw [hlo, hhi] at hP_shift
      exact four_hole_shifted_contradiction (L := 19) (U := 232792560) (C := 35345263800) (k := 4)
        hP_upper hP_shift (by omega)
        (le_trans (lcmInterval_zero_mono (by omega) (by omega : 19 ≤ 22)) lcmInterval_zero_22_le)
        choose_two_mul_ge_19 (by norm_num) (by norm_num)
    · have hP_shift := prod_Icc_erase_four_consec_shift_ge (b := b) (L := L) (d := 2) ha rfl (by omega)
        (by omega) hz_lo hz_hi
      rw [hL23_eq] at hP_shift hP_upper
      have hlo : ∏ x ∈ Icc (23 + 1) (23 + 2), x = 600 := by
        rw [show 23 + 1 = 24 by norm_num, show 23 + 2 = 25 by norm_num]
        have p0 : ∏ x ∈ Icc 24 24, x = 24 := prod_Icc_self 24
        have p1 := prod_Icc_eq_mul p0 (b := 25) (by omega) (by norm_num)
        rw [p1]
      have hhi : ∏ x ∈ Icc (2 * 23 - 2) (2 * 23 - 3 + 2), x = 1980 := by
        rw [show 2 * 23 - 2 = 44 by norm_num, show 2 * 23 - 3 + 2 = 45 by norm_num]
        have p0 : ∏ x ∈ Icc 44 44, x = 44 := prod_Icc_self 44
        have p1 := prod_Icc_eq_mul p0 (b := 45) (by omega) (by norm_num)
        rw [p1]
      rw [hlo, hhi] at hP_shift
      exact four_hole_shifted_contradiction (L := 23) (U := 5354228880) (C := 8233430727600) (k := 4)
        hP_upper hP_shift (by omega)
        (le_trans (lcmInterval_zero_mono (by omega) (by omega : 23 ≤ 24))
          (Nat.le_of_dvd (by norm_num) lcmInterval_zero_24_dvd))
        choose_two_mul_ge_23 (by norm_num) (by norm_num)
    · have hP_shift := prod_Icc_erase_four_consec_shift_ge (b := b) (L := L) (d := 1) ha rfl (by omega)
        (by omega) hz_lo hz_hi
      rw [hL31_eq] at hP_shift hP_upper
      have hlo : ∏ x ∈ Icc (31 + 1) (31 + 1), x = 32 := by
        rw [show 31 + 1 = 32 by norm_num, prod_Icc_self]
      have hhi : ∏ x ∈ Icc (2 * 31 - 2) (2 * 31 - 3 + 1), x = 60 := by
        rw [show 2 * 31 - 2 = 60 by norm_num, show 2 * 31 - 3 + 1 = 60 by norm_num, prod_Icc_self]
      rw [hlo, hhi] at hP_shift
      exact four_hole_shifted_contradiction (L := 31) (U := 72201776446800) (C := 465428353255261088) (k := 4)
        hP_upper hP_shift (by omega)
        (Nat.le_of_dvd (by norm_num) lcmInterval_zero_31_dvd)
        choose_two_mul_ge_31 (by norm_num) (by norm_num)

-- =============================================================================
-- PART E: UNIVERSAL FOUR-HOLE COLLISION GAP ELIMINATION (`n + k + 5 ≤ m`)
-- =============================================================================

/-- **Universal Elementary Four-Hole Gap Elimination**:
    For ALL `k ≥ 5`, every disjoint LCM collision `lcmInterval m k = lcmInterval n k`
    with `n + k ≤ m` satisfies `n + k + 5 ≤ m`. -/
theorem collision_gap_ge_add_five_all {m n k : ℕ} (hk : 5 ≤ k) (hm : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) : n + k + 5 ≤ m := by
  have hfour : n + k + 4 ≤ m := collision_gap_ge_add_four_all (by omega) hm heq
  by_contra hlt
  have hm_eq : m = n + k + 4 := by omega
  subst hm_eq
  have hwitness :
      ∃ x ∈ Icc (n + 1) (n + k + 4 + k),
        x ≠ n + k + 1 ∧ x ≠ n + k + 2 ∧ x ≠ n + k + 3 ∧ x ≠ n + k + 4 ∧
        ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ p ^ r ∣ x ∧
          ∀ y ∈ Icc (n + 1) (n + k + 4 + k), y ≠ x → ¬ p ^ r ∣ y := by
    by_cases h5a : k = 5 ∧ 13 ≤ n ∧ n ≤ 16
    · exact unique_prime_witness_of_erase_four_consec (p := 17) (by norm_num)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases h5b : k = 5 ∧ 17 ≤ n ∧ n ≤ 20
      · exact unique_prime_witness_of_erase_four_consec (p := 31) (by norm_num)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases h6 : k = 6 ∧ 15 ≤ n ∧ n ≤ 17
        · exact unique_prime_witness_of_erase_four_consec (p := 29) (by norm_num)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases h7a : k = 7 ∧ 17 ≤ n ∧ n ≤ 18
          · exact unique_prime_witness_of_erase_four_consec (p := 19) (by norm_num)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases h7b : k = 7 ∧ 19 ≤ n ∧ n ≤ 20
            · exact unique_prime_witness_of_erase_four_consec (p := 37) (by norm_num)
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases h8 : k = 8 ∧ 19 ≤ n ∧ n ≤ 23
              · exact unique_prime_witness_of_erase_four_consec (p := 37) (by norm_num)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              · by_cases h10 : k = 10 ∧ 23 ≤ n ∧ n ≤ 24
                · exact unique_prime_witness_of_erase_four_consec (p := 47) (by norm_num)
                    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                · by_cases h14 : k = 14 ∧ n = 31
                  · exact unique_prime_witness_of_erase_four_consec (p := 61) (by norm_num)
                      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                  · refine exists_unique_prime_pow_of_erase_four_consec
                      (a := n + 1) (b := n + k + 4 + k) (z := n + k + 1)
                      (by omega) (by omega) (by omega) (by omega) ?_
                    intro hlt2a
                    by_cases hk5 : k = 5
                    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
                    · by_cases hk6 : k = 6
                      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
                      · by_cases hk7 : k = 7
                        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
                        · by_cases hk8 : k = 8
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
                          · by_cases hk10 : k = 10
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
                            · by_cases hk14 : k = 14
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
                              · by_cases hk9 : k = 9
                                · exact Or.inl (Or.inl (by omega))
                                · exact Or.inl (Or.inr (Or.inr ⟨by omega, by omega⟩))
  obtain ⟨x, hx_mem, hx_ne1, hx_ne2, hx_ne3, hx_ne4, p, r, hp, hr, hpx, huniq⟩ := hwitness
  have hx' := mem_Icc.mp hx_mem
  by_cases hxn : x ≤ n + k
  · have hx_ioc : x ∈ Ioc n (n + k) := mem_Ioc.mpr ⟨by omega, hxn⟩
    have hdvd_n : p ^ r ∣ Finset.lcmInterval n k :=
      dvd_trans hpx (Finset.dvd_lcm hx_ioc)
    rw [← heq] at hdvd_n
    obtain ⟨y, hy_ioc, hpy⟩ :=
      exists_mem_Ioc_pow_dvd_of_pow_dvd_lcmInterval (by omega : 0 < k) hp hr hdvd_n
    have hy' := mem_Ioc.mp hy_ioc
    have hy_icc : y ∈ Icc (n + 1) (n + k + 4 + k) := mem_Icc.mpr ⟨by omega, hy'.2⟩
    exact huniq y hy_icc (by omega) hpy
  · have hx_ioc : x ∈ Ioc (n + k + 4) (n + k + 4 + k) :=
      mem_Ioc.mpr ⟨by omega, hx'.2⟩
    have hdvd_m : p ^ r ∣ Finset.lcmInterval (n + k + 4) k :=
      dvd_trans hpx (Finset.dvd_lcm hx_ioc)
    rw [heq] at hdvd_m
    obtain ⟨y, hy_ioc, hpy⟩ :=
      exists_mem_Ioc_pow_dvd_of_pow_dvd_lcmInterval (by omega : 0 < k) hp hr hdvd_m
    have hy' := mem_Ioc.mp hy_ioc
    have hy_icc : y ∈ Icc (n + 1) (n + k + 4 + k) := mem_Icc.mpr ⟨by omega, by omega⟩
    exact huniq y hy_icc (by omega) hpy

end FourHoleUniversal

-- =============================================================================
-- PURE-ℕ, ZERO-`def` PROOF OF `2^N * L_N ≤ 7^N` AND `2 * (m + 1) < 7 * (n + k)`
-- =============================================================================

private lemma lcm_dvd_cp_0 : lcmInterval 0 2 ∣ 2 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 2).all (fun j => decide (2 % (j + 1) = 0)) = true := by decide
  have hmod : 2 % ((x - 1) + 1) = 0 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hcert (x - 1) (List.mem_range.mpr (by omega)))
  rw [show x - 1 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_1 : lcmInterval 0 4 ∣ 12 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 4).all (fun j => decide (12 % (j + 1) = 0)) = true := by decide
  have hmod : 12 % ((x - 1) + 1) = 0 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hcert (x - 1) (List.mem_range.mpr (by omega)))
  rw [show x - 1 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_2 : lcmInterval 0 7 ∣ 420 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 7).all (fun j => decide (420 % (j + 1) = 0)) = true := by decide
  have hmod : 420 % ((x - 1) + 1) = 0 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hcert (x - 1) (List.mem_range.mpr (by omega)))
  rw [show x - 1 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_3 : lcmInterval 0 10 ∣ 2520 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 10).all (fun j => decide (2520 % (j + 1) = 0)) = true := by decide
  have hmod : 2520 % ((x - 1) + 1) = 0 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hcert (x - 1) (List.mem_range.mpr (by omega)))
  rw [show x - 1 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_4 : lcmInterval 0 16 ∣ 720720 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 16).all (fun j => decide (720720 % (j + 1) = 0)) = true := by decide
  have hmod : 720720 % ((x - 1) + 1) = 0 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hcert (x - 1) (List.mem_range.mpr (by omega)))
  rw [show x - 1 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_5 : lcmInterval 0 22 ∣ 232792560 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 22).all (fun j => decide (232792560 % (j + 1) = 0)) = true := by decide
  have hmod : 232792560 % ((x - 1) + 1) = 0 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hcert (x - 1) (List.mem_range.mpr (by omega)))
  rw [show x - 1 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_6 : lcmInterval 0 30 ∣ 2329089562800 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 30).all (fun j => decide (2329089562800 % (j + 1) = 0)) = true := by decide
  have hmod : 2329089562800 % ((x - 1) + 1) = 0 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hcert (x - 1) (List.mem_range.mpr (by omega)))
  rw [show x - 1 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_7 : lcmInterval 0 40 ∣ 5342931457063200 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 40).all (fun j => decide (5342931457063200 % (j + 1) = 0)) = true := by decide
  have hmod : 5342931457063200 % ((x - 1) + 1) = 0 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hcert (x - 1) (List.mem_range.mpr (by omega)))
  rw [show x - 1 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_8 : lcmInterval 0 52 ∣ 3099044504245996706400 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 52).all (fun j => decide (3099044504245996706400 % (j + 1) = 0)) = true := by decide
  have hmod : 3099044504245996706400 % ((x - 1) + 1) = 0 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hcert (x - 1) (List.mem_range.mpr (by omega)))
  rw [show x - 1 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_9 : lcmInterval 0 66 ∣ 1182266884102822267511361600 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 66).all (fun j => decide (1182266884102822267511361600 % (j + 1) = 0)) = true := by decide
  have hmod : 1182266884102822267511361600 % ((x - 1) + 1) = 0 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp hcert (x - 1) (List.mem_range.mpr (by omega)))
  rw [show x - 1 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_10 : lcmInterval 0 82 ∣ 97301577764381948734868316916891200 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 6).all (fun a => (List.range 14).all (fun b =>
      if 14 * a + b < 82 then decide (97301577764381948734868316916891200 % (14 * a + b + 1) = 0) else true)) = true := by decide
  have ha := List.all_eq_true.mp hcert ((x - 1) / 14) (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha ((x - 1) % 14) (List.mem_range.mpr (by omega))
  have hlt : 14 * ((x - 1) / 14) + (x - 1) % 14 < 82 := by omega
  simp only [hlt, ↓reduceIte] at hb
  have hmod : 97301577764381948734868316916891200 % (14 * ((x - 1) / 14) + (x - 1) % 14 + 1) = 0 := decide_eq_true_eq.mp hb
  rw [show 14 * ((x - 1) / 14) + (x - 1) % 14 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_11 : lcmInterval 0 106 ∣ 725301063514698899942645214354053893901390400 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 7).all (fun a => (List.range 16).all (fun b =>
      if 16 * a + b < 106 then decide (725301063514698899942645214354053893901390400 % (16 * a + b + 1) = 0) else true)) = true := by decide
  have ha := List.all_eq_true.mp hcert ((x - 1) / 16) (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha ((x - 1) % 16) (List.mem_range.mpr (by omega))
  have hlt : 16 * ((x - 1) / 16) + (x - 1) % 16 < 106 := by omega
  simp only [hlt, ↓reduceIte] at hb
  have hmod : 725301063514698899942645214354053893901390400 % (16 * ((x - 1) / 16) + (x - 1) % 16 + 1) = 0 := decide_eq_true_eq.mp hb
  rw [show 16 * ((x - 1) / 16) + (x - 1) % 16 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_12 : lcmInterval 0 136 ∣ 1749342047920660916901891145781670987072592322134428432000 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 8).all (fun a => (List.range 17).all (fun b =>
      decide (1749342047920660916901891145781670987072592322134428432000 % (17 * a + b + 1) = 0))) = true := by decide
  have ha := List.all_eq_true.mp hcert ((x - 1) / 17) (List.mem_range.mpr (by omega))
  have hmod : 1749342047920660916901891145781670987072592322134428432000 % (17 * ((x - 1) / 17) + (x - 1) % 17 + 1) = 0 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp ha ((x - 1) % 17) (List.mem_range.mpr (by omega)))
  rw [show 17 * ((x - 1) / 17) + (x - 1) % 17 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_13 : lcmInterval 0 172 ∣ 41640927904370300154508936603455936348626591748630593262827592445686864000 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 11).all (fun a => (List.range 16).all (fun b =>
      if 16 * a + b < 172 then decide (41640927904370300154508936603455936348626591748630593262827592445686864000 % (16 * a + b + 1) = 0) else true)) = true := by decide
  have ha := List.all_eq_true.mp hcert ((x - 1) / 16) (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha ((x - 1) % 16) (List.mem_range.mpr (by omega))
  have hlt : 16 * ((x - 1) / 16) + (x - 1) % 16 < 172 := by omega
  simp only [hlt, ↓reduceIte] at hb
  have hmod : 41640927904370300154508936603455936348626591748630593262827592445686864000 % (16 * ((x - 1) / 16) + (x - 1) % 16 + 1) = 0 := decide_eq_true_eq.mp hb
  rw [show 16 * ((x - 1) / 16) + (x - 1) % 16 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_14 : lcmInterval 0 222 ∣ 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 15).all (fun a => (List.range 15).all (fun b =>
      if 15 * a + b < 222 then decide (71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000 % (15 * a + b + 1) = 0) else true)) = true := by decide
  have ha := List.all_eq_true.mp hcert ((x - 1) / 15) (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha ((x - 1) % 15) (List.mem_range.mpr (by omega))
  have hlt : 15 * ((x - 1) / 15) + (x - 1) % 15 < 222 := by omega
  simp only [hlt, ↓reduceIte] at hb
  have hmod : 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000 % (15 * ((x - 1) / 15) + (x - 1) % 15 + 1) = 0 := decide_eq_true_eq.mp hb
  rw [show 15 * ((x - 1) / 15) + (x - 1) % 15 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma lcm_dvd_cp_15 : lcmInterval 0 240 ∣ 45942070740263958472221787130251842836869188553971257018827742120147044948642588526644918430507590896000 := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  have hx' := mem_Ioc.mp hx
  have hcert : (List.range 16).all (fun a => (List.range 15).all (fun b =>
      decide (45942070740263958472221787130251842836869188553971257018827742120147044948642588526644918430507590896000 % (15 * a + b + 1) = 0))) = true := by decide
  have ha := List.all_eq_true.mp hcert ((x - 1) / 15) (List.mem_range.mpr (by omega))
  have hmod : 45942070740263958472221787130251842836869188553971257018827742120147044948642588526644918430507590896000 % (15 * ((x - 1) / 15) + (x - 1) % 15 + 1) = 0 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp ha ((x - 1) % 15) (List.mem_range.mpr (by omega)))
  rw [show 15 * ((x - 1) / 15) + (x - 1) % 15 + 1 = x by omega] at hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma exp_step_seven_half {j : ℕ} (hj : 38 ≤ j) :
    1512 * 13824 ^ j ≤ 16807 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ t _ ih =>
      calc 1512 * 13824 ^ (t + 1) = (1512 * 13824 ^ t) * 13824 := by rw [pow_succ]; ring
        _ ≤ 16807 ^ t * 13824 := Nat.mul_le_mul_right _ ih
        _ ≤ 16807 ^ t * 16807 := Nat.mul_le_mul_left _ (by norm_num)
        _ = 16807 ^ (t + 1) := by rw [pow_succ]

private lemma two_pow_mul_lcmInterval_zero_le_seven_pow :
    ∀ N : ℕ, 2 ^ N * lcmInterval 0 N ≤ 7 ^ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
  by_cases h0 : N = 0
  · subst h0; unfold lcmInterval; simp
  by_cases hc0 : N ≤ 2
  · have hL_le : lcmInterval 0 N ≤ 2 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 2 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_0)
    have hpow : 2 ^ 1 * 2 ≤ 7 ^ 1 := by norm_num
    have hN_eq : N = 1 + (N - 1) := by omega
    have h27 : 2 ^ (N - 1) ≤ 7 ^ (N - 1) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 1) * (2 ^ 1 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 1 * 2 ^ (N - 1) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 1) * (2 ^ 1 * 2) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 1) * 7 ^ 1 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc1 : N ≤ 4
  · have hL_le : lcmInterval 0 N ≤ 12 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 4 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_1)
    have hpow : 2 ^ 3 * 12 ≤ 7 ^ 3 := by norm_num
    have hN_eq : N = 3 + (N - 3) := by omega
    have h27 : 2 ^ (N - 3) ≤ 7 ^ (N - 3) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 3) * (2 ^ 3 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 3 * 2 ^ (N - 3) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 3) * (2 ^ 3 * 12) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 3) * 7 ^ 3 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc2 : N ≤ 7
  · have hL_le : lcmInterval 0 N ≤ 420 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 7 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_2)
    have hpow : 2 ^ 5 * 420 ≤ 7 ^ 5 := by norm_num
    have hN_eq : N = 5 + (N - 5) := by omega
    have h27 : 2 ^ (N - 5) ≤ 7 ^ (N - 5) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 5) * (2 ^ 5 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 5 * 2 ^ (N - 5) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 5) * (2 ^ 5 * 420) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 5) * 7 ^ 5 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc3 : N ≤ 10
  · have hL_le : lcmInterval 0 N ≤ 2520 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 10 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_3)
    have hpow : 2 ^ 8 * 2520 ≤ 7 ^ 8 := by norm_num
    have hN_eq : N = 8 + (N - 8) := by omega
    have h27 : 2 ^ (N - 8) ≤ 7 ^ (N - 8) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 8) * (2 ^ 8 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 8 * 2 ^ (N - 8) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 8) * (2 ^ 8 * 2520) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 8) * 7 ^ 8 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc4 : N ≤ 16
  · have hL_le : lcmInterval 0 N ≤ 720720 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 16 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_4)
    have hpow : 2 ^ 11 * 720720 ≤ 7 ^ 11 := by norm_num
    have hN_eq : N = 11 + (N - 11) := by omega
    have h27 : 2 ^ (N - 11) ≤ 7 ^ (N - 11) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 11) * (2 ^ 11 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 11 * 2 ^ (N - 11) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 11) * (2 ^ 11 * 720720) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 11) * 7 ^ 11 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc5 : N ≤ 22
  · have hL_le : lcmInterval 0 N ≤ 232792560 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 22 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_5)
    have hpow : 2 ^ 17 * 232792560 ≤ 7 ^ 17 := by norm_num
    have hN_eq : N = 17 + (N - 17) := by omega
    have h27 : 2 ^ (N - 17) ≤ 7 ^ (N - 17) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 17) * (2 ^ 17 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 17 * 2 ^ (N - 17) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 17) * (2 ^ 17 * 232792560) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 17) * 7 ^ 17 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc6 : N ≤ 30
  · have hL_le : lcmInterval 0 N ≤ 2329089562800 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 30 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_6)
    have hpow : 2 ^ 23 * 2329089562800 ≤ 7 ^ 23 := by norm_num
    have hN_eq : N = 23 + (N - 23) := by omega
    have h27 : 2 ^ (N - 23) ≤ 7 ^ (N - 23) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 23) * (2 ^ 23 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 23 * 2 ^ (N - 23) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 23) * (2 ^ 23 * 2329089562800) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 23) * 7 ^ 23 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc7 : N ≤ 40
  · have hL_le : lcmInterval 0 N ≤ 5342931457063200 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 40 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_7)
    have hpow : 2 ^ 31 * 5342931457063200 ≤ 7 ^ 31 := by norm_num
    have hN_eq : N = 31 + (N - 31) := by omega
    have h27 : 2 ^ (N - 31) ≤ 7 ^ (N - 31) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 31) * (2 ^ 31 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 31 * 2 ^ (N - 31) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 31) * (2 ^ 31 * 5342931457063200) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 31) * 7 ^ 31 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc8 : N ≤ 52
  · have hL_le : lcmInterval 0 N ≤ 3099044504245996706400 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 52 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_8)
    have hpow : 2 ^ 41 * 3099044504245996706400 ≤ 7 ^ 41 := by norm_num
    have hN_eq : N = 41 + (N - 41) := by omega
    have h27 : 2 ^ (N - 41) ≤ 7 ^ (N - 41) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 41) * (2 ^ 41 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 41 * 2 ^ (N - 41) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 41) * (2 ^ 41 * 3099044504245996706400) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 41) * 7 ^ 41 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc9 : N ≤ 66
  · have hL_le : lcmInterval 0 N ≤ 1182266884102822267511361600 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 66 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_9)
    have hpow : 2 ^ 53 * 1182266884102822267511361600 ≤ 7 ^ 53 := by norm_num
    have hN_eq : N = 53 + (N - 53) := by omega
    have h27 : 2 ^ (N - 53) ≤ 7 ^ (N - 53) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 53) * (2 ^ 53 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 53 * 2 ^ (N - 53) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 53) * (2 ^ 53 * 1182266884102822267511361600) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 53) * 7 ^ 53 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc10 : N ≤ 82
  · have hL_le : lcmInterval 0 N ≤ 97301577764381948734868316916891200 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 82 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_10)
    have hpow : 2 ^ 67 * 97301577764381948734868316916891200 ≤ 7 ^ 67 := by norm_num
    have hN_eq : N = 67 + (N - 67) := by omega
    have h27 : 2 ^ (N - 67) ≤ 7 ^ (N - 67) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 67) * (2 ^ 67 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 67 * 2 ^ (N - 67) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 67) * (2 ^ 67 * 97301577764381948734868316916891200) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 67) * 7 ^ 67 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc11 : N ≤ 106
  · have hL_le : lcmInterval 0 N ≤ 725301063514698899942645214354053893901390400 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 106 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_11)
    have hpow : 2 ^ 83 * 725301063514698899942645214354053893901390400 ≤ 7 ^ 83 := by norm_num
    have hN_eq : N = 83 + (N - 83) := by omega
    have h27 : 2 ^ (N - 83) ≤ 7 ^ (N - 83) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 83) * (2 ^ 83 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 83 * 2 ^ (N - 83) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 83) * (2 ^ 83 * 725301063514698899942645214354053893901390400) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 83) * 7 ^ 83 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc12 : N ≤ 136
  · have hL_le : lcmInterval 0 N ≤ 1749342047920660916901891145781670987072592322134428432000 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 136 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_12)
    have hpow : 2 ^ 107 * 1749342047920660916901891145781670987072592322134428432000 ≤ 7 ^ 107 := by norm_num
    have hN_eq : N = 107 + (N - 107) := by omega
    have h27 : 2 ^ (N - 107) ≤ 7 ^ (N - 107) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 107) * (2 ^ 107 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 107 * 2 ^ (N - 107) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 107) * (2 ^ 107 * 1749342047920660916901891145781670987072592322134428432000) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 107) * 7 ^ 107 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc13 : N ≤ 172
  · have hL_le : lcmInterval 0 N ≤ 41640927904370300154508936603455936348626591748630593262827592445686864000 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 172 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_13)
    have hpow : 2 ^ 137 * 41640927904370300154508936603455936348626591748630593262827592445686864000 ≤ 7 ^ 137 := by norm_num
    have hN_eq : N = 137 + (N - 137) := by omega
    have h27 : 2 ^ (N - 137) ≤ 7 ^ (N - 137) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 137) * (2 ^ 137 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 137 * 2 ^ (N - 137) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 137) * (2 ^ 137 * 41640927904370300154508936603455936348626591748630593262827592445686864000) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 137) * 7 ^ 137 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc14 : N ≤ 222
  · have hL_le : lcmInterval 0 N ≤ 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 222 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_14)
    have hpow : 2 ^ 173 * 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000 ≤ 7 ^ 173 := by norm_num
    have hN_eq : N = 173 + (N - 173) := by omega
    have h27 : 2 ^ (N - 173) ≤ 7 ^ (N - 173) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 173) * (2 ^ 173 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 173 * 2 ^ (N - 173) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 173) * (2 ^ 173 * 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 173) * 7 ^ 173 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  by_cases hc15 : N ≤ 240
  · have hL_le : lcmInterval 0 N ≤ 45942070740263958472221787130251842836869188553971257018827742120147044948642588526644918430507590896000 :=
      le_trans (Nat.le_of_dvd (lcmInterval_pos 0 240 (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩)))
        (Nat.le_of_dvd (by omega) lcm_dvd_cp_15)
    have hpow : 2 ^ 223 * 45942070740263958472221787130251842836869188553971257018827742120147044948642588526644918430507590896000 ≤ 7 ^ 223 := by norm_num
    have hN_eq : N = 223 + (N - 223) := by omega
    have h27 : 2 ^ (N - 223) ≤ 7 ^ (N - 223) := Nat.pow_le_pow_left (by omega) _
    calc 2 ^ N * lcmInterval 0 N
        = 2 ^ (N - 223) * (2 ^ 223 * lcmInterval 0 N) := by
            rw [show 2 ^ N = 2 ^ 223 * 2 ^ (N - 223) by rw [← pow_add, ← hN_eq]]
            ring
      _ ≤ 7 ^ (N - 223) * (2 ^ 223 * 45942070740263958472221787130251842836869188553971257018827742120147044948642588526644918430507590896000) :=
            Nat.mul_le_mul h27 (Nat.mul_le_mul_left _ hL_le)
      _ ≤ 7 ^ (N - 223) * 7 ^ 223 := Nat.mul_le_mul_left _ hpow
      _ = 7 ^ N := by
            conv_rhs => rw [hN_eq, pow_add]
            ring
  · -- `241 ≤ N`: write `j = N / 6 ≥ 40`, `r = N % 6 ≤ 5`, `m = j + 1 < N`
    set j := N / 6
    set r := N % 6
    have hj_ge : 38 ≤ j := by omega
    have hN_eq : N = 6 * j + r := by omega
    have hm_lt : j + 1 < N := by omega
    have hih := ih (j + 1) hm_lt
    have hL_mono : lcmInterval 0 N ≤ lcmInterval 0 (6 * (j + 1)) :=
      Nat.le_of_dvd (lcmInterval_pos 0 (6 * (j + 1)) (by omega))
        (Finset.lcm_dvd fun x hx => Finset.dvd_lcm (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩))
    have hL6m : lcmInterval 0 (6 * (j + 1)) ≤ lcmInterval 0 (j + 1) * 432 ^ (j + 1) :=
      lcmInterval_zero_six_mul_le (j + 1) (by omega)
    have h1512 := exp_step_seven_half hj_ge
    have h3024 : 3024 * 13824 ^ j ≤ 2 * 16807 ^ j := by omega
    have h6j : 2 ^ (6 * j) * (7 ^ (j + 1) * 432 ^ (j + 1)) ≤ 2 ^ (j + 1) * 7 ^ (6 * j) := by
      have h13824 : 2 ^ (5 * j) * 432 ^ j = 13824 ^ j := by
        rw [pow_mul, ← mul_pow]; norm_num
      have h16807 : 16807 ^ j = 7 ^ (5 * j) := by
        rw [pow_mul]; norm_num
      calc 2 ^ (6 * j) * (7 ^ (j + 1) * 432 ^ (j + 1))
          = 2 ^ j * (3024 * (2 ^ (5 * j) * 432 ^ j)) * 7 ^ j := by
              rw [show 6 * j = j + 5 * j by omega, pow_add, pow_succ, pow_succ]; ring
        _ = 2 ^ j * (3024 * 13824 ^ j) * 7 ^ j := by rw [h13824]
        _ ≤ 2 ^ j * (2 * 16807 ^ j) * 7 ^ j :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3024)
        _ = 2 ^ (j + 1) * 7 ^ (6 * j) := by
              rw [h16807, show 6 * j = j + 5 * j by omega, pow_add, pow_succ]; ring
    have h27r : 2 ^ r ≤ 7 ^ r := Nat.pow_le_pow_left (by omega) r
    have hkey : 2 ^ N * (7 ^ (j + 1) * 432 ^ (j + 1)) ≤ 2 ^ (j + 1) * 7 ^ N := by
      calc 2 ^ N * (7 ^ (j + 1) * 432 ^ (j + 1))
          = 2 ^ r * (2 ^ (6 * j) * (7 ^ (j + 1) * 432 ^ (j + 1))) := by
              conv_lhs => rw [hN_eq, pow_add]
              ring
        _ ≤ 7 ^ r * (2 ^ (j + 1) * 7 ^ (6 * j)) := Nat.mul_le_mul h27r h6j
        _ = 2 ^ (j + 1) * 7 ^ N := by
              conv_rhs => rw [hN_eq, pow_add]
              ring
    have hfin : 2 ^ (j + 1) * (2 ^ N * lcmInterval 0 N) ≤ 2 ^ (j + 1) * 7 ^ N := by
      calc 2 ^ (j + 1) * (2 ^ N * lcmInterval 0 N)
          ≤ 2 ^ (j + 1) * (2 ^ N * (lcmInterval 0 (j + 1) * 432 ^ (j + 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_trans hL_mono hL6m))
        _ = 2 ^ N * ((2 ^ (j + 1) * lcmInterval 0 (j + 1)) * 432 ^ (j + 1)) := by ring
        _ ≤ 2 ^ N * (7 ^ (j + 1) * 432 ^ (j + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hih)
        _ ≤ 2 ^ (j + 1) * 7 ^ N := hkey
    exact Nat.le_of_mul_le_mul_left hfin (by positivity)

private lemma lcmInterval_dvd_prod_Ioc (n k : ℕ) :
    lcmInterval n k ∣ (Ioc n (n + k)).prod id := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => Finset.dvd_prod_of_mem id hx

private lemma Ioc_filter_dvd_card_eq_div' (N q : ℕ) :
    #{x ∈ Ioc 0 N | q ∣ x} = N / q := by
  by_cases hq : q = 0
  · subst hq
    have : {x ∈ Ioc 0 N | 0 ∣ x} = ∅ := by
      ext x; simp only [mem_filter, mem_Ioc, zero_dvd_iff, notMem_empty, iff_false]; omega
    rw [this, card_empty, Nat.div_zero]
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hbij : #{x ∈ Ioc 0 N | q ∣ x} = (Icc 1 (N / q)).card := by
      refine Finset.card_bij (fun x _ => x / q) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_Ioc] at hx
        simp only [mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd hx.1.1 hx.2) hqpos, Nat.div_le_div_right hx.1.2⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [mem_filter, mem_Ioc] at hx₁ hx₂
        rw [← Nat.mul_div_cancel' hx₁.2, ← Nat.mul_div_cancel' hx₂.2, heq]
      · intro b hb
        simp only [mem_Icc] at hb
        refine ⟨q * b, ?_, Nat.mul_div_cancel_left b hqpos⟩
        simp only [mem_filter, mem_Ioc]
        exact ⟨⟨mul_pos hqpos (by omega), le_trans (Nat.mul_le_mul_left q hb.2) (Nat.mul_div_le N q)⟩, dvd_mul_right q b⟩
    rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

private lemma card_Ioc_dvd_le_add_one (m n k q : ℕ) (hq : 0 < q) :
    #{x ∈ Ioc m (m + k) | q ∣ x} ≤ #{x ∈ Ioc n (n + k) | q ∣ x} + 1 := by
  have hformula : ∀ s : ℕ, #{x ∈ Ioc s (s + k) | q ∣ x} = (s + k) / q - s / q := by
    intro s
    have hsplit : Ioc 0 (s + k) = Ioc 0 s ∪ Ioc s (s + k) := by
      ext x; simp only [mem_Ioc, mem_union]; omega
    have hdisj : Disjoint (Ioc 0 s) (Ioc s (s + k)) := by
      rw [disjoint_left]; intro x hx hy; simp only [mem_Ioc] at hx hy; omega
    have hcard : #{x ∈ Ioc 0 (s + k) | q ∣ x} =
        #{x ∈ Ioc 0 s | q ∣ x} + #{x ∈ Ioc s (s + k) | q ∣ x} := by
      rw [← card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
      congr 1; ext x; simp only [hsplit, mem_filter, mem_union]; tauto
    rw [Ioc_filter_dvd_card_eq_div', Ioc_filter_dvd_card_eq_div'] at hcard
    omega
  have hbnd : ∀ s : ℕ, k / q ≤ (s + k) / q - s / q ∧ (s + k) / q - s / q ≤ k / q + 1 := by
    intro s
    have hlo : s / q + k / q ≤ (s + k) / q := add_div_ge_div_add s k q hq
    have hhi : (s + k) / q < s / q + k / q + 2 := by
      have hs := Nat.div_add_mod s q
      have hk := Nat.div_add_mod k q
      have hsk := Nat.div_add_mod (s + k) q
      have hsm := Nat.mod_lt s hq
      have hkm := Nat.mod_lt k hq
      have hmul : q * ((s + k) / q) < q * (s / q + k / q + 2) := by
        have : q * (s / q + k / q + 2) = q * (s / q) + q * (k / q) + q + q := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    generalize (s + k) / q = x at hlo hhi ⊢
    generalize s / q = y at hlo hhi ⊢
    generalize k / q = z at hlo hhi ⊢
    omega
  rw [hformula m, hformula n]
  have hm := hbnd m
  have hn := hbnd n
  omega

/-- Pure-`ℕ`, zero-`def` sharp linear ceiling `2 * (m + 1) < 7 * (n + k)` for all `k ≥ 2`. -/
private lemma collision_linear_ceiling_sharp {m n k : ℕ} (hk : 2 ≤ k) (hd : n + k ≤ m)
    (heq : lcmInterval m k = lcmInterval n k) :
    2 * (m + 1) < 7 * (n + k) := by
  have hkpos : 0 < k := by omega
  have hPm_pos : 0 < (Ioc m (m + k)).prod id :=
    Finset.prod_pos fun x hx => mem_lcmInterval_Ioc_pos hx
  have hPn_pos : 0 < (Ioc n (n + k)).prod id :=
    Finset.prod_pos fun x hx => mem_lcmInterval_Ioc_pos hx
  have hL_pos : 0 < lcmInterval n k := lcmInterval_pos n k hkpos
  have hLk_pos : 0 < lcmInterval 0 (k - 1) := lcmInterval_pos 0 (k - 1) (by omega)
  -- Prove `(Ioc m (m + k)).prod id ∣ (Ioc n (n + k)).prod id * lcmInterval 0 (k - 1)`
  have hdvd : (Ioc m (m + k)).prod id ∣ (Ioc n (n + k)).prod id * lcmInterval 0 (k - 1) := by
    refine (Nat.factorization_le_iff_dvd hPm_pos.ne' (mul_ne_zero hPn_pos.ne' hLk_pos.ne')).1 fun p => ?_
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul hPn_pos.ne' hLk_pos.ne', Finsupp.add_apply,
          factorization_lcmInterval_zero (k - 1) p (by omega) hp]
      have hfp : ∀ s : ℕ, ((Ioc s (s + k)).prod id).factorization p =
          ∑ x ∈ Ioc s (s + k), x.factorization p := fun s => by
        have h := Nat.factorization_prod (S := Ioc s (s + k)) (g := id)
          (fun a ha => (mem_lcmInterval_Ioc_pos (n := s) (k := k) ha).ne')
        simpa [Finsupp.finsetSum_apply] using congrArg (fun f => f p) h
      rw [hfp m, hfp n]
      set B := (m + k) + 1
      have hlayer : ∀ s ≤ m, ∑ x ∈ Ioc s (s + k), x.factorization p =
          ∑ r ∈ Ico 1 B, #{x ∈ Ioc s (s + k) | p ^ r ∣ x} := by
        intro s hs
        have h1 : ∀ x ∈ Ioc s (s + k), x.factorization p =
            ∑ r ∈ Ico 1 B, if p ^ r ∣ x then 1 else 0 := by
          intro x hx
          have hxpos : 0 < x := mem_lcmInterval_Ioc_pos hx
          have hxlt : x.factorization p < B := by
            have hpow : p ^ x.factorization p ≤ x := Nat.le_of_dvd hxpos (Nat.ordProj_dvd x p)
            have h2 : x.factorization p < p ^ x.factorization p := Nat.lt_pow_self hp.one_lt
            have hx_le : x ≤ m + k := by have := (mem_Ioc.mp hx).2; omega
            omega
          have hset : {r ∈ Ico 1 B | p ^ r ∣ x} = Icc 1 (x.factorization p) := by
            ext r; simp only [mem_filter, mem_Ico, mem_Icc, hp.pow_dvd_iff_le_factorization hxpos.ne']
            omega
          have hcard : #{r ∈ Ico 1 B | p ^ r ∣ x} = x.factorization p := by
            rw [hset, Nat.card_Icc]; omega
          simpa [sum_boole] using hcard.symm
        calc ∑ x ∈ Ioc s (s + k), x.factorization p
            = ∑ x ∈ Ioc s (s + k), ∑ r ∈ Ico 1 B, if p ^ r ∣ x then 1 else 0 :=
                Finset.sum_congr rfl h1
          _ = ∑ r ∈ Ico 1 B, ∑ x ∈ Ioc s (s + k), if p ^ r ∣ x then 1 else 0 :=
                Finset.sum_comm
          _ = ∑ r ∈ Ico 1 B, #{x ∈ Ioc s (s + k) | p ^ r ∣ x} := by
                refine Finset.sum_congr rfl fun r _ => by simp [sum_boole]
      rw [hlayer m le_rfl, hlayer n (by omega)]
      have hterm : ∀ r ∈ Ico 1 B,
          #{x ∈ Ioc m (m + k) | p ^ r ∣ x} ≤
            #{x ∈ Ioc n (n + k) | p ^ r ∣ x} + if r ≤ Nat.log p (k - 1) then 1 else 0 := by
        intro r hr
        by_cases hle : r ≤ Nat.log p (k - 1)
        · simp only [hle, ↓reduceIte]
          exact card_Ioc_dvd_le_add_one m n k (p ^ r) (pow_pos hp.pos r)
        · simp only [hle, ↓reduceIte, add_zero]
          have hpow_ge : k ≤ p ^ r := by
            have : k - 1 < p ^ r := by
              by_contra hle'
              push_neg at hle'
              exact hle ((Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hle')
            omega
          have hcard_le1 : ∀ s, #{x ∈ Ioc s (s + k) | p ^ r ∣ x} ≤ 1 := by
            intro s
            refine Finset.card_le_one.mpr fun a ha b hb => ?_
            simp only [mem_filter, mem_Ioc] at ha hb
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hd : p ^ r ∣ b - a := Nat_dvd_sub (by omega) hb.2 ha.2
              have := Nat.le_of_dvd (by omega) hd; omega
            · have hd : p ^ r ∣ a - b := Nat_dvd_sub (by omega) ha.2 hb.2
              have := Nat.le_of_dvd (by omega) hd; omega
          by_cases hm0 : #{x ∈ Ioc m (m + k) | p ^ r ∣ x} = 0
          · omega
          · have hm1 : #{x ∈ Ioc m (m + k) | p ^ r ∣ x} ≤ 1 := hcard_le1 m
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #{x ∈ Ioc m (m + k) | p ^ r ∣ x})
            simp only [mem_filter] at hx
            have hdvd_m : p ^ r ∣ lcmInterval m k := dvd_trans hx.2 (Finset.dvd_lcm hx.1)
            rw [heq] at hdvd_m
            have hfac_n : r ≤ (lcmInterval n k).factorization p :=
              (hp.pow_dvd_iff_le_factorization hL_pos.ne').mp hdvd_m
            obtain ⟨y, hy, hysup⟩ := Finset.exists_mem_eq_sup (Ioc n (n + k))
              (Ioc_nonempty_of_pos_length n k hkpos) (fun z => z.factorization p)
            rw [factorization_lcmInterval n k p hkpos, hysup] at hfac_n
            have hy_dvd : p ^ r ∣ y :=
              (hp.pow_dvd_iff_le_factorization (mem_lcmInterval_Ioc_pos hy).ne').mpr hfac_n
            have hn_pos : 0 < #{x ∈ Ioc n (n + k) | p ^ r ∣ x} :=
              Finset.card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hy_dvd⟩⟩
            omega
      have hlog_lt : Nat.log p (k - 1) < B := by
        have h1 : p ^ Nat.log p (k - 1) ≤ k - 1 := Nat.pow_log_le_self p (by omega)
        have h2 : Nat.log p (k - 1) < p ^ Nat.log p (k - 1) := Nat.lt_pow_self hp.one_lt
        omega
      have hcard_log : ∑ r ∈ Ico 1 B, (if r ≤ Nat.log p (k - 1) then 1 else 0) = Nat.log p (k - 1) := by
        have hset : {r ∈ Ico 1 B | r ≤ Nat.log p (k - 1)} = Icc 1 (Nat.log p (k - 1)) := by
          ext r; simp only [mem_filter, mem_Ico, mem_Icc]; omega
        have hcard : #{r ∈ Ico 1 B | r ≤ Nat.log p (k - 1)} = Nat.log p (k - 1) := by
          rw [hset, Nat.card_Icc]; omega
        simpa [sum_boole] using hcard
      calc ∑ r ∈ Ico 1 B, #{x ∈ Ioc m (m + k) | p ^ r ∣ x}
          ≤ ∑ r ∈ Ico 1 B, (#{x ∈ Ioc n (n + k) | p ^ r ∣ x} + if r ≤ Nat.log p (k - 1) then 1 else 0) :=
              Finset.sum_le_sum hterm
        _ = (∑ r ∈ Ico 1 B, #{x ∈ Ioc n (n + k) | p ^ r ∣ x}) + Nat.log p (k - 1) := by
              rw [Finset.sum_add_distrib, hcard_log]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hP_le : (Ioc m (m + k)).prod id ≤ lcmInterval 0 (k - 1) * (Ioc n (n + k)).prod id := by
    rw [mul_comm]
    exact Nat.le_of_dvd (mul_pos hPn_pos hLk_pos) hdvd
  have hlow : (m + 1) ^ k < (Ioc m (m + k)).prod id := by
    have hsplit : Ioc m (m + k) = insert (m + k) (Ioc m (m + k - 1)) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have hnot : m + k ∉ Ioc m (m + k - 1) := by simp only [mem_Ioc]; omega
    have hge_rest : (m + 1) ^ (k - 1) ≤ (Ioc m (m + k - 1)).prod id := by
      calc (m + 1) ^ (k - 1) = (Ioc m (m + k - 1)).prod (fun _ => m + 1) := by
            rw [Finset.prod_const, Nat.card_Ioc]; congr 1; omega
        _ ≤ (Ioc m (m + k - 1)).prod id := Finset.prod_le_prod' fun x hx => by
            have := (mem_Ioc.mp hx).1; change m + 1 ≤ x; omega
    rw [hsplit, Finset.prod_insert hnot, id_eq]
    have hkm : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hkm, pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega : m + 1 < m + k) hge_rest (lt_of_lt_of_le (by positivity) hge_rest)
  have hhigh : (Ioc n (n + k)).prod id ≤ (n + k) ^ k := by
    calc (Ioc n (n + k)).prod id ≤ (Ioc n (n + k)).prod (fun _ => n + k) :=
          Finset.prod_le_prod' fun x hx => (mem_Ioc.mp hx).2
      _ = (n + k) ^ k := by rw [Finset.prod_const, Nat.card_Ioc, add_tsub_cancel_left]
  have hL7 := two_pow_mul_lcmInterval_zero_le_seven_pow (k - 1)
  have hpow_lt : (2 * (m + 1)) ^ k < (7 * (n + k)) ^ k := by
    have hkm : k = (k - 1) + 1 := by omega
    calc (2 * (m + 1)) ^ k
        = 2 * (2 ^ (k - 1) * (m + 1) ^ k) := by rw [mul_pow, show 2 ^ k = 2 ^ (k - 1) * 2 by rw [← pow_succ, ← hkm]]; ring
      _ < 2 * (2 ^ (k - 1) * (Ioc m (m + k)).prod id) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hlow (by positivity)) (by omega)
      _ ≤ 2 * (2 ^ (k - 1) * (lcmInterval 0 (k - 1) * (Ioc n (n + k)).prod id)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP_le)
      _ = 2 * ((2 ^ (k - 1) * lcmInterval 0 (k - 1)) * (Ioc n (n + k)).prod id) := by ring
      _ ≤ 2 * (7 ^ (k - 1) * (n + k) ^ k) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hL7 hhigh)
      _ ≤ 7 * (7 ^ (k - 1) * (n + k) ^ k) := Nat.mul_le_mul_right _ (by omega)
      _ = (7 * (n + k)) ^ k := by rw [mul_pow, show 7 ^ k = 7 ^ (k - 1) * 7 by rw [← pow_succ, ← hkm]]; ring
  by_contra hge
  exact not_le_of_gt hpow_lt (Nat.pow_le_pow_left (by omega) k)

-- =============================================================================
-- PART 1: SELF-CONTAINED PURE-ℕ HELPERS FOR CHEBYSHEV-30
-- =============================================================================

private lemma lcmInterval_zero_pos_w11 (N : ℕ) : 0 < lcmInterval 0 N := by
  by_cases h : N = 0
  · subst h; unfold lcmInterval; simp
  · exact lcmInterval_pos 0 N (by omega)

private lemma lcmInterval_zero_dvd_of_le_w11 {a b : ℕ} (hab : a ≤ b) :
    lcmInterval 0 a ∣ lcmInterval 0 b := by
  unfold lcmInterval
  exact Finset.lcm_dvd fun x hx => Finset.dvd_lcm (by simp only [mem_Ioc] at hx ⊢; omega)

private lemma lcmInterval_zero_le_of_le_w11 {a b : ℕ} (hab : a ≤ b) :
    lcmInterval 0 a ≤ lcmInterval 0 b :=
  Nat.le_of_dvd (lcmInterval_zero_pos_w11 b) (lcmInterval_zero_dvd_of_le_w11 hab)

private lemma sum_tsub_eq_sub_sum_w11 {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, g x ≤ f x) :
    (∑ x ∈ s, f x) - (∑ x ∈ s, g x) = ∑ x ∈ s, (f x - g x) := by
  refine Nat.sub_eq_of_eq_add ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x hx => (Nat.sub_add_cancel (h x hx)).symm

private lemma div_fifteen_eq (k d : ℕ) : 15 * k / d = (30 * k / d) / 2 := by
  rw [show 15 * k = 30 * k / 2 by omega, Nat.div_div_eq_div_mul, mul_comm 2 d,
      ← Nat.div_div_eq_div_mul]

private lemma div_ten_eq (k d : ℕ) : 10 * k / d = (30 * k / d) / 3 := by
  rw [show 10 * k = 30 * k / 3 by omega, Nat.div_div_eq_div_mul, mul_comm 3 d,
      ← Nat.div_div_eq_div_mul]

private lemma div_six_eq (k d : ℕ) : 6 * k / d = (30 * k / d) / 5 := by
  rw [show 6 * k = 30 * k / 5 by omega, Nat.div_div_eq_div_mul, mul_comm 5 d,
      ← Nat.div_div_eq_div_mul]

private lemma div_one_eq (k d : ℕ) : k / d = (30 * k / d) / 30 := by
  conv_lhs => rw [show k = 30 * k / 30 by omega]
  rw [Nat.div_div_eq_div_mul, mul_comm 30 d, ← Nat.div_div_eq_div_mul]

private lemma chebyshev30_ineq (N : ℕ) :
    N / 2 + N / 3 + N / 5 ≤ N + N / 30 ∧
    N + N / 30 - (N / 2 + N / 3 + N / 5) ≤ 1 := by
  have hm_ineq : ∀ m < 30, m / 2 + m / 3 + m / 5 ≤ m ∧ m - (m / 2 + m / 3 + m / 5) ≤ 1 := by
    decide
  have hq := Nat.div_add_mod N 30
  set q := N / 30
  set m := N % 30
  have hm : m < 30 := Nat.mod_lt N (by omega)
  have hN : N = 30 * q + m := hq.symm
  rw [hN]
  have h2 : (30 * q + m) / 2 = 15 * q + m / 2 := by omega
  have h3 : (30 * q + m) / 3 = 10 * q + m / 3 := by omega
  have h5 : (30 * q + m) / 5 = 6 * q + m / 5 := by omega
  rw [h2, h3, h5]
  have hmi := hm_ineq m hm
  omega

private lemma chebyshev30_ge_one_1_5 (N : ℕ) (h1 : 1 ≤ N) (h5 : N ≤ 5) :
    1 ≤ N + N / 30 - (N / 2 + N / 3 + N / 5) := by
  have hdec : ∀ x ≤ 5, 1 ≤ x → 1 ≤ x + x / 30 - (x / 2 + x / 3 + x / 5) := by decide
  exact hdec N h5 h1

private lemma chebyshev30_ge_one_7_9 (N : ℕ) (h7 : 7 ≤ N) (h9 : N ≤ 9) :
    1 ≤ N + N / 30 - (N / 2 + N / 3 + N / 5) := by
  have hdec : ∀ x ≤ 9, 7 ≤ x → 1 ≤ x + x / 30 - (x / 2 + x / 3 + x / 5) := by decide
  exact hdec N h9 h7

private lemma factorization_mul3_w11 {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (p : ℕ) :
    (a * b * c).factorization p =
      a.factorization p + b.factorization p + c.factorization p := by
  rw [Nat.factorization_mul (mul_ne_zero ha hb) hc, Nat.factorization_mul ha hb,
      Finsupp.add_apply, Finsupp.add_apply]

-- =============================================================================
-- PART 2: CHEBYSHEV-30 INTEGER `((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial))`, LEGENDRE VALUATION, AND DIVISIBILITY
-- =============================================================================

/-- Exact Chebyshev-30 exponential base `(2 ^ 14 * 3 ^ 9 * 5 ^ 5) = 2^14 * 3^9 * 5^5 = 1007769600000`. -/
-- Inlined Chebyshev-30 constants (zero extra `def`s for Left-to-Solve lint compliance)

lemma T30_zero : ((30 * 0).factorial * (0).factorial / ((15 * 0).factorial * (10 * 0).factorial * (6 * 0).factorial)) = 1 := by decide

lemma T30_one : ((30 * 1).factorial * (1).factorial / ((15 * 1).factorial * (10 * 1).factorial * (6 * 1).factorial)) = 77636318760 := by decide

/-- Integrality of `((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial))`: `(15k)! * (10k)! * (6k)! ∣ (30k)! * k!`. -/
lemma T30_dvd (k : ℕ) :
    (15 * k).factorial * (10 * k).factorial * (6 * k).factorial ∣
      (30 * k).factorial * k.factorial := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  have hden0 : (15 * k).factorial * (10 * k).factorial * (6 * k).factorial ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)
  have hnum0 : (30 * k).factorial * k.factorial ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  refine (Nat.factorization_le_iff_dvd hden0 hnum0).1 fun p => ?_
  by_cases hp : p.Prime
  · rw [factorization_mul3_w11 (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
          (Nat.factorial_ne_zero _) p,
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Finsupp.add_apply]
    set K := Nat.log p (30 * k) + 1
    have hK : ∀ M ≤ 30 * k, Nat.log p M < K := fun M hM =>
      Nat.lt_succ_of_le (Nat.log_mono_right hM)
    have hLeg : ∀ M ≤ 30 * k, M.factorial.factorization p = ∑ r ∈ Ico 1 K, M / p ^ r :=
      fun M hM => Nat.factorization_factorial hp (hK M hM)
    rw [hLeg (15 * k) (by omega), hLeg (10 * k) (by omega), hLeg (6 * k) (by omega),
        hLeg (30 * k) le_rfl, hLeg k (by omega),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [div_fifteen_eq, div_ten_eq, div_six_eq, div_one_eq k (p ^ r)]
    exact (chebyshev30_ineq (30 * k / p ^ r)).1
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma T30_pos (k : ℕ) : 0 < ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) := by
  have hdvd := T30_dvd k
  exact Nat.div_pos
    (Nat.le_of_dvd (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hdvd)
    (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))

/-- Exact Legendre-sum formula for `(((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial))).factorization p`. -/
lemma factorization_T30 (k p : ℕ) (hp : p.Prime) :
    (((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial))).factorization p =
      ∑ r ∈ Ico 1 (Nat.log p (30 * k) + 1),
        (30 * k / p ^ r + k / p ^ r -
          (15 * k / p ^ r + 10 * k / p ^ r + 6 * k / p ^ r)) := by
  have hdiv := congrArg (fun f => f p) (Nat.factorization_div (T30_dvd k))
  rw [Finsupp.tsub_apply,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply,
      factorization_mul3_w11 (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
        (Nat.factorial_ne_zero _) p] at hdiv
  rw [hdiv]
  set K := Nat.log p (30 * k) + 1
  have hK : ∀ M ≤ 30 * k, Nat.log p M < K := fun M hM =>
    Nat.lt_succ_of_le (Nat.log_mono_right hM)
  have hLeg : ∀ M ≤ 30 * k, M.factorial.factorization p = ∑ r ∈ Ico 1 K, M / p ^ r :=
    fun M hM => Nat.factorization_factorial hp (hK M hM)
  rw [hLeg (30 * k) le_rfl, hLeg k (by omega),
      hLeg (15 * k) (by omega), hLeg (10 * k) (by omega), hLeg (6 * k) (by omega),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_tsub_eq_sub_sum_w11 _ _ _ fun r _ => ?_
  rw [div_fifteen_eq, div_ten_eq, div_six_eq, div_one_eq k (p ^ r)]
  exact (chebyshev30_ineq (30 * k / p ^ r)).1

/-- Divisibility step: `L_{30k} ∣ L_{5k} * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial))` for all `k ≥ 1`. -/
lemma lcmInterval_zero_dvd_div6_mul_T30 (k : ℕ) (hk : 1 ≤ k) :
    lcmInterval 0 (30 * k) ∣ lcmInterval 0 (5 * k) * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) := by
  have hL0 : lcmInterval 0 (30 * k) ≠ 0 := (lcmInterval_pos 0 (30 * k) (by omega)).ne'
  have hL5_pos : 0 < lcmInterval 0 (5 * k) := lcmInterval_pos 0 (5 * k) (by omega)
  have hT0 : ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) ≠ 0 := (T30_pos k).ne'
  refine (Nat.factorization_le_iff_dvd hL0 (mul_ne_zero hL5_pos.ne' hT0)).1 fun p => ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hL5_pos.ne' hT0, Finsupp.add_apply,
        factorization_lcmInterval_zero (30 * k) p (by omega) hp,
        factorization_lcmInterval_zero (5 * k) p (by omega) hp,
        factorization_T30 k p hp]
    set K := Nat.log p (30 * k) + 1
    have hsub_Ioc : Ioc (Nat.log p (5 * k)) (Nat.log p (30 * k)) ⊆ Ico 1 K := by
      intro r hr; simp only [mem_Ioc, mem_Ico] at hr ⊢; omega
    have hge_one : ∀ r ∈ Ioc (Nat.log p (5 * k)) (Nat.log p (30 * k)),
        1 ≤ 30 * k / p ^ r + k / p ^ r -
          (15 * k / p ^ r + 10 * k / p ^ r + 6 * k / p ^ r) := by
      intro r hr
      simp only [mem_Ioc] at hr
      have hpow_le : p ^ r ≤ 30 * k := (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mp hr.2
      have hpow_gt : 5 * k < p ^ r := by
        by_contra hle
        have hle' : p ^ r ≤ 5 * k := Nat.le_of_not_lt hle
        have := (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hle'
        omega
      have hq1 : 1 ≤ 30 * k / p ^ r := Nat.div_pos hpow_le (pow_pos hp.pos r)
      have hq5 : 30 * k / p ^ r ≤ 5 :=
        Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos r)).mpr (by omega))
      rw [div_fifteen_eq, div_ten_eq, div_six_eq, div_one_eq k (p ^ r)]
      exact chebyshev30_ge_one_1_5 (30 * k / p ^ r) hq1 hq5
    have hsum_ge : (Ioc (Nat.log p (5 * k)) (Nat.log p (30 * k))).card ≤
        ∑ r ∈ Ico 1 K,
          (30 * k / p ^ r + k / p ^ r -
            (15 * k / p ^ r + 10 * k / p ^ r + 6 * k / p ^ r)) := by
      calc (Ioc (Nat.log p (5 * k)) (Nat.log p (30 * k))).card
          = ∑ _r ∈ Ioc (Nat.log p (5 * k)) (Nat.log p (30 * k)), 1 := by simp
        _ ≤ ∑ r ∈ Ioc (Nat.log p (5 * k)) (Nat.log p (30 * k)),
              (30 * k / p ^ r + k / p ^ r -
                (15 * k / p ^ r + 10 * k / p ^ r + 6 * k / p ^ r)) :=
            Finset.sum_le_sum hge_one
        _ ≤ ∑ r ∈ Ico 1 K,
              (30 * k / p ^ r + k / p ^ r -
                (15 * k / p ^ r + 10 * k / p ^ r + 6 * k / p ^ r)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc (fun _ _ _ => Nat.zero_le _)
    have hcard : (Ioc (Nat.log p (5 * k)) (Nat.log p (30 * k))).card =
        Nat.log p (30 * k) - Nat.log p (5 * k) := by simp
    have hmono : Nat.log p (5 * k) ≤ Nat.log p (30 * k) := Nat.log_mono_right (by omega)
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Prime-free divisibility: if no prime lies in `(x, 30k]` and `30k < 2x`,
    then `((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) ∣ lcmInterval 0 x * lcmInterval 0 (Nat.sqrt (30 * k))`. -/
lemma T30_dvd_lcmInterval_mul_sqrt {x k : ℕ} (hx : 1 ≤ x) (hk : 1 ≤ k)
    (h30k : 30 * k < 2 * x)
    (hno : ∀ p : ℕ, p.Prime → x < p → ¬ p ≤ 30 * k) :
    ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) ∣ lcmInterval 0 x * lcmInterval 0 (Nat.sqrt (30 * k)) := by
  have hS_pos : 0 < Nat.sqrt (30 * k) := by rw [Nat.sqrt_pos]; omega
  have hLx_pos : 0 < lcmInterval 0 x := lcmInterval_pos 0 x (by omega)
  have hLs_pos : 0 < lcmInterval 0 (Nat.sqrt (30 * k)) := lcmInterval_pos 0 _ hS_pos
  have hT0 : ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) ≠ 0 := (T30_pos k).ne'
  refine (Nat.factorization_le_iff_dvd hT0 (mul_ne_zero hLx_pos.ne' hLs_pos.ne')).1 fun p => ?_
  by_cases hp : p.Prime
  · set r := (((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial))).factorization p
    by_cases hr0 : r = 0
    · omega
    have hr_le_log : r ≤ Nat.log p (30 * k) := by
      have hfac := factorization_T30 k p hp
      have hle1 : ∀ j ∈ Ico 1 (Nat.log p (30 * k) + 1),
          30 * k / p ^ j + k / p ^ j -
            (15 * k / p ^ j + 10 * k / p ^ j + 6 * k / p ^ j) ≤ 1 := by
        intro j _
        rw [div_fifteen_eq, div_ten_eq, div_six_eq, div_one_eq k (p ^ j)]
        exact (chebyshev30_ineq (30 * k / p ^ j)).2
      calc r = ∑ j ∈ Ico 1 (Nat.log p (30 * k) + 1),
                 (30 * k / p ^ j + k / p ^ j -
                   (15 * k / p ^ j + 10 * k / p ^ j + 6 * k / p ^ j)) := hfac
        _ ≤ ∑ _j ∈ Ico 1 (Nat.log p (30 * k) + 1), 1 := Finset.sum_le_sum hle1
        _ = Nat.log p (30 * k) := by simp
    have hpr_le : p ^ r ≤ 30 * k := (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mp hr_le_log
    have hp_le_30k : p ≤ 30 * k := le_trans (le_self_pow₀ hp.one_lt.le hr0) hpr_le
    have hp_le_x : p ≤ x := by
      by_contra hgt
      exact hno p hp (Nat.lt_of_not_ge hgt) hp_le_30k
    rw [Nat.factorization_mul hLx_pos.ne' hLs_pos.ne', Finsupp.add_apply,
        factorization_lcmInterval_zero x p (by omega) hp,
        factorization_lcmInterval_zero (Nat.sqrt (30 * k)) p hS_pos hp]
    by_cases hpr_x : p ^ r ≤ x
    · have hlogx : r ≤ Nat.log p x := (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hpr_x
      omega
    · have hr2 : 2 ≤ r := by
        by_contra hlt2
        have hr1 : r = 1 := by omega
        rw [hr1, pow_one] at hpr_x
        omega
      have hp2_le : p * p ≤ 30 * k := by
        calc p * p = p ^ 2 := (sq p).symm
          _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr2
          _ ≤ 30 * k := hpr_le
      have hp_le_s : p ≤ Nat.sqrt (30 * k) := Nat.le_sqrt.mpr hp2_le
      have hlog_s : 1 ≤ Nat.log p (Nat.sqrt (30 * k)) :=
        (Nat.le_log_iff_pow_le hp.one_lt hS_pos.ne').mpr (by simpa using hp_le_s)
      have hpr1_le : p ^ (r - 1) ≤ x := by
        have hmul : 2 * p ^ (r - 1) ≤ p ^ r := by
          have hr_eq : r = (r - 1) + 1 := by omega
          calc 2 * p ^ (r - 1) ≤ p * p ^ (r - 1) := Nat.mul_le_mul_right _ hp.two_le
            _ = p ^ ((r - 1) + 1) := by rw [pow_succ, mul_comm]
            _ = p ^ r := by rw [← hr_eq]
        omega
      have hlog_x : r - 1 ≤ Nat.log p x :=
        (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hpr1_le
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

-- =============================================================================
-- PART 3: EXACT 8-FACTOR RECURRENCE & PURE-ℕ BOUNDS ON `((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial))`
-- =============================================================================

/-- Exact 8-factor recurrence for `((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial))` vs `((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial))` (zero high-degree `ring`). -/
private lemma factorial_add_three (n : ℕ) :
    (n + 3).factorial = (n + 3) * (n + 2) * (n + 1) * n.factorial := by
  rw [show n + 3 = (n + 2) + 1 by omega, Nat.factorial_succ,
      show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]; ring

private lemma factorial_add_five (n : ℕ) :
    (n + 5).factorial = (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1) * n.factorial := by
  rw [show n + 5 = (n + 4) + 1 by omega, Nat.factorial_succ,
      show n + 4 = (n + 3) + 1 by omega, Nat.factorial_succ,
      factorial_add_three]; ring

private lemma factorial_add_six (n : ℕ) :
    (n + 6).factorial = (n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1) * n.factorial := by
  rw [show n + 6 = (n + 5) + 1 by omega, Nat.factorial_succ, factorial_add_five]; ring

private lemma T30_succ_eq (k : ℕ) :
    ((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial)) *
      ((5 * k + 1) * (5 * k + 2) * (5 * k + 3) * (5 * k + 4) * (5 * k + 5) *
       (3 * k + 1) * (2 * k + 1) * (3 * k + 2)) =
    ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) *
      (86400 * ((30 * k + 1) * (30 * k + 7) * (30 * k + 11) * (30 * k + 13) *
       (30 * k + 17) * (30 * k + 19) * (30 * k + 23) * (30 * k + 29))) := by
  set D0 := (15 * k).factorial * (10 * k).factorial * (6 * k).factorial
  set D1 := (15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial
  have hD0_pos : 0 < D0 :=
    mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hD1_pos : 0 < D1 :=
    mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hT0 : ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) * D0 = (30 * k).factorial * k.factorial :=
    Nat.div_mul_cancel (T30_dvd k)
  have hT1 : ((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial)) * D1 = (30 * (k + 1)).factorial * (k + 1).factorial :=
    Nat.div_mul_cancel (T30_dvd (k + 1))
  -- Expand `(30 * (k + 1)).factorial` in 5 degree-6 blocks
  have h30_1 : (30 * k + 6).factorial =
      120 * ((15 * k + 3) * (15 * k + 2) * (15 * k + 1)) * (10 * k + 1) * (6 * k + 1) *
        (30 * k + 1) * (30 * k).factorial := by
    rw [factorial_add_six (30 * k)]; ring
  have h30_2 : (30 * k + 12).factorial =
      24 * ((15 * k + 6) * (15 * k + 5) * (15 * k + 4)) * (10 * k + 3) *
        ((30 * k + 11) * (30 * k + 7)) * (30 * k + 6).factorial := by
    rw [show 30 * k + 12 = (30 * k + 6) + 6 by omega, factorial_add_six]; ring
  have h30_3 : (30 * k + 18).factorial =
      24 * ((15 * k + 9) * (15 * k + 8) * (15 * k + 7)) * (10 * k + 5) *
        ((30 * k + 17) * (30 * k + 13)) * (30 * k + 12).factorial := by
    rw [show 30 * k + 18 = (30 * k + 12) + 6 by omega, factorial_add_six]; ring
  have h30_4 : (30 * k + 24).factorial =
      24 * ((15 * k + 12) * (15 * k + 11) * (15 * k + 10)) * (10 * k + 7) *
        ((30 * k + 23) * (30 * k + 19)) * (30 * k + 18).factorial := by
    rw [show 30 * k + 24 = (30 * k + 18) + 6 by omega, factorial_add_six]; ring
  have h30_5 : (30 * (k + 1)).factorial =
      120 * ((15 * k + 15) * (15 * k + 14) * (15 * k + 13)) * (10 * k + 9) * (6 * k + 5) *
        (30 * k + 29) * (30 * k + 24).factorial := by
    rw [show 30 * (k + 1) = (30 * k + 24) + 6 by omega, factorial_add_six]; ring
  -- Expand `(15 * (k + 1)).factorial` in 5 degree-3 blocks
  have h15_1 : (15 * k + 3).factorial =
      ((15 * k + 3) * (15 * k + 2) * (15 * k + 1)) * (15 * k).factorial := by
    rw [factorial_add_three (15 * k)]
  have h15_2 : (15 * k + 6).factorial =
      ((15 * k + 6) * (15 * k + 5) * (15 * k + 4)) * (15 * k + 3).factorial := by
    rw [show 15 * k + 6 = (15 * k + 3) + 3 by omega, factorial_add_three]
  have h15_3 : (15 * k + 9).factorial =
      ((15 * k + 9) * (15 * k + 8) * (15 * k + 7)) * (15 * k + 6).factorial := by
    rw [show 15 * k + 9 = (15 * k + 6) + 3 by omega, factorial_add_three]
  have h15_4 : (15 * k + 12).factorial =
      ((15 * k + 12) * (15 * k + 11) * (15 * k + 10)) * (15 * k + 9).factorial := by
    rw [show 15 * k + 12 = (15 * k + 9) + 3 by omega, factorial_add_three]
  have h15_5 : (15 * (k + 1)).factorial =
      ((15 * k + 15) * (15 * k + 14) * (15 * k + 13)) * (15 * k + 12).factorial := by
    rw [show 15 * (k + 1) = (15 * k + 12) + 3 by omega, factorial_add_three]
  -- Expand `(10 * (k + 1)).factorial` in 2 degree-5 blocks
  have h10_1 : (10 * k + 5).factorial =
      4 * ((10 * k + 1) * (10 * k + 3) * (10 * k + 5)) *
        ((5 * k + 1) * (5 * k + 2)) * (10 * k).factorial := by
    rw [factorial_add_five (10 * k)]; ring
  have h10_2 : (10 * (k + 1)).factorial =
      8 * ((10 * k + 7) * (10 * k + 9)) *
        ((5 * k + 3) * (5 * k + 4) * (5 * k + 5)) * (10 * k + 5).factorial := by
    rw [show 10 * (k + 1) = (10 * k + 5) + 5 by omega, factorial_add_five]; ring
  -- Expand `(6 * (k + 1)).factorial` in 1 degree-6 block
  have h6 : (6 * (k + 1)).factorial =
      72 * ((6 * k + 1) * (6 * k + 5) * (k + 1)) *
        ((3 * k + 1) * (2 * k + 1) * (3 * k + 2)) * (6 * k).factorial := by
    rw [show 6 * (k + 1) = 6 * k + 6 by omega, factorial_add_six]; ring
  -- Group shared opaque factors so the final cancellation is degree-1 in each block
  set A1 := (15 * k + 3) * (15 * k + 2) * (15 * k + 1)
  set A2 := (15 * k + 6) * (15 * k + 5) * (15 * k + 4)
  set A3 := (15 * k + 9) * (15 * k + 8) * (15 * k + 7)
  set A4 := (15 * k + 12) * (15 * k + 11) * (15 * k + 10)
  set A5 := (15 * k + 15) * (15 * k + 14) * (15 * k + 13)
  set B1 := (10 * k + 1) * (10 * k + 3) * (10 * k + 5)
  set B2 := (10 * k + 7) * (10 * k + 9)
  set G := (6 * k + 1) * (6 * k + 5) * (k + 1)
  set Pden := (5 * k + 1) * (5 * k + 2) * (5 * k + 3) * (5 * k + 4) * (5 * k + 5) *
              (3 * k + 1) * (2 * k + 1) * (3 * k + 2)
  set Pnum := (30 * k + 1) * (30 * k + 7) * (30 * k + 11) * (30 * k + 13) *
              (30 * k + 17) * (30 * k + 19) * (30 * k + 23) * (30 * k + 29)
  have hnum_all : (30 * (k + 1)).factorial * (k + 1).factorial =
      2304 * 86400 * (A1 * A2 * A3 * A4 * A5 * B1 * B2 * G) * Pnum *
        ((30 * k).factorial * k.factorial) := by
    rw [h30_5, h30_4, h30_3, h30_2, h30_1, Nat.factorial_succ k]
    dsimp only [A1, A2, A3, A4, A5, B1, B2, G, Pnum]
    ring
  have hden_all : D1 = 2304 * (A1 * A2 * A3 * A4 * A5 * B1 * B2 * G) * Pden * D0 := by
    dsimp only [D1, D0]
    rw [h15_5, h15_4, h15_3, h15_2, h15_1, h10_2, h10_1, h6]
    dsimp only [A1, A2, A3, A4, A5, B1, B2, G, Pden]
    ring
  refine Nat.eq_of_mul_eq_mul_right (mul_pos hD0_pos hD1_pos) ?_
  calc ((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial)) * Pden * (D0 * D1)
      = (((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial)) * D1) * Pden * D0 := by ring
    _ = ((30 * (k + 1)).factorial * (k + 1).factorial) * Pden * D0 := by rw [hT1]
    _ = (2304 * 86400 * (A1 * A2 * A3 * A4 * A5 * B1 * B2 * G) * Pnum *
          ((30 * k).factorial * k.factorial)) * Pden * D0 := by rw [hnum_all]
    _ = ((30 * k).factorial * k.factorial) * (86400 * Pnum) *
          (2304 * (A1 * A2 * A3 * A4 * A5 * B1 * B2 * G) * Pden * D0) := by ring
    _ = (((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) * D0) * (86400 * Pnum) * D1 := by rw [hT0, hden_all]
    _ = ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) * (86400 * Pnum) * (D0 * D1) := by ring

/-- Pure-`ℕ` step upper bound `((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial)) ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial))` (term-by-term across 8 factors). -/
lemma T30_succ_le (k : ℕ) : ((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial)) ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) := by
  set Pden := (5 * k + 1) * (5 * k + 2) * (5 * k + 3) * (5 * k + 4) * (5 * k + 5) *
              (3 * k + 1) * (2 * k + 1) * (3 * k + 2)
  set Pnum := (30 * k + 1) * (30 * k + 7) * (30 * k + 11) * (30 * k + 13) *
              (30 * k + 17) * (30 * k + 19) * (30 * k + 23) * (30 * k + 29)
  have hPden_pos : 0 < 11664000 * Pden := by
    dsimp only [Pden]
    positivity
  have hfac_den : 11664000 * Pden =
      (30 * k + 6) * (30 * k + 10) * (30 * k + 12) * (30 * k + 15) *
      (30 * k + 18) * (30 * k + 20) * (30 * k + 24) * (30 * k + 30) := by
    dsimp only [Pden]; ring
  have hle_prod : Pnum ≤ 11664000 * Pden := by
    rw [hfac_den]; dsimp only [Pnum]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (by omega) (by omega)) (by omega)) (by omega))
        (by omega)) (by omega)) (by omega)) (by omega)
  have hC : 11664000 * 86400 = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) := by decide
  refine Nat.le_of_mul_le_mul_right ?_ hPden_pos
  calc ((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial)) * (11664000 * Pden)
      = 11664000 * (((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial)) * Pden) := by ring
    _ = 11664000 * (((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) * (86400 * Pnum)) := by dsimp only [Pden, Pnum]; rw [T30_succ_eq k]
    _ = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) * Pnum := by rw [← hC]; ring
    _ ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) * (11664000 * Pden) := Nat.mul_le_mul_left _ hle_prod

/-- Global pure-`ℕ` upper bound `((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k` for all `k : ℕ`. -/
lemma T30_le_C30_pow (k : ℕ) : ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k := by
  induction k with
  | zero => rw [T30_zero, pow_zero]
  | succ k ih =>
      calc ((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial)) ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) := T30_succ_le k
        _ ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k := Nat.mul_le_mul_left _ ih
        _ = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ (k + 1) := (pow_succ' (2 ^ 14 * 3 ^ 9 * 5 ^ 5) k).symm

/-- Pure-`ℕ` step lower bound `k * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) ≤ (k + 1) * ((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial))`
    (shifted term-by-term across 8 factors). -/
lemma T30_succ_ge (k : ℕ) : k * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) ≤ (k + 1) * ((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial)) := by
  set Pden := (5 * k + 1) * (5 * k + 2) * (5 * k + 3) * (5 * k + 4) * (5 * k + 5) *
              (3 * k + 1) * (2 * k + 1) * (3 * k + 2)
  set Pnum := (30 * k + 1) * (30 * k + 7) * (30 * k + 11) * (30 * k + 13) *
              (30 * k + 17) * (30 * k + 19) * (30 * k + 23) * (30 * k + 29)
  have hPden_pos : 0 < 30 * (11664000 * Pden) := by
    dsimp only [Pden]
    positivity
  have hfac_den : 11664000 * Pden =
      (30 * k + 6) * (30 * k + 10) * (30 * k + 12) * (30 * k + 15) *
      (30 * k + 18) * (30 * k + 20) * (30 * k + 24) * (30 * k + 30) := by
    dsimp only [Pden]; ring
  have hshift : 30 * k * (11664000 * Pden) ≤ 30 * (k + 1) * Pnum := by
    rw [hfac_den]
    have hL : 30 * k * ((30 * k + 6) * (30 * k + 10) * (30 * k + 12) * (30 * k + 15) *
        (30 * k + 18) * (30 * k + 20) * (30 * k + 24) * (30 * k + 30)) =
        ((30 * k) * (30 * k + 6) * (30 * k + 10) * (30 * k + 12) *
         (30 * k + 15) * (30 * k + 18) * (30 * k + 20) * (30 * k + 24)) *
        (30 * k + 30) := by ring
    have hR : 30 * (k + 1) * Pnum = Pnum * (30 * k + 30) := by ring
    rw [hL, hR]
    refine Nat.mul_le_mul_right (30 * k + 30) ?_
    dsimp only [Pnum]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (by omega) (by omega)) (by omega)) (by omega))
        (by omega)) (by omega)) (by omega)) (by omega)
  have hC : 11664000 * 86400 = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) := by decide
  refine Nat.le_of_mul_le_mul_right ?_ hPden_pos
  calc k * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) * (30 * (11664000 * Pden))
      = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) * (30 * k * (11664000 * Pden)) := by ring
    _ ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) * (30 * (k + 1) * Pnum) := Nat.mul_le_mul_left _ hshift
    _ = 30 * (k + 1) * 11664000 * (((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) * (86400 * Pnum)) := by rw [← hC]; ring
    _ = 30 * (k + 1) * 11664000 * (((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial)) * Pden) := by dsimp only [Pden, Pnum]; rw [← T30_succ_eq k]
    _ = (k + 1) * ((30 * (k + 1)).factorial * ((k + 1)).factorial / ((15 * (k + 1)).factorial * (10 * (k + 1)).factorial * (6 * (k + 1)).factorial)) * (30 * (11664000 * Pden)) := by ring

/-- Global pure-`ℕ` lower bound `77636318760 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * k * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial))` for all `k ≥ 1`. -/
lemma T30_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    77636318760 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * k * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one, mul_one, T30_one]; ring_nf; exact le_rfl
  | succ j hj ih =>
      calc 77636318760 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ (j + 1)
          = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (77636318760 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ j) := by rw [pow_succ']; ring
        _ ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * ((2 ^ 14 * 3 ^ 9 * 5 ^ 5) * j * ((30 * j).factorial * (j).factorial / ((15 * j).factorial * (10 * j).factorial * (6 * j).factorial))) := Nat.mul_le_mul_left _ ih
        _ = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (j * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * ((30 * j).factorial * (j).factorial / ((15 * j).factorial * (10 * j).factorial * (6 * j).factorial))) := by ring
        _ ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * ((j + 1) * ((30 * (j + 1)).factorial * ((j + 1)).factorial / ((15 * (j + 1)).factorial * (10 * (j + 1)).factorial * (6 * (j + 1)).factorial))) := Nat.mul_le_mul_left _ (T30_succ_ge j)
        _ = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (j + 1) * ((30 * (j + 1)).factorial * ((j + 1)).factorial / ((15 * (j + 1)).factorial * (10 * (j + 1)).factorial * (6 * (j + 1)).factorial)) := by ring

-- =============================================================================
-- PART 4: PURE-ℕ SHARPENED LCM BOUND `L_{30k} ≤ (35/31)^1320 * (31/10)^(30k)`
-- =============================================================================

/-- Auxiliary exponential inequality `31^25 * 10^k ≤ 10^25 * 19^k` for `k ≥ 45`. -/
private lemma exp_step_lcm30 {k : ℕ} (hk : 45 ≤ k) :
    31 ^ 25 * 10 ^ k ≤ 10 ^ 25 * 19 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
      calc 31 ^ 25 * 10 ^ (j + 1)
          = 10 * (31 ^ 25 * 10 ^ j) := by rw [pow_succ']; ring
        _ ≤ 10 * (10 ^ 25 * 19 ^ j) := Nat.mul_le_mul_left _ ih
        _ ≤ 19 * (10 ^ 25 * 19 ^ j) := Nat.mul_le_mul_right _ (by omega)
        _ = 10 ^ 25 * 19 ^ (j + 1) := by rw [pow_succ']; ring

/-- Auxiliary step inequality `10^(25k - 25) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5)^k ≤ 31^(25k - 25)` for `k ≥ 45`. -/
private lemma C30_pow_le_ratio_pow {k : ℕ} (hk : 45 ≤ k) :
    10 ^ (25 * k - 25) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k ≤ 31 ^ (25 * k - 25) := by
  have h19 : 19 * (10 ^ 25 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5)) ≤ 10 * 31 ^ 25 := by norm_num
  have h19k : 19 ^ k * (10 ^ 25 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5)) ^ k ≤ 10 ^ k * (31 ^ 25) ^ k := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left h19 k
  have hstep := exp_step_lcm30 hk
  have hmul : 31 ^ 25 * (10 ^ 25 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5)) ^ k ≤ 10 ^ 25 * (31 ^ 25) ^ k := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by omega : 0 < 19) k)
    calc 19 ^ k * (31 ^ 25 * (10 ^ 25 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5)) ^ k)
        = 31 ^ 25 * (19 ^ k * (10 ^ 25 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5)) ^ k) := by ring
      _ ≤ 31 ^ 25 * (10 ^ k * (31 ^ 25) ^ k) := Nat.mul_le_mul_left _ h19k
      _ = (31 ^ 25 * 10 ^ k) * (31 ^ 25) ^ k := by ring
      _ ≤ (10 ^ 25 * 19 ^ k) * (31 ^ 25) ^ k := Nat.mul_le_mul_right _ hstep
      _ = 19 ^ k * (10 ^ 25 * (31 ^ 25) ^ k) := by ring
  have h25 : 25 * k - 25 + 25 = 25 * k := by omega
  refine Nat.le_of_mul_le_mul_right ?_ (mul_pos (pow_pos (by omega : 0 < 10) 25)
    (pow_pos (by omega : 0 < 31) 25))
  calc 10 ^ (25 * k - 25) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k * (10 ^ 25 * 31 ^ 25)
      = 31 ^ 25 * (10 ^ (25 * k - 25 + 25) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k) := by rw [pow_add]; ring
    _ = 31 ^ 25 * (10 ^ 25 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5)) ^ k := by rw [h25, pow_mul 10 25 k, ← mul_pow]
    _ ≤ 10 ^ 25 * (31 ^ 25) ^ k := hmul
    _ = 10 ^ 25 * 31 ^ (25 * k - 25 + 25) := by rw [← pow_mul, h25]
    _ = 31 ^ (25 * k - 25) * (10 ^ 25 * 31 ^ 25) := by rw [pow_add]; ring

/-- **Pure-`ℕ` Sharpened Chebyshev-30 LCM Bound**:
    `10^(30k) * 31^1320 * lcmInterval 0 (30k) ≤ 35^1320 * 31^(30k)` for ALL `k : ℕ`. -/
private lemma lcmInterval_zero_thirty_mul_le (k : ℕ) :
    10 ^ (30 * k) * 31 ^ 1320 * lcmInterval 0 (30 * k) ≤ 35 ^ 1320 * 31 ^ (30 * k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < 45
    · -- Base case `k ≤ 44` (`30 * k ≤ 1320`): symbolic lift from `v10`'s `2^N * L_N ≤ 7^N`
      have h7 := two_pow_mul_lcmInterval_zero_le_seven_pow (30 * k)
      have h35 : 10 ^ (30 * k) * lcmInterval 0 (30 * k) ≤ 35 ^ (30 * k) := by
        calc 10 ^ (30 * k) * lcmInterval 0 (30 * k)
            = 5 ^ (30 * k) * (2 ^ (30 * k) * lcmInterval 0 (30 * k)) := by
                rw [show (10 : ℕ) = 5 * 2 by rfl, mul_pow]; ring
          _ ≤ 5 ^ (30 * k) * 7 ^ (30 * k) := Nat.mul_le_mul_left _ h7
          _ = 35 ^ (30 * k) := by rw [← mul_pow, show 5 * 7 = 35 by norm_num]
      have hsub : 30 * k + (1320 - 30 * k) = 1320 := by omega
      have h31_35 : 31 ^ (1320 - 30 * k) ≤ 35 ^ (1320 - 30 * k) :=
        Nat.pow_le_pow_left (by omega) _
      calc 10 ^ (30 * k) * 31 ^ 1320 * lcmInterval 0 (30 * k)
          = 31 ^ 1320 * (10 ^ (30 * k) * lcmInterval 0 (30 * k)) := by ring
        _ ≤ 31 ^ 1320 * 35 ^ (30 * k) := Nat.mul_le_mul_left _ h35
        _ = 35 ^ (30 * k) * 31 ^ (1320 - 30 * k) * 31 ^ (30 * k) := by
              (conv_lhs => rw [← hsub, pow_add]); ring
        _ ≤ 35 ^ (30 * k) * 35 ^ (1320 - 30 * k) * 31 ^ (30 * k) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h31_35)
        _ = 35 ^ 1320 * 31 ^ (30 * k) := by rw [← pow_add, hsub]
    · -- Inductive step `k ≥ 45`: `L_{30k} ∣ L_{5k} * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) ≤ L_{30j} * (2 ^ 14 * 3 ^ 9 * 5 ^ 5)^k`
      have hk45 : 45 ≤ k := by omega
      set j := (k + 5) / 6
      have hj_lt : j < k := by dsimp only [j]; omega
      have h5k_le : 5 * k ≤ 30 * j := by dsimp only [j]; omega
      have hdvd := lcmInterval_zero_dvd_div6_mul_T30 k (by omega)
      have hL_le : lcmInterval 0 (30 * k) ≤ lcmInterval 0 (30 * j) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k := by
        calc lcmInterval 0 (30 * k)
            ≤ lcmInterval 0 (5 * k) * ((30 * k).factorial * (k).factorial / ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) :=
                Nat.le_of_dvd (mul_pos (lcmInterval_pos 0 (5 * k) (by omega)) (T30_pos k)) hdvd
          _ ≤ lcmInterval 0 (30 * j) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k :=
                Nat.mul_le_mul (lcmInterval_zero_le_of_le_w11 h5k_le) (T30_le_C30_pow k)
      have hIH := ih j hj_lt
      have hdiff_ge : 25 * k - 25 ≤ 30 * (k - j) := by dsimp only [j]; omega
      have hdiff_split : (25 * k - 25) + (30 * (k - j) - (25 * k - 25)) = 30 * (k - j) := by omega
      have hkj_eq : 30 * j + 30 * (k - j) = 30 * k := by omega
      have h10_31 : 10 ^ (30 * (k - j) - (25 * k - 25)) ≤
          31 ^ (30 * (k - j) - (25 * k - 25)) := Nat.pow_le_pow_left (by omega) _
      have hC_step : 10 ^ (30 * (k - j)) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k ≤ 31 ^ (30 * (k - j)) := by
        calc 10 ^ (30 * (k - j)) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k
            = 10 ^ (30 * (k - j) - (25 * k - 25)) * (10 ^ (25 * k - 25) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k) := by
                (conv_lhs => rw [← hdiff_split, pow_add]); ring
          _ ≤ 10 ^ (30 * (k - j) - (25 * k - 25)) * 31 ^ (25 * k - 25) :=
                Nat.mul_le_mul_left _ (C30_pow_le_ratio_pow hk45)
          _ ≤ 31 ^ (30 * (k - j) - (25 * k - 25)) * 31 ^ (25 * k - 25) :=
                Nat.mul_le_mul_right _ h10_31
          _ = 31 ^ (30 * (k - j)) := by rw [mul_comm, ← pow_add, hdiff_split]
      calc 10 ^ (30 * k) * 31 ^ 1320 * lcmInterval 0 (30 * k)
          ≤ 10 ^ (30 * k) * 31 ^ 1320 * (lcmInterval 0 (30 * j) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k) :=
              Nat.mul_le_mul_left _ hL_le
        _ = (10 ^ (30 * j) * 31 ^ 1320 * lcmInterval 0 (30 * j)) *
              (10 ^ (30 * (k - j)) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k) := by
              rw [← hkj_eq, pow_add]; ring
        _ ≤ (35 ^ 1320 * 31 ^ (30 * j)) * 31 ^ (30 * (k - j)) :=
              Nat.mul_le_mul hIH hC_step
        _ = 35 ^ 1320 * 31 ^ (30 * k) := by rw [mul_assoc, ← pow_add, hkj_eq]

-- =============================================================================
-- WAVE V12 (AGENT 3): PURE-ℕ UNIVERSAL LOWER BOUND `5 * k < 4 * n` (`k ≥ 7`)
-- =============================================================================
-- Drop-in extension for `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1`
-- (placed immediately after `lcmInterval_zero_thirty_mul_le`, reusing `T30_*`,
-- `two_pow_mul_lcmInterval_zero_le_seven_pow`, `collision_Ioc_prime_power_free`).
-- Pure-ℕ, elementary, audited for Lean 4.33.1.

-- -----------------------------------------------------------------------------
-- SECTION A: CLEAN `3.1^N` AND 4-TERM `T30` DIVISIBILITY → `L_{30k} ≤ 2^1200 * 3^(30k)`
-- -----------------------------------------------------------------------------

/-- Clean power-of-2 form of `lcmInterval_zero_thirty_mul_le`:
    `10 ^ (30 * k) * lcmInterval 0 (30 * k) ≤ 2 ^ 240 * 31 ^ (30 * k)` for all `k : ℕ`. -/
private lemma lcmInterval_zero_thirty_mul_le_31_clean (k : ℕ) :
    10 ^ (30 * k) * lcmInterval 0 (30 * k) ≤ 2 ^ 240 * 31 ^ (30 * k) := by
  have h35_11 : 35 ^ 11 ≤ 4 * 31 ^ 11 := by norm_num
  have h35_1320 : 35 ^ 1320 ≤ 2 ^ 240 * 31 ^ 1320 := by
    have hpow := Nat.pow_le_pow_left h35_11 120
    rw [← pow_mul, mul_pow, ← pow_mul] at hpow
    have h4 : (4 : ℕ) ^ 120 = 2 ^ 240 := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    simpa [h4] using hpow
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by omega : 0 < 31) 1320)
  calc 10 ^ (30 * k) * lcmInterval 0 (30 * k) * 31 ^ 1320
      = 10 ^ (30 * k) * 31 ^ 1320 * lcmInterval 0 (30 * k) := by ring
    _ ≤ 35 ^ 1320 * 31 ^ (30 * k) := lcmInterval_zero_thirty_mul_le k
    _ ≤ (2 ^ 240 * 31 ^ 1320) * 31 ^ (30 * k) := Nat.mul_le_mul_right _ h35_1320
    _ = 2 ^ 240 * 31 ^ (30 * k) * 31 ^ 1320 := by ring

/-- Exact pure-`ℕ` lower divisibility: `T30(k) ∣ lcmInterval 0 (30 * k)` for all `k ≥ 1`. -/
private lemma T30_dvd_lcmInterval_zero (k : ℕ) (hk : 1 ≤ k) :
    ((30 * k).factorial * k.factorial /
      ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) ∣
        lcmInterval 0 (30 * k) := by
  have hT0 : ((30 * k).factorial * k.factorial /
      ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) ≠ 0 := (T30_pos k).ne'
  have hL0 : lcmInterval 0 (30 * k) ≠ 0 := (lcmInterval_pos 0 (30 * k) (by omega)).ne'
  refine (Nat.factorization_le_iff_dvd hT0 hL0).1 fun p => ?_
  by_cases hp : p.Prime
  · rw [factorization_T30 k p hp,
        factorization_lcmInterval_zero (30 * k) p (by omega) hp]
    calc ∑ r ∈ Ico 1 (Nat.log p (30 * k) + 1),
            (30 * k / p ^ r + k / p ^ r -
              (15 * k / p ^ r + 10 * k / p ^ r + 6 * k / p ^ r))
        ≤ ∑ _r ∈ Ico 1 (Nat.log p (30 * k) + 1), 1 := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [div_fifteen_eq, div_ten_eq, div_six_eq, div_one_eq k (p ^ r)]
          exact (chebyshev30_ineq (30 * k / p ^ r)).2
      _ = Nat.log p (30 * k) := by simp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- 4-term Chebyshev-30 divisibility (zero `sqrt` error term):
    `L_{30k} * L_{30*(k/7)} ∣ L_{5k} * L_{3k} * T30(k)` for all `k ≥ 7`. -/
private lemma lcmInterval_zero_mul_div7_dvd (k : ℕ) (hk : 7 ≤ k) :
    lcmInterval 0 (30 * k) * lcmInterval 0 (30 * (k / 7)) ∣
      lcmInterval 0 (5 * k) * lcmInterval 0 (3 * k) *
        ((30 * k).factorial * k.factorial /
          ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) := by
  have hk7 : 1 ≤ k / 7 := by omega
  have hL30 : lcmInterval 0 (30 * k) ≠ 0 := (lcmInterval_pos 0 (30 * k) (by omega)).ne'
  have hL7 : lcmInterval 0 (30 * (k / 7)) ≠ 0 := (lcmInterval_pos 0 (30 * (k / 7)) (by omega)).ne'
  have hL5 : lcmInterval 0 (5 * k) ≠ 0 := (lcmInterval_pos 0 (5 * k) (by omega)).ne'
  have hL3 : lcmInterval 0 (3 * k) ≠ 0 := (lcmInterval_pos 0 (3 * k) (by omega)).ne'
  have hT0 : ((30 * k).factorial * k.factorial /
      ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) ≠ 0 := (T30_pos k).ne'
  refine (Nat.factorization_le_iff_dvd (mul_ne_zero hL30 hL7)
    (mul_ne_zero (mul_ne_zero hL5 hL3) hT0)).1 fun p => ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hL30 hL7, Finsupp.add_apply,
        factorization_mul3_w11 hL5 hL3 hT0 p,
        factorization_lcmInterval_zero (30 * k) p (by omega) hp,
        factorization_lcmInterval_zero (30 * (k / 7)) p (by omega) hp,
        factorization_lcmInterval_zero (5 * k) p (by omega) hp,
        factorization_lcmInterval_zero (3 * k) p (by omega) hp,
        factorization_T30 k p hp]
    set K := Nat.log p (30 * k) + 1
    set S1 := Ioc (Nat.log p (5 * k)) (Nat.log p (30 * k))
    set S2 := Ioc (Nat.log p (3 * k)) (Nat.log p (30 * (k / 7)))
    have h7_le_5 : Nat.log p (30 * (k / 7)) ≤ Nat.log p (5 * k) :=
      Nat.log_mono_right (by omega)
    have h5_le_30 : Nat.log p (5 * k) ≤ Nat.log p (30 * k) :=
      Nat.log_mono_right (by omega)
    have hdisj : Disjoint S1 S2 := by
      refine Finset.disjoint_left.mpr fun r hr1 hr2 => ?_
      simp only [S1, S2, mem_Ioc] at hr1 hr2
      omega
    have hsub : S1 ∪ S2 ⊆ Ico 1 K := by
      intro r hr
      simp only [mem_union, S1, S2, mem_Ioc, mem_Ico] at hr ⊢
      rcases hr with hr1 | hr2 <;> omega
    have hge_one : ∀ r ∈ S1 ∪ S2,
        1 ≤ 30 * k / p ^ r + k / p ^ r -
          (15 * k / p ^ r + 10 * k / p ^ r + 6 * k / p ^ r) := by
      intro r hr
      simp only [mem_union, S1, S2, mem_Ioc] at hr
      rcases hr with hr1 | hr2
      · have hpow_le : p ^ r ≤ 30 * k := (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mp hr1.2
        have hpow_gt : 5 * k < p ^ r := by
          by_contra hle
          have hle' : p ^ r ≤ 5 * k := Nat.le_of_not_lt hle
          have := (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hle'
          omega
        have hq1 : 1 ≤ 30 * k / p ^ r := Nat.div_pos hpow_le (pow_pos hp.pos r)
        have hq5 : 30 * k / p ^ r ≤ 5 :=
          Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos r)).mpr (by omega))
        rw [div_fifteen_eq, div_ten_eq, div_six_eq, div_one_eq k (p ^ r)]
        exact chebyshev30_ge_one_1_5 (30 * k / p ^ r) hq1 hq5
      · have hpow_le : p ^ r ≤ 30 * (k / 7) :=
          (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mp hr2.2
        have hpow_gt : 3 * k < p ^ r := by
          by_contra hle
          have hle' : p ^ r ≤ 3 * k := Nat.le_of_not_lt hle
          have := (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hle'
          omega
        have h7mul : 7 * p ^ r ≤ 30 * k := by omega
        have hq7 : 7 ≤ 30 * k / p ^ r :=
          (Nat.le_div_iff_mul_le (pow_pos hp.pos r)).mpr (by omega)
        have hq9 : 30 * k / p ^ r ≤ 9 :=
          Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos r)).mpr (by omega))
        rw [div_fifteen_eq, div_ten_eq, div_six_eq, div_one_eq k (p ^ r)]
        exact chebyshev30_ge_one_7_9 (30 * k / p ^ r) hq7 hq9
    have hsum_ge : S1.card + S2.card ≤
        ∑ r ∈ Ico 1 K,
          (30 * k / p ^ r + k / p ^ r -
            (15 * k / p ^ r + 10 * k / p ^ r + 6 * k / p ^ r)) := by
      calc S1.card + S2.card
          = (S1 ∪ S2).card := (Finset.card_union_of_disjoint hdisj).symm
        _ = ∑ _r ∈ S1 ∪ S2, 1 := by simp
        _ ≤ ∑ r ∈ S1 ∪ S2,
              (30 * k / p ^ r + k / p ^ r -
                (15 * k / p ^ r + 10 * k / p ^ r + 6 * k / p ^ r)) :=
            Finset.sum_le_sum hge_one
        _ ≤ ∑ r ∈ Ico 1 K,
              (30 * k / p ^ r + k / p ^ r -
                (15 * k / p ^ r + 10 * k / p ^ r + 6 * k / p ^ r)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hc1 : S1.card = Nat.log p (30 * k) - Nat.log p (5 * k) := by simp [S1]
    have hc2 : S2.card = Nat.log p (30 * (k / 7)) - Nat.log p (3 * k) := by simp [S2]
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Auxiliary exponential inequality for the `3^(30k)` induction (`r ≥ 96`). -/
private lemma exp_step_lcm30_three {r : ℕ} (hr : 96 ≤ r) :
    (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r * 2 ^ 240 * 31 ^ 27 * 36 ^ 6 * 3 ^ 25 ≤
      77636318760 * 10 ^ 27 * 14 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
      have hlin : j + 1 ≤ 14 * j := by omega
      calc (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (j + 1) * 2 ^ 240 * 31 ^ 27 * 36 ^ 6 * 3 ^ 25
          ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (14 * j) * 2 ^ 240 * 31 ^ 27 * 36 ^ 6 * 3 ^ 25 := by
              refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_left _ hlin))))
        _ = 14 * ((2 ^ 14 * 3 ^ 9 * 5 ^ 5) * j * 2 ^ 240 * 31 ^ 27 * 36 ^ 6 * 3 ^ 25) := by ring
        _ ≤ 14 * (77636318760 * 10 ^ 27 * 14 ^ j) := Nat.mul_le_mul_left _ ih
        _ = 77636318760 * 10 ^ 27 * 14 ^ (j + 1) := by rw [pow_succ']; ring

/-- **Pure-`ℕ` `3^(30k)` Chebyshev-30 LCM Bound**:
    `lcmInterval 0 (30 * k) ≤ 2 ^ 1200 * 3 ^ (30 * k)` for ALL `k : ℕ`. -/
private lemma lcmInterval_zero_thirty_mul_le_three_pow (k : ℕ) :
    lcmInterval 0 (30 * k) ≤ 2 ^ 1200 * 3 ^ (30 * k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < 672
    · -- Base case `k ≤ 671` (`30 * k ≤ 20130 ≤ 21 * 960`): lift from `3.1^(30k)` via `31^21 ≤ 2 * 30^21`
      have h31 := lcmInterval_zero_thirty_mul_le_31_clean k
      have h31_21 : 31 ^ 21 ≤ 2 * 30 ^ 21 := by norm_num
      have h31_20160 : 31 ^ 20160 ≤ 2 ^ 960 * 30 ^ 20160 := by
        calc 31 ^ 20160 = (31 ^ 21) ^ 960 := by rw [← pow_mul, show 21 * 960 = 20160 by norm_num]
          _ ≤ (2 * 30 ^ 21) ^ 960 := Nat.pow_le_pow_left h31_21 960
          _ = 2 ^ 960 * (30 ^ 21) ^ 960 := mul_pow 2 (30 ^ 21) 960
          _ = 2 ^ 960 * 30 ^ 20160 := by rw [← pow_mul, show 21 * 960 = 20160 by norm_num]
      have hsub : 30 * k + (20160 - 30 * k) = 20160 := by omega
      have h30_31 : 30 ^ (20160 - 30 * k) ≤ 31 ^ (20160 - 30 * k) :=
        Nat.pow_le_pow_left (by omega) _
      have hratio : 31 ^ (30 * k) ≤ 2 ^ 960 * 30 ^ (30 * k) := by
        refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by omega : 0 < 30) (20160 - 30 * k))
        calc 31 ^ (30 * k) * 30 ^ (20160 - 30 * k)
            ≤ 31 ^ (30 * k) * 31 ^ (20160 - 30 * k) := Nat.mul_le_mul_left _ h30_31
          _ = 31 ^ 20160 := by rw [← pow_add, hsub]
          _ ≤ 2 ^ 960 * 30 ^ 20160 := h31_20160
          _ = 2 ^ 960 * 30 ^ (30 * k) * 30 ^ (20160 - 30 * k) := by
                (conv_lhs => rw [← hsub, pow_add]); ring
      refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by omega : 0 < 10) (30 * k))
      calc 10 ^ (30 * k) * lcmInterval 0 (30 * k)
          ≤ 2 ^ 240 * 31 ^ (30 * k) := h31
        _ ≤ 2 ^ 240 * (2 ^ 960 * 30 ^ (30 * k)) := Nat.mul_le_mul_left _ hratio
        _ = 10 ^ (30 * k) * (2 ^ 1200 * 3 ^ (30 * k)) := by
              have h30 : 30 ^ (30 * k) = 10 ^ (30 * k) * 3 ^ (30 * k) := by
                rw [← mul_pow, show 10 * 3 = 30 by norm_num]
              have h2 : (2 : ℕ) ^ 1200 = 2 ^ 240 * 2 ^ 960 := by
                rw [← pow_add, show 240 + 960 = 1200 by norm_num]
              rw [h30, h2]; ring
    · -- Inductive step `k ≥ 672` (`r = k / 7 ≥ 96`)
      have hk672 : 672 ≤ k := by omega
      set r := k / 7
      set rem := k % 7
      set j1 := (k + 5) / 6
      set j2 := (k + 9) / 10
      have hr_ge : 96 ≤ r := by dsimp only [r]; omega
      have hrem_lt : rem < 7 := Nat.mod_lt k (by omega)
      have hk_eq : k = 7 * r + rem := (Nat.div_add_mod k 7).symm
      have hj1_lt : j1 < k := by dsimp only [j1]; omega
      have h5k_le : 5 * k ≤ 30 * j1 := by dsimp only [j1]; omega
      have h3k_le : 3 * k ≤ 30 * j2 := by dsimp only [j2]; omega
      have h30j2_le : 30 * j2 ≤ 21 * r + 3 * rem + 27 := by dsimp only [j2, r, rem]; omega
      have hdiff_ge : 175 * r + 25 * rem - 25 ≤ 30 * (k - j1) := by dsimp only [j1, r, rem]; omega
      have hkr_eq : k = r + (6 * r + rem) := by omega
      -- Step 1: Divisibility `L_{30k} * T30(r) ∣ L_{5k} * L_{3k} * T30(k)`
      have hdvd1 := lcmInterval_zero_mul_div7_dvd k (by omega)
      have hdvdT := T30_dvd_lcmInterval_zero r (by omega)
      have hdvd2 : lcmInterval 0 (30 * k) *
          ((30 * r).factorial * r.factorial /
            ((15 * r).factorial * (10 * r).factorial * (6 * r).factorial)) ∣
          lcmInterval 0 (5 * k) * lcmInterval 0 (3 * k) *
            ((30 * k).factorial * k.factorial /
              ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) :=
        dvd_trans (mul_dvd_mul_left _ hdvdT) hdvd1
      have hmul_le : lcmInterval 0 (30 * k) *
          ((30 * r).factorial * r.factorial /
            ((15 * r).factorial * (10 * r).factorial * (6 * r).factorial)) ≤
          lcmInterval 0 (30 * j1) * lcmInterval 0 (30 * j2) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k := by
        calc lcmInterval 0 (30 * k) *
              ((30 * r).factorial * r.factorial /
                ((15 * r).factorial * (10 * r).factorial * (6 * r).factorial))
            ≤ lcmInterval 0 (5 * k) * lcmInterval 0 (3 * k) *
                ((30 * k).factorial * k.factorial /
                  ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) :=
              Nat.le_of_dvd (mul_pos (mul_pos (lcmInterval_pos 0 (5 * k) (by omega))
                (lcmInterval_pos 0 (3 * k) (by omega))) (T30_pos k)) hdvd2
          _ ≤ lcmInterval 0 (30 * j1) * lcmInterval 0 (30 * j2) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k :=
              Nat.mul_le_mul
                (Nat.mul_le_mul (lcmInterval_zero_le_of_le_w11 h5k_le)
                  (lcmInterval_zero_le_of_le_w11 h3k_le))
                (T30_le_C30_pow k)
      -- Step 2: Plug in `T30_lower_bound r`, IH for `j1`, and `3.1`-clean bound for `j2`
      have hTr := T30_lower_bound (k := r) (by omega)
      have hIH := ih j1 hj1_lt
      have hL2 := lcmInterval_zero_thirty_mul_le_31_clean j2
      have hcomb : 10 ^ (30 * j2) * (77636318760 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ r) *
          lcmInterval 0 (30 * k) ≤
          (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r * 2 ^ 240 * 31 ^ (30 * j2) *
            (2 ^ 1200 * 3 ^ (30 * j1)) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k := by
        calc 10 ^ (30 * j2) * (77636318760 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ r) *
              lcmInterval 0 (30 * k)
            ≤ 10 ^ (30 * j2) * ((2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r *
                ((30 * r).factorial * r.factorial /
                  ((15 * r).factorial * (10 * r).factorial * (6 * r).factorial))) *
                lcmInterval 0 (30 * k) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hTr)
          _ = 10 ^ (30 * j2) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r *
                (lcmInterval 0 (30 * k) *
                  ((30 * r).factorial * r.factorial /
                    ((15 * r).factorial * (10 * r).factorial * (6 * r).factorial))) := by ring
          _ ≤ 10 ^ (30 * j2) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r *
                (lcmInterval 0 (30 * j1) * lcmInterval 0 (30 * j2) *
                  (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k) :=
              Nat.mul_le_mul_left _ hmul_le
          _ = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r * lcmInterval 0 (30 * j1) *
                (10 ^ (30 * j2) * lcmInterval 0 (30 * j2)) *
                (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k := by ring
          _ ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r * (2 ^ 1200 * 3 ^ (30 * j1)) *
                (2 ^ 240 * 31 ^ (30 * j2)) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hIH) hL2)
          _ = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r * 2 ^ 240 * 31 ^ (30 * j2) *
                (2 ^ 1200 * 3 ^ (30 * j1)) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k := by ring
      -- Step 3: Cancel `(2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ r` and lift `30 * j2` to `M2 = 21 * r + 3 * rem + 27`
      set M2 := 21 * r + 3 * rem + 27
      have hM2_eq : 30 * j2 + (M2 - 30 * j2) = M2 := by omega
      have h10_31 : 10 ^ (M2 - 30 * j2) ≤ 31 ^ (M2 - 30 * j2) := Nat.pow_le_pow_left (by omega) _
      have hcancel : 10 ^ M2 * 77636318760 * lcmInterval 0 (30 * k) ≤
          (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r * 2 ^ 240 * 31 ^ M2 *
            (2 ^ 1200 * 3 ^ (30 * j1)) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ (6 * r + rem) := by
        refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ r)
        calc 10 ^ M2 * 77636318760 * lcmInterval 0 (30 * k) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ r
            = 10 ^ (M2 - 30 * j2) *
                (10 ^ (30 * j2) * (77636318760 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ r) *
                  lcmInterval 0 (30 * k)) := by
                (conv_lhs => rw [← hM2_eq, pow_add]); ring
          _ ≤ 10 ^ (M2 - 30 * j2) *
                ((2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r * 2 ^ 240 * 31 ^ (30 * j2) *
                  (2 ^ 1200 * 3 ^ (30 * j1)) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k) :=
                Nat.mul_le_mul_left _ hcomb
          _ ≤ 31 ^ (M2 - 30 * j2) *
                ((2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r * 2 ^ 240 * 31 ^ (30 * j2) *
                  (2 ^ 1200 * 3 ^ (30 * j1)) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k) :=
                Nat.mul_le_mul_right _ h10_31
          _ = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r * 2 ^ 240 * 31 ^ M2 *
                (2 ^ 1200 * 3 ^ (30 * j1)) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ (6 * r + rem) *
                (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ r := by
                (conv_rhs => rw [← hM2_eq, pow_add])
                (conv_lhs => rw [hkr_eq, pow_add]); ring
      -- Step 4: Bound `(31^3 * C30)^rem ≤ 36^6 * (10^3 * 3^25)^rem` and `(31^21 * C30^6)^r`
      have hrem_base : 31 ^ 3 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ≤ 36 * (10 ^ 3 * 3 ^ 25) := by norm_num
      have hrem_pow : (31 ^ 3 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5)) ^ rem ≤
          36 ^ 6 * (10 ^ 3 * 3 ^ 25) ^ rem := by
        calc (31 ^ 3 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5)) ^ rem
            ≤ (36 * (10 ^ 3 * 3 ^ 25)) ^ rem := Nat.pow_le_pow_left hrem_base rem
          _ = 36 ^ rem * (10 ^ 3 * 3 ^ 25) ^ rem := by rw [mul_pow]
          _ ≤ 36 ^ 6 * (10 ^ 3 * 3 ^ 25) ^ rem :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      have hr_base : 14 * (31 ^ 21 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ 6) ≤ 10 ^ 21 * 3 ^ 175 := by
        norm_num
      have hr_pow : 14 ^ r * (31 ^ 21 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ 6) ^ r ≤
          (10 ^ 21 * 3 ^ 175) ^ r := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hr_base r
      have hexp := exp_step_lcm30_three hr_ge
      have h3_split : 30 * j1 + (175 * r + 25 * rem - 25) ≤ 30 * k := by omega
      have h3_le : 3 ^ (175 * r + 25 * rem) * 3 ^ (30 * j1) ≤ 3 ^ 25 * 3 ^ (30 * k) := by
        have hadd : (175 * r + 25 * rem - 25) + 25 = 175 * r + 25 * rem := by omega
        calc 3 ^ (175 * r + 25 * rem) * 3 ^ (30 * j1)
            = 3 ^ 25 * 3 ^ (30 * j1 + (175 * r + 25 * rem - 25)) := by
                (conv_lhs => rw [← hadd, pow_add]); rw [pow_add]; ring
          _ ≤ 3 ^ 25 * 3 ^ (30 * k) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h3_split)
      -- Step 5: Assemble and cancel `10 ^ M2 * 77636318760 * 14 ^ r * 3 ^ 25`
      refine Nat.le_of_mul_le_mul_left ?_
        (by positivity : 0 < 10 ^ M2 * 77636318760 * 14 ^ r * 3 ^ 25)
      calc 10 ^ M2 * 77636318760 * 14 ^ r * 3 ^ 25 * lcmInterval 0 (30 * k)
          = 14 ^ r * 3 ^ 25 * (10 ^ M2 * 77636318760 * lcmInterval 0 (30 * k)) := by ring
        _ ≤ 14 ^ r * 3 ^ 25 *
              ((2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r * 2 ^ 240 * 31 ^ M2 *
                (2 ^ 1200 * 3 ^ (30 * j1)) * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ (6 * r + rem)) :=
              Nat.mul_le_mul_left _ hcancel
        _ = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r * 2 ^ 240 * 31 ^ 27 * 3 ^ 25 *
              (2 ^ 1200 * 3 ^ (30 * j1)) *
              (14 ^ r * (31 ^ 21 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ 6) ^ r) *
              (31 ^ 3 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5)) ^ rem := by
              dsimp only [M2]
              rw [pow_add 31, pow_add 31, pow_add (2 ^ 14 * 3 ^ 9 * 5 ^ 5),
                  mul_pow (31 ^ 21), mul_pow (31 ^ 3),
                  ← pow_mul 31 21 r, ← pow_mul (2 ^ 14 * 3 ^ 9 * 5 ^ 5) 6 r,
                  ← pow_mul 31 3 rem]; ring
        _ ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r * 2 ^ 240 * 31 ^ 27 * 3 ^ 25 *
              (2 ^ 1200 * 3 ^ (30 * j1)) * (10 ^ 21 * 3 ^ 175) ^ r *
              (36 ^ 6 * (10 ^ 3 * 3 ^ 25) ^ rem) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hr_pow) hrem_pow
        _ = ((2 ^ 14 * 3 ^ 9 * 5 ^ 5) * r * 2 ^ 240 * 31 ^ 27 * 36 ^ 6 * 3 ^ 25) *
              (10 ^ (21 * r + 3 * rem) * 2 ^ 1200 *
                (3 ^ (175 * r + 25 * rem) * 3 ^ (30 * j1))) := by
              rw [mul_pow (10 ^ 21), mul_pow (10 ^ 3), pow_add 10, pow_add 3,
                  ← pow_mul 10 21 r, ← pow_mul 3 175 r, ← pow_mul 10 3 rem,
                  ← pow_mul 3 25 rem]; ring
        _ ≤ (77636318760 * 10 ^ 27 * 14 ^ r) *
              (10 ^ (21 * r + 3 * rem) * 2 ^ 1200 * (3 ^ 25 * 3 ^ (30 * k))) :=
              Nat.mul_le_mul hexp (Nat.mul_le_mul_left _ h3_le)
        _ = 10 ^ M2 * 77636318760 * 14 ^ r * 3 ^ 25 * (2 ^ 1200 * 3 ^ (30 * k)) := by
              dsimp only [M2]; rw [pow_add 10 (21 * r + 3 * rem) 27]; ring

-- -----------------------------------------------------------------------------
-- SECTION B: 64-PRIME `7/6` LADDER + PURE-`ℕ` NAGURA `6/5` PRIME-INTERVAL THEOREM
-- -----------------------------------------------------------------------------

/-- 64-prime explicit `norm_num` ladder covering `[32, 336600)` at ratio `7/6`:
    for every `32 ≤ x < 336600`, there exists a prime `p` with `x < p ≤ x + x / 6`. -/
private lemma exists_prime_lt_and_le_seven_sixths_below_336600 {x : ℕ}
    (hx : 32 ≤ x) (hlim : x < 336600) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x / 6 := by
  rcases lt_or_ge x 37 with hlt | hx; · exact ⟨37, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 43 with hlt | hx; · exact ⟨43, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 47 with hlt | hx; · exact ⟨47, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 53 with hlt | hx; · exact ⟨53, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 61 with hlt | hx; · exact ⟨61, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 71 with hlt | hx; · exact ⟨71, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 79 with hlt | hx; · exact ⟨79, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 89 with hlt | hx; · exact ⟨89, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 103 with hlt | hx; · exact ⟨103, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 113 with hlt | hx; · exact ⟨113, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 131 with hlt | hx; · exact ⟨131, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 151 with hlt | hx; · exact ⟨151, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 173 with hlt | hx; · exact ⟨173, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 199 with hlt | hx; · exact ⟨199, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 229 with hlt | hx; · exact ⟨229, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 263 with hlt | hx; · exact ⟨263, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 293 with hlt | hx; · exact ⟨293, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 337 with hlt | hx; · exact ⟨337, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 389 with hlt | hx; · exact ⟨389, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 449 with hlt | hx; · exact ⟨449, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 523 with hlt | hx; · exact ⟨523, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 607 with hlt | hx; · exact ⟨607, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 701 with hlt | hx; · exact ⟨701, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 811 with hlt | hx; · exact ⟨811, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 941 with hlt | hx; · exact ⟨941, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 1097 with hlt | hx; · exact ⟨1097, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 1279 with hlt | hx; · exact ⟨1279, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 1489 with hlt | hx; · exact ⟨1489, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 1733 with hlt | hx; · exact ⟨1733, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 2017 with hlt | hx; · exact ⟨2017, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 2351 with hlt | hx; · exact ⟨2351, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 2741 with hlt | hx; · exact ⟨2741, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 3191 with hlt | hx; · exact ⟨3191, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 3719 with hlt | hx; · exact ⟨3719, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 4337 with hlt | hx; · exact ⟨4337, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 5059 with hlt | hx; · exact ⟨5059, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 5897 with hlt | hx; · exact ⟨5897, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 6871 with hlt | hx; · exact ⟨6871, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 8011 with hlt | hx; · exact ⟨8011, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 9343 with hlt | hx; · exact ⟨9343, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 10891 with hlt | hx; · exact ⟨10891, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 12703 with hlt | hx; · exact ⟨12703, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 14813 with hlt | hx; · exact ⟨14813, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 17257 with hlt | hx; · exact ⟨17257, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 20129 with hlt | hx; · exact ⟨20129, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 23473 with hlt | hx; · exact ⟨23473, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 27367 with hlt | hx; · exact ⟨27367, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 31907 with hlt | hx; · exact ⟨31907, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 37223 with hlt | hx; · exact ⟨37223, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 43411 with hlt | hx; · exact ⟨43411, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 50627 with hlt | hx; · exact ⟨50627, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 59063 with hlt | hx; · exact ⟨59063, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 68903 with hlt | hx; · exact ⟨68903, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 80369 with hlt | hx; · exact ⟨80369, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 93763 with hlt | hx; · exact ⟨93763, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 109387 with hlt | hx; · exact ⟨109387, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 127609 with hlt | hx; · exact ⟨127609, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 148873 with hlt | hx; · exact ⟨148873, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 173683 with hlt | hx; · exact ⟨173683, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 202627 with hlt | hx; · exact ⟨202627, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 236387 with hlt | hx; · exact ⟨236387, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 275783 with hlt | hx; · exact ⟨275783, by norm_num, by omega, by omega⟩
  rcases lt_or_ge x 321743 with hlt | hx; · exact ⟨321743, by norm_num, by omega, by omega⟩
  exact ⟨375359, by norm_num, by omega, by omega⟩

/-- Core exponential inequality for pure-`ℕ` Nagura `6/5` (`t ≥ 748`). -/
private lemma nagura_exp_ineq {t : ℕ} (ht : 748 ≤ t) :
    (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (18 * t + 17) * 2 ^ 1200 * 3 ^ 450 * 7 <
      77636318760 * 2 * 6 ^ t := by
  induction t, ht using Nat.le_induction with
  | base =>
      have h2_3 : (2 ^ 19 : ℕ) ≤ 3 ^ 12 := by norm_num
      have hpow : (2 ^ 456 : ℕ) ≤ 3 ^ 288 := by
        calc (2 ^ 456 : ℕ) = (2 ^ 19) ^ 24 := by rw [← pow_mul]
          _ ≤ (3 ^ 12) ^ 24 := Nat.pow_le_pow_left h2_3 24
          _ = 3 ^ 288 := by rw [← pow_mul]
      have hsmall : (512 * 5 ^ 5 * 7 * (18 * 748 + 17) : ℕ) < 77636318760 * 3 := by norm_num
      have h6_748 : (6 ^ 748 : ℕ) = 2 ^ 748 * 3 ^ 748 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
      calc (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (18 * 748 + 17) * 2 ^ 1200 * 3 ^ 450 * 7
          = 2 ^ 749 * 3 ^ 459 * (2 ^ 456 * (512 * 5 ^ 5 * 7 * (18 * 748 + 17))) := by
              have h2a : (2 ^ 1200 : ℕ) = 2 ^ 749 * 2 ^ 451 := by rw [← pow_add]
              have h2b : (2 ^ 456 : ℕ) = 2 ^ 451 * 2 ^ 5 := by rw [← pow_add]
              have h2c : (2 ^ 14 : ℕ) = 512 * 2 ^ 5 := by norm_num
              have h3a : (3 ^ 459 : ℕ) = 3 ^ 450 * 3 ^ 9 := by rw [← pow_add]
              rw [h2a, h2b, h2c, h3a]
              ring
        _ ≤ 2 ^ 749 * 3 ^ 459 * (3 ^ 288 * (512 * 5 ^ 5 * 7 * (18 * 748 + 17))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
        _ < 2 ^ 749 * 3 ^ 459 * (3 ^ 288 * (77636318760 * 3)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hsmall (by positivity)) (by positivity)
        _ = 77636318760 * 2 * (2 ^ 748 * 3 ^ 748) := by
              have h2_749 : (2 ^ 749 : ℕ) = 2 ^ 748 * 2 := by rw [← pow_succ]
              have h3_748 : (3 ^ 748 : ℕ) = 3 ^ 459 * 3 ^ 288 * 3 := by rw [← pow_add, ← pow_succ]
              rw [h2_749, h3_748]
              ring
        _ = 77636318760 * 2 * 6 ^ 748 := by rw [← h6_748]
  | succ j hj ih =>
      have hlin : 18 * (j + 1) + 17 ≤ 6 * (18 * j + 17) := by omega
      calc (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (18 * (j + 1) + 17) * 2 ^ 1200 * 3 ^ 450 * 7
          ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (6 * (18 * j + 17)) * 2 ^ 1200 * 3 ^ 450 * 7 := by
              refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlin)))
        _ = 6 * ((2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (18 * j + 17) * 2 ^ 1200 * 3 ^ 450 * 7) := by ring
        _ < 6 * (77636318760 * 2 * 6 ^ j) := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ = 77636318760 * 2 * 6 ^ (j + 1) := by rw [Nat.pow_succ]; ring

/-- **Theorem (Pure-`ℕ` Nagura `6/5` Prime-Interval Bound)**:
    For EVERY `x ≥ 25`, there exists a prime `p` with `x < p ∧ p ≤ x + x / 5`. -/
private lemma exists_prime_lt_and_le_six_fifths {x : ℕ} (hx : 25 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x / 5 := by
  by_cases hsmall : x < 336600
  · by_cases hx32 : 32 ≤ x
    · obtain ⟨p, hp, hgt, hle⟩ := exists_prime_lt_and_le_seven_sixths_below_336600 hx32 hsmall
      exact ⟨p, hp, hgt, by omega⟩
    · rcases lt_or_ge x 29 with hlt | hx; · exact ⟨29, by norm_num, by omega, by omega⟩
      rcases lt_or_ge x 31 with hlt | hx; · exact ⟨31, by norm_num, by omega, by omega⟩
      exact ⟨37, by norm_num, by omega, by omega⟩
  · -- Analytic-free pure-`ℕ` Chebyshev-30 proof for `x ≥ 336600`
    by_contra hnone
    set k := (x + x / 5) / 30
    set t := k / 18
    set rem := k % 18
    set m := x / 30 + 1
    have hk_ge : 13464 ≤ k := by dsimp only [k]; omega
    have ht_ge : 748 ≤ t := by dsimp only [t]; omega
    have hrem_lt : rem < 18 := Nat.mod_lt k (by omega)
    have hk_eq : k = 18 * t + rem := (Nat.div_add_mod k 18).symm
    have h30k_le : 30 * k ≤ x + x / 5 := by dsimp only [k]; omega
    have h30k_lt : 30 * k < 2 * x := by omega
    have hx_le_30m : x ≤ 30 * m := by dsimp only [m]; omega
    have h30m_le : 30 * m ≤ 450 * t + 450 := by dsimp only [m, k, t]; omega
    have hs_le : Nat.sqrt (30 * k) ≤ t + 1 := by
      by_contra hgt
      have h1 : t + 2 ≤ Nat.sqrt (30 * k) := by omega
      have h2 : (t + 2) * (t + 2) ≤ 30 * k := Nat.le_sqrt.mp h1
      nlinarith
    have hno30k : ∀ p : ℕ, p.Prime → x < p → ¬ p ≤ 30 * k := by
      intro p hp hxp hp30k
      exact hnone ⟨p, hp, hxp, le_trans hp30k h30k_le⟩
    have hdvd := T30_dvd_lcmInterval_mul_sqrt (by omega) (by omega) h30k_lt hno30k
    have hT_le : ((30 * k).factorial * k.factorial /
        ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial)) ≤
        lcmInterval 0 (30 * m) * lcmInterval 0 (t + 1) := by
      calc ((30 * k).factorial * k.factorial /
            ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial))
          ≤ lcmInterval 0 x * lcmInterval 0 (Nat.sqrt (30 * k)) :=
              Nat.le_of_dvd (mul_pos (lcmInterval_zero_pos_w11 x)
                (lcmInterval_zero_pos_w11 (Nat.sqrt (30 * k)))) hdvd
        _ ≤ lcmInterval 0 (30 * m) * lcmInterval 0 (t + 1) :=
              Nat.mul_le_mul (lcmInterval_zero_le_of_le_w11 hx_le_30m)
                (lcmInterval_zero_le_of_le_w11 hs_le)
    have hT_low := T30_lower_bound (k := k) (by omega)
    have hLm := lcmInterval_zero_thirty_mul_le_three_pow m
    have hLs := two_pow_mul_lcmInterval_zero_le_seven_pow (t + 1)
    have hC30_drop : (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ (18 * t) ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k := by
      rw [hk_eq, pow_add]
      exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow rem _ (by positivity))
    have h3_lift : 3 ^ (30 * m) ≤ 3 ^ (450 * t + 450) :=
      Nat.pow_le_pow_right (by omega) h30m_le
    have hcomb : 2 ^ (t + 1) * (77636318760 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ (18 * t)) ≤
        (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (18 * t + 17) * 2 ^ 1200 * 3 ^ (450 * t + 450) * 7 ^ (t + 1) := by
      calc 2 ^ (t + 1) * (77636318760 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ (18 * t))
          ≤ 2 ^ (t + 1) * (77636318760 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ k) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hC30_drop)
        _ ≤ 2 ^ (t + 1) * ((2 ^ 14 * 3 ^ 9 * 5 ^ 5) * k *
              ((30 * k).factorial * k.factorial /
                ((15 * k).factorial * (10 * k).factorial * (6 * k).factorial))) :=
              Nat.mul_le_mul_left _ hT_low
        _ ≤ 2 ^ (t + 1) * ((2 ^ 14 * 3 ^ 9 * 5 ^ 5) * k *
              (lcmInterval 0 (30 * m) * lcmInterval 0 (t + 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT_le)
        _ = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * k * lcmInterval 0 (30 * m) *
              (2 ^ (t + 1) * lcmInterval 0 (t + 1)) := by ring
        _ ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * k * (2 ^ 1200 * 3 ^ (30 * m)) * 7 ^ (t + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hLm) hLs
        _ ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (18 * t + 17) * (2 ^ 1200 * 3 ^ (450 * t + 450)) *
              7 ^ (t + 1) := by
              refine Nat.mul_le_mul_right _ ?_
              exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
                (Nat.mul_le_mul_left _ h3_lift)
        _ = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (18 * t + 17) * 2 ^ 1200 *
              3 ^ (450 * t + 450) * 7 ^ (t + 1) := by ring
    have hbase : 6 * (3 ^ 450 * 7) ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ 18 * 2 := by
      have hstep1 : (3 ^ 16 * 1189 : ℕ) ≤ 2 ^ 14 * 5 ^ 5 * 1000 := by norm_num
      have hstep1_pow : (3 ^ 288 * 1189 ^ 18 : ℕ) ≤ (2 ^ 14 * 5 ^ 5) ^ 18 * 1000 ^ 18 := by
        calc (3 ^ 288 * 1189 ^ 18 : ℕ) = (3 ^ 16 * 1189) ^ 18 := by rw [mul_pow, ← pow_mul]
          _ ≤ (2 ^ 14 * 5 ^ 5 * 1000) ^ 18 := Nat.pow_le_pow_left hstep1 18
          _ = (2 ^ 14 * 5 ^ 5) ^ 18 * 1000 ^ 18 := mul_pow _ _ 18
      have hstep2 : (1000 ^ 3 * 168 : ℕ) ≤ 1189 ^ 3 * 100 := by norm_num
      have hstep2_pow : (1000 ^ 18 * 168 ^ 6 : ℕ) ≤ 1189 ^ 18 * 100 ^ 6 := by
        calc (1000 ^ 18 * 168 ^ 6 : ℕ) = (1000 ^ 3 * 168) ^ 6 := by rw [mul_pow, ← pow_mul]
          _ ≤ (1189 ^ 3 * 100) ^ 6 := Nat.pow_le_pow_left hstep2 6
          _ = 1189 ^ 18 * 100 ^ 6 := by rw [mul_pow, ← pow_mul]
      have hstep3 : (21 * 100 ^ 6 : ℕ) ≤ 168 ^ 6 := by norm_num
      have hcore : (21 * 3 ^ 288 : ℕ) ≤ (2 ^ 14 * 5 ^ 5) ^ 18 := by
        refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 1189 ^ 18 * 100 ^ 6 * 1000 ^ 18 * 168 ^ 6)
        calc (21 * 3 ^ 288) * (1189 ^ 18 * 100 ^ 6 * 1000 ^ 18 * 168 ^ 6)
            = (21 * 100 ^ 6) * (3 ^ 288 * 1189 ^ 18) * (1000 ^ 18 * 168 ^ 6) := by ring
          _ ≤ 168 ^ 6 * ((2 ^ 14 * 5 ^ 5) ^ 18 * 1000 ^ 18) * (1189 ^ 18 * 100 ^ 6) :=
              Nat.mul_le_mul (Nat.mul_le_mul hstep3 hstep1_pow) hstep2_pow
          _ = (2 ^ 14 * 5 ^ 5) ^ 18 * (1189 ^ 18 * 100 ^ 6 * 1000 ^ 18 * 168 ^ 6) := by ring
      calc 6 * (3 ^ 450 * 7)
          = 2 * 3 ^ 162 * (21 * 3 ^ 288) := by
              rw [show (3 ^ 450 : ℕ) = 3 ^ 162 * 3 ^ 288 by rw [← pow_add]]
              ring
        _ ≤ 2 * 3 ^ 162 * (2 ^ 14 * 5 ^ 5) ^ 18 := Nat.mul_le_mul_left _ hcore
        _ = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ 18 * 2 := by
              rw [mul_pow, mul_pow, mul_pow, show (3 ^ 9) ^ 18 = 3 ^ 162 by rw [← pow_mul]]
              ring
    have hbase_t : 6 ^ t * (3 ^ 450 * 7) ^ t ≤ ((2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ 18 * 2) ^ t := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hbase t
    have hfinal : 77636318760 * 2 * 6 ^ t ≤
        (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (18 * t + 17) * 2 ^ 1200 * 3 ^ 450 * 7 := by
      refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (3 ^ 450 * 7) ^ t)
      calc 77636318760 * 2 * 6 ^ t * (3 ^ 450 * 7) ^ t
          = 77636318760 * 2 * (6 ^ t * (3 ^ 450 * 7) ^ t) := by ring
        _ ≤ 77636318760 * 2 * ((2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ 18 * 2) ^ t :=
              Nat.mul_le_mul_left _ hbase_t
        _ = 2 ^ (t + 1) * (77636318760 * (2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ (18 * t)) := by
              rw [pow_succ 2 t, mul_pow ((2 ^ 14 * 3 ^ 9 * 5 ^ 5) ^ 18) 2 t,
                  ← pow_mul (2 ^ 14 * 3 ^ 9 * 5 ^ 5) 18 t]; ring
        _ ≤ (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (18 * t + 17) * 2 ^ 1200 *
              3 ^ (450 * t + 450) * 7 ^ (t + 1) := hcomb
        _ = (2 ^ 14 * 3 ^ 9 * 5 ^ 5) * (18 * t + 17) * 2 ^ 1200 * 3 ^ 450 * 7 *
              (3 ^ 450 * 7) ^ t := by
              rw [pow_add, pow_succ, mul_pow, ← pow_mul]; ring
    have hcontra := nagura_exp_ineq ht_ge
    omega

-- -----------------------------------------------------------------------------
-- SECTION C: PURE-`ℕ` PAIRING AM-GM CEILINGS AND `5 * k < 4 * n` (`k ≥ 7`)
-- -----------------------------------------------------------------------------

/-- Involution identity on `Ioc a (a + k)`: reversing the interval preserves the product. -/
private lemma prod_Ioc_rev (a k : ℕ) :
    (Ioc a (a + k)).prod (fun x => 2 * a + k + 1 - x) = (Ioc a (a + k)).prod id := by
  refine Finset.prod_bij (fun x _ => 2 * a + k + 1 - x) ?_ ?_ ?_ ?_
  · intro x hx; have hx' := mem_Ioc.mp hx; simp only [mem_Ioc]; omega
  · intro x₁ hx₁ x₂ hx₂ h
    have hx₁' := mem_Ioc.mp hx₁; have hx₂' := mem_Ioc.mp hx₂; omega
  · intro y hy; have hy' := mem_Ioc.mp hy
    exact ⟨2 * a + k + 1 - y, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

/-- Pure-`ℕ` pairing AM-GM upper bound: `2 ^ k * ∏_{x ∈ (n, n+k]} x ≤ (2 * n + k + 1) ^ k`. -/
private lemma prod_Ioc_pairing_upper (n k : ℕ) :
    2 ^ k * (Ioc n (n + k)).prod id ≤ (2 * n + k + 1) ^ k := by
  have hsq : (2 ^ k * (Ioc n (n + k)).prod id) ^ 2 ≤ ((2 * n + k + 1) ^ k) ^ 2 := by
    calc (2 ^ k * (Ioc n (n + k)).prod id) ^ 2
        = (Ioc n (n + k)).prod (fun _ => 4) *
            ((Ioc n (n + k)).prod id *
              (Ioc n (n + k)).prod (fun x => 2 * n + k + 1 - x)) := by
            rw [prod_Ioc_rev n k, Finset.prod_const, Nat.card_Ioc, add_tsub_cancel_left,
                mul_pow, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm 2 k]; ring
      _ = (Ioc n (n + k)).prod (fun x => 4 * (x * (2 * n + k + 1 - x))) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; rfl
      _ ≤ (Ioc n (n + k)).prod (fun _ => (2 * n + k + 1) ^ 2) := by
            refine Finset.prod_le_prod' fun x hx => ?_
            have hx' := mem_Ioc.mp hx
            set y := 2 * n + k + 1 - x
            have hxy : x + y = 2 * n + k + 1 := by omega
            rw [← hxy]
            rcases le_total x y with hle | hle
            · have hy : y = x + (y - x) := (Nat.add_sub_cancel' hle).symm
              have hid : 4 * (x * (x + (y - x))) + (y - x) ^ 2 = (x + (x + (y - x))) ^ 2 := by ring
              rw [hy, ← hid]; exact Nat.le_add_right _ _
            · have hx0 : x = y + (x - y) := (Nat.add_sub_cancel' hle).symm
              have hid : 4 * ((y + (x - y)) * y) + (x - y) ^ 2 = ((y + (x - y)) + y) ^ 2 := by ring
              rw [hx0, ← hid]; exact Nat.le_add_right _ _
      _ = ((2 * n + k + 1) ^ k) ^ 2 := by
            rw [Finset.prod_const, Nat.card_Ioc, add_tsub_cancel_left, ← pow_mul, ← pow_mul,
                mul_comm 2 k]
  exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hsq

/-- Pure-`ℕ` pairing lower bound: `((m + 1) * (m + k)) ^ k < (∏_{x ∈ (m, m+k]} x) ^ 2`
    for all `k ≥ 3`. -/
private lemma prod_Ioc_pairing_lower (m k : ℕ) (hk : 3 ≤ k) :
    ((m + 1) * (m + k)) ^ k < ((Ioc m (m + k)).prod id) ^ 2 := by
  have hprod_sq : ((Ioc m (m + k)).prod id) ^ 2 =
      (Ioc m (m + k)).prod (fun x => x * (2 * m + k + 1 - x)) := by
    calc ((Ioc m (m + k)).prod id) ^ 2
        = (Ioc m (m + k)).prod id * (Ioc m (m + k)).prod id := sq _
      _ = (Ioc m (m + k)).prod id * (Ioc m (m + k)).prod (fun x => 2 * m + k + 1 - x) := by
            rw [prod_Ioc_rev m k]
      _ = (Ioc m (m + k)).prod (fun x => x * (2 * m + k + 1 - x)) := by
            rw [← Finset.prod_mul_distrib]; rfl
  rw [hprod_sq]
  have hmem : m + 2 ∈ Ioc m (m + k) := mem_Ioc.mpr ⟨by omega, by omega⟩
  have hterm_ge : ∀ x ∈ Ioc m (m + k), (m + 1) * (m + k) ≤ x * (2 * m + k + 1 - x) := by
    intro x hx
    have hx' := mem_Ioc.mp hx
    set i := x - (m + 1)
    set j := m + k - x
    have hxeq : x = m + 1 + i := by omega
    have hyeq : 2 * m + k + 1 - x = m + 1 + j := by omega
    have hij : m + k = m + 1 + (i + j) := by omega
    rw [hyeq, hxeq, hij]
    nlinarith
  have hstrict : (m + 1) * (m + k) < (m + 2) * (2 * m + k + 1 - (m + 2)) := by
    have hsub : 2 * m + k + 1 - (m + 2) = m + k - 1 := by omega
    rw [hsub]
    have hkm : m + k = (m + k - 1) + 1 := by omega
    nlinarith
  have hrest_ge : ((m + 1) * (m + k)) ^ (k - 1) ≤
      ((Ioc m (m + k)).erase (m + 2)).prod (fun x => x * (2 * m + k + 1 - x)) := by
    calc ((m + 1) * (m + k)) ^ (k - 1)
        = ((Ioc m (m + k)).erase (m + 2)).prod (fun _ => (m + 1) * (m + k)) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem hmem, Nat.card_Ioc,
                add_tsub_cancel_left]
      _ ≤ ((Ioc m (m + k)).erase (m + 2)).prod (fun x => x * (2 * m + k + 1 - x)) :=
            Finset.prod_le_prod' fun x hx => hterm_ge x (Finset.mem_of_mem_erase hx)
  have hrest_pos : 0 < ((Ioc m (m + k)).erase (m + 2)).prod (fun x => x * (2 * m + k + 1 - x)) :=
    lt_of_lt_of_le (by positivity) hrest_ge
  rw [← Finset.mul_prod_erase (Ioc m (m + k)) (fun x => x * (2 * m + k + 1 - x)) hmem]
  have hkm : k = (k - 1) + 1 := by omega
  have hpow_split : ((m + 1) * (m + k)) ^ k =
      ((m + 1) * (m + k)) * ((m + 1) * (m + k)) ^ (k - 1) := by
    calc ((m + 1) * (m + k)) ^ k
        = ((m + 1) * (m + k)) ^ (k - 1 + 1) := by rw [← hkm]
      _ = ((m + 1) * (m + k)) ^ (k - 1) * ((m + 1) * (m + k)) := Nat.pow_succ _ _
      _ = ((m + 1) * (m + k)) * ((m + 1) * (m + k)) ^ (k - 1) := mul_comm _ _
  rw [hpow_split]
  exact Nat.mul_lt_mul_of_lt_of_le hstrict hrest_ge hrest_pos

/-- Extracted product-divisibility ceiling from `collision_linear_ceiling_sharp`:
    `∏_{x ∈ (m, m+k]} x ≤ lcmInterval 0 (k - 1) * ∏_{x ∈ (n, n+k]} x`. -/
private lemma collision_prod_le_lcm_mul_prod {m n k : ℕ} (hk : 2 ≤ k) (hd : n + k ≤ m)
    (heq : lcmInterval m k = lcmInterval n k) :
    (Ioc m (m + k)).prod id ≤ lcmInterval 0 (k - 1) * (Ioc n (n + k)).prod id := by
  have hkpos : 0 < k := by omega
  have hPm_pos : 0 < (Ioc m (m + k)).prod id :=
    Finset.prod_pos fun x hx => mem_lcmInterval_Ioc_pos hx
  have hPn_pos : 0 < (Ioc n (n + k)).prod id :=
    Finset.prod_pos fun x hx => mem_lcmInterval_Ioc_pos hx
  have hL_pos : 0 < lcmInterval n k := lcmInterval_pos n k hkpos
  have hLk_pos : 0 < lcmInterval 0 (k - 1) := lcmInterval_pos 0 (k - 1) (by omega)
  have hdvd : (Ioc m (m + k)).prod id ∣ (Ioc n (n + k)).prod id * lcmInterval 0 (k - 1) := by
    refine (Nat.factorization_le_iff_dvd hPm_pos.ne' (mul_ne_zero hPn_pos.ne' hLk_pos.ne')).1 fun p => ?_
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul hPn_pos.ne' hLk_pos.ne', Finsupp.add_apply,
          factorization_lcmInterval_zero (k - 1) p (by omega) hp]
      have hfp : ∀ s : ℕ, ((Ioc s (s + k)).prod id).factorization p =
          ∑ x ∈ Ioc s (s + k), x.factorization p := fun s => by
        have h := Nat.factorization_prod (S := Ioc s (s + k)) (g := id)
          (fun a ha => (mem_lcmInterval_Ioc_pos (n := s) (k := k) ha).ne')
        simpa [Finsupp.finsetSum_apply] using congrArg (fun f => f p) h
      rw [hfp m, hfp n]
      set B := (m + k) + 1
      have hlayer : ∀ s ≤ m, ∑ x ∈ Ioc s (s + k), x.factorization p =
          ∑ r ∈ Ico 1 B, #{x ∈ Ioc s (s + k) | p ^ r ∣ x} := by
        intro s hs
        have h1 : ∀ x ∈ Ioc s (s + k), x.factorization p =
            ∑ r ∈ Ico 1 B, if p ^ r ∣ x then 1 else 0 := by
          intro x hx
          have hxpos : 0 < x := mem_lcmInterval_Ioc_pos hx
          have hxlt : x.factorization p < B := by
            have hpow : p ^ x.factorization p ≤ x := Nat.le_of_dvd hxpos (Nat.ordProj_dvd x p)
            have h2 : x.factorization p < p ^ x.factorization p := Nat.lt_pow_self hp.one_lt
            have hx_le : x ≤ m + k := by have := (mem_Ioc.mp hx).2; omega
            omega
          have hset : {r ∈ Ico 1 B | p ^ r ∣ x} = Icc 1 (x.factorization p) := by
            ext r; simp only [mem_filter, mem_Ico, mem_Icc, hp.pow_dvd_iff_le_factorization hxpos.ne']
            omega
          have hcard : #{r ∈ Ico 1 B | p ^ r ∣ x} = x.factorization p := by
            rw [hset, Nat.card_Icc]; omega
          simpa [sum_boole] using hcard.symm
        calc ∑ x ∈ Ioc s (s + k), x.factorization p
            = ∑ x ∈ Ioc s (s + k), ∑ r ∈ Ico 1 B, if p ^ r ∣ x then 1 else 0 :=
                Finset.sum_congr rfl h1
          _ = ∑ r ∈ Ico 1 B, ∑ x ∈ Ioc s (s + k), if p ^ r ∣ x then 1 else 0 :=
                Finset.sum_comm
          _ = ∑ r ∈ Ico 1 B, #{x ∈ Ioc s (s + k) | p ^ r ∣ x} := by
                refine Finset.sum_congr rfl fun r _ => by simp [sum_boole]
      rw [hlayer m le_rfl, hlayer n (by omega)]
      have hterm : ∀ r ∈ Ico 1 B,
          #{x ∈ Ioc m (m + k) | p ^ r ∣ x} ≤
            #{x ∈ Ioc n (n + k) | p ^ r ∣ x} + if r ≤ Nat.log p (k - 1) then 1 else 0 := by
        intro r hr
        by_cases hle : r ≤ Nat.log p (k - 1)
        · simp only [hle, ↓reduceIte]
          exact card_Ioc_dvd_le_add_one m n k (p ^ r) (pow_pos hp.pos r)
        · simp only [hle, ↓reduceIte, add_zero]
          have hpow_ge : k ≤ p ^ r := by
            have : k - 1 < p ^ r := by
              by_contra hle'
              push_neg at hle'
              exact hle ((Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hle')
            omega
          have hcard_le1 : ∀ s, #{x ∈ Ioc s (s + k) | p ^ r ∣ x} ≤ 1 := by
            intro s
            refine Finset.card_le_one.mpr fun a ha b hb => ?_
            simp only [mem_filter, mem_Ioc] at ha hb
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hd' : p ^ r ∣ b - a := Nat_dvd_sub (by omega) hb.2 ha.2
              have := Nat.le_of_dvd (by omega) hd'; omega
            · have hd' : p ^ r ∣ a - b := Nat_dvd_sub (by omega) ha.2 hb.2
              have := Nat.le_of_dvd (by omega) hd'; omega
          by_cases hm0 : #{x ∈ Ioc m (m + k) | p ^ r ∣ x} = 0
          · omega
          · have hm1 : #{x ∈ Ioc m (m + k) | p ^ r ∣ x} ≤ 1 := hcard_le1 m
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #{x ∈ Ioc m (m + k) | p ^ r ∣ x})
            simp only [mem_filter] at hx
            have hdvd_m : p ^ r ∣ lcmInterval m k := dvd_trans hx.2 (Finset.dvd_lcm hx.1)
            rw [heq] at hdvd_m
            have hfac_n : r ≤ (lcmInterval n k).factorization p :=
              (hp.pow_dvd_iff_le_factorization hL_pos.ne').mp hdvd_m
            obtain ⟨y, hy, hysup⟩ := Finset.exists_mem_eq_sup (Ioc n (n + k))
              (Ioc_nonempty_of_pos_length n k hkpos) (fun z => z.factorization p)
            rw [factorization_lcmInterval n k p hkpos, hysup] at hfac_n
            have hy_dvd : p ^ r ∣ y :=
              (hp.pow_dvd_iff_le_factorization (mem_lcmInterval_Ioc_pos hy).ne').mpr hfac_n
            have hn_pos : 0 < #{x ∈ Ioc n (n + k) | p ^ r ∣ x} :=
              Finset.card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hy_dvd⟩⟩
            omega
      have hlog_lt : Nat.log p (k - 1) < B := by
        have h1 : p ^ Nat.log p (k - 1) ≤ k - 1 := Nat.pow_log_le_self p (by omega)
        have h2 : Nat.log p (k - 1) < p ^ Nat.log p (k - 1) := Nat.lt_pow_self hp.one_lt
        omega
      have hcard_log : ∑ r ∈ Ico 1 B, (if r ≤ Nat.log p (k - 1) then 1 else 0) = Nat.log p (k - 1) := by
        have hset : {r ∈ Ico 1 B | r ≤ Nat.log p (k - 1)} = Icc 1 (Nat.log p (k - 1)) := by
          ext r; simp only [mem_filter, mem_Ico, mem_Icc]; omega
        have hcard : #{r ∈ Ico 1 B | r ≤ Nat.log p (k - 1)} = Nat.log p (k - 1) := by
          rw [hset, Nat.card_Icc]; omega
        simpa [sum_boole] using hcard
      calc ∑ r ∈ Ico 1 B, #{x ∈ Ioc m (m + k) | p ^ r ∣ x}
          ≤ ∑ r ∈ Ico 1 B, (#{x ∈ Ioc n (n + k) | p ^ r ∣ x} + if r ≤ Nat.log p (k - 1) then 1 else 0) :=
              Finset.sum_le_sum hterm
        _ = (∑ r ∈ Ico 1 B, #{x ∈ Ioc n (n + k) | p ^ r ∣ x}) + Nat.log p (k - 1) := by
              rw [Finset.sum_add_distrib, hcard_log]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [mul_comm]
  exact Nat.le_of_dvd (mul_pos hPn_pos hLk_pos) hdvd

/-- Universal pairing ceiling (all `k ≥ 3`): `16 * (m + 1) * (m + k) < 49 * (2 * n + k + 1) ^ 2`. -/
private lemma collision_pairing_ceiling_seven_half {m n k : ℕ} (hk : 3 ≤ k) (hd : n + k ≤ m)
    (heq : lcmInterval m k = lcmInterval n k) :
    16 * (m + 1) * (m + k) < 49 * (2 * n + k + 1) ^ 2 := by
  have hP := collision_prod_le_lcm_mul_prod (by omega) hd heq
  have hlow := prod_Ioc_pairing_lower m k hk
  have hhigh := prod_Ioc_pairing_upper n k
  have hL7 := two_pow_mul_lcmInterval_zero_le_seven_pow (k - 1)
  have hL7k : 2 ^ k * lcmInterval 0 (k - 1) ≤ 7 ^ k := by
    have hkm : k = (k - 1) + 1 := by omega
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      calc 2 ^ k = 2 ^ (k - 1 + 1) := by rw [← hkm]
        _ = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
        _ = 2 * 2 ^ (k - 1) := mul_comm _ _
    have h7k : 7 ^ k = 7 * 7 ^ (k - 1) := by
      calc 7 ^ k = 7 ^ (k - 1 + 1) := by rw [← hkm]
        _ = 7 ^ (k - 1) * 7 := Nat.pow_succ 7 (k - 1)
        _ = 7 * 7 ^ (k - 1) := mul_comm _ _
    calc 2 ^ k * lcmInterval 0 (k - 1)
        = 2 * (2 ^ (k - 1) * lcmInterval 0 (k - 1)) := by rw [h2k]; ring
      _ ≤ 2 * 7 ^ (k - 1) := Nat.mul_le_mul_left _ hL7
      _ ≤ 7 * 7 ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 7 ^ k := h7k.symm
  have hpow_lt : (16 * (m + 1) * (m + k)) ^ k < (49 * (2 * n + k + 1) ^ 2) ^ k := by
    calc (16 * (m + 1) * (m + k)) ^ k
        = (2 ^ k) ^ 2 * (2 ^ k) ^ 2 * ((m + 1) * (m + k)) ^ k := by
            rw [mul_assoc, mul_pow, show (16 : ℕ) = 2 ^ 2 * 2 ^ 2 by rfl, mul_pow,
                ← pow_mul, ← pow_mul, mul_comm 2 k]
      _ < (2 ^ k) ^ 2 * (2 ^ k) ^ 2 * ((Ioc m (m + k)).prod id) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hlow (by positivity)
      _ ≤ (2 ^ k) ^ 2 * (2 ^ k) ^ 2 * (lcmInterval 0 (k - 1) * (Ioc n (n + k)).prod id) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP 2)
      _ = (2 ^ k * lcmInterval 0 (k - 1)) ^ 2 * (2 ^ k * (Ioc n (n + k)).prod id) ^ 2 := by ring
      _ ≤ (7 ^ k) ^ 2 * ((2 * n + k + 1) ^ k) ^ 2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hL7k 2) (Nat.pow_le_pow_left hhigh 2)
      _ = (49 * (2 * n + k + 1) ^ 2) ^ k := by
            rw [mul_pow, show (49 : ℕ) = 7 ^ 2 by rfl, ← pow_mul, ← pow_mul,
                ← pow_mul, ← pow_mul, mul_comm 2 k]
  by_contra hge
  exact not_le_of_gt hpow_lt (Nat.pow_le_pow_left (by omega) k)

/-- Asymptotic `3.1`-base LCM bound for `k ≥ 27390`:
    `10 ^ k * lcmInterval 0 (k - 1) ≤ 31 ^ k`. -/
private lemma ten_pow_mul_lcmInterval_le_31_pow {k : ℕ} (hk : 27390 ≤ k) :
    10 ^ k * lcmInterval 0 (k - 1) ≤ 31 ^ k := by
  set j := (k + 28) / 30
  have hkm_le : k - 1 ≤ 30 * j := by dsimp only [j]; omega
  have h30j_le : 30 * j ≤ k + 28 := by dsimp only [j]; omega
  have hL3 := lcmInterval_zero_thirty_mul_le_three_pow j
  have h3_28 : 3 ^ 28 ≤ 2 ^ 45 := by norm_num
  have h30_22 : 2 * 30 ^ 22 ≤ 31 ^ 22 := by norm_num
  have h2_1245 : 2 ^ 1245 * 30 ^ 27390 ≤ 31 ^ 27390 := by
    calc 2 ^ 1245 * 30 ^ 27390
        = 2 ^ 1245 * (30 ^ 22) ^ 1245 := by rw [← pow_mul, show 22 * 1245 = 27390 by norm_num]
      _ = (2 * 30 ^ 22) ^ 1245 := (mul_pow 2 (30 ^ 22) 1245).symm
      _ ≤ (31 ^ 22) ^ 1245 := Nat.pow_le_pow_left h30_22 1245
      _ = 31 ^ 27390 := by rw [← pow_mul, show 22 * 1245 = 27390 by norm_num]
  have hsub : 27390 + (k - 27390) = k := by omega
  have h30_31 : 30 ^ (k - 27390) ≤ 31 ^ (k - 27390) := Nat.pow_le_pow_left (by omega) _
  calc 10 ^ k * lcmInterval 0 (k - 1)
      ≤ 10 ^ k * lcmInterval 0 (30 * j) :=
          Nat.mul_le_mul_left _ (lcmInterval_zero_le_of_le_w11 hkm_le)
    _ ≤ 10 ^ k * (2 ^ 1200 * 3 ^ (30 * j)) := Nat.mul_le_mul_left _ hL3
    _ ≤ 10 ^ k * (2 ^ 1200 * 3 ^ (k + 28)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h30j_le))
    _ = 2 ^ 1200 * 3 ^ 28 * 30 ^ k := by
          rw [pow_add, show (30 : ℕ) = 10 * 3 by rfl, mul_pow]; ring
    _ ≤ 2 ^ 1200 * 2 ^ 45 * 30 ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3_28)
    _ = (2 ^ 1245 * 30 ^ 27390) * 30 ^ (k - 27390) := by
          have h2_eq : (2 : ℕ) ^ 1200 * 2 ^ 45 = 2 ^ 1245 := by rw [← pow_add]
          have h30_eq : (30 : ℕ) ^ k = 30 ^ 27390 * 30 ^ (k - 27390) := by rw [← pow_add, hsub]
          rw [h2_eq, h30_eq]; ring
    _ ≤ 31 ^ 27390 * 31 ^ (k - 27390) := Nat.mul_le_mul h2_1245 h30_31
    _ = 31 ^ k := by rw [← pow_add, hsub]

/-- Sharpened pairing ceiling (`k ≥ 27390`): `400 * (m + 1) * (m + k) < 961 * (2 * n + k + 1) ^ 2`. -/
private lemma collision_pairing_ceiling_31 {m n k : ℕ} (hk : 27390 ≤ k) (hd : n + k ≤ m)
    (heq : lcmInterval m k = lcmInterval n k) :
    400 * (m + 1) * (m + k) < 961 * (2 * n + k + 1) ^ 2 := by
  have hP := collision_prod_le_lcm_mul_prod (by omega) hd heq
  have hlow := prod_Ioc_pairing_lower m k (by omega)
  have hhigh := prod_Ioc_pairing_upper n k
  have hL31 := ten_pow_mul_lcmInterval_le_31_pow hk
  have hpow_lt : (400 * (m + 1) * (m + k)) ^ k < (961 * (2 * n + k + 1) ^ 2) ^ k := by
    calc (400 * (m + 1) * (m + k)) ^ k
        = (10 ^ k) ^ 2 * (2 ^ k) ^ 2 * ((m + 1) * (m + k)) ^ k := by
            rw [mul_assoc, mul_pow, show (400 : ℕ) = 10 ^ 2 * 2 ^ 2 by rfl, mul_pow,
                ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2 k]
      _ < (10 ^ k) ^ 2 * (2 ^ k) ^ 2 * ((Ioc m (m + k)).prod id) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left hlow (by positivity)
      _ ≤ (10 ^ k) ^ 2 * (2 ^ k) ^ 2 * (lcmInterval 0 (k - 1) * (Ioc n (n + k)).prod id) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP 2)
      _ = (10 ^ k * lcmInterval 0 (k - 1)) ^ 2 * (2 ^ k * (Ioc n (n + k)).prod id) ^ 2 := by ring
      _ ≤ (31 ^ k) ^ 2 * ((2 * n + k + 1) ^ k) ^ 2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hL31 2) (Nat.pow_le_pow_left hhigh 2)
      _ = (961 * (2 * n + k + 1) ^ 2) ^ k := by
            rw [mul_pow, show (961 : ℕ) = 31 ^ 2 by rfl, ← pow_mul, ← pow_mul,
                ← pow_mul, ← pow_mul, mul_comm 2 k]
  by_contra hge
  exact not_le_of_gt hpow_lt (Nat.pow_le_pow_left (by omega) k)

/-- **Main Theorem (Unconditional `5 * k < 4 * n` for ALL `k ≥ 7`)**:
    Upgrades `k < 7 * n` to `5 * k < 4 * n` (`n > 1.25 * k`, `~8.75×` sharper for every `k ≥ 7`),
    combining pure-`ℕ` Nagura `6/5`, the 64-prime `7/6` ladder, pairing AM-GM ceilings,
    and `collision_Ioc_prime_power_free`. -/
private lemma collision_five_mul_k_lt_four_mul_n {m n k : ℕ} (hk : 7 ≤ k) (hd : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    5 * k < 4 * n := by
  by_contra hle
  have h4n : 4 * n ≤ 5 * k := Nat.le_of_not_lt hle
  have hprime : ∃ p : ℕ, p.Prime ∧ p ∈ Ioc m (m + k) := by
    by_cases hm32 : 32 ≤ m
    · by_cases hkbig : 27390 ≤ k
      · have hceil := collision_pairing_ceiling_31 hkbig hd heq
        have hm_le_5k : m ≤ 5 * k := by
          by_contra hmgt
          have hm5 : 5 * k + 1 ≤ m := by omega
          have h1 : 1600 * (5 * k + 2) * (6 * k + 1) ≤ 1600 * (m + 1) * (m + k) := by nlinarith
          have h2 : 1600 * (m + 1) * (m + k) < 961 * (4 * n + 2 * k + 2) ^ 2 := by nlinarith
          have h3 : 961 * (4 * n + 2 * k + 2) ^ 2 ≤ 961 * (7 * k + 2) ^ 2 := by nlinarith
          nlinarith
        obtain ⟨p, hp, hgt, hple⟩ := exists_prime_lt_and_le_six_fifths (by omega : 25 ≤ m)
        exact ⟨p, hp, mem_Ioc.mpr ⟨hgt, by omega⟩⟩
      · have hceil := collision_pairing_ceiling_seven_half (by omega) hd heq
        have hm_le_6k : m ≤ 6 * k := by
          by_contra hmgt
          have hm6 : 6 * k + 1 ≤ m := by omega
          have h1 : 64 * (6 * k + 2) * (7 * k + 1) ≤ 64 * (m + 1) * (m + k) := by nlinarith
          have h2 : 64 * (m + 1) * (m + k) < 49 * (4 * n + 2 * k + 2) ^ 2 := by nlinarith
          have h3 : 49 * (4 * n + 2 * k + 2) ^ 2 ≤ 49 * (7 * k + 2) ^ 2 := by nlinarith
          nlinarith
        have hm_lt : m < 336600 := by omega
        obtain ⟨p, hp, hgt, hple⟩ :=
          exists_prime_lt_and_le_seven_sixths_below_336600 hm32 hm_lt
        exact ⟨p, hp, mem_Ioc.mpr ⟨hgt, by omega⟩⟩
    · -- `7 ≤ m < 32` and `7 ≤ k`: explicit primes `{11, 13, 17, 19, 23, 29, 31, 37}` hit `(m, m + 7]`
      have hm7 : 7 ≤ m := by omega
      rcases lt_or_ge m 11 with hlt | hm7; · exact ⟨11, by norm_num, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
      rcases lt_or_ge m 13 with hlt | hm7; · exact ⟨13, by norm_num, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
      rcases lt_or_ge m 17 with hlt | hm7; · exact ⟨17, by norm_num, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
      rcases lt_or_ge m 19 with hlt | hm7; · exact ⟨19, by norm_num, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
      rcases lt_or_ge m 23 with hlt | hm7; · exact ⟨23, by norm_num, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
      rcases lt_or_ge m 29 with hlt | hm7; · exact ⟨29, by norm_num, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
      rcases lt_or_ge m 31 with hlt | hm7; · exact ⟨31, by norm_num, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
      exact ⟨37, by norm_num, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨p, hp, hmem⟩ := hprime
  exact collision_Ioc_prime_power_free (by omega) hd heq hp (r := 1) (by omega)
    (by simpa [pow_one] using hmem)

/-- Immediate corollary: `k < n` (`n > k`) for ALL `k ≥ 7`. -/
private lemma collision_k_lt_n {m n k : ℕ} (hk : 7 ≤ k) (hd : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    k < n := by
  have h := collision_five_mul_k_lt_four_mul_n hk hd heq
  omega


-- =============================================================================
-- SHIFT-WINDOW BINOMIAL DIVISIBILITY `k * C(m + k, k) ∣ lcmInterval (m - n - k) (2k - 1)`
-- =============================================================================

private lemma lcmInterval_dvd_shift_window {m n k : ℕ} (hk : 1 ≤ k) (hd : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    Finset.lcmInterval m k ∣ Finset.lcmInterval (m - n - k) (2 * k - 1) := by
  have hMpos : 0 < Finset.lcmInterval m k := lcmInterval_pos m k (by omega)
  have hSpos : 0 < Finset.lcmInterval (m - n - k) (2 * k - 1) :=
    lcmInterval_pos (m - n - k) (2 * k - 1) (by omega)
  refine (Nat.factorization_le_iff_dvd hMpos.ne' hSpos.ne').1 fun p => ?_
  by_cases hp : p.Prime
  · set r := (Finset.lcmInterval m k).factorization p
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · omega
    · obtain ⟨b, hb, hbsup⟩ := Finset.exists_mem_eq_sup (Ioc m (m + k))
        (Ioc_nonempty_of_pos_length m k (by omega)) (fun x => x.factorization p)
      obtain ⟨a, ha, hasup⟩ := Finset.exists_mem_eq_sup (Ioc n (n + k))
        (Ioc_nonempty_of_pos_length n k (by omega)) (fun x => x.factorization p)
      have hrb : r = b.factorization p := by
        dsimp [r]; rw [factorization_lcmInterval m k p (by omega), hbsup]
      have hra : r = a.factorization p := by
        dsimp [r]; rw [heq, factorization_lcmInterval n k p (by omega), hasup]
      have hdb : p ^ r ∣ b :=
        (hp.pow_dvd_iff_le_factorization (mem_lcmInterval_Ioc_pos hb).ne').mpr (le_of_eq hrb)
      have hda : p ^ r ∣ a :=
        (hp.pow_dvd_iff_le_factorization (mem_lcmInterval_Ioc_pos ha).ne').mpr (le_of_eq hra)
      have ha' := mem_Ioc.mp ha
      have hb' := mem_Ioc.mp hb
      have hdsub : p ^ r ∣ b - a := Nat_dvd_sub (by omega) hdb hda
      have hmem : b - a ∈ Ioc (m - n - k) (m - n - k + (2 * k - 1)) := by
        rw [mem_Ioc]; omega
      have hdS : p ^ r ∣ Finset.lcmInterval (m - n - k) (2 * k - 1) :=
        dvd_trans hdsub (Finset.dvd_lcm hmem)
      exact (hp.pow_dvd_iff_le_factorization hSpos.ne').mp hdS
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
private lemma prod_Ioc_eq_factorial_mul_choose (m k : ℕ) :
    (Ioc m (m + k)).prod id = k.factorial * Nat.choose (m + k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1, Finset.prod_Ioc_succ_top (by omega : m ≤ m + k), ih]
    change k.factorial * Nat.choose (m + k) k * (m + k + 1) =
      (k + 1).factorial * Nat.choose (m + k + 1) (k + 1)
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m)
    have hch1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ m + k by omega)
    have hch2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ m + k + 1 by omega)
    rw [show m + k - k = m by omega] at hch1
    rw [show m + k + 1 - (k + 1) = m by omega] at hch2
    calc
      k.factorial * Nat.choose (m + k) k * (m + k + 1) * m.factorial
          = (m + k + 1) * (Nat.choose (m + k) k * k.factorial * m.factorial) := by ring
      _ = (m + k + 1) * (m + k).factorial := by rw [hch1]
      _ = (m + k + 1).factorial := (Nat.factorial_succ (m + k)).symm
      _ = Nat.choose (m + k + 1) (k + 1) * (k + 1).factorial * m.factorial := hch2.symm
      _ = (k + 1).factorial * Nat.choose (m + k + 1) (k + 1) * m.factorial := by ring
private lemma prod_Ioc_zero_eq_factorial (N : ℕ) : (Ioc 0 N).prod id = N.factorial := by
  simpa using prod_Ioc_eq_factorial_mul_choose 0 N
private lemma prod_Ioc_dvd_factorial_sub_one_mul_lcmInterval (m k : ℕ) (hk : 1 ≤ k) :
    (Ioc m (m + k)).prod id ∣ (k - 1).factorial * Finset.lcmInterval m k := by
  have hPpos : 0 < (Ioc m (m + k)).prod id := by
    rw [prod_Ioc_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos (by omega))
  have hLpos : 0 < Finset.lcmInterval m k := lcmInterval_pos m k (by omega)
  have hRpos : 0 < (k - 1).factorial * Finset.lcmInterval m k :=
    Nat.mul_pos (Nat.factorial_pos (k - 1)) hLpos
  refine (Nat.factorization_le_iff_dvd hPpos.ne' hRpos.ne').1 fun p => ?_
  by_cases hp : p.Prime
  · obtain ⟨x₀, hx₀, hsup⟩ := Finset.exists_mem_eq_sup (Ioc m (m + k))
      (Ioc_nonempty_of_pos_length m k (by omega)) (fun x => x.factorization p)
    have hx₀' := mem_Ioc.mp hx₀
    have hLfac : (Finset.lcmInterval m k).factorization p = x₀.factorization p := by
      rw [factorization_lcmInterval m k p (by omega), hsup]
    have hsplit : (Ioc m (m + k)).prod id =
        x₀ * ((Ioc m (x₀ - 1)).prod id * (Ioc x₀ (m + k)).prod id) := by
      have hdisj : Disjoint (Ioc m (x₀ - 1)) (Ioc x₀ (m + k)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        have := mem_Ioc.mp ha1; have := mem_Ioc.mp ha2; omega
      have hunion : (Ioc m (m + k)).erase x₀ = Ioc m (x₀ - 1) ∪ Ioc x₀ (m + k) := by
        ext a
        simp only [mem_erase, mem_Ioc, mem_union]
        omega
      rw [← Finset.mul_prod_erase (Ioc m (m + k)) id hx₀, hunion, Finset.prod_union hdisj]
      rfl
    have hleft_pos : 0 < (Ioc m (x₀ - 1)).prod id :=
      Finset.prod_pos fun a ha => by simp only [id_eq]; have := mem_Ioc.mp ha; omega
    have hright_pos : 0 < (Ioc x₀ (m + k)).prod id :=
      Finset.prod_pos fun a ha => by simp only [id_eq]; have := mem_Ioc.mp ha; omega
    have hleft_le : ((Ioc m (x₀ - 1)).prod id).factorization p ≤
        ((x₀ - m - 1).factorial).factorization p := by
      rw [← prod_Ioc_zero_eq_factorial (x₀ - m - 1)]
      rw [Nat.factorization_prod (fun a ha => by simp only [id_eq]; have := mem_Ioc.mp ha; omega),
          Nat.factorization_prod (fun a ha => by simp only [id_eq]; have := mem_Ioc.mp ha; omega)]
      simp only [Finsupp.finsetSum_apply, id_eq]
      have hbij : ∑ a ∈ Ioc m (x₀ - 1), (x₀ - a).factorization p =
          ∑ b ∈ Ioc 0 (x₀ - m - 1), b.factorization p := by
        refine Finset.sum_bij (fun a _ => x₀ - a) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro a ha; have := mem_Ioc.mp ha; simp only [mem_Ioc]; omega
        · intro a₁ ha₁ a₂ ha₂ heq
          have := mem_Ioc.mp ha₁; have := mem_Ioc.mp ha₂; omega
        · intro b hb; have := mem_Ioc.mp hb
          exact ⟨x₀ - b, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [← hbij]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' := mem_Ioc.mp ha
      have ha_mem : a ∈ Ioc m (m + k) := mem_Ioc.mpr ⟨ha'.1, by omega⟩
      have hle_sup : a.factorization p ≤ x₀.factorization p := by
        rw [← hsup]; exact Finset.le_sup (f := fun y => y.factorization p) ha_mem
      have hda : p ^ a.factorization p ∣ a :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
      have hdx₀ : p ^ a.factorization p ∣ x₀ :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr hle_sup
      have hsub : p ^ a.factorization p ∣ x₀ - a := Nat_dvd_sub (by omega) hdx₀ hda
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hsub
    have hright_le : ((Ioc x₀ (m + k)).prod id).factorization p ≤
        ((m + k - x₀).factorial).factorization p := by
      rw [← prod_Ioc_zero_eq_factorial (m + k - x₀)]
      rw [Nat.factorization_prod (fun a ha => by simp only [id_eq]; have := mem_Ioc.mp ha; omega),
          Nat.factorization_prod (fun a ha => by simp only [id_eq]; have := mem_Ioc.mp ha; omega)]
      simp only [Finsupp.finsetSum_apply, id_eq]
      have hbij : ∑ a ∈ Ioc x₀ (m + k), (a - x₀).factorization p =
          ∑ b ∈ Ioc 0 (m + k - x₀), b.factorization p := by
        refine Finset.sum_bij (fun a _ => a - x₀) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro a ha; have := mem_Ioc.mp ha; simp only [mem_Ioc]; omega
        · intro a₁ ha₁ a₂ ha₂ heq
          have := mem_Ioc.mp ha₁; have := mem_Ioc.mp ha₂; omega
        · intro b hb; have := mem_Ioc.mp hb
          exact ⟨x₀ + b, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [← hbij]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' := mem_Ioc.mp ha
      have ha_mem : a ∈ Ioc m (m + k) := mem_Ioc.mpr ⟨by omega, ha'.2⟩
      have hle_sup : a.factorization p ≤ x₀.factorization p := by
        rw [← hsup]; exact Finset.le_sup (f := fun y => y.factorization p) ha_mem
      have hda : p ^ a.factorization p ∣ a :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
      have hdx₀ : p ^ a.factorization p ∣ x₀ :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr hle_sup
      have hsub : p ^ a.factorization p ∣ a - x₀ := Nat_dvd_sub (by omega) hda hdx₀
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hsub
    have hfac_dvd : (x₀ - m - 1).factorial * (m + k - x₀).factorial ∣ (k - 1).factorial := by
      have hsum : (x₀ - m - 1) + (m + k - x₀) = k - 1 := by omega
      rw [← hsum]
      exact Nat.factorial_mul_factorial_dvd_factorial_add (x₀ - m - 1) (m + k - x₀)
    have hfac_le := (Nat.factorization_le_iff_dvd
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
      (Nat.factorial_pos (k - 1)).ne').mpr hfac_dvd p
    rw [Nat.factorization_mul (Nat.factorial_pos _).ne' (Nat.factorial_pos _).ne',
        Finsupp.add_apply] at hfac_le
    rw [hsplit,
        Nat.factorization_mul (by omega) (Nat.mul_pos hleft_pos hright_pos).ne',
        Nat.factorization_mul hleft_pos.ne' hright_pos.ne',
        Nat.factorization_mul (Nat.factorial_pos (k - 1)).ne' hLpos.ne',
        Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, hLfac]
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
private lemma k_mul_choose_dvd_lcmInterval (m k : ℕ) (hk : 1 ≤ k) :
    k * Nat.choose (m + k) k ∣ Finset.lcmInterval m k := by
  have hdvd := prod_Ioc_dvd_factorial_sub_one_mul_lcmInterval m k hk
  rw [prod_Ioc_eq_factorial_mul_choose] at hdvd
  have hfac : k.factorial = (k - 1).factorial * k := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.factorial_succ, mul_comm]
  rw [hfac, mul_assoc] at hdvd
  exact (mul_dvd_mul_iff_left (Nat.factorial_pos (k - 1)).ne').mp hdvd
private lemma k_mul_choose_dvd_shift_window {m n k : ℕ} (hk : 1 ≤ k) (hd : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    k * Nat.choose (m + k) k ∣ Finset.lcmInterval (m - n - k) (2 * k - 1) :=
  dvd_trans (k_mul_choose_dvd_lcmInterval m k hk) (lcmInterval_dvd_shift_window hk hd heq)

-- =============================================================================
-- COMPLETE `k = 6` ELLIPTIC CURVE REDUCTION ENGINE (`E_2`, `E_{5/2}`, `E_5`, `E_{10}`)
-- =============================================================================

private lemma lcmInterval_six_dvd_prod (n : ℕ) :
    lcmInterval n 6 ∣ (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) := by
  unfold lcmInterval
  refine Finset.lcm_dvd fun x hx => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hx
  have hcases : x = n + 1 ∨ x = n + 2 ∨ x = n + 3 ∨ x = n + 4 ∨ x = n + 5 ∨ x = n + 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6), by simp only [id_eq]; ring⟩
  · exact ⟨(n + 1) * (n + 3) * (n + 4) * (n + 5) * (n + 6), by simp only [id_eq]; ring⟩
  · exact ⟨(n + 1) * (n + 2) * (n + 4) * (n + 5) * (n + 6), by simp only [id_eq]; ring⟩
  · exact ⟨(n + 1) * (n + 2) * (n + 3) * (n + 5) * (n + 6), by simp only [id_eq]; ring⟩
  · exact ⟨(n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 6), by simp only [id_eq]; ring⟩
  · exact ⟨(n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5), by simp only [id_eq]; ring⟩

private lemma prod_six_pos (n : ℕ) :
    0 < (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) := by
  positivity

private lemma defect_six_pos (n : ℕ) :
    0 < ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) / lcmInterval n 6 :=
  Nat.div_pos
    (Nat.le_of_dvd (prod_six_pos n) (lcmInterval_six_dvd_prod n))
    (lcmInterval_pos n 6 (by omega))

private lemma factorization_prod_six (n p : ℕ) :
    ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)).factorization p =
      (n + 1).factorization p + (n + 2).factorization p + (n + 3).factorization p +
        (n + 4).factorization p + (n + 5).factorization p + (n + 6).factorization p := by
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]

private lemma sup_Ioc_six (n : ℕ) (f : ℕ → ℕ) :
    (Ioc n (n + 6)).sup f =
      f (n + 1) ⊔ f (n + 2) ⊔ f (n + 3) ⊔ f (n + 4) ⊔ f (n + 5) ⊔ f (n + 6) := by
  have hset : Ioc n (n + 6) = {n + 1, n + 2, n + 3, n + 4, n + 5, n + 6} := by
    ext x
    simp only [mem_Ioc, mem_insert, mem_singleton]
    omega
  rw [hset]
  simp only [Finset.sup_insert, Finset.sup_singleton, sup_assoc]

private lemma factorization_defect_six (n p : ℕ) :
    (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) / lcmInterval n 6).factorization p =
      ((n + 1).factorization p + (n + 2).factorization p + (n + 3).factorization p +
        (n + 4).factorization p + (n + 5).factorization p + (n + 6).factorization p) -
        ((n + 1).factorization p ⊔ (n + 2).factorization p ⊔ (n + 3).factorization p ⊔
          (n + 4).factorization p ⊔ (n + 5).factorization p ⊔ (n + 6).factorization p) := by
  have hdiv := lcmInterval_six_dvd_prod n
  have hfac := congrArg (fun f => f p) (Nat.factorization_div hdiv)
  rw [hfac, Finsupp.tsub_apply, factorization_prod_six,
      factorization_lcmInterval n 6 p (by omega), sup_Ioc_six]

-- =============================================================================
-- SECTION 2: EXACT k = 6 DEFECT CLASSIFICATION D(n, 6) ∈ {12, 24, 60, 120}
-- =============================================================================

private lemma dvd_unique_in_Ioc_of_lt {n k p a b : ℕ} (hp : k < p)
    (ha : a ∈ Ioc n (n + k)) (hb : b ∈ Ioc n (n + k))
    (hpa : p ∣ a) (hpb : p ∣ b) : a = b := by
  simp only [mem_Ioc] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hdvd : p ∣ b - a := Nat_dvd_sub hlt.le hpb hpa
    have : p ≤ b - a := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
    omega
  · have hdvd : p ∣ a - b := Nat_dvd_sub hlt.le hpa hpb
    have : p ≤ a - b := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
    omega

private lemma factorization_defect_six_of_ge_seven {n p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) / lcmInterval n 6).factorization p = 0 := by
  have hdiv := lcmInterval_six_dvd_prod n
  have hfac := congrArg (fun f => f p) (Nat.factorization_div hdiv)
  rw [hfac, Finsupp.tsub_apply, factorization_lcmInterval n 6 p (by omega)]
  have hsum_eq :
      ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)).factorization p =
        ∑ a ∈ Ioc n (n + 6), a.factorization p := by
    have hset : Ioc n (n + 6) = {n + 1, n + 2, n + 3, n + 4, n + 5, n + 6} := by
      ext x; simp only [mem_Ioc, mem_insert, mem_singleton]; omega
    have n12 : n + 1 ∉ ({n + 2, n + 3, n + 4, n + 5, n + 6} : Finset ℕ) := by
      intro h; simp only [mem_insert, mem_singleton] at h; omega
    have n23 : n + 2 ∉ ({n + 3, n + 4, n + 5, n + 6} : Finset ℕ) := by
      intro h; simp only [mem_insert, mem_singleton] at h; omega
    have n34 : n + 3 ∉ ({n + 4, n + 5, n + 6} : Finset ℕ) := by
      intro h; simp only [mem_insert, mem_singleton] at h; omega
    have n45 : n + 4 ∉ ({n + 5, n + 6} : Finset ℕ) := by
      intro h; simp only [mem_insert, mem_singleton] at h; omega
    have n56 : n + 5 ∉ ({n + 6} : Finset ℕ) := by
      intro h; simp only [mem_singleton] at h; omega
    rw [factorization_prod_six, hset, sum_insert n12, sum_insert n23, sum_insert n34,
        sum_insert n45, sum_insert n56, sum_singleton]
    ac_rfl
  rw [hsum_eq]
  have hpk : 6 < p := by omega
  by_cases hany : ∃ a ∈ Ioc n (n + 6), p ∣ a
  · obtain ⟨a, ha, hpa⟩ := hany
    have hsum : ∑ b ∈ Ioc n (n + 6), b.factorization p = a.factorization p := by
      refine sum_eq_single_of_mem _ ha ?_
      intro b hb hba
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun hpb => hba (dvd_unique_in_Ioc_of_lt hpk hb ha hpb hpa))
    have hsup : (Ioc n (n + 6)).sup (fun b => b.factorization p) = a.factorization p := by
      refine le_antisymm ?_ (Finset.le_sup (f := fun b => b.factorization p) ha)
      refine Finset.sup_le ?_
      intro b hb
      by_cases hpb : p ∣ b
      · rw [dvd_unique_in_Ioc_of_lt hpk hb ha hpb hpa]
      · rw [Nat.factorization_eq_zero_of_not_dvd hpb]
        exact Nat.zero_le _
    omega
  · have hz : ∀ a ∈ Ioc n (n + 6), a.factorization p = 0 := fun a ha =>
      Nat.factorization_eq_zero_of_not_dvd (fun hpa => hany ⟨a, ha, hpa⟩)
    have hsum : ∑ a ∈ Ioc n (n + 6), a.factorization p = 0 := sum_eq_zero hz
    have hsup : (Ioc n (n + 6)).sup (fun a => a.factorization p) = 0 := by
      refine le_antisymm ?_ (Nat.zero_le _)
      refine Finset.sup_le ?_
      intro a ha
      simp [hz a ha]
    omega

private lemma min_factorization_eq_one_of_add_prime {a b p : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hdiff : b = a + p) (hpa : p ∣ a) (hpb : p ∣ b) :
    min (a.factorization p) (b.factorization p) = 1 := by
  have hmin_ge : 1 ≤ min (a.factorization p) (b.factorization p) :=
    le_min ((hp.dvd_iff_one_le_factorization ha.ne').mp hpa)
      ((hp.dvd_iff_one_le_factorization hb.ne').mp hpb)
  have hmin_le : min (a.factorization p) (b.factorization p) ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ min (a.factorization p) (b.factorization p) := by omega
    have ha2 : p ^ 2 ∣ a :=
      (hp.pow_dvd_iff_le_factorization ha.ne').mpr (le_trans h2 (min_le_left _ _))
    have hb2 : p ^ 2 ∣ b :=
      (hp.pow_dvd_iff_le_factorization hb.ne').mpr (le_trans h2 (min_le_right _ _))
    have hdvd : p ^ 2 ∣ b - a := Nat_dvd_sub (by omega) hb2 ha2
    have hba : b - a = p := by omega
    have : p ^ 2 ∣ p := by simpa [hba] using hdvd
    have : p ∣ 1 := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [pow_two] using this)
    exact hp.not_dvd_one this
  omega

private lemma factorization_defect_six_three (n : ℕ) :
    (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) / lcmInterval n 6).factorization 3 = 1 := by
  have hp : Nat.Prime 3 := Nat.prime_three
  rw [factorization_defect_six]
  have h3c : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3c with h0 | h1 | h2
  · have h3 : 3 ∣ n + 3 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h6 : 3 ∣ n + 6 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have z1 : (n + 1).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have z2 : (n + 2).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have z4 : (n + 4).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have z5 : (n + 5).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    rw [z1, z2, z4, z5]
    have hmin := min_factorization_eq_one_of_add_prime hp (by omega) (by omega) (by omega) h3 h6
    have hs : ∀ x y : ℕ, x ⊔ y = max x y := fun _ _ => rfl
    simp only [zero_add, add_zero, bot_sup_eq, sup_bot_eq, Nat.zero_max, Nat.max_zero]
    rw [hs, ← min_add_max, hmin, Nat.add_sub_cancel]
  · have h2d : 3 ∣ n + 2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h5d : 3 ∣ n + 5 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have z1 : (n + 1).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have z3 : (n + 3).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have z4 : (n + 4).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have z6 : (n + 6).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    rw [z1, z3, z4, z6]
    have hmin := min_factorization_eq_one_of_add_prime hp (by omega) (by omega) (by omega) h2d h5d
    have hs : ∀ x y : ℕ, x ⊔ y = max x y := fun _ _ => rfl
    simp only [zero_add, add_zero, bot_sup_eq, sup_bot_eq, Nat.zero_max, Nat.max_zero]
    rw [hs, ← min_add_max, hmin, Nat.add_sub_cancel]
  · have h1d : 3 ∣ n + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h4d : 3 ∣ n + 4 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have z2 : (n + 2).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have z3 : (n + 3).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have z5 : (n + 5).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have z6 : (n + 6).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    rw [z2, z3, z5, z6]
    have hmin := min_factorization_eq_one_of_add_prime hp (by omega) (by omega) (by omega) h1d h4d
    have hs : ∀ x y : ℕ, x ⊔ y = max x y := fun _ _ => rfl
    simp only [zero_add, add_zero, bot_sup_eq, sup_bot_eq, Nat.zero_max, Nat.max_zero]
    rw [hs, ← min_add_max, hmin, Nat.add_sub_cancel]

private lemma factorization_two_eq_one_of_mod_four_two {a : ℕ} (ha : 0 < a) (h : a % 4 = 2) :
    a.factorization 2 = 1 := by
  have h2 : 2 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have n4 : ¬ 4 ∣ a := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have hge : 1 ≤ a.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization ha.ne').mp h2
  have hlt : a.factorization 2 < 2 := by
    by_contra hle
    exact n4 (by simpa using (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mpr (by omega : 2 ≤ a.factorization 2))
  omega

private lemma factorization_two_eq_zero_of_odd {a : ℕ} (h : a % 2 = 1) :
    a.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)

private lemma two_le_factorization_two_of_mod_four_zero {a : ℕ} (ha : 0 < a) (h : a % 4 = 0) :
    2 ≤ a.factorization 2 := by
  have : 4 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr h
  exact (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp (by simpa using this)

private lemma min_factorization_two_eq_two_of_add_four {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hdiff : b = a + 4) (ha4 : 4 ∣ a) (hb4 : 4 ∣ b) :
    min (a.factorization 2) (b.factorization 2) = 2 := by
  have hge : 2 ≤ min (a.factorization 2) (b.factorization 2) :=
    le_min (two_le_factorization_two_of_mod_four_zero ha (Nat.dvd_iff_mod_eq_zero.mp ha4))
      (two_le_factorization_two_of_mod_four_zero hb (Nat.dvd_iff_mod_eq_zero.mp hb4))
  have hle : min (a.factorization 2) (b.factorization 2) ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ min (a.factorization 2) (b.factorization 2) := by omega
    have ha8 : 2 ^ 3 ∣ a :=
      (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mpr (le_trans h3 (min_le_left _ _))
    have hb8 : 2 ^ 3 ∣ b :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hb.ne').mpr (le_trans h3 (min_le_right _ _))
    have hdvd : 2 ^ 3 ∣ b - a := Nat_dvd_sub (by omega) hb8 ha8
    have : 8 ∣ 4 := by simpa [show b - a = 4 by omega] using hdvd
    exact (by decide : ¬ 8 ∣ 4) this
  omega

private lemma factorization_defect_six_two (n : ℕ) :
    (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) / lcmInterval n 6).factorization 2 =
      if n % 4 ≤ 1 then 2 else 3 := by
  rw [factorization_defect_six]
  have h4c : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4c with h0 | h1 | h2 | h3
  · have z1 : (n + 1).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
    have z3 : (n + 3).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
    have z5 : (n + 5).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
    have e2 : (n + 2).factorization 2 = 1 :=
      factorization_two_eq_one_of_mod_four_two (by omega) (by omega)
    have e6 : (n + 6).factorization 2 = 1 :=
      factorization_two_eq_one_of_mod_four_two (by omega) (by omega)
    have h4 : 2 ≤ (n + 4).factorization 2 :=
      two_le_factorization_two_of_mod_four_zero (by omega) (by omega)
    rw [z1, z3, z5, e2, e6, show (if n % 4 ≤ 1 then 2 else 3) = 2 by simp [h0]]
    set x := (n + 4).factorization 2
    simp only [zero_add, add_zero, Nat.zero_max, Nat.max_zero]
    have : max (max 1 x) 1 = x := by omega
    rw [this]
    omega
  · have z2 : (n + 2).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
    have z4 : (n + 4).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
    have z6 : (n + 6).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
    have e1 : (n + 1).factorization 2 = 1 :=
      factorization_two_eq_one_of_mod_four_two (by omega) (by omega)
    have e5 : (n + 5).factorization 2 = 1 :=
      factorization_two_eq_one_of_mod_four_two (by omega) (by omega)
    have h3v : 2 ≤ (n + 3).factorization 2 :=
      two_le_factorization_two_of_mod_four_zero (by omega) (by omega)
    rw [z2, z4, z6, e1, e5, show (if n % 4 ≤ 1 then 2 else 3) = 2 by simp [h1]]
    set x := (n + 3).factorization 2
    simp only [zero_add, add_zero, Nat.zero_max, Nat.max_zero]
    have : max (max 1 x) 1 = x := by omega
    rw [this]
    omega
  · have z1 : (n + 1).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
    have z3 : (n + 3).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
    have z5 : (n + 5).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
    have e4 : (n + 4).factorization 2 = 1 :=
      factorization_two_eq_one_of_mod_four_two (by omega) (by omega)
    have ha4 : 4 ∣ n + 2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hb4 : 4 ∣ n + 6 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hmin : min ((n + 2).factorization 2) ((n + 6).factorization 2) = 2 :=
      min_factorization_two_eq_two_of_add_four (by omega) (by omega) (by omega) ha4 hb4
    rw [z1, z3, z5, e4, show (if n % 4 ≤ 1 then 2 else 3) = 3 by simp [h2]]
    set x := (n + 2).factorization 2
    set y := (n + 6).factorization 2
    simp only [zero_add, add_zero, Nat.zero_max, Nat.max_zero]
    have hx2 : 2 ≤ x := by have := min_le_left x y; omega
    have hy2 : 2 ≤ y := by have := min_le_right x y; omega
    have hmax : max (max x 1) y = max x y := by omega
    rw [hmax]
    have : x + 1 + y - max x y = 1 + min x y := by
      have h := min_add_max x y
      omega
    rw [this, hmin]
  · have z2 : (n + 2).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
    have z4 : (n + 4).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
    have z6 : (n + 6).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
    have e3 : (n + 3).factorization 2 = 1 :=
      factorization_two_eq_one_of_mod_four_two (by omega) (by omega)
    have ha4 : 4 ∣ n + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hb4 : 4 ∣ n + 5 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hmin : min ((n + 1).factorization 2) ((n + 5).factorization 2) = 2 :=
      min_factorization_two_eq_two_of_add_four (by omega) (by omega) (by omega) ha4 hb4
    rw [z2, z4, z6, e3, show (if n % 4 ≤ 1 then 2 else 3) = 3 by simp [h3]]
    set x := (n + 1).factorization 2
    set y := (n + 5).factorization 2
    simp only [zero_add, add_zero, Nat.zero_max, Nat.max_zero]
    have hx2 : 2 ≤ x := by have := min_le_left x y; omega
    have hy2 : 2 ≤ y := by have := min_le_right x y; omega
    have hmax : max (max x 1) y = max x y := by omega
    rw [hmax]
    have : x + 1 + y - max x y = 1 + min x y := by
      have h := min_add_max x y
      omega
    rw [this, hmin]

private lemma factorization_defect_six_five (n : ℕ) :
    (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) / lcmInterval n 6).factorization 5 =
      if n % 5 = 4 then 1 else 0 := by
  have hp : Nat.Prime 5 := by decide
  rw [factorization_defect_six]
  have h5c : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h5c with h0 | h1 | h2 | h3 | h4
  · rw [Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 1),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 2),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 3),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 4),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 6),
        show (if n % 5 = 4 then 1 else 0) = 0 by simp [h0]]
    simp only [zero_add, add_zero, bot_sup_eq, sup_bot_eq, Nat.zero_max, Nat.max_zero, Nat.sub_self]
  · rw [Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 1),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 2),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 3),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 5),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 6),
        show (if n % 5 = 4 then 1 else 0) = 0 by simp [h1]]
    simp only [zero_add, add_zero, bot_sup_eq, sup_bot_eq, Nat.zero_max, Nat.max_zero, Nat.sub_self]
  · rw [Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 1),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 2),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 4),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 5),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 6),
        show (if n % 5 = 4 then 1 else 0) = 0 by simp [h2]]
    simp only [zero_add, add_zero, bot_sup_eq, sup_bot_eq, Nat.zero_max, Nat.max_zero, Nat.sub_self]
  · rw [Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 1),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 3),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 4),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 5),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 6),
        show (if n % 5 = 4 then 1 else 0) = 0 by simp [h3]]
    simp only [zero_add, add_zero, bot_sup_eq, sup_bot_eq, Nat.zero_max, Nat.max_zero, Nat.sub_self]
  · rw [Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 2),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 3),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 4),
        Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬ 5 ∣ n + 5),
        show (if n % 5 = 4 then 1 else 0) = 1 by simp [h4]]
    have hmin := min_factorization_eq_one_of_add_prime hp (by omega) (by omega) (by omega)
      (Nat.dvd_iff_mod_eq_zero.mpr (by omega : (n + 1) % 5 = 0))
      (Nat.dvd_iff_mod_eq_zero.mpr (by omega : (n + 6) % 5 = 0))
    have hs : ∀ x y : ℕ, x ⊔ y = max x y := fun _ _ => rfl
    simp only [zero_add, add_zero, bot_sup_eq, sup_bot_eq, Nat.zero_max, Nat.max_zero]
    rw [hs, ← min_add_max, hmin, Nat.add_sub_cancel]

private lemma factorization_two_pow_mul_three_mul_five_pow (a b p : ℕ) (hp : p.Prime) :
    (2 ^ a * 3 * 5 ^ b).factorization p =
      if p = 2 then a else if p = 3 then 1 else if p = 5 then b else 0 := by
  have h2 : (2 ^ a).factorization p = if p = 2 then a else 0 := by
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.prime_two.factorization_self, mul_one]
    · rw [if_neg hp2, Nat.factorization_eq_zero_of_not_dvd]
      intro hdvd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))
  have h3 : (3 : ℕ).factorization p = if p = 3 then 1 else 0 := by
    by_cases hp3 : p = 3
    · subst hp3
      rw [if_pos rfl, Nat.prime_three.factorization_self]
    · rw [if_neg hp3, Nat.factorization_eq_zero_of_not_dvd]
      intro hdvd
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  have h5 : (5 ^ b).factorization p = if p = 5 then b else 0 := by
    by_cases hp5 : p = 5
    · subst hp5
      have h5p : Nat.Prime 5 := by decide
      rw [if_pos rfl, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          h5p.factorization_self, mul_one]
    · rw [if_neg hp5, Nat.factorization_eq_zero_of_not_dvd]
      intro hdvd
      exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow hdvd))
  have hmul := Nat.factorization_mul (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0)) (by decide : (3 : ℕ) ≠ 0)
  have hmul2 := Nat.factorization_mul
    (mul_ne_zero (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0)) (by decide : (3 : ℕ) ≠ 0))
    (pow_ne_zero b (by decide : (5 : ℕ) ≠ 0))
  rw [hmul2, Finsupp.add_apply, hmul, Finsupp.add_apply, h2, h3, h5]
  split_ifs <;> omega

private lemma defect_six_eq (n : ℕ) :
    ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) / lcmInterval n 6 =
      2 ^ (if n % 4 ≤ 1 then 2 else 3) * 3 * 5 ^ (if n % 5 = 4 then 1 else 0) := by
  refine Nat.eq_of_factorization_eq (defect_six_pos n).ne' (by positivity) ?_
  intro p
  by_cases hp : p.Prime
  · rw [factorization_two_pow_mul_three_mul_five_pow _ _ p hp]
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl]
      exact factorization_defect_six_two n
    · by_cases hp3 : p = 3
      · subst hp3
        rw [if_neg (by decide), if_pos rfl]
        exact factorization_defect_six_three n
      · by_cases hp5 : p = 5
        · subst hp5
          rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
          exact factorization_defect_six_five n
        · rw [if_neg hp2, if_neg hp3, if_neg hp5]
          have hp2_le : 2 ≤ p := hp.two_le
          have hp7 : 7 ≤ p := by
            have n4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
            have n6 : p ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
            omega
          exact factorization_defect_six_of_ge_seven hp hp7
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma defect_six_cases (n : ℕ) :
    (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) / lcmInterval n 6 = 12 ∧
      (n % 4 = 0 ∨ n % 4 = 1) ∧ n % 5 ≠ 4) ∨
    (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) / lcmInterval n 6 = 24 ∧
      (n % 4 = 2 ∨ n % 4 = 3) ∧ n % 5 ≠ 4) ∨
    (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) / lcmInterval n 6 = 60 ∧
      (n % 4 = 0 ∨ n % 4 = 1) ∧ n % 5 = 4) ∨
    (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) / lcmInterval n 6 = 120 ∧
      (n % 4 = 2 ∨ n % 4 = 3) ∧ n % 5 = 4) := by
  rw [defect_six_eq]
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h4 with h4 | h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 | h5 | h5 <;>
    simp [h4, h5]

-- =============================================================================
-- SECTION 3: SHARP SIXTH-ROOT RATIO WINDOWS & SMALL-n EXCLUSION (201 ≤ n)
-- =============================================================================

private lemma prod_six_strict_mono {m n : ℕ} (h : n < m) :
    (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) <
      (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) := by
  have h1 : n + 1 < m + 1 := by omega
  have h2 : n + 2 < m + 2 := by omega
  have h3 : n + 3 < m + 3 := by omega
  have h4 : n + 4 < m + 4 := by omega
  have h5 : n + 5 < m + 5 := by omega
  have h6 : n + 6 < m + 6 := by omega
  gcongr

private lemma prod_six_bounds (a : ℕ) :
    (a + 1) ^ 6 < (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) ∧
      (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) < (a + 6) ^ 6 := by
  have h1 : a + 1 < a + 2 := by omega
  have h2 : a + 1 < a + 3 := by omega
  have h3 : a + 1 < a + 4 := by omega
  have h4 : a + 1 < a + 5 := by omega
  have h5 : a + 1 < a + 6 := by omega
  have g1 : a + 1 < a + 6 := by omega
  have g2 : a + 2 < a + 6 := by omega
  have g3 : a + 3 < a + 6 := by omega
  have g4 : a + 4 < a + 6 := by omega
  have g5 : a + 5 < a + 6 := by omega
  constructor
  · calc (a + 1) ^ 6
        = (a + 1) * (a + 1) * (a + 1) * (a + 1) * (a + 1) * (a + 1) := by ring
      _ < (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) := by gcongr
  · calc (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6)
        < (a + 6) * (a + 6) * (a + 6) * (a + 6) * (a + 6) * (a + 6) := by gcongr
      _ = (a + 6) ^ 6 := by ring

private lemma linear_envelope_of_prod_ratio {m n num den aLo bLo aHi bHi : ℕ}
    (hden : 0 < den) (hbLo : 0 < bLo) (hbHi : 0 < bHi)
    (heq : den * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) =
      num * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)))
    (hLo : den * aLo ^ 6 < num * bLo ^ 6)
    (hHi : num * bHi ^ 6 < den * aHi ^ 6) :
    aLo * (n + 1) < bLo * (m + 6) ∧ bHi * (m + 1) < aHi * (n + 6) := by
  have ⟨hm_gt, hm_lt⟩ := prod_six_bounds m
  have ⟨hn_gt, hn_lt⟩ := prod_six_bounds n
  constructor
  · by_contra hnot
    have hge : bLo * (m + 6) ≤ aLo * (n + 1) := not_lt.mp hnot
    have hpow : bLo ^ 6 * (m + 6) ^ 6 ≤ aLo ^ 6 * (n + 1) ^ 6 := by
      simpa [mul_pow] using Nat.pow_le_pow_left hge 6
    have h2 : den * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) < den * (m + 6) ^ 6 :=
      Nat.mul_lt_mul_of_pos_left hm_lt hden
    have h3 : num * (n + 1) ^ 6 ≤ num * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) :=
      Nat.mul_le_mul_left num (le_of_lt hn_gt)
    have h4 : num * (n + 1) ^ 6 < den * (m + 6) ^ 6 := by omega
    have h5 : num * bLo ^ 6 * (n + 1) ^ 6 < den * bLo ^ 6 * (m + 6) ^ 6 := by
      have := Nat.mul_lt_mul_of_pos_left h4 (pow_pos hbLo 6)
      nlinarith
    have h6 : den * bLo ^ 6 * (m + 6) ^ 6 ≤ den * aLo ^ 6 * (n + 1) ^ 6 := by
      have := Nat.mul_le_mul_left den hpow
      nlinarith
    have h7 : num * bLo ^ 6 * (n + 1) ^ 6 < den * aLo ^ 6 * (n + 1) ^ 6 := lt_of_lt_of_le h5 h6
    have h8 : den * aLo ^ 6 * (n + 1) ^ 6 < num * bLo ^ 6 * (n + 1) ^ 6 :=
      Nat.mul_lt_mul_of_pos_right hLo (pow_pos (by omega) 6)
    omega
  · by_contra hnot
    have hge : aHi * (n + 6) ≤ bHi * (m + 1) := not_lt.mp hnot
    have hpow : aHi ^ 6 * (n + 6) ^ 6 ≤ bHi ^ 6 * (m + 1) ^ 6 := by
      simpa [mul_pow] using Nat.pow_le_pow_left hge 6
    have h2 : den * (m + 1) ^ 6 < den * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) :=
      Nat.mul_lt_mul_of_pos_left hm_gt hden
    have h3 : num * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) ≤ num * (n + 6) ^ 6 :=
      Nat.mul_le_mul_left num (le_of_lt hn_lt)
    have h4 : den * (m + 1) ^ 6 < num * (n + 6) ^ 6 := by omega
    have h5 : den * bHi ^ 6 * (m + 1) ^ 6 < num * bHi ^ 6 * (n + 6) ^ 6 := by
      have := Nat.mul_lt_mul_of_pos_left h4 (pow_pos hbHi 6)
      nlinarith
    have h6 : den * aHi ^ 6 * (n + 6) ^ 6 ≤ den * bHi ^ 6 * (m + 1) ^ 6 := by
      have := Nat.mul_le_mul_left den hpow
      nlinarith
    have h7 : den * aHi ^ 6 * (n + 6) ^ 6 < num * bHi ^ 6 * (n + 6) ^ 6 := lt_of_le_of_lt h6 h5
    have h8 : num * bHi ^ 6 * (n + 6) ^ 6 < den * aHi ^ 6 * (n + 6) ^ 6 :=
      Nat.mul_lt_mul_of_pos_right hHi (pow_pos (by omega) 6)
    omega

/-- Heartbeat-safe kernel certificate for `R = 2`, `0 ≤ n ≤ 130` (364 inner iterations). -/
private lemma no_small_k6_hit_r2_lo :
    (List.range 131).all (fun n =>
      if n % 4 = 0 ∨ n % 4 = 1 then
        let pn := (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)
        let mLo := max (n + 10) ((10 * (n + 1)) / 9 - 6)
        let mHi := (9 * (n + 6)) / 8
        (List.range (mHi + 1 - mLo)).all fun k =>
          let m := mLo + k
          if (m % 4 = 2 ∨ m % 4 = 3) ∧ (decide (m % 5 = 4) = decide (n % 5 = 4)) then
            decide ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) ≠ 2 * pn)
          else true
      else true) = true := by decide

/-- Heartbeat-safe kernel certificate for `R = 2`, `131 ≤ n ≤ 200` (517 inner iterations). -/
private lemma no_small_k6_hit_r2_hi :
    (List.range 70).all (fun idx =>
      let n := 131 + idx
      if n % 4 = 0 ∨ n % 4 = 1 then
        let pn := (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)
        let mLo := max (n + 10) ((10 * (n + 1)) / 9 - 6)
        let mHi := (9 * (n + 6)) / 8
        (List.range (mHi + 1 - mLo)).all fun k =>
          let m := mLo + k
          if (m % 4 = 2 ∨ m % 4 = 3) ∧ (decide (m % 5 = 4) = decide (n % 5 = 4)) then
            decide ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) ≠ 2 * pn)
          else true
      else true) = true := by decide

/-- Heartbeat-safe stride-5 kernel certificate for `R = 5/2`, `0 ≤ n ≤ 200` (235 inner iterations). -/
private lemma no_small_k6_hit_r52 :
    (List.range 201).all (fun n =>
      if (n % 4 = 2 ∨ n % 4 = 3) ∧ n % 5 ≠ 4 then
        let pn := (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)
        let qLo := max (n + 10) ((8 * (n + 1)) / 7 - 6) / 5
        let qHi := (7 * (n + 6)) / 30
        (List.range (qHi + 1 - qLo)).all fun k =>
          let m := 5 * (qLo + k) + 4
          if m % 20 = 4 ∨ m % 20 = 9 then
            decide (2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠ 5 * pn)
          else true
      else true) = true := by decide

/-- Heartbeat-safe stride-5 kernel certificate for `R = 5`, `0 ≤ n ≤ 200` (608 inner iterations). -/
private lemma no_small_k6_hit_r5 :
    (List.range 201).all (fun n =>
      if n % 5 ≠ 4 then
        let pn := (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)
        let qLo := max (n + 10) ((13 * (n + 1)) / 10 - 6) / 5
        let qHi := (4 * (n + 6)) / 15
        (List.range (qHi + 1 - qLo)).all fun k =>
          let m := 5 * (qLo + k) + 4
          if decide (m % 4 ≤ 1) = decide (n % 4 ≤ 1) then
            decide ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) ≠ 5 * pn)
          else true
      else true) = true := by decide

/-- Heartbeat-safe stride-5 kernel certificate for `R = 10`, `0 ≤ n ≤ 200` (350 inner iterations). -/
private lemma no_small_k6_hit_r10 :
    (List.range 201).all (fun n =>
      if (n % 4 = 0 ∨ n % 4 = 1) ∧ n % 5 ≠ 4 then
        let pn := (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)
        let qLo := max (n + 10) ((16 * (n + 1)) / 11 - 6) / 5
        let qHi := (3 * (n + 6)) / 10
        (List.range (qHi + 1 - qLo)).all fun k =>
          let m := 5 * (qLo + k) + 4
          if m % 20 = 14 ∨ m % 20 = 19 then
            decide ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) ≠ 10 * pn)
          else true
      else true) = true := by decide

private lemma no_small_k6_r2 {m n : ℕ} (hm10 : n + 10 ≤ m)
    (hm4 : m % 4 = 2 ∨ m % 4 = 3) (hn4 : n % 4 = 0 ∨ n % 4 = 1)
    (h5 : decide (m % 5 = 4) = decide (n % 5 = 4))
    (hwin1 : 10 * (n + 1) < 9 * (m + 6)) (hwin2 : 8 * (m + 1) < 9 * (n + 6))
    (hPeq : (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) =
      2 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))) :
    201 ≤ n := by
  by_contra hlt
  have hadd : max (n + 10) ((10 * (n + 1)) / 9 - 6) +
      (m - max (n + 10) ((10 * (n + 1)) / 9 - 6)) = m := by omega
  by_cases hn131 : n < 131
  · have hrow := List.all_eq_true.mp no_small_k6_hit_r2_lo n (List.mem_range.mpr hn131)
    dsimp only at hrow
    rw [if_pos hn4] at hrow
    have hcell := List.all_eq_true.mp hrow
      (m - max (n + 10) ((10 * (n + 1)) / 9 - 6)) (List.mem_range.mpr (by omega))
    rw [hadd, if_pos ⟨hm4, h5⟩] at hcell
    exact (decide_eq_true_eq.mp hcell) hPeq
  · have hrow := List.all_eq_true.mp no_small_k6_hit_r2_hi (n - 131) (List.mem_range.mpr (by omega))
    have hn_add : 131 + (n - 131) = n := by omega
    dsimp only at hrow
    rw [hn_add, if_pos hn4] at hrow
    have hcell := List.all_eq_true.mp hrow
      (m - max (n + 10) ((10 * (n + 1)) / 9 - 6)) (List.mem_range.mpr (by omega))
    rw [hadd, if_pos ⟨hm4, h5⟩] at hcell
    exact (decide_eq_true_eq.mp hcell) hPeq

private lemma no_small_k6_r52 {m n : ℕ} (hm10 : n + 10 ≤ m)
    (hm20 : m % 20 = 4 ∨ m % 20 = 9) (hn4 : n % 4 = 2 ∨ n % 4 = 3) (hn5 : n % 5 ≠ 4)
    (hwin1 : 8 * (n + 1) < 7 * (m + 6)) (hwin2 : 6 * (m + 1) < 7 * (n + 6))
    (hPeq : 2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) =
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))) :
    201 ≤ n := by
  by_contra hlt
  have hrow := List.all_eq_true.mp no_small_k6_hit_r52 n (List.mem_range.mpr (by omega))
  dsimp only at hrow
  rw [if_pos ⟨hn4, hn5⟩] at hrow
  have hadd : 5 * (max (n + 10) ((8 * (n + 1)) / 7 - 6) / 5 +
      (m / 5 - max (n + 10) ((8 * (n + 1)) / 7 - 6) / 5)) + 4 = m := by omega
  have hcell := List.all_eq_true.mp hrow
    (m / 5 - max (n + 10) ((8 * (n + 1)) / 7 - 6) / 5) (List.mem_range.mpr (by omega))
  rw [hadd, if_pos hm20] at hcell
  exact (decide_eq_true_eq.mp hcell) hPeq

private lemma no_small_k6_r5 {m n : ℕ} (hm10 : n + 10 ≤ m)
    (hm5 : m % 5 = 4) (hn5 : n % 5 ≠ 4)
    (h4 : decide (m % 4 ≤ 1) = decide (n % 4 ≤ 1))
    (hwin1 : 13 * (n + 1) < 10 * (m + 6)) (hwin2 : 3 * (m + 1) < 4 * (n + 6))
    (hPeq : (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) =
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))) :
    201 ≤ n := by
  by_contra hlt
  have hrow := List.all_eq_true.mp no_small_k6_hit_r5 n (List.mem_range.mpr (by omega))
  dsimp only at hrow
  rw [if_pos hn5] at hrow
  have hadd : 5 * (max (n + 10) ((13 * (n + 1)) / 10 - 6) / 5 +
      (m / 5 - max (n + 10) ((13 * (n + 1)) / 10 - 6) / 5)) + 4 = m := by omega
  have hcell := List.all_eq_true.mp hrow
    (m / 5 - max (n + 10) ((13 * (n + 1)) / 10 - 6) / 5) (List.mem_range.mpr (by omega))
  rw [hadd, if_pos h4] at hcell
  exact (decide_eq_true_eq.mp hcell) hPeq

private lemma no_small_k6_r10 {m n : ℕ} (hm10 : n + 10 ≤ m)
    (hm20 : m % 20 = 14 ∨ m % 20 = 19) (hn4 : n % 4 = 0 ∨ n % 4 = 1) (hn5 : n % 5 ≠ 4)
    (hwin1 : 16 * (n + 1) < 11 * (m + 6)) (hwin2 : 2 * (m + 1) < 3 * (n + 6))
    (hPeq : (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) =
      10 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))) :
    201 ≤ n := by
  by_contra hlt
  have hrow := List.all_eq_true.mp no_small_k6_hit_r10 n (List.mem_range.mpr (by omega))
  dsimp only at hrow
  rw [if_pos ⟨hn4, hn5⟩] at hrow
  have hadd : 5 * (max (n + 10) ((16 * (n + 1)) / 11 - 6) / 5 +
      (m / 5 - max (n + 10) ((16 * (n + 1)) / 11 - 6) / 5)) + 4 = m := by omega
  have hcell := List.all_eq_true.mp hrow
    (m / 5 - max (n + 10) ((16 * (n + 1)) / 11 - 6) / 5) (List.mem_range.mpr (by omega))
  rw [hadd, if_pos hm20] at hcell
  exact (decide_eq_true_eq.mp hcell) hPeq

-- =============================================================================
-- SECTION 4: BIRATIONAL FORWARD MAP TO Ẽ_R AND MINIMAL WEIERSTRASS MODELS
-- =============================================================================

private lemma etilde_poly_ident {R t A X1 Ym : ℚ} (hR : R ≠ 0) (ht0 : t ≠ 0)
    (hX1 : X1 = A / t ^ 2)
    (hYm : Ym = (2 * (X1 ^ 2 - 4 * R ^ 2) * t - 6 * R * X1 - 12 * R ^ 3) / (4 * R)) :
    4 * R ^ 2 * t ^ 6 *
      (Ym ^ 2 - (X1 ^ 3 - 8 * R * X1 ^ 2 + 5 * R ^ 2 * X1 + (9 * R ^ 4 + 32 * R ^ 3 + 9 * R ^ 2))) =
      (A ^ 2 - 4 * R ^ 2 * t ^ 4) *
        ((A - 2 * R ^ 2 - 3 * R * t) ^ 2 -
          4 * R ^ 2 * (t ^ 4 + 3 * R * t ^ 3 - 8 * R * t ^ 2 + 3 * R * t + R ^ 2)) := by
  have h1 : 2 * (X1 ^ 2 - 4 * R ^ 2) * t - 6 * R * X1 - 12 * R ^ 3 =
      (2 * A ^ 2 - 6 * R * A * t - 8 * R ^ 2 * t ^ 4 - 12 * R ^ 3 * t ^ 3) / t ^ 3 := by
    rw [hX1]; field_simp; ring
  have hYm2 : 4 * R ^ 2 * t ^ 6 * Ym ^ 2 =
      (A ^ 2 - 3 * R * A * t - 4 * R ^ 2 * t ^ 4 - 6 * R ^ 3 * t ^ 3) ^ 2 := by
    rw [hYm, h1]; field_simp; ring
  have hX1_poly : 4 * R ^ 2 * t ^ 6 *
      (X1 ^ 3 - 8 * R * X1 ^ 2 + 5 * R ^ 2 * X1 + (9 * R ^ 4 + 32 * R ^ 3 + 9 * R ^ 2)) =
      4 * R ^ 2 * (A ^ 3 - 8 * R * A ^ 2 * t ^ 2 + 5 * R ^ 2 * A * t ^ 4 +
        (9 * R ^ 4 + 32 * R ^ 3 + 9 * R ^ 2) * t ^ 6) := by
    rw [hX1]; field_simp
  calc 4 * R ^ 2 * t ^ 6 *
        (Ym ^ 2 - (X1 ^ 3 - 8 * R * X1 ^ 2 + 5 * R ^ 2 * X1 + (9 * R ^ 4 + 32 * R ^ 3 + 9 * R ^ 2)))
      = 4 * R ^ 2 * t ^ 6 * Ym ^ 2 -
          4 * R ^ 2 * t ^ 6 * (X1 ^ 3 - 8 * R * X1 ^ 2 + 5 * R ^ 2 * X1 + (9 * R ^ 4 + 32 * R ^ 3 + 9 * R ^ 2)) := by ring
    _ = (A ^ 2 - 3 * R * A * t - 4 * R ^ 2 * t ^ 4 - 6 * R ^ 3 * t ^ 3) ^ 2 -
          4 * R ^ 2 * (A ^ 3 - 8 * R * A ^ 2 * t ^ 2 + 5 * R ^ 2 * A * t ^ 4 +
            (9 * R ^ 4 + 32 * R ^ 3 + 9 * R ^ 2) * t ^ 6) := by rw [hYm2, hX1_poly]
    _ = (A ^ 2 - 4 * R ^ 2 * t ^ 4) *
          ((A - 2 * R ^ 2 - 3 * R * t) ^ 2 -
            4 * R ^ 2 * (t ^ 4 + 3 * R * t ^ 3 - 8 * R * t ^ 2 + 3 * R * t + R ^ 2)) := by ring

private lemma etilde_of_prod_ratio_aux {m n : ℕ} {R U t w X1 Ym : ℚ}
    (hm : n + 10 ≤ m) (hR : R ≠ 0)
    (hP : (((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) : ℕ) : ℚ) =
      R * (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) : ℕ) : ℚ))
    (hU_def : U = (2 * (n : ℚ) + 7) ^ 2 - 1)
    (ht_def : t = ((2 * (m : ℚ) + 7) ^ 2 - 1) / U)
    (hw_def : w = ((t ^ 3 - R) * U - 16 * (t ^ 2 - R)) / 8)
    (hX1_def : X1 = (2 * R * (w + R) + 3 * R * t) / t ^ 2)
    (hYm_def : Ym = (2 * (X1 ^ 2 - 4 * R ^ 2) * t - 6 * R * X1 - 12 * R ^ 3) / (4 * R)) :
    Ym ^ 2 = X1 ^ 3 - 8 * R * X1 ^ 2 + 5 * R ^ 2 * X1 + (9 * R ^ 4 + 32 * R ^ 3 + 9 * R ^ 2) := by
  have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  have hmn : (n : ℚ) + 10 ≤ (m : ℚ) := by exact_mod_cast hm
  have hUpos : (0 : ℚ) < U := by rw [hU_def]; nlinarith
  have hU0 : U ≠ 0 := hUpos.ne'
  have htgt : (1 : ℚ) < t := by
    rw [ht_def, one_lt_div hUpos, hU_def]
    nlinarith
  have ht0 : t ≠ 0 := (lt_trans (by norm_num : (0 : ℚ) < 1) htgt).ne'
  have h64m : (64 : ℚ) * (((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) : ℕ) : ℚ) =
      ((2 * (m : ℚ) + 7) ^ 2 - 1) * ((2 * (m : ℚ) + 7) ^ 2 - 9) * ((2 * (m : ℚ) + 7) ^ 2 - 25) := by
    push_cast; ring
  have h64n : (64 : ℚ) * (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) : ℕ) : ℚ) =
      ((2 * (n : ℚ) + 7) ^ 2 - 1) * ((2 * (n : ℚ) + 7) ^ 2 - 9) * ((2 * (n : ℚ) + 7) ^ 2 - 25) := by
    push_cast; ring
  have hcr : ((2 * (m : ℚ) + 7) ^ 2 - 1) * ((2 * (m : ℚ) + 7) ^ 2 - 9) * ((2 * (m : ℚ) + 7) ^ 2 - 25) =
      R * (((2 * (n : ℚ) + 7) ^ 2 - 1) * ((2 * (n : ℚ) + 7) ^ 2 - 9) * ((2 * (n : ℚ) + 7) ^ 2 - 25)) := by
    rw [← h64m, ← h64n, hP]; ring
  have hV : t * U = (2 * (m : ℚ) + 7) ^ 2 - 1 := by
    rw [ht_def]; exact div_mul_cancel₀ _ hU0
  have hfac : U * ((t ^ 3 - R) * U ^ 2 - 32 * (t ^ 2 - R) * U + 192 * (t - R)) = 0 := by
    have hid : U * ((t ^ 3 - R) * U ^ 2 - 32 * (t ^ 2 - R) * U + 192 * (t - R)) =
        (t * U) * (t * U - 8) * (t * U - 24) - R * (U * (U - 8) * (U - 24)) := by ring
    rw [hid, hV, hU_def]
    linear_combination hcr
  have hquad : (t ^ 3 - R) * U ^ 2 - 32 * (t ^ 2 - R) * U + 192 * (t - R) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hU0
  have hw : w ^ 2 = t ^ 4 + 3 * R * t ^ 3 - 8 * R * t ^ 2 + 3 * R * t + R ^ 2 := by
    have h256 : (256 : ℚ) ≠ 0 := by norm_num
    have h1 : 256 * (w ^ 2 - (t ^ 4 + 3 * R * t ^ 3 - 8 * R * t ^ 2 + 3 * R * t + R ^ 2)) =
        4 * (t ^ 3 - R) * ((t ^ 3 - R) * U ^ 2 - 32 * (t ^ 2 - R) * U + 192 * (t - R)) := by
      rw [hw_def]; ring
    rw [hquad, mul_zero] at h1
    have h2 : w ^ 2 - (t ^ 4 + 3 * R * t ^ 3 - 8 * R * t ^ 2 + 3 * R * t + R ^ 2) = 0 :=
      (mul_eq_zero.mp h1).resolve_left h256
    linear_combination h2
  set A : ℚ := 2 * R * (w + R) + 3 * R * t
  have hPA : (A - 2 * R ^ 2 - 3 * R * t) ^ 2 -
      4 * R ^ 2 * (t ^ 4 + 3 * R * t ^ 3 - 8 * R * t ^ 2 + 3 * R * t + R ^ 2) = 0 := by
    have hAw : A - 2 * R ^ 2 - 3 * R * t = 2 * R * w := by dsimp only [A]; ring
    rw [hAw]
    linear_combination 4 * R ^ 2 * hw
  have hnum := etilde_poly_ident hR ht0 hX1_def hYm_def
  rw [hPA, mul_zero] at hnum
  have hden0 : (4 : ℚ) * R ^ 2 * t ^ 6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hR)) (pow_ne_zero 6 ht0)
  have hzero : Ym ^ 2 - (X1 ^ 3 - 8 * R * X1 ^ 2 + 5 * R ^ 2 * X1 + (9 * R ^ 4 + 32 * R ^ 3 + 9 * R ^ 2)) = 0 :=
    (mul_eq_zero.mp hnum).resolve_left hden0
  linear_combination hzero

private lemma etilde_weierstrass_r2 {X1 Ym : ℚ}
    (h : Ym ^ 2 = X1 ^ 3 - 8 * 2 * X1 ^ 2 + 5 * 2 ^ 2 * X1 + (9 * 2 ^ 4 + 32 * 2 ^ 3 + 9 * 2 ^ 2)) :
    Ym ^ 2 = (X1 - 5) ^ 3 - (X1 - 5) ^ 2 - 65 * (X1 - 5) + 261 := by
  linear_combination h

private lemma etilde_weierstrass_r52 {X1 Ym : ℚ}
    (h : Ym ^ 2 = X1 ^ 3 - 8 * (5 / 2) * X1 ^ 2 + 5 * (5 / 2) ^ 2 * X1 +
      (9 * (5 / 2) ^ 4 + 32 * (5 / 2) ^ 3 + 9 * (5 / 2) ^ 2)) :
    (8 * Ym) ^ 2 = (4 * X1 - 27) ^ 3 + (4 * X1 - 27) ^ 2 - 1633 * (4 * X1 - 27) + 32963 := by
  linear_combination 64 * h

private lemma etilde_weierstrass_r5 {X1 Ym : ℚ}
    (h : Ym ^ 2 = X1 ^ 3 - 8 * 5 * X1 ^ 2 + 5 * 5 ^ 2 * X1 + (9 * 5 ^ 4 + 32 * 5 ^ 3 + 9 * 5 ^ 2)) :
    Ym ^ 2 = (X1 - 13) ^ 3 - (X1 - 13) ^ 2 - 408 * (X1 - 13) + 6912 := by
  linear_combination h

private lemma etilde_weierstrass_r10 {X1 Ym : ℚ}
    (h : Ym ^ 2 = X1 ^ 3 - 8 * 10 * X1 ^ 2 + 5 * 10 ^ 2 * X1 + (9 * 10 ^ 4 + 32 * 10 ^ 3 + 9 * 10 ^ 2)) :
    Ym ^ 2 = (X1 - 27) ^ 3 + (X1 - 27) ^ 2 - 1633 * (X1 - 27) + 97763 := by
  linear_combination h

private lemma etilde_r2_of_prod {m n : ℕ} (hm : n + 10 ≤ m)
    (hP : (((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) : ℕ) : ℚ) =
      2 * (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) : ℕ) : ℚ)) :
    let U : ℚ := (2 * (n : ℚ) + 7) ^ 2 - 1
    let t : ℚ := ((2 * (m : ℚ) + 7) ^ 2 - 1) / U
    let w : ℚ := ((t ^ 3 - 2) * U - 16 * (t ^ 2 - 2)) / 8
    let X1 : ℚ := (2 * 2 * (w + 2) + 3 * 2 * t) / t ^ 2
    let Ym : ℚ := (2 * (X1 ^ 2 - 4 * 2 ^ 2) * t - 6 * 2 * X1 - 12 * 2 ^ 3) / (4 * 2)
    Ym ^ 2 = (X1 - 5) ^ 3 - (X1 - 5) ^ 2 - 65 * (X1 - 5) + 261 := by
  intro U t w X1 Ym
  exact etilde_weierstrass_r2
    (etilde_of_prod_ratio_aux hm (by norm_num : (2 : ℚ) ≠ 0) hP rfl rfl rfl rfl rfl)

private lemma etilde_r52_of_prod {m n : ℕ} (hm : n + 10 ≤ m)
    (hP : (((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) : ℕ) : ℚ) =
      (5 / 2 : ℚ) * (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) : ℕ) : ℚ)) :
    let U : ℚ := (2 * (n : ℚ) + 7) ^ 2 - 1
    let t : ℚ := ((2 * (m : ℚ) + 7) ^ 2 - 1) / U
    let w : ℚ := ((t ^ 3 - (5 / 2 : ℚ)) * U - 16 * (t ^ 2 - (5 / 2 : ℚ))) / 8
    let X1 : ℚ := (2 * (5 / 2 : ℚ) * (w + (5 / 2 : ℚ)) + 3 * (5 / 2 : ℚ) * t) / t ^ 2
    let Ym : ℚ := (2 * (X1 ^ 2 - 4 * (5 / 2 : ℚ) ^ 2) * t - 6 * (5 / 2 : ℚ) * X1 - 12 * (5 / 2 : ℚ) ^ 3) / (4 * (5 / 2 : ℚ))
    (8 * Ym) ^ 2 = (4 * X1 - 27) ^ 3 + (4 * X1 - 27) ^ 2 - 1633 * (4 * X1 - 27) + 32963 := by
  intro U t w X1 Ym
  exact etilde_weierstrass_r52
    (etilde_of_prod_ratio_aux hm (by norm_num : (5 / 2 : ℚ) ≠ 0) hP rfl rfl rfl rfl rfl)

private lemma etilde_r5_of_prod {m n : ℕ} (hm : n + 10 ≤ m)
    (hP : (((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) : ℕ) : ℚ) =
      5 * (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) : ℕ) : ℚ)) :
    let U : ℚ := (2 * (n : ℚ) + 7) ^ 2 - 1
    let t : ℚ := ((2 * (m : ℚ) + 7) ^ 2 - 1) / U
    let w : ℚ := ((t ^ 3 - 5) * U - 16 * (t ^ 2 - 5)) / 8
    let X1 : ℚ := (2 * 5 * (w + 5) + 3 * 5 * t) / t ^ 2
    let Ym : ℚ := (2 * (X1 ^ 2 - 4 * 5 ^ 2) * t - 6 * 5 * X1 - 12 * 5 ^ 3) / (4 * 5)
    Ym ^ 2 = (X1 - 13) ^ 3 - (X1 - 13) ^ 2 - 408 * (X1 - 13) + 6912 := by
  intro U t w X1 Ym
  exact etilde_weierstrass_r5
    (etilde_of_prod_ratio_aux hm (by norm_num : (5 : ℚ) ≠ 0) hP rfl rfl rfl rfl rfl)

private lemma etilde_r10_of_prod {m n : ℕ} (hm : n + 10 ≤ m)
    (hP : (((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) : ℕ) : ℚ) =
      10 * (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) : ℕ) : ℚ)) :
    let U : ℚ := (2 * (n : ℚ) + 7) ^ 2 - 1
    let t : ℚ := ((2 * (m : ℚ) + 7) ^ 2 - 1) / U
    let w : ℚ := ((t ^ 3 - 10) * U - 16 * (t ^ 2 - 10)) / 8
    let X1 : ℚ := (2 * 10 * (w + 10) + 3 * 10 * t) / t ^ 2
    let Ym : ℚ := (2 * (X1 ^ 2 - 4 * 10 ^ 2) * t - 6 * 10 * X1 - 12 * 10 ^ 3) / (4 * 10)
    Ym ^ 2 = (X1 - 27) ^ 3 + (X1 - 27) ^ 2 - 1633 * (X1 - 27) + 97763 := by
  intro U t w X1 Ym
  exact etilde_weierstrass_r10
    (etilde_of_prod_ratio_aux hm (by norm_num : (10 : ℚ) ≠ 0) hP rfl rfl rfl rfl rfl)


-- =============================================================================
-- COMPLETE `k = 5` MOD-12 DEFECT, 7-RATIO WINDOWS & GENUS-2 QUOTIENT ENGINE
-- =============================================================================

private lemma Ioc_five (n : ℕ) :
    Ioc n (n + 5) = {n + 1, n + 2, n + 3, n + 4, n + 5} := by
  ext x
  simp only [mem_Ioc, mem_insert, mem_singleton]
  omega

private lemma sup_Ioc_five (n : ℕ) (f : ℕ → ℕ) :
    (Ioc n (n + 5)).sup f =
      f (n + 1) ⊔ f (n + 2) ⊔ f (n + 3) ⊔ f (n + 4) ⊔ f (n + 5) := by
  rw [Ioc_five]
  simp [sup_insert, sup_singleton, sup_assoc]

private lemma factorization_prod_five (n p : ℕ) :
    ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)).factorization p =
      (n + 1).factorization p + (n + 2).factorization p + (n + 3).factorization p +
        (n + 4).factorization p + (n + 5).factorization p := by
  rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply]
  rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply]
  rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply]
  rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]

private lemma factorization_two_pow_mul_three_pow (a b p : ℕ) (hp : p.Prime) :
    (2 ^ a * 3 ^ b).factorization p =
      if p = 2 then a else if p = 3 then b else 0 := by
  have h2 : (2 ^ a).factorization p = if p = 2 then a else 0 := by
    by_cases hp2 : p = 2
    · subst hp2
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.prime_two.factorization_self, mul_one]
      simp
    · rw [Nat.factorization_eq_zero_of_not_dvd]
      · simp [hp2]
      · intro hdvd
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))
  have h3 : (3 ^ b).factorization p = if p = 3 then b else 0 := by
    by_cases hp3 : p = 3
    · subst hp3
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.prime_three.factorization_self, mul_one]
      simp
    · rw [Nat.factorization_eq_zero_of_not_dvd]
      · simp [hp3]
      · intro hdvd
        exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hdvd))
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, h2, h3]
  split_ifs <;> omega


private lemma defect5_cases (x : ℕ) :
    let d := 2 ^ (if x % 2 = 0 then 1 else if x % 4 = 1 then 2 else 3) *
             3 ^ (if x % 3 = 0 then 0 else 1)
    (d = 2 ∧ x % 2 = 0 ∧ x % 3 = 0) ∨
    (d = 4 ∧ x % 4 = 1 ∧ x % 3 = 0) ∨
    (d = 6 ∧ x % 2 = 0 ∧ x % 3 ≠ 0) ∨
    (d = 8 ∧ x % 4 = 3 ∧ x % 3 = 0) ∨
    (d = 12 ∧ x % 4 = 1 ∧ x % 3 ≠ 0) ∨
    (d = 24 ∧ x % 4 = 3 ∧ x % 3 ≠ 0) := by
  intro d
  have h4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have h3 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h4 with h4 | h4 | h4 | h4 <;> rcases h3 with h3 | h3 | h3
  · left
    exact ⟨by dsimp [d]; rw [if_pos (by omega), if_pos h3]; norm_num, by omega, h3⟩
  · right; right; left
    exact ⟨by dsimp [d]; rw [if_pos (by omega), if_neg (by omega)]; norm_num, by omega, by omega⟩
  · right; right; left
    exact ⟨by dsimp [d]; rw [if_pos (by omega), if_neg (by omega)]; norm_num, by omega, by omega⟩
  · right; left
    exact ⟨by dsimp [d]; rw [if_neg (by omega), if_pos h4, if_pos h3]; norm_num, h4, h3⟩
  · right; right; right; right; left
    exact ⟨by dsimp [d]; rw [if_neg (by omega), if_pos h4, if_neg (by omega)]; norm_num, h4, by omega⟩
  · right; right; right; right; left
    exact ⟨by dsimp [d]; rw [if_neg (by omega), if_pos h4, if_neg (by omega)]; norm_num, h4, by omega⟩
  · left
    exact ⟨by dsimp [d]; rw [if_pos (by omega), if_pos h3]; norm_num, by omega, h3⟩
  · right; right; left
    exact ⟨by dsimp [d]; rw [if_pos (by omega), if_neg (by omega)]; norm_num, by omega, by omega⟩
  · right; right; left
    exact ⟨by dsimp [d]; rw [if_pos (by omega), if_neg (by omega)]; norm_num, by omega, by omega⟩
  · right; right; right; left
    exact ⟨by dsimp [d]; rw [if_neg (by omega), if_neg (by omega), if_pos h3]; norm_num, h4, h3⟩
  · right; right; right; right; right
    exact ⟨by dsimp [d]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num, h4, by omega⟩
  · right; right; right; right; right
    exact ⟨by dsimp [d]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num, h4, by omega⟩


private lemma min_factorization_three_eq_one_of_add_three {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hdiff : b = a + 3) (ha3 : 3 ∣ a) (hb3 : 3 ∣ b) :
    min (a.factorization 3) (b.factorization 3) = 1 := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hge : 1 ≤ min (a.factorization 3) (b.factorization 3) :=
    le_min ((hp.dvd_iff_one_le_factorization ha.ne').mp ha3)
      ((hp.dvd_iff_one_le_factorization hb.ne').mp hb3)
  have hle : min (a.factorization 3) (b.factorization 3) ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ min (a.factorization 3) (b.factorization 3) := by omega
    have ha9 : 3 ^ 2 ∣ a :=
      (hp.pow_dvd_iff_le_factorization ha.ne').mpr (le_trans h2 (min_le_left _ _))
    have hb9 : 3 ^ 2 ∣ b :=
      (hp.pow_dvd_iff_le_factorization hb.ne').mpr (le_trans h2 (min_le_right _ _))
    have hdvd : 3 ^ 2 ∣ b - a := Nat_dvd_sub (by omega) hb9 ha9
    have : 9 ∣ 3 := by simpa [show b - a = 3 by omega] using hdvd
    exact (by decide : ¬ 9 ∣ 3) this
  omega

private lemma prod_five_eq_defect_mul_lcmInterval (n : ℕ) :
    (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) =
      (2 ^ (if n % 2 = 0 then 1 else if n % 4 = 1 then 2 else 3) *
       3 ^ (if n % 3 = 0 then 0 else 1)) * lcmInterval n 5 := by
  have hLpos : lcmInterval n 5 ≠ 0 := (lcmInterval_pos n 5 (by omega)).ne'
  refine Nat.eq_of_factorization_eq (by positivity) (Nat.mul_ne_zero (by positivity) hLpos) ?_
  intro p
  by_cases hp : p.Prime
  · rw [factorization_prod_five, Nat.factorization_mul (by positivity) hLpos, Finsupp.add_apply,
        factorization_two_pow_mul_three_pow _ _ p hp, factorization_lcmInterval n 5 p (by omega),
        sup_Ioc_five]
    have hs : ∀ x y : ℕ, x ⊔ y = max x y := fun _ _ => rfl
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte]
      have h4c : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases h4c with h0 | h1 | h2 | h3
      · have z1 : (n + 1).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
        have z3 : (n + 3).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
        have z5 : (n + 5).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
        have e2 : (n + 2).factorization 2 = 1 :=
          factorization_two_eq_one_of_mod_four_two (by omega) (by omega)
        have h4 : 2 ≤ (n + 4).factorization 2 :=
          two_le_factorization_two_of_mod_four_zero (by omega) (by omega)
        rw [z1, z3, z5, e2, if_pos (by omega : n % 2 = 0)]
        simp only [zero_add, add_zero, hs, Nat.zero_max, Nat.max_zero]
        omega
      · have z2 : (n + 2).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
        have z4 : (n + 4).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
        have e1 : (n + 1).factorization 2 = 1 :=
          factorization_two_eq_one_of_mod_four_two (by omega) (by omega)
        have e5 : (n + 5).factorization 2 = 1 :=
          factorization_two_eq_one_of_mod_four_two (by omega) (by omega)
        have h3v : 2 ≤ (n + 3).factorization 2 :=
          two_le_factorization_two_of_mod_four_zero (by omega) (by omega)
        rw [z2, z4, e1, e5, if_neg (by omega : n % 2 ≠ 0), if_pos h1]
        simp only [zero_add, add_zero, hs, Nat.zero_max, Nat.max_zero]
        omega
      · have z1 : (n + 1).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
        have z3 : (n + 3).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
        have z5 : (n + 5).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
        have e4 : (n + 4).factorization 2 = 1 :=
          factorization_two_eq_one_of_mod_four_two (by omega) (by omega)
        have h2v : 2 ≤ (n + 2).factorization 2 :=
          two_le_factorization_two_of_mod_four_zero (by omega) (by omega)
        rw [z1, z3, z5, e4, if_pos (by omega : n % 2 = 0)]
        simp only [zero_add, add_zero, hs, Nat.zero_max, Nat.max_zero]
        omega
      · have z2 : (n + 2).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
        have z4 : (n + 4).factorization 2 = 0 := factorization_two_eq_zero_of_odd (by omega)
        have e3 : (n + 3).factorization 2 = 1 :=
          factorization_two_eq_one_of_mod_four_two (by omega) (by omega)
        have ha4 : 4 ∣ n + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
        have hb4 : 4 ∣ n + 5 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
        have hmin : min ((n + 1).factorization 2) ((n + 5).factorization 2) = 2 :=
          min_factorization_two_eq_two_of_add_four (by omega) (by omega) (by omega) ha4 hb4
        rw [z2, z4, e3, if_neg (by omega : n % 2 ≠ 0), if_neg (by omega : n % 4 ≠ 1)]
        simp only [zero_add, add_zero, hs, Nat.zero_max, Nat.max_zero]
        set x := (n + 1).factorization 2
        set y := (n + 5).factorization 2
        have hx2 : 2 ≤ x := by have := min_le_left x y; omega
        have hy2 : 2 ≤ y := by have := min_le_right x y; omega
        have hmm := min_add_max x y
        omega
    · by_cases hp3 : p = 3
      · subst hp3
        simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
        have h3c : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases h3c with h0 | h1 | h2
        · have z1 : (n + 1).factorization 3 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
          have z2 : (n + 2).factorization 3 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
          have z4 : (n + 4).factorization 3 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
          have z5 : (n + 5).factorization 3 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
          rw [z1, z2, z4, z5, if_pos h0]
          simp only [zero_add, add_zero, hs, Nat.zero_max, Nat.max_zero]
        · have z1 : (n + 1).factorization 3 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
          have z3 : (n + 3).factorization 3 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
          have z4 : (n + 4).factorization 3 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
          have h2d : 3 ∣ n + 2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          have h5d : 3 ∣ n + 5 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          have hmin := min_factorization_three_eq_one_of_add_three (by omega) (by omega) (by omega) h2d h5d
          rw [z1, z3, z4, if_neg (by omega : n % 3 ≠ 0)]
          simp only [zero_add, add_zero, hs, Nat.zero_max, Nat.max_zero]
          have hmm := min_add_max ((n + 2).factorization 3) ((n + 5).factorization 3)
          omega
        · have z2 : (n + 2).factorization 3 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
          have z3 : (n + 3).factorization 3 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
          have z5 : (n + 5).factorization 3 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
          have h1d : 3 ∣ n + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          have h4d : 3 ∣ n + 4 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
          have hmin := min_factorization_three_eq_one_of_add_three (by omega) (by omega) (by omega) h1d h4d
          rw [z2, z3, z5, if_neg (by omega : n % 3 ≠ 0)]
          simp only [zero_add, add_zero, hs, Nat.zero_max, Nat.max_zero]
          have hmm := min_add_max ((n + 1).factorization 3) ((n + 4).factorization 3)
          omega
      · simp only [hp2, hp3, ↓reduceIte, zero_add]
        have hp5 : 5 ≤ p := by
          have hp2' : 2 ≤ p := hp.two_le
          have n4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
          omega
        have huniq : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 5 →
            (n + i).factorization p = 0 ∨ (n + j).factorization p = 0 := by
          intro i j hi hij hj
          by_contra hboth
          have h1 : 1 ≤ (n + i).factorization p := by omega
          have h2 : 1 ≤ (n + j).factorization p := by omega
          have hd1 : p ∣ n + i := (hp.dvd_iff_one_le_factorization (by omega)).mpr h1
          have hd2 : p ∣ n + j := (hp.dvd_iff_one_le_factorization (by omega)).mpr h2
          have hdsub : p ∣ (n + j) - (n + i) := Nat_dvd_sub (by omega) hd2 hd1
          have hle : p ≤ (n + j) - (n + i) := Nat.le_of_dvd (by omega) hdsub
          omega
        by_cases h1 : (n + 1).factorization p = 0
        · by_cases h2 : (n + 2).factorization p = 0
          · by_cases h3 : (n + 3).factorization p = 0
            · by_cases h4 : (n + 4).factorization p = 0
              · simp only [h1, h2, h3, h4, zero_add, hs, Nat.zero_max]
              · have h5 : (n + 5).factorization p = 0 :=
                  (huniq 4 5 (by omega) (by omega) (by omega)).resolve_left h4
                simp only [h1, h2, h3, h5, zero_add, add_zero, hs, Nat.zero_max, Nat.max_zero]
            · have h4 : (n + 4).factorization p = 0 :=
                (huniq 3 4 (by omega) (by omega) (by omega)).resolve_left h3
              have h5 : (n + 5).factorization p = 0 :=
                (huniq 3 5 (by omega) (by omega) (by omega)).resolve_left h3
              simp only [h1, h2, h4, h5, zero_add, add_zero, hs, Nat.zero_max, Nat.max_zero]
          · have h3 : (n + 3).factorization p = 0 :=
              (huniq 2 3 (by omega) (by omega) (by omega)).resolve_left h2
            have h4 : (n + 4).factorization p = 0 :=
              (huniq 2 4 (by omega) (by omega) (by omega)).resolve_left h2
            have h5 : (n + 5).factorization p = 0 :=
              (huniq 2 5 (by omega) (by omega) (by omega)).resolve_left h2
            simp only [h1, h3, h4, h5, zero_add, add_zero, hs, Nat.zero_max, Nat.max_zero]
        · have h2 : (n + 2).factorization p = 0 :=
            (huniq 1 2 (by omega) (by omega) (by omega)).resolve_left h1
          have h3 : (n + 3).factorization p = 0 :=
            (huniq 1 3 (by omega) (by omega) (by omega)).resolve_left h1
          have h4 : (n + 4).factorization p = 0 :=
            (huniq 1 4 (by omega) (by omega) (by omega)).resolve_left h1
          have h5 : (n + 5).factorization p = 0 :=
            (huniq 1 5 (by omega) (by omega) (by omega)).resolve_left h1
          simp only [h2, h3, h4, h5, zero_add, add_zero, hs, Nat.zero_max, Nat.max_zero]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma prod_five_strictMono {a b : ℕ} (hab : a < b) :
    (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) <
      (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) := by
  have h1 : a + 1 < b + 1 := by omega
  have h2 : a + 2 < b + 2 := by omega
  have h3 : a + 3 < b + 3 := by omega
  have h4 : a + 4 < b + 4 := by omega
  have h5 : a + 5 < b + 5 := by omega
  gcongr

private lemma prod_five_mono {a b : ℕ} (hab : a ≤ b) :
    (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) ≤
      (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (prod_five_strictMono hlt).le

private lemma prod_five_bounds (a : ℕ) :
    (a + 1) ^ 5 < (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) ∧
      (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) < (a + 5) ^ 5 := by
  have h1 : a + 1 < a + 2 := by omega
  have h2 : a + 1 < a + 3 := by omega
  have h3 : a + 1 < a + 4 := by omega
  have h4 : a + 1 < a + 5 := by omega
  have g2 : a + 2 < a + 5 := by omega
  have g3 : a + 3 < a + 5 := by omega
  have g4 : a + 4 < a + 5 := by omega
  constructor
  · calc (a + 1) ^ 5
        = (a + 1) * (a + 1) * (a + 1) * (a + 1) * (a + 1) := by ring
      _ < (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) := by gcongr
  · calc (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5)
        < (a + 5) * (a + 5) * (a + 5) * (a + 5) * (a + 5) := by gcongr
      _ = (a + 5) ^ 5 := by ring

private lemma linear_envelope_of_prod_ratio5 {m n num den aLo bLo aHi bHi : ℕ}
    (hden : 0 < den)
    (heq : den * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) =
           num * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)))
    (hLo : den * aLo ^ 5 < num * bLo ^ 5)
    (hHi : num * bHi ^ 5 < den * aHi ^ 5) :
    aLo * (n + 1) < bLo * (m + 5) ∧ bHi * (m + 1) < aHi * (n + 5) := by
  have ⟨hm_gt, hm_lt⟩ := prod_five_bounds m
  have ⟨hn_gt, hn_lt⟩ := prod_five_bounds n
  constructor
  · by_contra hge
    have hle : bLo * (m + 5) ≤ aLo * (n + 1) := Nat.le_of_not_lt hge
    have hpow : (bLo * (m + 5)) ^ 5 ≤ (aLo * (n + 1)) ^ 5 := Nat.pow_le_pow_left hle 5
    have h1 : bLo ^ 5 * (m + 5) ^ 5 ≤ aLo ^ 5 * (n + 1) ^ 5 := by simpa [mul_pow] using hpow
    have h2 : den * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) < den * (m + 5) ^ 5 :=
      Nat.mul_lt_mul_of_pos_left hm_lt hden
    have h3 : num * (n + 1) ^ 5 ≤ num * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)) :=
      Nat.mul_le_mul_left num hn_gt.le
    have h4 : num * (n + 1) ^ 5 < den * (m + 5) ^ 5 := by omega
    have hb0 : 0 < bLo ^ 5 := by
      by_contra hb
      have hb' : bLo ^ 5 = 0 := by omega
      rw [hb', mul_zero] at hLo; omega
    have h5 : num * bLo ^ 5 * (n + 1) ^ 5 < den * bLo ^ 5 * (m + 5) ^ 5 := by
      have hmul := Nat.mul_lt_mul_of_pos_left h4 hb0
      calc num * bLo ^ 5 * (n + 1) ^ 5
          = bLo ^ 5 * (num * (n + 1) ^ 5) := by ring
        _ < bLo ^ 5 * (den * (m + 5) ^ 5) := hmul
        _ = den * bLo ^ 5 * (m + 5) ^ 5 := by ring
    have h6 : den * bLo ^ 5 * (m + 5) ^ 5 ≤ den * aLo ^ 5 * (n + 1) ^ 5 := by
      have hmul := Nat.mul_le_mul_left den h1
      calc den * bLo ^ 5 * (m + 5) ^ 5
          = den * (bLo ^ 5 * (m + 5) ^ 5) := by ring
        _ ≤ den * (aLo ^ 5 * (n + 1) ^ 5) := hmul
        _ = den * aLo ^ 5 * (n + 1) ^ 5 := by ring
    have h7 : num * bLo ^ 5 * (n + 1) ^ 5 < den * aLo ^ 5 * (n + 1) ^ 5 := lt_of_lt_of_le h5 h6
    have h8 : den * aLo ^ 5 * (n + 1) ^ 5 < num * bLo ^ 5 * (n + 1) ^ 5 :=
      Nat.mul_lt_mul_of_pos_right hLo (pow_pos (by omega) 5)
    omega
  · by_contra hge
    have hle : aHi * (n + 5) ≤ bHi * (m + 1) := Nat.le_of_not_lt hge
    have hpow : (aHi * (n + 5)) ^ 5 ≤ (bHi * (m + 1)) ^ 5 := Nat.pow_le_pow_left hle 5
    have h1 : aHi ^ 5 * (n + 5) ^ 5 ≤ bHi ^ 5 * (m + 1) ^ 5 := by simpa [mul_pow] using hpow
    have h2 : den * (m + 1) ^ 5 < den * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) :=
      Nat.mul_lt_mul_of_pos_left hm_gt hden
    have h3 : num * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)) ≤ num * (n + 5) ^ 5 :=
      Nat.mul_le_mul_left num hn_lt.le
    have h4 : den * (m + 1) ^ 5 < num * (n + 5) ^ 5 := by omega
    have hb0 : 0 < bHi ^ 5 := by
      by_contra hb
      have hb' : bHi ^ 5 = 0 := by omega
      have ha0 : 0 < aHi ^ 5 := by
        by_contra ha
        have ha' : aHi ^ 5 = 0 := by omega
        rw [ha', mul_zero] at hHi; omega
      have ha_pos : 0 < aHi := by
        by_contra ha
        have ha' : aHi = 0 := by omega
        subst ha'; simp at ha0
      have hpow0 : (bHi * (m + 1)) ^ 5 = 0 := by rw [mul_pow, hb', zero_mul]
      rw [hpow0] at hpow
      have : 0 < (aHi * (n + 5)) ^ 5 := pow_pos (Nat.mul_pos ha_pos (by omega)) 5
      omega
    have h5 : den * bHi ^ 5 * (m + 1) ^ 5 < num * bHi ^ 5 * (n + 5) ^ 5 := by
      have hmul := Nat.mul_lt_mul_of_pos_left h4 hb0
      calc den * bHi ^ 5 * (m + 1) ^ 5
          = bHi ^ 5 * (den * (m + 1) ^ 5) := by ring
        _ < bHi ^ 5 * (num * (n + 5) ^ 5) := hmul
        _ = num * bHi ^ 5 * (n + 5) ^ 5 := by ring
    have h6 : den * aHi ^ 5 * (n + 5) ^ 5 ≤ den * bHi ^ 5 * (m + 1) ^ 5 := by
      have hmul := Nat.mul_le_mul_left den h1
      calc den * aHi ^ 5 * (n + 5) ^ 5
          = den * (aHi ^ 5 * (n + 5) ^ 5) := by ring
        _ ≤ den * (bHi ^ 5 * (m + 1) ^ 5) := hmul
        _ = den * bHi ^ 5 * (m + 1) ^ 5 := by ring
    have h7 : den * aHi ^ 5 * (n + 5) ^ 5 < num * bHi ^ 5 * (n + 5) ^ 5 := lt_of_le_of_lt h6 h5
    have h8 : num * bHi ^ 5 * (n + 5) ^ 5 < den * aHi ^ 5 * (n + 5) ^ 5 :=
      Nat.mul_lt_mul_of_pos_right hHi (pow_pos (by omega) 5)
    omega


private lemma quintic_and_genus2_quotient {m n : ℕ} {a b : ℤ}
    (hrat : b * (((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) : ℕ) : ℤ) =
            a * (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) : ℕ) : ℤ)) :
    let u : ℤ := (n : ℤ) + 3
    let v : ℤ := (m : ℤ) + 3
    b * (v * (v ^ 2 - 1) * (v ^ 2 - 4)) = a * (u * (u ^ 2 - 1) * (u ^ 2 - 4)) ∧
    (2 * b * v ^ 5 - 5 * b * v ^ 3 - 2 * a * u ^ 5 + 5 * a * u ^ 3) ^ 2 =
      9 * b ^ 2 * v ^ 6 + 16 * a * b * u * v ^ 5 - 50 * a * b * u ^ 3 * v ^ 3 +
        16 * a * b * u ^ 5 * v + 9 * a ^ 2 * u ^ 6 := by
  intro u v
  have hm_eq : (((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) : ℕ) : ℤ) =
      v * (v ^ 2 - 1) * (v ^ 2 - 4) := by
    dsimp [v]; push_cast; ring
  have hn_eq : (((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) : ℕ) : ℤ) =
      u * (u ^ 2 - 1) * (u ^ 2 - 4) := by
    dsimp [u]; push_cast; ring
  have hquint : b * (v * (v ^ 2 - 1) * (v ^ 2 - 4)) = a * (u * (u ^ 2 - 1) * (u ^ 2 - 4)) := by
    rwa [hm_eq, hn_eq] at hrat
  refine ⟨hquint, ?_⟩
  have hid :
      (2 * b * v ^ 5 - 5 * b * v ^ 3 - 2 * a * u ^ 5 + 5 * a * u ^ 3) ^ 2 -
        (9 * b ^ 2 * v ^ 6 + 16 * a * b * u * v ^ 5 - 50 * a * b * u ^ 3 * v ^ 3 +
          16 * a * b * u ^ 5 * v + 9 * a ^ 2 * u ^ 6) =
      4 * (b * v ^ 5 - a * u ^ 5) *
        (b * (v * (v ^ 2 - 1) * (v ^ 2 - 4)) - a * (u * (u ^ 2 - 1) * (u ^ 2 - 4))) := by
    ring
  linear_combination hid + 4 * (b * v ^ 5 - a * u ^ 5) * hquint

private lemma main_k5
    (h1 :
      ∀ m n : ℕ, ∀ a b : ℤ,
        ((a = 4 ∧ b = 3 ∧ m % 12 = 3 ∧ n % 2 = 0 ∧ n % 3 ≠ 0 ∧
          18 * (n + 1) < 17 * (m + 5) ∧ 16 * (m + 1) < 17 * (n + 5)) ∨
         (a = 3 ∧ b = 2 ∧
          ((m % 2 = 0 ∧ m % 3 ≠ 0 ∧ n % 12 = 9) ∨ (m % 4 = 1 ∧ m % 3 ≠ 0 ∧ n % 12 = 3)) ∧
          13 * (n + 1) < 12 * (m + 5) ∧ 11 * (m + 1) < 12 * (n + 5)) ∨
         (a = 2 ∧ b = 1 ∧ (m % 3 = 0 ↔ n % 3 = 0) ∧
          ((m % 4 = 1 ∧ n % 2 = 0) ∨ (m % 4 = 3 ∧ n % 4 = 1)) ∧
          8 * (n + 1) < 7 * (m + 5) ∧ 20 * (m + 1) < 23 * (n + 5)) ∨
         (a = 4 ∧ b = 1 ∧ (m % 3 = 0 ↔ n % 3 = 0) ∧ m % 4 = 3 ∧ n % 2 = 0 ∧
          25 * (n + 1) < 19 * (m + 5) ∧ 3 * (m + 1) < 4 * (n + 5)) ∨
         (a = 3 ∧ b = 1 ∧ m % 3 ≠ 0 ∧ n % 3 = 0 ∧
          ((m % 2 = 0 ∧ n % 2 = 0) ∨ (m % 4 = 1 ∧ n % 4 = 1) ∨ (m % 4 = 3 ∧ n % 4 = 3)) ∧
          21 * (n + 1) < 17 * (m + 5) ∧ 4 * (m + 1) < 5 * (n + 5)) ∨
         (a = 6 ∧ b = 1 ∧ m % 3 ≠ 0 ∧ n % 3 = 0 ∧
          ((m % 4 = 1 ∧ n % 2 = 0) ∨ (m % 4 = 3 ∧ n % 4 = 1)) ∧
          10 * (n + 1) < 7 * (m + 5) ∧ 16 * (m + 1) < 23 * (n + 5)) ∨
         (a = 12 ∧ b = 1 ∧ m % 4 = 3 ∧ m % 3 ≠ 0 ∧ n % 6 = 0 ∧
          23 * (n + 1) < 14 * (m + 5) ∧ 17 * (m + 1) < 28 * (n + 5))) →
        n + 10 ≤ m → m ≠ 2 * n + 3 → 16 * (m + 1) * (m + 5) < 49 * (2 * n + 6) ^ 2 →
        let u : ℤ := (n : ℤ) + 3
        let v : ℤ := (m : ℤ) + 3
        b * (v * (v ^ 2 - 1) * (v ^ 2 - 4)) = a * (u * (u ^ 2 - 1) * (u ^ 2 - 4)) →
        (2 * b * v ^ 5 - 5 * b * v ^ 3 - 2 * a * u ^ 5 + 5 * a * u ^ 3) ^ 2 =
          9 * b ^ 2 * v ^ 6 + 16 * a * b * u * v ^ 5 - 50 * a * b * u ^ 3 * v ^ 3 +
            16 * a * b * u ^ 5 * v + 9 * a ^ 2 * u ^ 6 →
        (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m 5 → p ≤ n + 5) →
        (∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∉ Finset.Ioc m (m + 5)) →
        (∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∣ Finset.lcmInterval m 5 → p ^ r ≤ m - n + 4) →
        5 * Nat.choose (m + 5) 5 ∣ Finset.lcmInterval (m - n - 5) 9 →
        Finset.lcmInterval m 5 ≠ Finset.lcmInterval n 5)
    {m n : ℕ}
    (hgap5 : n + 5 + 5 ≤ m)
    (hquad : 16 * (m + 1) * (m + 5) < 49 * (2 * n + 5 + 1) ^ 2)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m 5 → p ≤ n + 5)
    (hpf : ∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∉ Finset.Ioc m (m + 5))
    (hsh : ∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∣ Finset.lcmInterval m 5 → p ^ r ≤ m - n + 5 - 1)
    (hch : 5 * Nat.choose (m + 5) 5 ∣ Finset.lcmInterval (m - n - 5) (2 * 5 - 1))
    (heq : Finset.lcmInterval m 5 = Finset.lcmInterval n 5) : False := by
  have hne2n3 : m ≠ 2 * n + 3 := fun h2 => collision_not_two_mul_add_three_k5 n (h2 ▸ heq)
  have hsh5 : ∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∣ Finset.lcmInterval m 5 → p ^ r ≤ m - n + 4 :=
    fun p r hp hr hdvd => by have := hsh p r hp hr hdvd; omega
  set dn := 2 ^ (if n % 2 = 0 then 1 else if n % 4 = 1 then 2 else 3) *
            3 ^ (if n % 3 = 0 then 0 else 1)
  set dm := 2 ^ (if m % 2 = 0 then 1 else if m % 4 = 1 then 2 else 3) *
            3 ^ (if m % 3 = 0 then 0 else 1)
  set pn := (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)
  set pm := (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)
  have hPn_eq : pn = dn * lcmInterval n 5 := prod_five_eq_defect_mul_lcmInterval n
  have hPm_eq : pm = dm * lcmInterval n 5 := by
    rw [← heq]; exact prod_five_eq_defect_mul_lcmInterval m
  have hPlt : pn < pm := prod_five_strictMono (by omega)
  have hD_lt : dn < dm := by
    by_contra hge
    have : dm * lcmInterval n 5 ≤ dn * lcmInterval n 5 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hEqNat : dn * pm = dm * pn := by
    rw [hPm_eq, hPn_eq]; ring
  have dispatch43 : m % 12 = 3 → n % 2 = 0 → n % 3 ≠ 0 → 3 * pm = 4 * pn → False := by
    intro hm12 hn2 hn3' hratN
    have hratZ : (3 : ℤ) * (pm : ℤ) = (4 : ℤ) * (pn : ℤ) := by exact_mod_cast hratN
    have hwin := linear_envelope_of_prod_ratio5 (m := m) (n := n) (num := 4) (den := 3)
      (aLo := 18) (bLo := 17) (aHi := 17) (bHi := 16) (by omega) hratN (by norm_num) (by norm_num)
    have ⟨hquint, hquot⟩ := quintic_and_genus2_quotient hratZ
    exact h1 m n 4 3 (Or.inl ⟨rfl, rfl, hm12, hn2, hn3', hwin.1, hwin.2⟩)
      hgap5 hne2n3 hquad hquint hquot hsmooth hpf hsh5 hch heq
  have dispatch32 :
      ((m % 2 = 0 ∧ m % 3 ≠ 0 ∧ n % 12 = 9) ∨ (m % 4 = 1 ∧ m % 3 ≠ 0 ∧ n % 12 = 3)) →
      2 * pm = 3 * pn → False := by
    intro hlock hratN
    have hratZ : (2 : ℤ) * (pm : ℤ) = (3 : ℤ) * (pn : ℤ) := by exact_mod_cast hratN
    have hwin := linear_envelope_of_prod_ratio5 (m := m) (n := n) (num := 3) (den := 2)
      (aLo := 13) (bLo := 12) (aHi := 12) (bHi := 11) (by omega) hratN (by norm_num) (by norm_num)
    have ⟨hquint, hquot⟩ := quintic_and_genus2_quotient hratZ
    exact h1 m n 3 2 (Or.inr (Or.inl ⟨rfl, rfl, hlock, hwin.1, hwin.2⟩))
      hgap5 hne2n3 hquad hquint hquot hsmooth hpf hsh5 hch heq
  have dispatch2 :
      (m % 3 = 0 ↔ n % 3 = 0) →
      ((m % 4 = 1 ∧ n % 2 = 0) ∨ (m % 4 = 3 ∧ n % 4 = 1)) →
      1 * pm = 2 * pn → False := by
    intro hmod3 hmod4 hratN
    have hratZ : (1 : ℤ) * (pm : ℤ) = (2 : ℤ) * (pn : ℤ) := by exact_mod_cast hratN
    have hwin := linear_envelope_of_prod_ratio5 (m := m) (n := n) (num := 2) (den := 1)
      (aLo := 8) (bLo := 7) (aHi := 23) (bHi := 20) (by omega) hratN (by norm_num) (by norm_num)
    have ⟨hquint, hquot⟩ := quintic_and_genus2_quotient hratZ
    exact h1 m n 2 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hmod3, hmod4, hwin.1, hwin.2⟩)))
      hgap5 hne2n3 hquad hquint hquot hsmooth hpf hsh5 hch heq
  have dispatch4 :
      (m % 3 = 0 ↔ n % 3 = 0) → m % 4 = 3 → n % 2 = 0 →
      1 * pm = 4 * pn → False := by
    intro hmod3 hm4' hn2 hratN
    have hratZ : (1 : ℤ) * (pm : ℤ) = (4 : ℤ) * (pn : ℤ) := by exact_mod_cast hratN
    have hwin := linear_envelope_of_prod_ratio5 (m := m) (n := n) (num := 4) (den := 1)
      (aLo := 25) (bLo := 19) (aHi := 4) (bHi := 3) (by omega) hratN (by norm_num) (by norm_num)
    have ⟨hquint, hquot⟩ := quintic_and_genus2_quotient hratZ
    exact h1 m n 4 1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hmod3, hm4', hn2, hwin.1, hwin.2⟩))))
      hgap5 hne2n3 hquad hquint hquot hsmooth hpf hsh5 hch heq
  have dispatch3 :
      m % 3 ≠ 0 → n % 3 = 0 →
      ((m % 2 = 0 ∧ n % 2 = 0) ∨ (m % 4 = 1 ∧ n % 4 = 1) ∨ (m % 4 = 3 ∧ n % 4 = 3)) →
      1 * pm = 3 * pn → False := by
    intro hm3' hn3' hmod4 hratN
    have hratZ : (1 : ℤ) * (pm : ℤ) = (3 : ℤ) * (pn : ℤ) := by exact_mod_cast hratN
    have hwin := linear_envelope_of_prod_ratio5 (m := m) (n := n) (num := 3) (den := 1)
      (aLo := 21) (bLo := 17) (aHi := 5) (bHi := 4) (by omega) hratN (by norm_num) (by norm_num)
    have ⟨hquint, hquot⟩ := quintic_and_genus2_quotient hratZ
    exact h1 m n 3 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hm3', hn3', hmod4, hwin.1, hwin.2⟩)))))
      hgap5 hne2n3 hquad hquint hquot hsmooth hpf hsh5 hch heq
  have dispatch6 :
      m % 3 ≠ 0 → n % 3 = 0 →
      ((m % 4 = 1 ∧ n % 2 = 0) ∨ (m % 4 = 3 ∧ n % 4 = 1)) →
      1 * pm = 6 * pn → False := by
    intro hm3' hn3' hmod4 hratN
    have hratZ : (1 : ℤ) * (pm : ℤ) = (6 : ℤ) * (pn : ℤ) := by exact_mod_cast hratN
    have hwin := linear_envelope_of_prod_ratio5 (m := m) (n := n) (num := 6) (den := 1)
      (aLo := 10) (bLo := 7) (aHi := 23) (bHi := 16) (by omega) hratN (by norm_num) (by norm_num)
    have ⟨hquint, hquot⟩ := quintic_and_genus2_quotient hratZ
    exact h1 m n 6 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hm3', hn3', hmod4, hwin.1, hwin.2⟩))))))
      hgap5 hne2n3 hquad hquint hquot hsmooth hpf hsh5 hch heq
  have dispatch12 :
      m % 4 = 3 → m % 3 ≠ 0 → n % 6 = 0 →
      1 * pm = 12 * pn → False := by
    intro hm4' hm3' hn6 hratN
    have hratZ : (1 : ℤ) * (pm : ℤ) = (12 : ℤ) * (pn : ℤ) := by exact_mod_cast hratN
    have hwin := linear_envelope_of_prod_ratio5 (m := m) (n := n) (num := 12) (den := 1)
      (aLo := 23) (bLo := 14) (aHi := 28) (bHi := 17) (by omega) hratN (by norm_num) (by norm_num)
    have ⟨hquint, hquot⟩ := quintic_and_genus2_quotient hratZ
    exact h1 m n 12 1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hm4', hm3', hn6, hwin.1, hwin.2⟩))))))
      hgap5 hne2n3 hquad hquint hquot hsmooth hpf hsh5 hch heq
  have hmc :
      (dm = 2 ∧ m % 2 = 0 ∧ m % 3 = 0) ∨
      (dm = 4 ∧ m % 4 = 1 ∧ m % 3 = 0) ∨
      (dm = 6 ∧ m % 2 = 0 ∧ m % 3 ≠ 0) ∨
      (dm = 8 ∧ m % 4 = 3 ∧ m % 3 = 0) ∨
      (dm = 12 ∧ m % 4 = 1 ∧ m % 3 ≠ 0) ∨
      (dm = 24 ∧ m % 4 = 3 ∧ m % 3 ≠ 0) := defect5_cases m
  have hnc :
      (dn = 2 ∧ n % 2 = 0 ∧ n % 3 = 0) ∨
      (dn = 4 ∧ n % 4 = 1 ∧ n % 3 = 0) ∨
      (dn = 6 ∧ n % 2 = 0 ∧ n % 3 ≠ 0) ∨
      (dn = 8 ∧ n % 4 = 3 ∧ n % 3 = 0) ∨
      (dn = 12 ∧ n % 4 = 1 ∧ n % 3 ≠ 0) ∨
      (dn = 24 ∧ n % 4 = 3 ∧ n % 3 ≠ 0) := defect5_cases n
  rcases hmc with
      ⟨hdm, hm2, hm3⟩ | ⟨hdm, hm4, hm3⟩ | ⟨hdm, hm2, hm3⟩ |
      ⟨hdm, hm4, hm3⟩ | ⟨hdm, hm4, hm3⟩ | ⟨hdm, hm4, hm3⟩ <;>
  rcases hnc with
      ⟨hdn, hn2, hn3⟩ | ⟨hdn, hn4, hn3⟩ | ⟨hdn, hn2, hn3⟩ |
      ⟨hdn, hn4, hn3⟩ | ⟨hdn, hn4, hn3⟩ | ⟨hdn, hn4, hn3⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact dispatch2 (by constructor <;> intro <;> omega) (Or.inl ⟨hm4, hn2⟩)
      (by rw [hdm, hdn] at hEqNat; omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact dispatch3 hm3 hn3 (Or.inl ⟨hm2, hn2⟩)
      (by rw [hdm, hdn] at hEqNat; omega)
  · exact dispatch32 (Or.inl ⟨hm2, hm3, by omega⟩)
      (by rw [hdm, hdn] at hEqNat; omega)
  · omega
  · omega
  · omega
  · omega
  · exact dispatch4 (by constructor <;> intro <;> omega) hm4 hn2
      (by rw [hdm, hdn] at hEqNat; omega)
  · exact dispatch2 (by constructor <;> intro <;> omega) (Or.inr ⟨hm4, hn4⟩)
      (by rw [hdm, hdn] at hEqNat; omega)
  · exact dispatch43 (by omega) hn2 hn3
      (by rw [hdm, hdn] at hEqNat; omega)
  · omega
  · omega
  · omega
  · exact dispatch6 hm3 hn3 (Or.inl ⟨hm4, hn2⟩)
      (by rw [hdm, hdn] at hEqNat; omega)
  · exact dispatch3 hm3 hn3 (Or.inr (Or.inl ⟨hm4, hn4⟩))
      (by rw [hdm, hdn] at hEqNat; omega)
  · exact dispatch2 (by constructor <;> intro <;> omega) (Or.inl ⟨hm4, hn2⟩)
      (by rw [hdm, hdn] at hEqNat; omega)
  · exact dispatch32 (Or.inr ⟨hm4, hm3, by omega⟩)
      (by rw [hdm, hdn] at hEqNat; omega)
  · omega
  · omega
  · exact dispatch12 hm4 hm3 (by omega)
      (by rw [hdm, hdn] at hEqNat; omega)
  · exact dispatch6 hm3 hn3 (Or.inr ⟨hm4, hn4⟩)
      (by rw [hdm, hdn] at hEqNat; omega)
  · exact dispatch4 (by constructor <;> intro <;> omega) hm4 hn2
      (by rw [hdm, hdn] at hEqNat; omega)
  · exact dispatch3 hm3 hn3 (Or.inr (Or.inr ⟨hm4, hn4⟩))
      (by rw [hdm, hdn] at hEqNat; omega)
  · exact dispatch2 (by constructor <;> intro <;> omega) (Or.inr ⟨hm4, hn4⟩)
      (by rw [hdm, hdn] at hEqNat; omega)
  · omega

private lemma main_k6
    (h2 :
      ∀ m n : ℕ, ∀ R : ℚ, 201 ≤ n → n + 11 ≤ m →
        let U : ℚ := (2 * (n : ℚ) + 7) ^ 2 - 1
        let t : ℚ := ((2 * (m : ℚ) + 7) ^ 2 - 1) / U
        let w : ℚ := ((t ^ 3 - R) * U - 16 * (t ^ 2 - R)) / 8
        let X1 : ℚ := (2 * R * (w + R) + 3 * R * t) / t ^ 2
        let Ym : ℚ := (2 * (X1 ^ 2 - 4 * R ^ 2) * t - 6 * R * X1 - 12 * R ^ 3) / (4 * R)
        let Pm : ℕ := (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)
        let Pn : ℕ := (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)
        ((R = 2 ∧ (m % 4 = 2 ∨ m % 4 = 3) ∧ (n % 4 = 0 ∨ n % 4 = 1) ∧ (m % 5 = 4 ↔ n % 5 = 4) ∧
          10 * (n + 1) < 9 * (m + 6) ∧ 8 * (m + 1) < 9 * (n + 6) ∧ Pm = 2 * Pn ∧
          Ym ^ 2 = (X1 - 5) ^ 3 - (X1 - 5) ^ 2 - 65 * (X1 - 5) + 261) ∨
         (R = 5 / 2 ∧ (m % 20 = 4 ∨ m % 20 = 9) ∧ (n % 4 = 2 ∨ n % 4 = 3) ∧ n % 5 ≠ 4 ∧
          8 * (n + 1) < 7 * (m + 6) ∧ 6 * (m + 1) < 7 * (n + 6) ∧ 2 * Pm = 5 * Pn ∧
          (8 * Ym) ^ 2 = (4 * X1 - 27) ^ 3 + (4 * X1 - 27) ^ 2 - 1633 * (4 * X1 - 27) + 32963) ∨
         (R = 5 ∧ m % 5 = 4 ∧ n % 5 ≠ 4 ∧ ((m % 4 ≤ 1 ∧ n % 4 ≤ 1) ∨ (2 ≤ m % 4 ∧ 2 ≤ n % 4)) ∧
          13 * (n + 1) < 10 * (m + 6) ∧ 3 * (m + 1) < 4 * (n + 6) ∧ Pm = 5 * Pn ∧
          Ym ^ 2 = (X1 - 13) ^ 3 - (X1 - 13) ^ 2 - 408 * (X1 - 13) + 6912) ∨
         (R = 10 ∧ (m % 20 = 14 ∨ m % 20 = 19) ∧ (n % 4 = 0 ∨ n % 4 = 1) ∧ n % 5 ≠ 4 ∧
          16 * (n + 1) < 11 * (m + 6) ∧ 2 * (m + 1) < 3 * (n + 6) ∧ Pm = 10 * Pn ∧
          Ym ^ 2 = (X1 - 27) ^ 3 + (X1 - 27) ^ 2 - 1633 * (X1 - 27) + 97763)) →
        False)
    {m n : ℕ}
    (hgap5 : n + 6 + 5 ≤ m)
    (heq : Finset.lcmInterval m 6 = Finset.lcmInterval n 6) : False := by
  have hm10 : n + 10 ≤ m := by omega
  set Pm := (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)
  set Pn := (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)
  set Dm := Pm / lcmInterval m 6
  set Dn := Pn / lcmInterval n 6
  have hPm_eq : Pm = Dm * lcmInterval m 6 :=
    (Nat.div_mul_cancel (lcmInterval_six_dvd_prod m)).symm
  have hPn_eq : Pn = Dn * lcmInterval n 6 :=
    (Nat.div_mul_cancel (lcmInterval_six_dvd_prod n)).symm
  have hcross : Pm * Dn = Dm * Pn := by
    calc Pm * Dn = (Dm * lcmInterval m 6) * Dn := by rw [hPm_eq]
      _ = (Dm * lcmInterval n 6) * Dn := by rw [heq]
      _ = Dm * (Dn * lcmInterval n 6) := by ring
      _ = Dm * Pn := by rw [← hPn_eq]
  have hPlt : Pn < Pm := prod_six_strict_mono (by omega)
  have hPn_pos : 0 < Pn := prod_six_pos n
  have hDlt : Dn < Dm := by nlinarith
  rcases defect_six_cases m with ⟨hmD, hm4, hm5⟩ | ⟨hmD, hm4, hm5⟩ | ⟨hmD, hm4, hm5⟩ | ⟨hmD, hm4, hm5⟩ <;>
  rcases defect_six_cases n with ⟨hnD, hn4, hn5⟩ | ⟨hnD, hn4, hn5⟩ | ⟨hnD, hn4, hn5⟩ | ⟨hnD, hn4, hn5⟩
  all_goals
    change Dm = _ at hmD
    change Dn = _ at hnD
    try omega
  · have hPeq : Pm = 2 * Pn := by rw [hmD, hnD] at hcross; omega
    obtain ⟨hwin1, hwin2⟩ := linear_envelope_of_prod_ratio (m := m) (n := n) (num := 2) (den := 1)
      (aLo := 10) (bLo := 9) (aHi := 9) (bHi := 8)
      (by omega) (by omega) (by omega) (by simpa [Pm, Pn] using hPeq) (by norm_num) (by norm_num)
    have hn201 : 201 ≤ n :=
      no_small_k6_r2 hm10 hm4 hn4 (by simp [hm5, hn5]) hwin1 hwin2 hPeq
    have hPQ : (Pm : ℚ) = 2 * (Pn : ℚ) := by exact_mod_cast hPeq
    exact h2 m n 2 hn201 hgap5 (Or.inl ⟨rfl, hm4, hn4, by simp [hm5, hn5], hwin1, hwin2, hPeq,
      etilde_r2_of_prod hm10 hPQ⟩)
  · have hPeq : Pm = 5 * Pn := by rw [hmD, hnD] at hcross; omega
    obtain ⟨hwin1, hwin2⟩ := linear_envelope_of_prod_ratio (m := m) (n := n) (num := 5) (den := 1)
      (aLo := 13) (bLo := 10) (aHi := 4) (bHi := 3)
      (by omega) (by omega) (by omega) (by simpa [Pm, Pn] using hPeq) (by norm_num) (by norm_num)
    have hm4le : m % 4 ≤ 1 := by omega
    have hn4le : n % 4 ≤ 1 := by omega
    have hn201 : 201 ≤ n :=
      no_small_k6_r5 hm10 hm5 hn5 (by simp [hm4le, hn4le]) hwin1 hwin2 hPeq
    have hPQ : (Pm : ℚ) = 5 * (Pn : ℚ) := by exact_mod_cast hPeq
    exact h2 m n 5 hn201 hgap5 (Or.inr (Or.inr (Or.inl ⟨rfl, hm5, hn5, Or.inl ⟨hm4le, hn4le⟩,
      hwin1, hwin2, hPeq, etilde_r5_of_prod hm10 hPQ⟩)))
  · have hPeq : 2 * Pm = 5 * Pn := by rw [hmD, hnD] at hcross; omega
    obtain ⟨hwin1, hwin2⟩ := linear_envelope_of_prod_ratio (m := m) (n := n) (num := 5) (den := 2)
      (aLo := 8) (bLo := 7) (aHi := 7) (bHi := 6)
      (by omega) (by omega) (by omega) (by simpa [Pm, Pn] using hPeq) (by norm_num) (by norm_num)
    have hm20 : m % 20 = 4 ∨ m % 20 = 9 := by omega
    have hn201 : 201 ≤ n :=
      no_small_k6_r52 hm10 hm20 hn4 hn5 hwin1 hwin2 hPeq
    have hPQ : (Pm : ℚ) = (5 / 2 : ℚ) * (Pn : ℚ) := by
      have h2Q : (2 : ℚ) * (Pm : ℚ) = (5 : ℚ) * (Pn : ℚ) := by exact_mod_cast hPeq
      linarith
    exact h2 m n (5 / 2) hn201 hgap5 (Or.inr (Or.inl ⟨rfl, hm20, hn4, hn5, hwin1, hwin2, hPeq,
      etilde_r52_of_prod hm10 hPQ⟩))
  · have hPeq : Pm = 10 * Pn := by rw [hmD, hnD] at hcross; omega
    obtain ⟨hwin1, hwin2⟩ := linear_envelope_of_prod_ratio (m := m) (n := n) (num := 10) (den := 1)
      (aLo := 16) (bLo := 11) (aHi := 3) (bHi := 2)
      (by omega) (by omega) (by omega) (by simpa [Pm, Pn] using hPeq) (by norm_num) (by norm_num)
    have hm20 : m % 20 = 14 ∨ m % 20 = 19 := by omega
    have hn201 : 201 ≤ n :=
      no_small_k6_r10 hm10 hm20 hn4 hn5 hwin1 hwin2 hPeq
    have hPQ : (Pm : ℚ) = 10 * (Pn : ℚ) := by exact_mod_cast hPeq
    exact h2 m n 10 hn201 hgap5 (Or.inr (Or.inr (Or.inr ⟨rfl, hm20, hn4, hn5, hwin1, hwin2, hPeq,
      etilde_r10_of_prod hm10 hPQ⟩)))
  · have hPeq : Pm = 5 * Pn := by rw [hmD, hnD] at hcross; omega
    obtain ⟨hwin1, hwin2⟩ := linear_envelope_of_prod_ratio (m := m) (n := n) (num := 5) (den := 1)
      (aLo := 13) (bLo := 10) (aHi := 4) (bHi := 3)
      (by omega) (by omega) (by omega) (by simpa [Pm, Pn] using hPeq) (by norm_num) (by norm_num)
    have hm4gt : ¬ m % 4 ≤ 1 := by omega
    have hn4gt : ¬ n % 4 ≤ 1 := by omega
    have hn201 : 201 ≤ n :=
      no_small_k6_r5 hm10 hm5 hn5 (by simp [hm4gt, hn4gt]) hwin1 hwin2 hPeq
    have hPQ : (Pm : ℚ) = 5 * (Pn : ℚ) := by exact_mod_cast hPeq
    exact h2 m n 5 hn201 hgap5 (Or.inr (Or.inr (Or.inl ⟨rfl, hm5, hn5, Or.inr ⟨by omega, by omega⟩,
      hwin1, hwin2, hPeq, etilde_r5_of_prod hm10 hPQ⟩)))
  · have hPeq : Pm = 2 * Pn := by rw [hmD, hnD] at hcross; omega
    obtain ⟨hwin1, hwin2⟩ := linear_envelope_of_prod_ratio (m := m) (n := n) (num := 2) (den := 1)
      (aLo := 10) (bLo := 9) (aHi := 9) (bHi := 8)
      (by omega) (by omega) (by omega) (by simpa [Pm, Pn] using hPeq) (by norm_num) (by norm_num)
    have hn201 : 201 ≤ n :=
      no_small_k6_r2 hm10 hm4 hn4 (by simp [hm5, hn5]) hwin1 hwin2 hPeq
    have hPQ : (Pm : ℚ) = 2 * (Pn : ℚ) := by exact_mod_cast hPeq
    exact h2 m n 2 hn201 hgap5 (Or.inl ⟨rfl, hm4, hn4, by simp [hm5, hn5], hwin1, hwin2, hPeq,
      etilde_r2_of_prod hm10 hPQ⟩)

-- =============================================================================
-- MAIN REDUCTION THEOREM FOR `OMA.R_Erdos677_erdos_677_R1_H4_R1.H2`
-- =============================================================================

/-- Length 5 (`(n + 5)`-smooth) reduced to the 7 exact mod-12 product ratios
    `R = a / b ∈ {4/3, 3/2, 2, 3, 4, 6, 12}` with sharp 5th-root ratio windows,
    centered quintic, genus-2 hyperelliptic quotient `Y_int^2 = F_{a,b}^hom(u, v)`,
    `n + 10 ≤ m`, `m ≠ 2 * n + 3`, quadratic pairing ceiling, prime-power-free
    upper block, prime-power shift bound, and shift-window binomial divisibility. -/
def H1 : Prop :=
  ∀ m n : ℕ, ∀ a b : ℤ,
    ((a = 4 ∧ b = 3 ∧ m % 12 = 3 ∧ n % 2 = 0 ∧ n % 3 ≠ 0 ∧
      18 * (n + 1) < 17 * (m + 5) ∧ 16 * (m + 1) < 17 * (n + 5)) ∨
     (a = 3 ∧ b = 2 ∧
      ((m % 2 = 0 ∧ m % 3 ≠ 0 ∧ n % 12 = 9) ∨ (m % 4 = 1 ∧ m % 3 ≠ 0 ∧ n % 12 = 3)) ∧
      13 * (n + 1) < 12 * (m + 5) ∧ 11 * (m + 1) < 12 * (n + 5)) ∨
     (a = 2 ∧ b = 1 ∧ (m % 3 = 0 ↔ n % 3 = 0) ∧
      ((m % 4 = 1 ∧ n % 2 = 0) ∨ (m % 4 = 3 ∧ n % 4 = 1)) ∧
      8 * (n + 1) < 7 * (m + 5) ∧ 20 * (m + 1) < 23 * (n + 5)) ∨
     (a = 4 ∧ b = 1 ∧ (m % 3 = 0 ↔ n % 3 = 0) ∧ m % 4 = 3 ∧ n % 2 = 0 ∧
      25 * (n + 1) < 19 * (m + 5) ∧ 3 * (m + 1) < 4 * (n + 5)) ∨
     (a = 3 ∧ b = 1 ∧ m % 3 ≠ 0 ∧ n % 3 = 0 ∧
      ((m % 2 = 0 ∧ n % 2 = 0) ∨ (m % 4 = 1 ∧ n % 4 = 1) ∨ (m % 4 = 3 ∧ n % 4 = 3)) ∧
      21 * (n + 1) < 17 * (m + 5) ∧ 4 * (m + 1) < 5 * (n + 5)) ∨
     (a = 6 ∧ b = 1 ∧ m % 3 ≠ 0 ∧ n % 3 = 0 ∧
      ((m % 4 = 1 ∧ n % 2 = 0) ∨ (m % 4 = 3 ∧ n % 4 = 1)) ∧
      10 * (n + 1) < 7 * (m + 5) ∧ 16 * (m + 1) < 23 * (n + 5)) ∨
     (a = 12 ∧ b = 1 ∧ m % 4 = 3 ∧ m % 3 ≠ 0 ∧ n % 6 = 0 ∧
      23 * (n + 1) < 14 * (m + 5) ∧ 17 * (m + 1) < 28 * (n + 5))) →
    n + 10 ≤ m → m ≠ 2 * n + 3 → 16 * (m + 1) * (m + 5) < 49 * (2 * n + 6) ^ 2 →
    let u : ℤ := (n : ℤ) + 3
    let v : ℤ := (m : ℤ) + 3
    b * (v * (v ^ 2 - 1) * (v ^ 2 - 4)) = a * (u * (u ^ 2 - 1) * (u ^ 2 - 4)) →
    (2 * b * v ^ 5 - 5 * b * v ^ 3 - 2 * a * u ^ 5 + 5 * a * u ^ 3) ^ 2 =
      9 * b ^ 2 * v ^ 6 + 16 * a * b * u * v ^ 5 - 50 * a * b * u ^ 3 * v ^ 3 +
        16 * a * b * u ^ 5 * v + 9 * a ^ 2 * u ^ 6 →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m 5 → p ≤ n + 5) →
    (∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∉ Finset.Ioc m (m + 5)) →
    (∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∣ Finset.lcmInterval m 5 → p ^ r ≤ m - n + 4) →
    5 * Nat.choose (m + 5) 5 ∣ Finset.lcmInterval (m - n - 5) 9 →
    Finset.lcmInterval m 5 ≠ Finset.lcmInterval n 5

/-- Length 6 (`(n + 6)`-smooth) completely reduced to affine rational points on the 4 minimal
    Weierstrass elliptic curves `E_2`, `E_{5/2}`, `E_5`, `E_{10}` with `201 ≤ n`, `n + 11 ≤ m`,
    exact mod-20 congruence locks, sharp 6th-root ratio windows, and exact product ratios. -/
def H2 : Prop :=
  ∀ m n : ℕ, ∀ R : ℚ, 201 ≤ n → n + 11 ≤ m →
    let U : ℚ := (2 * (n : ℚ) + 7) ^ 2 - 1
    let t : ℚ := ((2 * (m : ℚ) + 7) ^ 2 - 1) / U
    let w : ℚ := ((t ^ 3 - R) * U - 16 * (t ^ 2 - R)) / 8
    let X1 : ℚ := (2 * R * (w + R) + 3 * R * t) / t ^ 2
    let Ym : ℚ := (2 * (X1 ^ 2 - 4 * R ^ 2) * t - 6 * R * X1 - 12 * R ^ 3) / (4 * R)
    let Pm : ℕ := (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)
    let Pn : ℕ := (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)
    ((R = 2 ∧ (m % 4 = 2 ∨ m % 4 = 3) ∧ (n % 4 = 0 ∨ n % 4 = 1) ∧ (m % 5 = 4 ↔ n % 5 = 4) ∧
      10 * (n + 1) < 9 * (m + 6) ∧ 8 * (m + 1) < 9 * (n + 6) ∧ Pm = 2 * Pn ∧
      Ym ^ 2 = (X1 - 5) ^ 3 - (X1 - 5) ^ 2 - 65 * (X1 - 5) + 261) ∨
     (R = 5 / 2 ∧ (m % 20 = 4 ∨ m % 20 = 9) ∧ (n % 4 = 2 ∨ n % 4 = 3) ∧ n % 5 ≠ 4 ∧
      8 * (n + 1) < 7 * (m + 6) ∧ 6 * (m + 1) < 7 * (n + 6) ∧ 2 * Pm = 5 * Pn ∧
      (8 * Ym) ^ 2 = (4 * X1 - 27) ^ 3 + (4 * X1 - 27) ^ 2 - 1633 * (4 * X1 - 27) + 32963) ∨
     (R = 5 ∧ m % 5 = 4 ∧ n % 5 ≠ 4 ∧ ((m % 4 ≤ 1 ∧ n % 4 ≤ 1) ∨ (2 ≤ m % 4 ∧ 2 ≤ n % 4)) ∧
      13 * (n + 1) < 10 * (m + 6) ∧ 3 * (m + 1) < 4 * (n + 6) ∧ Pm = 5 * Pn ∧
      Ym ^ 2 = (X1 - 13) ^ 3 - (X1 - 13) ^ 2 - 408 * (X1 - 13) + 6912) ∨
     (R = 10 ∧ (m % 20 = 14 ∨ m % 20 = 19) ∧ (n % 4 = 0 ∨ n % 4 = 1) ∧ n % 5 ≠ 4 ∧
      16 * (n + 1) < 11 * (m + 6) ∧ 2 * (m + 1) < 3 * (n + 6) ∧ Pm = 10 * Pn ∧
      Ym ^ 2 = (X1 - 27) ^ 3 + (X1 - 27) ^ 2 - 1633 * (X1 - 27) + 97763)) →
    False

/-- Lengths `k ≥ 7` (`(n + k)`-smooth) with Nagura `6/5` + `7/6` pairing `5 * k < 4 * n`
    and `k < n`, four-hole elimination `n + k + 5 ≤ m`, sharp linear & quadratic pairing ceilings
    (including the asymptotic `3.1`-base pairing ceiling for `k ≥ 27390`), prime-power-free upper
    block, prime-power shift bound, and shift-window binomial divisibility. -/
def H3 : Prop :=
  ∀ m n k : ℕ, 7 ≤ k → 5 * k < 4 * n → k < n → n + k + 5 ≤ m →
    2 * (m + 1) < 7 * (n + k) → 16 * (m + 1) * (m + k) < 49 * (2 * n + k + 1) ^ 2 →
    (27390 ≤ k → 400 * (m + 1) * (m + k) < 961 * (2 * n + k + 1) ^ 2) →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ n + k) →
    (∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∉ Finset.Ioc m (m + k)) →
    (∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∣ Finset.lcmInterval m k → p ^ r ≤ m - n + k - 1) →
    k * Nat.choose (m + k) k ∣ Finset.lcmInterval (m - n - k) (2 * k - 1) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1.H2
  intro m n k hk hm hsmooth heq
  have hgap5 : n + k + 5 ≤ m :=
    collision_gap_ge_add_five_all (by omega) hm heq
  have hceil : 2 * (m + 1) < 7 * (n + k) :=
    collision_linear_ceiling_sharp (by omega) hm heq
  have hquad : 16 * (m + 1) * (m + k) < 49 * (2 * n + k + 1) ^ 2 :=
    collision_pairing_ceiling_seven_half (by omega) hm heq
  have hpf : ∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∉ Finset.Ioc m (m + k) :=
    fun p r hp hr => collision_Ioc_prime_power_free (by omega) hm heq hp hr
  have hsh : ∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∣ Finset.lcmInterval m k → p ^ r ≤ m - n + k - 1 :=
    fun p r hp hr hdvd => collision_prime_power_dvd_le_shift_add (by omega) hm heq hp hr hdvd
  have hch : k * Nat.choose (m + k) k ∣ Finset.lcmInterval (m - n - k) (2 * k - 1) :=
    k_mul_choose_dvd_shift_window (by omega) hm heq
  by_cases hk5 : k = 5
  · subst hk5
    exact main_k5 h1 hgap5 hquad hsmooth hpf hsh hch heq
  · by_cases hk6 : k = 6
    · subst hk6
      exact main_k6 h2 hgap5 heq
    · have h5k4n : 5 * k < 4 * n := collision_five_mul_k_lt_four_mul_n (by omega) hm heq
      have hkn : k < n := collision_k_lt_n (by omega) hm heq
      have hquad31 : 27390 ≤ k → 400 * (m + 1) * (m + k) < 961 * (2 * n + k + 1) ^ 2 :=
        fun hkbig => collision_pairing_ceiling_31 hkbig hm heq
      exact h3 m n k (by omega) h5k4n hkn hgap5 hceil hquad hquad31 hsmooth hpf hsh hch heq

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1
