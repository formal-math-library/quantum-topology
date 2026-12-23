/-
Lemmas only: the offset between the tower bottoms over the integers and modulo two.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.ReductionModTwo
import Canon.Lemmas.FloerTheory.RationalTower.Basic

/-!
# The offset of the two bottoms is intrinsic

Let integral coefficients have a square-zero differential on `∞` whose homology is one rational
tower, as a copy of the Laurent polynomials is.  Then the bottom of the tower modulo two differs
from the one over the integers by an even number, which the module `HF⁺` over `ℤ[U]` determines without its grading:
the classes of degree at most `d + 2 j` in the image of `π` are those all of whose powers of `U`
divide, up to one more power of `U` being torsion, and the bottom modulo two is below that degree
exactly when one of them is not twice a class.  So an isomorphism of the modules `HF⁺` over
`ℤ[U]` that need not keep degrees keeps `d` once the bottom modulo two is kept.

This is an elementary substitute for the invariance of the integral absolute grading in the
definition of the correction term (Ozsváth and Szabó's paper on absolute gradings, Theorem 7.1).

## Main definitions

* `FloerTheory.CorrectionTerm.HasUndoubledClass N j`: the ungraded condition.

## Main results

* `FloerTheory.RationalTower.IsRationalTower.of_equiv`: a copy of the Laurent polynomials qualifies.
* `FloerTheory.CorrectionTerm.exists_bottom_offset`: the offset of the two bottoms.
* `FloerTheory.CorrectionTerm.bottom_eq_of_equiv`: equal bottoms from an ungraded isomorphism.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
open FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels FloerAnalysis.PolynomialHomology

noncomputable section

namespace FloerTheory.CorrectionTerm

/-- Some element that every power of the variable divides, and that is torsion after `A + 1`
steps, is not twice an element after `B` steps, where `A - B = j`. -/
def HasUndoubledClass (N : Type*) [AddCommGroup N] [Module ℤ[X] N] (j : ℤ) : Prop :=
  ∃ (x : N) (A B : ℕ), (A : ℤ) - B = j ∧ (∀ n : ℕ, ∃ y, (X ^ n : ℤ[X]) • y = x) ∧
    (∃ r : ℤ, r ≠ 0 ∧ (C r * X ^ (A + 1) : ℤ[X]) • x = 0) ∧
    ∀ y : N, (C (2 : ℤ) : ℤ[X]) • y ≠ (X ^ B : ℤ[X]) • x

/-- An isomorphism keeps the condition. -/
theorem HasUndoubledClass.map {N N' : Type*} [AddCommGroup N] [Module ℤ[X] N] [AddCommGroup N']
    [Module ℤ[X] N'] (e : N ≃ₗ[ℤ[X]] N') {j : ℤ} (h : HasUndoubledClass N j) :
    HasUndoubledClass N' j := by
  obtain ⟨x, A, B, hj, hdiv, ⟨r, hr, hr0⟩, htwo⟩ := h
  refine ⟨e x, A, B, hj, fun n => ?_, ⟨r, hr, by rw [← map_smul, hr0, map_zero]⟩, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := hdiv n
    exact ⟨e y, by rw [← map_smul, hy]⟩
  · refine htwo (e.symm y) (e.injective ?_)
    rw [map_smul, map_smul, e.apply_symm_apply, hy]

variable {G : Type*} [Finite G] {c : G → G → ℤ → ℤ} {M : G → ℤ} (H : IsGradedBy c M)
include H

omit H [Finite G] in
/-- A copy of the Laurent polynomials has no torsion over the polynomials. -/
theorem eq_zero_or_eq_zero_of_smul
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) {P : ℤ[X]}
    {h : levelHomology c Flavour.infinity.levels} (h0 : P • h = 0) : P = 0 ∨ h = 0 := by
  have := congrArg e h0
  rw [map_smul, map_zero, Algebra.smul_def, mul_eq_zero] at this
  refine this.imp (fun hP => Polynomial.toLaurent_injective (hP.trans (map_zero _).symm))
    fun hh => e.injective (hh.trans (map_zero e).symm)

omit H [Finite G] in
/-- Two classes of a copy of the Laurent polynomials are dependent over the polynomials. -/
theorem exists_smul_eq_smul
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[ℤ[X]] ℤ[T;T⁻¹])
    {h g : levelHomology c Flavour.infinity.levels} (hg : g ≠ 0) :
    ∃ P Q : ℤ[X], P ≠ 0 ∧ P • h = Q • g := by
  obtain ⟨n, Pg, hPg⟩ := (e g).exists_T_pow
  obtain ⟨m, Ph, hPh⟩ := (e h).exists_T_pow
  have key : ∀ (i : ℕ) (z : ℤ[T;T⁻¹]) (P Q : ℤ[X]), toLaurent Q = z * LaurentPolynomial.T (i : ℤ) →
      (P * X ^ i) • z = toLaurent (P * Q) := fun i z P Q hQ => by
    rw [Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent, map_mul, map_mul,
      Polynomial.toLaurent_X_pow, hQ]
    ring
  refine ⟨Pg * X ^ m, Ph * X ^ n, mul_ne_zero (fun h0 => hg ?_) (pow_ne_zero _ X_ne_zero),
    e.injective ?_⟩
  · rw [h0, map_zero] at hPg
    refine e.injective ((mul_eq_zero.1 hPg.symm).resolve_right ?_ |>.trans (map_zero e).symm)
    exact IsUnit.ne_zero (LaurentPolynomial.isUnit_T _)
  · rw [map_smul, map_smul, key _ _ _ _ hPh, key _ _ _ _ hPg, mul_comm]

/-- **Homogeneous classes of the tower are powers of `U` apart up to scalars.** -/
theorem exists_monomial_relation
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[ℤ[X]] ℤ[T;T⁻¹])
    {k n : ℤ} {h g : levelHomology c Flavour.infinity.levels}
    (hh : h ∈ piece c M .infinity n) (hg : g ∈ piece c M .infinity k) (hh0 : h ≠ 0) (hg0 : g ≠ 0) :
    ∃ (p q : ℤ) (i l : ℕ), p ≠ 0 ∧ q ≠ 0 ∧ n - 2 * i = k - 2 * l ∧
      (C p * X ^ i : ℤ[X]) • h = (C q * X ^ l : ℤ[X]) • g := by
  classical
  obtain ⟨P, Q, hP, hPQ⟩ := exists_smul_eq_smul e hg0 (h := h)
  obtain ⟨i, hi⟩ : ∃ i, P.coeff i ≠ 0 := by
    by_contra! hall
    exact hP (Polynomial.ext fun i => by simp [hall i])
  have hcomp : ∀ (S : ℤ[X]) {m : ℤ} (z : levelHomology c Flavour.infinity.levels),
      z ∈ piece c M .infinity m → ∀ j : ℕ,
        component H .infinity (m - 2 * j) (S • z) = (C (S.coeff j) * X ^ j : ℤ[X]) • z := by
    intro S m z hz j
    conv_lhs => rw [S.as_sum_range' (max (S.natDegree + 1) (j + 1)) (by omega), Finset.sum_smul,
      map_sum]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (by omega)) fun l _ hl => ?_]
    · rw [← C_mul_X_pow_eq_monomial,
        component_of_mem H _ (monomial_smul_mem_piece H _ hz _ _), if_pos rfl]
    · rw [← C_mul_X_pow_eq_monomial,
        component_of_mem H _ (monomial_smul_mem_piece H _ hz _ _), if_neg (by omega)]
  have hne : (C (P.coeff i) * X ^ i : ℤ[X]) • h ≠ 0 := fun h0 =>
    (eq_zero_or_eq_zero_of_smul e h0).elim
      (fun hz => mul_ne_zero (C_ne_zero.2 hi) (pow_ne_zero _ X_ne_zero) hz) hh0
  have hl := hcomp P h hh i
  rw [hPQ] at hl
  by_cases hd : ∃ l : ℕ, n - 2 * i = k - 2 * l
  · obtain ⟨l, hl'⟩ := hd
    rw [hl', hcomp Q g hg l] at hl
    exact ⟨P.coeff i, Q.coeff l, i, l, hi,
      fun h0 => hne (hl.symm.trans (by rw [h0, C_0, zero_mul, zero_smul])), hl', hl.symm⟩
  · refine absurd (hl.symm.trans ?_) hne
    rw [Q.as_sum_range, Finset.sum_smul, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← C_mul_X_pow_eq_monomial, component_of_mem H _ (monomial_smul_mem_piece H _ hg _ _),
      if_neg fun h0 => hd ⟨l, h0.symm⟩]

/-- **A copy of the Laurent polynomials is one rational tower.** -/
theorem _root_.FloerTheory.RationalTower.IsRationalTower.of_equiv
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) :
    RationalTower.IsRationalTower c M where
  two_torsionFree h h0 :=
    (eq_zero_or_eq_zero_of_smul e h0).resolve_left (C_ne_zero.2 two_ne_zero)
  exists_undoubled := ⟨e.symm 1, fun z h1 => by
    have h2 := congrArg e h1
    rw [map_smul, e.apply_symm_apply, Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C] at h2
    have := (IsUnit.of_mul_eq_one _ h2).map
      (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 2)) 1)
    rw [LaurentPolynomial.eval₂_C] at this
    exact not_isUnit_zero ((show (Int.castRingHom (ZMod 2)) 2 = 0 by decide) ▸ this)⟩
  dependent {n k h g} hn hk hh hg :=
    exists_monomial_relation H e hn hk (fun h0 => hh 1 one_ne_zero (by rw [h0, smul_zero]))
      (fun h0 => hg 1 one_ne_zero (by rw [h0, smul_zero]))

/-- **The offset of the two bottoms.**  It is even, and it is read from the module `HF⁺` over
`ℤ[U]` without its grading. -/
theorem exists_bottom_offset
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (hQ : RationalTower.IsRationalTower c M) {a d d₂ : ℚ}
    (hd : IsLevelTowerBottom c M a d) (hd₂ : IsLevelTowerBottom (castTwo c) M a d₂) :
    ∃ j₀ : ℤ, d₂ = d + 2 * j₀ ∧
      ∀ j, HasUndoubledClass (levelHomology c Flavour.plus.levels) j ↔ j₀ ≤ j := by
  classical
  have H₂ := isGradedBy_castTwo H
  obtain ⟨Φ, hΦ, hΦdeg, hΦv⟩ := exists_plusMap H
  obtain ⟨⟨k, g, hg, hgi, hgfree, rfl⟩, hlow⟩ := hd
  obtain ⟨⟨k₂, g₂, hg₂, hgi₂, hgfree₂, rfl⟩, hlow₂⟩ := hd₂
  -- the bottom over the integers in the tower
  obtain ⟨hz, hzk, hzg⟩ := exists_mem_infinityPiece H hg hgi
  obtain rfl : Φ hz = g := (existsUnique_mapsToPlus H hz).unique (hΦ hz) hzg
  have himage : ∀ h, Φ h ∈ levelInfinityImage c := fun h => Submodule.subset_span ⟨h, hΦ h⟩
  have hlowtor : ∀ {n : ℤ} (y : levelHomology c Flavour.plus.levels), y ∈ piece c M .plus n →
      y ∈ levelInfinityImage c → n < k → ∃ r : ℤ, r ≠ 0 ∧ (C r : ℤ[X]) • y = 0 := by
    intro n y hy hyi hn
    by_contra! hfree
    have := hlow ⟨n, y, hy, hyi, hfree, rfl⟩
    have : (n : ℚ) < k := by exact_mod_cast hn
    linarith
  -- the bottom modulo two lifts to the tower
  obtain ⟨h₂, hh₂, hh₂g⟩ := exists_mem_infinityPiece H₂ hg₂ hgi₂
  obtain ⟨v₂, hv₂, hv₂s, rfl⟩ := exists_of_mem_piece (H₂.commute .infinity) hh₂
  obtain ⟨v, hvs, hv, rfl⟩ := exists_lift_cycle H hsq hQ.two_torsionFree hv₂ hv₂s
  set h := cycleClass (H.commute .infinity) v hv with hhdef
  have hhk : h ∈ piece c M .infinity k₂ := cycleClass_mem_piece _ hvs
  have hund : ∀ y, (C (2 : ℤ) : ℤ[X]) • y ≠ Φ h := by
    intro y hy
    obtain ⟨u, hu⟩ := (exists_two_smul_iff H hsq _ _).1 ⟨y, hy.trans (hΦv v hv)⟩
    refine hgfree₂ 1 one_ne_zero ?_
    rw [C_1, one_smul, (mapsToPlus_iff H₂ _ hv₂ g₂).1 hh₂g]
    refine (cycleClass_eq_zero (H₂.commute .plus)).2 ⟨u, ?_⟩
    rw [hu, reduceTwo_plusProjection]
  have hhfree : ∀ r : ℤ, r ≠ 0 → (C r : ℤ[X]) • h ≠ 0 := fun r hr h0 => by
    obtain ⟨h', hh'⟩ := hQ.exists_two_smul_eq hr h0
    exact hund (Φ h') (by rw [← map_smul, hh'])
  have hzfree : ∀ r : ℤ, r ≠ 0 → (C r : ℤ[X]) • hz ≠ 0 := fun r hr h0 =>
    hgfree r hr (by rw [← map_smul, h0, map_zero])
  obtain ⟨-, -, i₀, l₀, -, -, hil, -⟩ := hQ.dependent hhk hzk hhfree hzfree
  refine ⟨(i₀ : ℤ) - l₀, ?_, fun j => ⟨?_, fun hj => ?_⟩⟩
  · have : (k₂ : ℚ) - 2 * i₀ = k - 2 * l₀ := by exact_mod_cast hil
    push_cast
    linarith
  · rintro ⟨x, A, B, rfl, hdiv, ⟨r, hr, hr0⟩, htwo⟩
    obtain ⟨s, hs⟩ := exists_sum_component H .plus x
    obtain ⟨n, hn⟩ : ∃ n, ∀ y, (C (2 : ℤ) : ℤ[X]) • y ≠
        (X ^ B : ℤ[X]) • component H .plus n x := by
      by_contra! hall
      choose y hy using hall
      refine htwo (∑ n ∈ s, y n) ?_
      conv_rhs => rw [← hs]
      rw [Finset.smul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ => hy n
    set y := component H .plus n x with hydef
    have hyn : y ∈ piece c M .plus n := component_mem H _ _ _
    have hyi : y ∈ levelInfinityImage c := (mem_infinityImage_iff_forall_pow_smul H hyn).2
      fun m => by
        obtain ⟨z, hzx⟩ := hdiv m
        exact ⟨component H .plus (n + 2 * m) z, by rw [← component_pow_smul, hzx]⟩
    have hr0' : (C r * X ^ (A + 1) : ℤ[X]) • y = 0 := by
      have := component_monomial_smul H .plus r (A + 1) (n - 2 * ((A + 1 : ℕ) : ℤ)) x
      rw [hr0, map_zero, sub_add_cancel] at this
      exact this.symm
    obtain ⟨hy', hy'n, hy'Φ⟩ := exists_mem_infinityPiece H hyn hyi
    have hyΦ : Φ hy' = y := (existsUnique_mapsToPlus H hy').unique (hΦ hy') hy'Φ
    have hy'free : ∀ r : ℤ, r ≠ 0 → (C r : ℤ[X]) • hy' ≠ 0 := fun r hr h0 => by
      obtain ⟨z, hz2⟩ := hQ.exists_two_smul_eq hr h0
      refine hn ((X ^ B : ℤ[X]) • Φ z) ?_
      rw [smul_comm, ← map_smul, hz2, hyΦ]
    obtain ⟨p, q, i, l, -, hq, hil', hrel⟩ := hQ.dependent hy'n hzk hy'free hzfree
    -- above `k + 2 A` a class cannot become torsion after `A + 1` steps
    have hnA : n ≤ k + 2 * A := by
      by_contra! hgt
      obtain ⟨m, rfl⟩ : ∃ m, i = l + (A + 1 + m) := ⟨i - (l + (A + 1)), by omega⟩
      have hcancel : (C p * X ^ (A + 1 + m) : ℤ[X]) • hy' = (C q : ℤ[X]) • hz := by
        have h0 : (X ^ l : ℤ[X]) • ((C p * X ^ (A + 1 + m) : ℤ[X]) • hy' - (C q : ℤ[X]) • hz) =
            0 := by
          rw [smul_sub, smul_smul, smul_smul, mul_comm (X ^ l) (C q), sub_eq_zero]
          rw [show X ^ l * (C p * X ^ (A + 1 + m)) = (C p * X ^ (l + (A + 1 + m)) : ℤ[X]) by
            rw [pow_add]; ring]
          exact hrel
        exact sub_eq_zero.1 (RationalTower.eq_zero_of_pow_smul H l h0)
      refine hgfree (r * q) (mul_ne_zero hr hq) ?_
      have := congrArg Φ hcancel
      rw [map_smul, map_smul, hyΦ] at this
      rw [map_mul, mul_smul, ← this, smul_smul,
        show C r * (C p * X ^ (A + 1 + m)) = (C p * X ^ m * (C r * X ^ (A + 1)) : ℤ[X]) by
          rw [pow_add]; ring, mul_smul, hr0', smul_zero]
    -- the class after `B` steps is not zero modulo two
    obtain ⟨w, hw, hws, hwy⟩ := exists_of_mem_piece (H.commute .infinity)
      (pow_smul_mem_piece H .infinity hy'n B)
    have hred : levelDifferential (castTwo c) Flavour.infinity.levels (reduceTwo _ w) = 0 := by
      rw [← reduceTwo_levelDifferential H, hw, map_zero]
    have hle := hlow₂ (a := ((n - 2 * B : ℤ) : ℚ) + a) ⟨n - 2 * B,
      cycleClass (H₂.commute .plus) (plusProjection _ G (reduceTwo _ w))
        (by rw [← projection_differential H₂, hred, map_zero]),
      cycleClass_mem_piece (H₂.commute .plus) ((Finsupp.mem_supported' _ _).2 fun ⟨x, i⟩ hp => by
        rw [projection_apply, reduceTwo_apply,
          (Finsupp.mem_supported' ℤ _).1 hws _ fun e => hp (by simpa [levelDegree] using e),
          Int.cast_zero]),
      Submodule.subset_span ⟨_, (mapsToPlus_iff H₂ _ hred _).2 rfl⟩, fun r' hr' h0 => ?_, rfl⟩
    · have : (k₂ : ℚ) - 2 * i₀ = k - 2 * l₀ := by exact_mod_cast hil
      have hnA' : (n : ℚ) ≤ k + 2 * A := by exact_mod_cast hnA
      have : (((i₀ : ℤ) - l₀ : ℤ) : ℚ) ≤ (((A : ℤ) - B : ℤ) : ℚ) := by
        push_cast at hle ⊢
        linarith
      exact_mod_cast this
    · obtain rfl : r' = 1 := (by decide : ∀ r : ZMod 2, r ≠ 0 → r = 1) r' hr'
      rw [map_one] at h0
      replace h0 := (cycleClass_eq_zero (H₂.commute .plus)).1 ((one_smul _ _).symm.trans h0)
      rw [← reduceTwo_plusProjection] at h0
      obtain ⟨z, hz'⟩ := (exists_two_smul_iff H hsq _
        (by rw [← projection_differential H, hw, map_zero])).2 h0
      refine hn z (hz'.trans ?_)
      rw [← hΦv w hw, hwy, map_smul, hyΦ]
  · obtain ⟨A, B, hAB, hA⟩ : ∃ A B : ℕ, (A : ℤ) - B = j ∧ (A : ℤ) = max j 0 :=
      ⟨j.toNat, (-j).toNat, by omega, by omega⟩
    obtain ⟨h', hh', hBh⟩ := exists_mem_piece_pow_smul_eq H hhk B
    refine ⟨Φ h', A, B, hAB,
      (mem_infinityImage_iff_forall_pow_smul H (hΦdeg _ _ hh')).1 (himage h'), ?_, fun y => ?_⟩
    · obtain ⟨r, hr, hr0⟩ := hlowtor ((X ^ (A + 1) : ℤ[X]) • Φ h')
        (pow_smul_mem_piece H .plus (hΦdeg _ _ hh') (A + 1))
        (Submodule.smul_mem _ _ (himage h')) (by push_cast; omega)
      exact ⟨r, hr, by rw [mul_smul, hr0]⟩
    · rw [← map_smul, hBh]
      exact hund y

/-- **Ungraded isomorphisms keep the bottom over the integers**, once the bottoms modulo two
agree. -/
theorem bottom_eq_of_equiv
    {G' : Type*} [Finite G'] {c' : G' → G' → ℤ → ℤ} {M' : G' → ℤ} (H' : IsGradedBy c' M')
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (hsq' : ∀ v, levelDifferential c' Flavour.infinity.levels
      (levelDifferential c' Flavour.infinity.levels v) = 0)
    (hQ : RationalTower.IsRationalTower c M) (hQ' : RationalTower.IsRationalTower c' M')
    (φ : levelHomology c Flavour.plus.levels ≃ₗ[ℤ[X]] levelHomology c' Flavour.plus.levels)
    {a a' d d' d₂ : ℚ} (hd : IsLevelTowerBottom c M a d) (hd' : IsLevelTowerBottom c' M' a' d')
    (hd₂ : IsLevelTowerBottom (castTwo c) M a d₂)
    (hd₂' : IsLevelTowerBottom (castTwo c') M' a' d₂) : d = d' := by
  obtain ⟨j₀, hj, hiff⟩ := exists_bottom_offset H hsq hQ hd hd₂
  obtain ⟨j₀', hj', hiff'⟩ := exists_bottom_offset H' hsq' hQ' hd' hd₂'
  have heq : j₀ = j₀' := le_antisymm ((hiff _).1 (((hiff' _).2 le_rfl).map φ.symm))
    ((hiff' _).1 (((hiff _).2 le_rfl).map φ))
  subst heq
  linarith

end FloerTheory.CorrectionTerm

end
