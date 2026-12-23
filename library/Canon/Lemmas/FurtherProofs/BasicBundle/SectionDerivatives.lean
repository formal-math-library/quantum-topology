/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.OppositeWord
import Canon.Lemmas.FurtherProofs.BasicBundle.WordSections

/-!
# Derivatives of sections on words

Functions on words that change with the isomorphisms of bundles like a linear form on the vacuum
module of level one satisfy the relations of the vacuum: they are constant in the directions of the
functions on the second chart, and along a root loop with a simple pole they are polynomials of
bounded degree, since the family of bundles extends to infinity.

## Main results

* `HopfAlgebra.CellDatum.WordFunction.ChangesLike.derivative_eq_zero`: functions on the second
  chart.
* `HopfAlgebra.CellDatum.WordFunction.ChangesLike.exists_pow_derivative_eq_zero`: **root loops with
  a simple pole.**
-/

noncomputable section

open LieAlgebra.AffineLaurent TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Polynomial nonZeroDivisors

/-- An identity between polynomials in a variable and in its inverse bounds the degrees. -/
theorem LaurentPolynomial.natDegree_le_of_mul_invert_eq {R : Type*} [CommRing R] {P Q A B : R[X]}
    {K n : ℕ} (h : Polynomial.toLaurent P * invert (Polynomial.toLaurent A) ^ n =
      invert (Polynomial.toLaurent Q) * Polynomial.toLaurent B ^ n) (hA : A.coeff 0 ∈ R⁰)
    (hB : B.natDegree ≤ K) : P.natDegree ≤ n * K := by
  have h1 : P * A.reverse ^ n * Polynomial.X ^ Q.natDegree =
      Q.reverse * (B ^ n * Polynomial.X ^ (n * A.natDegree)) := by
    refine Polynomial.toLaurent_injective ?_
    simp only [map_mul, Polynomial.toLaurent_X_pow]
    rw [map_pow, map_pow, toLaurent_reverse, toLaurent_reverse, mul_pow, T_pow, Nat.cast_mul]
    linear_combination (T (n * A.natDegree) * T Q.natDegree) * h
  by_contra! hP
  have hP0 : P ≠ 0 := fun h0 => by simp [h0] at hP
  have h2 := congrArg (fun p => p.coeff (P.natDegree + n * A.natDegree + Q.natDegree)) h1
  have hrev (p : R[X]) : p.reverse.natDegree ≤ p.natDegree := Polynomial.reverse_natDegree_le p
  have h3 : (P * A.reverse ^ n * Polynomial.X ^ Q.natDegree).coeff
      (P.natDegree + n * A.natDegree + Q.natDegree) = P.leadingCoeff * A.coeff 0 ^ n := by
    rw [Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_add_eq_of_natDegree_le le_rfl
      (Polynomial.natDegree_pow_le_of_le n (hrev A)), Polynomial.coeff_pow_of_natDegree_le (hrev A),
      Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
    rfl
  have h4 : (Q.reverse * (B ^ n * Polynomial.X ^ (n * A.natDegree))).natDegree ≤
      Q.natDegree + (n * K + n * A.natDegree) :=
    Polynomial.natDegree_mul_le_of_le (hrev Q) (Polynomial.natDegree_mul_le_of_le
      (Polynomial.natDegree_pow_le_of_le n hB) (Polynomial.natDegree_X_pow_le _))
  refine hP0 (Polynomial.leadingCoeff_eq_zero.1
    ((mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hA n)).1 (h3.symm.trans (h2.trans ?_))))
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {C : TwoChartCurve ℂ} {E : C.Disc}
  {R : Type} [CommRing R] [Algebra ℂ R]

/-- Words tangent to functions on a chart are points over this chart. -/
theorem IsTangent.exists_pointsMap_eq {B : Type} [CommRing B] [Algebra ℂ B] {j : B →ₐ[ℂ] C.A}
    (hj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id R R) j)) {b : B}
    {x : PointDerivation ℂ H} {q : List (ι × ℂ[X] ⊗[ℂ] C.A)}
    (hq : D.IsTangent hκ hκs E q (j b ⊗ₜ x)) {s : R} (hs : s * s = 0) :
    ∃ δ : Points ℂ H (R ⊗[ℂ] B), pointsMap ℂ H
      ((Algebra.TensorProduct.map (AlgHom.id R R) j).restrictScalars ℂ) δ =
        D.word (substWord s q) := by
  let f := (Algebra.TensorProduct.map (AlgHom.id R R) j).restrictScalars ℂ
  have hr (a : H) : (D.word (substWord s q)).toAlgHom a ∈ f.range := by
    refine ⟨algebraMap ℂ _ (Coalgebra.counit a) +
      s ⊗ₜ (PointDerivation.toForm ℂ H x a • b), ?_⟩
    refine Eq.trans ?_ (congrArg (fun φ => φ.ofConv a) (hq R s hs).1).symm
    change f _ = algebraMap ℂ _ (Coalgebra.counit a) +
      s • ((1 : R) ⊗ₜ[ℂ] (PointDerivation.toForm ℂ H x a • j b))
    rw [map_add, f.commutes, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← map_smul]
    rfl
  let e := AlgEquiv.ofInjective f hj
  refine ⟨Points.ofAlgHom ℂ H (e.symm.toAlgHom.comp
    ((D.word (substWord s q)).toAlgHom.codRestrict _ hr)), Points.toAlgHom_injective
      (AlgHom.ext fun a => ?_)⟩
  exact congrArg Subtype.val (e.apply_symm_apply _)

/-- Root loops are nilpotent on each vector of a vacuum module. -/
theorem VacuumModule.exists_pow_act_apply_eq_zero {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ)
    (E : C.Disc) (a : C.A) (i : ι) (z : N.V) :
    ∃ k : ℕ, (N.act E (a ⊗ₜ D.rootVector i) ^ k) z = 0 := by
  obtain ⟨k, hk⟩ := exists_pow_restrictScalars_apply_eq_zero N.isSmooth
    (D.form_rootVector_self i hκ) (N.isVacuumModule.exists_pow_apply_eq_zero i)
    (LaurentSeries.expand E.exp ℂ (1 ⊗ₜ a)) (1 ⊗ₜ z)
  rw [N.seriesAction_expand_tmul, one_smul] at hk
  refine ⟨k, (TensorProduct.lid ℂ N.V).symm.injective ?_⟩
  rw [map_zero, ← hk]
  clear hk
  induction k generalizing z with
  | zero => rfl
  | succ k ih => exact ih _

namespace WordFunction

variable {θ : D.WordFunction hκ hκs E} {ℓ : ℕ} {N₁ : D.VacuumModule hκ hκs 1}
  {φ : Module.Dual ℂ N₁.V}

/-- The values of a linear form at a word followed by a letter have bounded degree in the parameter
of the letter. -/
theorem natDegree_value_le {k : ℕ} (N : D.VacuumModule hκ hκs k) (φ : Module.Dual ℂ N.V) {i : ι}
    {a : C.A} {K : ℕ} (hK : (N.act E (a ⊗ₜ D.rootVector i) ^ K) N.v₀ = 0)
    {w : List (ι × R ⊗[ℂ] C.A)} (hw : θ.toFun R w ∈ R⁰) :
    (N.value E φ (mapBase Polynomial.CAlgHom w ++
      substWord Polynomial.X [(i, Polynomial.X ⊗ₜ a)])).natDegree ≤ K := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
  have h1 := factorial_smul_coeff_app (formSection θ N φ N.v₀) i a hw n
  have h2 (z : N.V) : ((derivative (isTangent_singleton i a) ^ n) (formSection θ N φ z)) =
      formSection θ N φ ((N.act E (a ⊗ₜ D.rootVector i) ^ n) z) := by
    clear h1 hn
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, derivative_formSection, ih, pow_succ,
        Module.End.mul_apply]
  rw [h2, Module.End.pow_map_zero_of_le hn.le hK, app_formSection, app_formSection,
    TensorProduct.tmul_zero, map_zero, map_zero, ← N.value_eq_operator, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 n.factorial_ne_zero)] at h1
  exact h1

open LaurentPolynomial in
/-- **Root loops with a simple pole**: along them the functions that change like a linear form are
polynomials of bounded degree. -/
theorem ChangesLike.exists_pow_derivative_eq_zero [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) {N₁ : D.VacuumModule hκ hκs 1}
    {φ : Module.Dual ℂ N₁.V} (hφ : ∀ (R : Type) [CommRing R] [Algebra ℂ R]
      (w : List (ι × R ⊗[ℂ] C.A)), θ.toFun R w ∈ R⁰ → N₁.value E φ w ∈ R⁰)
    {h : θ.sections ℓ} (hh : ChangesLike N₁ φ h) (i : ι) :
    ∃ (a : C.A) (γ : List (ι × ℂ ⊗[ℂ] C.A)) (k : ℕ),
      E.exp a - HahnSeries.single (-1) 1 ∈ LaurentSeries.degreeGE 0 ∧
      ∀ (R : Type) [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.A)) (hw : θ.toFun R w ∈ R⁰),
        (θ.translate γ).toFun R w ∈ R⁰ →
          app ((derivative (isTangent_singleton i a) ^ k) h) w hw = 0 := by
  obtain ⟨a, g, v, ha, hv⟩ := D.exists_opposite_word E hD i
  obtain ⟨K, hK⟩ := N₁.exists_pow_act_apply_eq_zero E a i N₁.v₀
  let γ : List (ι × ℂ ⊗[ℂ] C.A) := v.map (Prod.map id fun a => 1 ⊗ₜ a)
  refine ⟨a, γ, ℓ * K + 1, ha, fun R _ _ w hw hw' => ?_⟩
  let q : List (ι × ℂ[X] ⊗[ℂ] C.A) := [(i, Polynomial.X ⊗ₜ a)]
  let q' : List (ι × ℂ[X] ⊗[ℂ] C.A) := [(D.opp i, Polynomial.X ⊗ₜ g)]
  have hq' : D.IsTangent hκ hκs E q' (g ⊗ₜ D.rootVector (D.opp i)) := isTangent_singleton _ g
  let f : R[X] →ₐ[ℂ] R[T;T⁻¹] := Polynomial.toLaurentAlg.restrictScalars ℂ
  let f' : R[X] →ₐ[ℂ] R[T;T⁻¹] :=
    ((invert (R := R)).toAlgHom.comp Polynomial.toLaurentAlg).restrictScalars ℂ
  have hc : f'.comp Polynomial.CAlgHom = f.comp Polynomial.CAlgHom := AlgHom.ext fun r => by
    change invert (Polynomial.toLaurent (Polynomial.C r)) = Polynomial.toLaurent (Polynomial.C r)
    rw [Polynomial.toLaurent_C, invert_C]
  have hfX : D.word (substWord (f Polynomial.X) q) = D.x i ((T 1 : R[T;T⁻¹]) ⊗ₜ[ℂ] a) := by
    have h1 : f Polynomial.X = T 1 := Polynomial.toLaurent_X
    simp [q, h1, substWord, mapBase, word]
  have hfX' : D.word (substWord (f' Polynomial.X) q') =
      D.x (D.opp i) ((T (-1) : R[T;T⁻¹]) ⊗ₜ[ℂ] g) := by
    have h1 : f' Polynomial.X = T (-1) :=
      (congrArg invert Polynomial.toLaurent_X).trans (invert_T 1)
    simp [q', h1, substWord, mapBase, word]
  have hγ : mapBase (f'.comp (Algebra.ofId ℂ R[X])) γ = v.map (Prod.map id fun a => 1 ⊗ₜ a) := by
    rw [mapBase, List.map_map]
    exact List.map_congr_left fun p _ => Prod.ext rfl (by simp)
  have h1 := hh R[X] R[X] R[T;T⁻¹] f f' (mapBase Polynomial.CAlgHom w ++ substWord Polynomial.X q)
    (mapBase Polynomial.CAlgHom w ++ substWord Polynomial.X q' ++ mapBase (Algebra.ofId ℂ R[X]) γ)
    (mem_poly (isTangent_singleton i a) hw) (mem_poly (θ := θ.translate γ) hq' hw') (by
      obtain ⟨δ, hδ⟩ := hv R[T;T⁻¹] ⟨T 1, T (-1), by rw [← T_add, add_neg_cancel, T_zero], by
        rw [← T_add, neg_add_cancel, T_zero]⟩
      refine ⟨1, δ, ?_⟩
      rw [mapBase_append, mapBase_append, mapBase_append, mapBase_mapBase, mapBase_mapBase,
        mapBase_mapBase, mapBase_substWord, mapBase_substWord, hc, map_one, one_mul, D.word_append,
        D.word_append, D.word_append, hfX, hfX', hγ, mul_assoc, mul_assoc, ← mul_assoc (D.x _ _)]
      exact congrArg (_ * ·) hδ)
  have h2 := natDegree_le_of_mul_invert_eq h1 (by
    have h3 := coeff_zero_toFun (θ := (ofForm E N₁ φ).translate γ) (v := w) hq'
    exact (congrArg (· ∈ R⁰) h3).mpr (hφ R _ hw')) (natDegree_value_le N₁ φ hK hw)
  rw [← factorial_smul_coeff_app h i a hw,
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h2), smul_zero]

/-- Functions that change like a linear form are constant in the directions of the functions on the
second chart, up to an element with square zero. -/
theorem ChangesLike.mul_app_derivative_eq_zero (hφ : ∀ (R : Type) [CommRing R] [Algebra ℂ R]
      (w : List (ι × R ⊗[ℂ] C.A)), θ.toFun R w ∈ R⁰ → N₁.value E φ w ∈ R⁰)
    {h : θ.sections ℓ} (hh : ChangesLike N₁ φ h) {b : C.A₁} {x : PointDerivation ℂ H}
    {q : List (ι × ℂ[X] ⊗[ℂ] C.A)} (hq : D.IsTangent hκ hκs E q (C.i₁ b ⊗ₜ x))
    {w : List (ι × R ⊗[ℂ] C.A)} (hw : θ.toFun R w ∈ R⁰) {s : R} (hs : s * s = 0) :
    s * app (derivative hq h) w hw = 0 := by
  obtain ⟨δ, hδ⟩ := hq.exists_pointsMap_eq (C.res₁_injective R) hs
  have h1 := hh R R R (AlgHom.id ℂ R) (AlgHom.id ℂ R) (w ++ substWord s q) w
    (mem_append hq hs hw) hw ⟨1, δ, by
      rw [mapBase_id, mapBase_id, map_one, one_mul, D.word_append, hδ]⟩
  have h2 : N₁.act E (C.i₁ b ⊗ₜ x) N₁.v₀ = 0 :=
    N₁.isVacuumModule.regular_apply _ _ ((E.mem_range_iff _).1 ⟨b, rfl⟩)
  have h3 : N₁.value E φ (w ++ substWord s q) = N₁.value E φ w := by
    rw [N₁.value_eq_operator, N₁.operator_append, (hq _ _ hs).2, Module.End.mul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul, h2,
      TensorProduct.tmul_zero, smul_zero, add_zero, Module.End.one_apply, N₁.value_eq_operator]
  rw [h3, AlgHom.id_apply, AlgHom.id_apply, app_append h hq hs hw] at h1
  exact add_eq_left.1 ((mul_cancel_right_mem_nonZeroDivisors (pow_mem (hφ _ _ hw) ℓ)).1 h1)

/-- Functions that change like a linear form are constant in the directions of the functions on the
second chart. -/
theorem ChangesLike.derivative_eq_zero (hφ : ∀ (R : Type) [CommRing R] [Algebra ℂ R]
      (w : List (ι × R ⊗[ℂ] C.A)), θ.toFun R w ∈ R⁰ → N₁.value E φ w ∈ R⁰)
    {h : θ.sections ℓ} (hh : ChangesLike N₁ φ h) {b : C.A₁} {x : PointDerivation ℂ H}
    {q : List (ι × ℂ[X] ⊗[ℂ] C.A)} (hq : D.IsTangent hκ hκs E q (C.i₁ b ⊗ₜ x)) :
    derivative hq h = 0 := by
  refine ext_app fun p => ?_
  have h1 := hh.mul_app_derivative_eq_zero (R := DualNumber p.R) hφ hq (mem_dual p.mem)
    DualNumber.eps_mul_eps
  rw [app_dual _ p.mem] at h1
  have h2 : app (derivative hq h) p.w p.mem = 0 := by simpa using congrArg TrivSqZeroExt.snd h1
  exact h2

end WordFunction

end HopfAlgebra.CellDatum
