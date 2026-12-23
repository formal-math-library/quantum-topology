/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CompactOperators
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Matrix algebras onto corners of the compact operators

An equivariant map of a matrix algebra into the compact operators with a projective action that
takes the unit to an idempotent of rank the size of the matrices is a bijection on equivariant
`K_0`: both groups are the twisted part of the representation ring of the extension, by
flattening idempotents over the range of that idempotent.  The idempotent need not be
orthogonal.

## Main results

* `KTheory.IsCompactOperatorModel.k0Map_matrix_bijective`: the bijection.
-/

open InnerProductSpace Matrix Module
open scoped Matrix.Norms.Operator

namespace KTheory.IsCompactOperatorModel

variable {H E : Type*} [Group H] [TopologicalSpace H] [Group E] [TopologicalSpace E]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] {ev : A →ₙₐ[ℂ] (𝓗 →L[ℂ] 𝓗)} {W : E →* (𝓗 →L[ℂ] 𝓗)}
  {α : AlgAction H A} {q : E →* H} {χ : E → ℂ} {δ : Type*} [Fintype δ] [DecidableEq δ]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The value at the unit of an equivariant map of a matrix algebra is fixed by the action. -/
theorem toFun_map_one {β : AlgAction H (Matrix δ δ ℂ)} {φ : Matrix δ δ ℂ →ₙₐ[ℂ] A}
    (hφ : β.IsEquivariant α φ) (h : H) : α.toFun h (φ 1) = φ 1 := by
  have h₁ : β.toFun h 1 = 1 := by
    calc β.toFun h 1 = β.toFun h 1 * β.toFun h (β.toFun h⁻¹ 1) := by
          rw [← β.map_mul h h⁻¹, mul_inv_cancel, β.map_one, mul_one]
      _ = 1 := by rw [← map_mul, one_mul, ← β.map_mul, mul_inv_cancel, β.map_one]
  rw [← hφ, h₁]

variable [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [IsTopologicalGroup E]
  [CompactSpace E] [CompleteSpace 𝓗] [Nontrivial 𝓗] [CompleteSpace A] [Nonempty δ]

/-- **A matrix algebra mapped onto the corner of an invariant idempotent of the same rank has the
equivariant `K_0` of the compact operators.** -/
theorem k0Map_matrix_bijective (hM : IsCompactOperatorModel α q χ W ev)
    {β : AlgAction H (Matrix δ δ ℂ)} {φ : Matrix δ δ ℂ →ₙₐ[ℂ] A} (hφ : β.IsEquivariant α φ)
    (hrank : finrank ℂ (ev (φ 1) : 𝓗 →ₗ[ℂ] 𝓗).range = Fintype.card δ) :
    Function.Bijective (AlgAction.k0Map φ hφ) := by
  set P := ev (φ 1) with hP
  have hPl : ∀ X, P * ev (φ X) = ev (φ X) := fun X => by
    rw [hP, ← map_mul, ← map_mul, one_mul]
  have hPr : ∀ X, ev (φ X) * P = ev (φ X) := fun X => by
    rw [hP, ← map_mul, ← map_mul, mul_one]
  have hWP : ∀ e, W e * P = P * W e := fun e => by
    calc W e * P = W e * P * W e⁻¹ * W e := by
          rw [mul_assoc _ (W e⁻¹), ← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = P * W e := by rw [hP, ← hM.conj, toFun_map_one hφ]
  have hfin : FiniteDimensional ℂ (P : 𝓗 →ₗ[ℂ] 𝓗).range :=
    Module.finite_of_finrank_pos (hrank ▸ Fintype.card_pos)
  let V₀ : FiniteInvariant W := ⟨(P : 𝓗 →ₗ[ℂ] 𝓗).range, hfin, fun e v ⟨x, hx⟩ =>
    ⟨W e x, by rw [← hx]; exact (DFunLike.congr_fun (hWP e) x).symm⟩⟩
  have hV₀ : V₀.1 ≠ ⊥ := fun h => Fintype.card_ne_zero
    (hrank ▸ Submodule.finrank_eq_zero.2 h)
  have hdim : V₀.dim = Fintype.card δ := hrank
  have hmem : ∀ X x, ev (φ X) x ∈ V₀.1 := fun X x =>
    ⟨ev (φ X) x, DFunLike.congr_fun (hPl X) x⟩
  have hfix : ∀ v ∈ V₀.1, P v = v := fun v ⟨x, hx⟩ => by
    rw [← hx]
    exact DFunLike.congr_fun (show P * P = P from hP ▸ hPl 1) x
  -- the matrices on the range of the idempotent
  let π₀ : Matrix δ δ ℂ →ₙₐ[ℂ] Matrix (Fin V₀.dim) (Fin V₀.dim) ℂ :=
    { toFun := fun X => V₀.coeff (ev (φ X))
      map_smul' := fun c X => by ext i j; simp [inner_smul_right]
      map_zero' := by ext i j; simp
      map_add' := fun X Y => by ext i j; simp [inner_add_right]
      map_mul' := fun X Y => by
        rw [map_mul, map_mul]
        exact V₀.coeff_mul _ _ fun j => hmem Y _ }
  have hπ₁ : π₀ 1 = 1 := by
    rw [← V₀.coeff_one]
    ext i j
    show inner ℂ (V₀.vec i) (P (V₀.vec j)) = _
    rw [hfix _ (V₀.vec_mem j)]
    simp
  have : Nonempty (Fin V₀.dim) := Fin.pos_iff_nonempty.1 (hdim ▸ Fintype.card_pos)
  have hinj : Function.Injective π₀ :=
    RingHom.injective
      ({ toFun := π₀, map_one' := hπ₁, map_mul' := map_mul π₀, map_zero' := map_zero π₀,
         map_add' := map_add π₀ } : Matrix δ δ ℂ →+* Matrix (Fin V₀.dim) (Fin V₀.dim) ℂ)
  have hbij : Function.Bijective π₀ := ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_matrix, hdim])
      (f := (π₀ : Matrix δ δ ℂ →ₗ[ℂ] Matrix (Fin V₀.dim) (Fin V₀.dim) ℂ))).1 hinj⟩
  have hπ₀ : ∀ h X, π₀ (β.toFun h X) = hM.matrixAction V₀ h (π₀ X) := fun h X => by
    obtain ⟨e, rfl⟩ := hM.surjective_proj h
    rw [hM.matrixAction_proj]
    change V₀.coeff (ev (φ (β.toFun (q e) X))) =
      V₀.coeff (W e) * V₀.coeff (ev (φ X)) * V₀.coeff (W e⁻¹)
    rw [hφ, hM.conj, V₀.coeff_mul (W e * ev (φ X)) _ fun j => V₀.2.2 _ _ (V₀.vec_mem j),
      V₀.coeff_mul (W e) _ fun j => hmem X _]
  -- a larger subspace whose corner has all the values
  set S : 𝓗 →L[ℂ] 𝓗 := star P
  have hS : ∀ x y, inner ℂ y (S x) = inner ℂ (P y) x := fun x y =>
    ContinuousLinearMap.adjoint_inner_right P y x
  have hWS : ∀ e x, S (W e x) = W e (S x) := fun e x => ext_inner_left ℂ fun y => by
    have h : P (W e⁻¹ y) = W e⁻¹ (P y) := (DFunLike.congr_fun (hWP e⁻¹) y).symm
    rw [hS, ← inner_conj_symm, inner_apply_left hM.isometry_rep, inner_conj_symm, ← h, ← hS,
      ← inner_conj_symm, ← inner_apply_left hM.isometry_rep, inner_conj_symm]
  let V₁ : FiniteInvariant W := ⟨V₀.1.map (S : 𝓗 →ₗ[ℂ] 𝓗), inferInstance, by
    rintro e _ ⟨x, hx, rfl⟩
    exact ⟨W e x, V₀.2.2 e x hx, hWS e x⟩⟩
  obtain ⟨U, hU₀, hU₁⟩ := FiniteInvariant.directed V₀ V₁
  let V : NonzeroInvariant W := ⟨U, ne_bot_of_le_ne_bot hV₀ hU₀⟩
  have hSU : ∀ x, S x ∈ U.1 := fun x => by
    refine hU₁ ⟨V₀.1.starProjection x, Submodule.starProjection_apply_mem _ _, ?_⟩
    refine ext_inner_left ℂ fun y => ?_
    show inner ℂ y (S (V₀.1.starProjection x)) = inner ℂ y (S x)
    rw [hS, hS, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (show P y ∈ V₀.1 from ⟨y, rfl⟩)]
  have hPU : P * U.1.starProjection = P := ContinuousLinearMap.ext fun x =>
    ext_inner_left ℂ fun y => by
      rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.adjoint_inner_left P x y, ← Submodule.inner_starProjection_left_eq_right]
      rw [show ContinuousLinearMap.adjoint P y = S y from rfl,
        Submodule.starProjection_eq_self_iff.2 (hSU y)]
  have hcorner : ∀ X, φ X ∈ corner ev V.1 := fun X => by
    refine mem_corner.2 ⟨ContinuousLinearMap.ext fun x =>
      Submodule.starProjection_eq_self_iff.2 (hU₀ (hmem X x)), ?_⟩
    rw [← hPr X, mul_assoc, hPU]
  let φV := NonUnitalAlgHom.codRestrict φ _ hcorner
  have hφV : β.IsEquivariant (hM.cornerAction V.1) φV := fun h X => Subtype.ext (hφ h X)
  obtain ⟨Φ, hΦ⟩ := hM.exists_addEquiv
  -- both sides are the flattenings at the range
  let c := collapseHom (hM.matrixAction_proj V₀) hM.surjective_proj
    (hM.isTwistedExtension_matrixRep V₀)
  let m : β.k0 → equivariantK0 (hM.matrixAction V₀) := fun x =>
    equivariantK0.map (Unitization.lift π₀) (β.lift_unitAction π₀ hπ₀)
      (x : equivariantK0 β.unitAction)
  have hm : Function.Bijective m := AlgAction.bijective_map_k0 π₀ hπ₀ hbij
  have hkey : ∀ x, (Φ (AlgAction.k0Map φ hφ x) : equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))) =
      c (m x) := fun x => by
    have hinc : AlgAction.k0Map φ hφ x = AlgAction.k0Map (NonUnitalSubalgebraClass.subtype _)
        (hM.isLimitCone.equivariant_cone V) (AlgAction.k0Map φV hφV x) :=
      (AlgAction.k0Map_congr hφ ((hM.isLimitCone.equivariant_cone V).comp hφV) (fun _ => rfl) x).trans
        (AlgAction.k0Map_k0Map hφV (hM.isLimitCone.equivariant_cone V) x).symm
    rw [hinc, hΦ]
    have hf := (hM.cornerAction V.1).lift_unitAction _ (hM.compressHom_equivariant V.1)
    have hc := AlgAction.comp_unitMap_unitAction _ hφV (Unitization.lift (compressHom ev V.1)) hf
    refine (congrArg (collapseHom (hM.matrixAction_proj V.1) hM.surjective_proj
      (hM.isTwistedExtension_matrixRep V.1)) (AlgAction.map_unitK0Map _ hφV
        (Unitization.lift (compressHom ev V.1)) hf hc (x : equivariantK0 β.unitAction))).trans ?_
    refine collapseHom_map_eq_of_compress (hM.matrixAction_proj V₀) (hM.matrixAction_proj V.1)
      hM.surjective_proj (hM.isTwistedExtension_matrixRep V₀)
      (hM.isTwistedExtension_matrixRep V.1) _ (β.lift_unitAction π₀ hπ₀) _ hc
      (J := V₀.overlap U) (K := Matrix.of fun l j => inner ℂ (V₀.vec l) (P (U.vec j))) ?_
      (FiniteInvariant.matrixRep_mul_overlap hU₀) (fun e => ?_) (fun r => ?_) x
    · ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, FiniteInvariant.overlap, Matrix.one_apply,
        ← V₀.inner_vec i j]
      have hv : ∑ k, inner ℂ (U.vec k) (V₀.vec j) • U.vec k = V₀.vec j :=
        U.sum_inner_smul (hU₀ (V₀.vec_mem j))
      conv_rhs => rw [← hfix _ (V₀.vec_mem j), ← hv, map_sum, inner_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, inner_smul_right, mul_comm]
    · ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, FiniteInvariant.matrixRep_apply,
        FiniteInvariant.coeff_apply]
      trans inner ℂ (V₀.vec i) (W e (P (U.vec j)))
      · rw [← V₀.sum_inner_smul (show P (U.vec j) ∈ V₀.1 from ⟨_, rfl⟩), map_sum, inner_sum]
        simp only [V₀.sum_inner_smul (show P (U.vec j) ∈ V₀.1 from ⟨_, rfl⟩)]
        exact Finset.sum_congr rfl fun k _ => by rw [map_smul, inner_smul_right, mul_comm]
      · rw [show W e (P (U.vec j)) = P (W e (U.vec j)) from DFunLike.congr_fun (hWP e) (U.vec j)]
        conv_lhs => rw [← U.sum_inner_smul (U.2.2 e _ (U.vec_mem j)), map_sum, inner_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [map_smul, inner_smul_right, mul_comm]
    · have hT : U.coeff (ev (φ r.snd)) = V₀.overlap U * V₀.coeff (ev (φ r.snd)) *
          Matrix.of fun l j => inner ℂ (V₀.vec l) (P (U.vec j)) := by
        ext i j
        simp only [FiniteInvariant.coeff_apply, FiniteInvariant.overlap, Matrix.mul_apply,
          Matrix.of_apply, Finset.sum_mul]
        conv_lhs => rw [← hPr r.snd, mul_apply_eq_comp,
          ← V₀.sum_inner_smul (show P (U.vec j) ∈ V₀.1 from ⟨_, rfl⟩), map_sum, inner_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, inner_smul_right]
        conv_lhs => rw [← V₀.sum_inner_smul (hmem r.snd (V₀.vec l)), inner_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right]; ring
      simp [compressHom_apply, φV, π₀, hT, Algebra.algebraMap_eq_smul_one, Matrix.mul_add,
        Matrix.add_mul, smul_sub, V]
      abel
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · refine hm.1 ((collapseHom_injective (hM.matrixAction_proj V₀) hM.surjective_proj
      (hM.isTwistedExtension_matrixRep V₀)) ?_)
    show c (m x) = c (m y)
    rw [← hkey, ← hkey, hxy]
  · obtain ⟨z, hz⟩ := (range_collapseHom (hM.matrixAction_proj V₀) hM.surjective_proj
      (hM.isTwistedExtension_matrixRep V₀)).ge (Φ y).2
    obtain ⟨x, rfl⟩ := hm.2 z
    exact ⟨x, Φ.injective (Subtype.ext ((hkey x).trans hz))⟩

end KTheory.IsCompactOperatorModel
