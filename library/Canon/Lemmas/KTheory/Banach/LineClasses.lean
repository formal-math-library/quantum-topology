/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CompactOperatorsRestrict
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Classes on an invariant line

A line fixed by a projective representation gives an equivariant map of the scalars, with the
trivial action, into the compact operators.  The character of the image of a class is the
character by which the extension acts on the line times the character of the class.

## Main definitions

* `KTheory.AlgAction.scalarMatrixAction`: the trivial action on the matrices of size one.
* `KTheory.AlgAction.scalarClass`: the class in the representation ring of a class over them.

## Main results

* `KTheory.IsCompactOperatorModel.character_k0Equiv_line`: the character of the image.
-/

open InnerProductSpace Matrix
open scoped Kronecker Matrix.Norms.Operator

noncomputable section

namespace KTheory

namespace AlgAction

variable (H : Type*) [Group H] [TopologicalSpace H]

/-- The trivial action on the matrices of size one. -/
def scalarMatrixAction : AlgAction H (Matrix (Fin 1) (Fin 1) ℂ) where
  toFun _ := NonUnitalAlgHom.id ℂ _
  map_one _ := rfl
  map_mul _ _ _ := rfl
  continuous := continuous_snd

/-- The entry of a matrix of size one. -/
def entryHom : Matrix (Fin 1) (Fin 1) ℂ →ₙₐ[ℂ] ℂ where
  toFun X := X 0 0
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' X Y := by simp [Matrix.mul_apply]

/-- The class in the representation ring of a class over the matrices of size one. -/
def scalarClass :
    equivariantK0 (scalarMatrixAction H).unitAction →+ equivariantK0 (1 : H →* (ℂ →ₐ[ℂ] ℂ)) :=
  equivariantK0.map (Unitization.lift entryHom)
    ((scalarMatrixAction H).lift_unitAction entryHom fun _ _ => rfl)

/-- The isomorphisms of the suspensions in even degree are natural in the algebra. -/
theorem k0EquivEuclideanEven_natural [IsTopologicalGroup H] [CompactSpace H] {A B : Type*}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [CompleteSpace A] [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
    [SMulCommClass ℂ B B] [CompleteSpace B] {α : AlgAction H A} {β : AlgAction H B}
    {f : A →ₙₐ[ℂ] B} (hf : α.IsEquivariant β f) (hc : Continuous f) : ∀ (m : ℕ) (x : α.k0),
    k0Map (ZeroAtInftyContinuousMap.mapValues (EuclideanSpace ℝ (Fin (2 * m))) f hc)
      (hf.mapValues hc) (α.k0EquivEuclideanEven m x) = β.k0EquivEuclideanEven m (k0Map f hf x)
  | 0, x => by
    refine β.k0EquivEuclideanZero.injective ?_
    refine Eq.trans ?_ (AddEquiv.apply_symm_apply _ _).symm
    refine (k0Map_k0Map _ _ _).trans ((k0Map_k0Map _ _ _).trans ?_)
    exact k0Map_congr _ _ (fun _ => rfl) _
  | m + 1, x => by
    refine (euclideanPeriodicity_natural (2 * m) hf hc _).symm.trans ?_
    exact congrArg (β.euclideanPeriodicity (2 * m)) (k0EquivEuclideanEven_natural hf hc m x)

end AlgAction

section Collapse

variable {E H : Type*} [Group E] [Group H] [TopologicalSpace E] [TopologicalSpace H]
  {δ : Type} [Fintype δ] [DecidableEq δ] {q : E →* H} {χ : E → ℂ} {W : E →* Matrix δ δ ℂ}
  {σ : H →* (Matrix δ δ ℂ →ₐ[ℂ] Matrix δ δ ℂ)}
  {R : Type*} [Ring R] [Algebra ℂ R] {ρ : H →* (R →ₐ[ℂ] R)}
  (hσ : ∀ e X, σ (q e) X = W e * X * W e⁻¹) (hsurj : Function.Surjective q)
  (hX : IsTwistedExtension χ W q)

/-- Classes mapped by scalars into a matrix algebra have as characters those of the twisted
representation times their own. -/
theorem character_collapseHom_map {f : R →ₐ[ℂ] Matrix δ δ ℂ}
    (hf : ∀ g r, f (ρ g r) = σ g (f r)) {ε : R →ₐ[ℂ] ℂ}
    (hε : ∀ g r, ε (ρ g r) = (1 : H →* (ℂ →ₐ[ℂ] ℂ)) g (ε r)) (h : ∀ r, f r = ε r • 1)
    (x : equivariantK0 ρ) (e : E) :
    equivariantK0.character e (collapseHom hσ hsurj hX (equivariantK0.map f hf x)) =
      (W e).trace * equivariantK0.character (q e) (equivariantK0.map ε hε x) := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := ((equivariantK0.character e).comp (collapseHom hσ hsurj hX)).comp
      (equivariantK0.map f hf))
    (ψ := (AddMonoidHom.mulLeft (W e).trace).comp
      ((equivariantK0.character (q e)).comp (equivariantK0.map ε hε))) fun P => ?_) x
  simp only [AddMonoidHom.comp_apply, equivariantK0.map, equivariantK0.lift_of, collapseHom_of,
    AddMonoidHom.coe_mulLeft, equivariantK0.character_of]
  show equivariantK0.character e (equivariantK0.of _) = _
  rw [equivariantK0.character_of]
  have hM : Matrix.comp _ _ _ _ ℂ (P.matrix.map f) =
      P.matrix.map ε ⊗ₖ (1 : Matrix δ δ ℂ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [h]
  let σ := (Fintype.equivFin (Fin P.rank × δ)).symm
  show Matrix.trace ((P.rep (q e) ⊗ₖ W e).submatrix σ σ *
    (Matrix.comp _ _ _ _ ℂ (P.matrix.map f)).submatrix σ σ) =
      _ * Matrix.trace (P.rep (q e) * P.matrix.map ε)
  rw [hM, submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  refine ((Fintype.sum_equiv σ _ (fun x => ((P.rep (q e) * P.matrix.map ε) ⊗ₖ W e) x x)
    fun _ => rfl).trans (Matrix.trace_kronecker _ _)).trans ?_
  rw [mul_comm]

end Collapse

namespace IsCompactOperatorModel

variable {H E : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [T2Space H] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] [Nontrivial 𝓗]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [CompleteSpace A] {α : AlgAction H A} {q : E →* H} {χ : E → ℂ}
  {W : E →* (𝓗 →L[ℂ] 𝓗)} {ev : A →ₙₐ[ℂ] (𝓗 →L[ℂ] 𝓗)}
  (hM : IsCompactOperatorModel α q χ W ev)

/-- **The character of a class on an invariant line.** -/
theorem character_k0Equiv_line {v : 𝓗} (hv : ‖v‖ = 1) (hW : ∀ e, ∃ z : ℂ, W e v = z • v)
    {φ : Matrix (Fin 1) (Fin 1) ℂ →ₙₐ[ℂ] A}
    (hφ : (AlgAction.scalarMatrixAction H).IsEquivariant α φ)
    (hval : ∀ X, ev (φ X) = X 0 0 • rankOne ℂ v v)
    (y : (AlgAction.scalarMatrixAction H).k0) (e : E) :
    equivariantK0.character e (hM.k0Equiv (AlgAction.k0Map φ hφ y) :
        equivariantK0 (1 : E →* (ℂ →ₐ[ℂ] ℂ))) =
      inner ℂ v (W e v) * equivariantK0.character (q e)
        (AlgAction.scalarClass H
          (y : equivariantK0 (AlgAction.scalarMatrixAction H).unitAction)) := by
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  let V₀ : FiniteInvariant W := ⟨ℂ ∙ v, inferInstance, fun g x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨z, hz⟩ := hW g
    rw [map_smul, hz]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))⟩
  let V : NonzeroInvariant W :=
    ⟨V₀, fun h => hv0 (Submodule.span_singleton_eq_bot.1 h)⟩
  have hproj : ∀ x, V.1.1.starProjection x = rankOne ℂ v v x := fun x => by
    show (ℂ ∙ v).starProjection x = _
    rw [Submodule.starProjection_singleton, hv, rankOne_apply]
    simp
  have hfix : ∀ i, rankOne ℂ v v (V.1.vec i) = V.1.vec i := fun i => by
    rw [← hproj]
    exact Submodule.starProjection_eq_self_iff.2 (V.1.vec_mem i)
  have hcorner : ∀ X, φ X ∈ corner ev V.1 := fun X => by
    refine mem_corner.2 ⟨?_, ?_⟩ <;> refine ContinuousLinearMap.ext fun x => ?_ <;>
      simp [hval, hproj, hv]
  let φV := NonUnitalAlgHom.codRestrict φ _ hcorner
  have hφV : (AlgAction.scalarMatrixAction H).IsEquivariant (hM.cornerAction V.1) φV :=
    fun h X => Subtype.ext (hφ h X)
  have hinc : AlgAction.k0Map φ hφ y = AlgAction.k0Map (NonUnitalSubalgebraClass.subtype _)
      (hM.isLimitCone.equivariant_cone V) (AlgAction.k0Map φV hφV y) :=
    (AlgAction.k0Map_congr hφ ((hM.isLimitCone.equivariant_cone V).comp hφV) (fun _ => rfl) y).trans
      (AlgAction.k0Map_k0Map hφV (hM.isLimitCone.equivariant_cone V) y).symm
  rw [hinc, hM.k0Equiv_k0Map]
  have hf := (hM.cornerAction V.1).lift_unitAction _ (hM.compressHom_equivariant V.1)
  have hc := AlgAction.comp_unitMap_unitAction _ hφV (Unitization.lift (compressHom ev V.1)) hf
  refine (congrArg (fun z => equivariantK0.character e (collapseHom (hM.matrixAction_proj V.1)
    hM.surjective_proj (hM.isTwistedExtension_matrixRep V.1) z)) (AlgAction.map_unitK0Map _ hφV
      (Unitization.lift (compressHom ev V.1)) hf hc
      (y : equivariantK0 (AlgAction.scalarMatrixAction H).unitAction))).trans ?_
  have hscal : ∀ r, (Unitization.lift (compressHom ev V.1)).comp (AlgAction.unitMap φV) r =
      Unitization.lift AlgAction.entryHom r • (1 : Matrix (Fin V.1.dim) (Fin V.1.dim) ℂ) :=
        fun r => by
    ext i j
    show (algebraMap ℂ (Matrix (Fin V.1.dim) (Fin V.1.dim) ℂ) (AlgAction.unitMap φV r).fst +
        compressHom ev V.1 (AlgAction.unitMap φV r).snd) i j =
      (algebraMap ℂ ℂ r.fst + r.snd 0 0) * (1 : Matrix (Fin V.1.dim) (Fin V.1.dim) ℂ) i j
    rw [AlgAction.fst_unitMap, AlgAction.snd_unitMap, Matrix.add_apply, compressHom_apply,
      FiniteInvariant.coeff_apply]
    show _ + inner ℂ _ (ev (φ r.snd) (V.1.vec j)) = _
    rw [hval, _root_.smul_apply, hfix, inner_smul_right, V.1.inner_vec, add_mul, Matrix.one_apply]
    simp [Matrix.algebraMap_matrix_apply]
  refine (character_collapseHom_map (hM.matrixAction_proj V.1) hM.surjective_proj
    (hM.isTwistedExtension_matrixRep V.1) hc
    ((AlgAction.scalarMatrixAction H).lift_unitAction AlgAction.entryHom fun _ _ => rfl) hscal
    (y : equivariantK0 (AlgAction.scalarMatrixAction H).unitAction) e).trans ?_
  have hdim : V.1.dim = 1 := finrank_span_singleton hv0
  have htr : ∀ i, inner ℂ (V.1.vec i) (W e (V.1.vec i)) = inner ℂ v (W e v) := fun i => by
    obtain ⟨z, hz⟩ := hW e
    obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.1 (V.1.vec_mem i)
    have h1 : inner ℂ (V.1.vec i) (V.1.vec i) = (1 : ℂ) := by rw [V.1.inner_vec, if_pos rfl]
    rw [← hc', map_smul, hz, smul_comm, hc', inner_smul_right, h1, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one hv]
  refine congrArg (· * _) ?_
  simp only [Matrix.trace, Matrix.diag, FiniteInvariant.matrixRep_apply,
    FiniteInvariant.coeff_apply, htr]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, one_smul]

end IsCompactOperatorModel

end KTheory
