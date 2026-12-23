import Canon.Lemmas.LatticeConjectures.WalkerWang.VertexCommute
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The projector clause as identities of operators

Let `A` be the orthogonal projection onto the admissible vectors, those that all vertex
projections fix. If the plaquette operators are symmetric commuting idempotents on the admissible
vectors, then the `B_p A` are orthogonal projections on the whole space, and they commute with
each other and with the vertex projections.

## Main results

* `LatticeConjectures.PlaquetteCurves.projections_of_forall_admissible`
-/

open scoped InnerProductSpace

namespace LatticeConjectures.PlaquetteCurves

open FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) (T : FusionTheory M)
  (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- Symmetric commuting idempotents on the admissible vectors give commuting orthogonal
projections on the whole space, after the projection onto the admissible vectors. -/
theorem projections_of_forall_admissible
    (h : ∀ x y, (∀ v, T.vertexProj Γ b v x = x) → (∀ v, T.vertexProj Γ b v y = y) → ∀ p,
      inner ℂ (L.plaquetteOp T B b p x) y = inner ℂ x (L.plaquetteOp T B b p y) ∧
      L.plaquetteOp T B b p (L.plaquetteOp T B b p x) = L.plaquetteOp T B b p x ∧
      ∀ q, L.plaquetteOp T B b p (L.plaquetteOp T B b q x) =
        L.plaquetteOp T B b q (L.plaquetteOp T B b p x)) :
    (∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
      (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
      (∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p)) ∧
      let A := (⨅ v, LinearMap.ker ((T.vertexProj Γ b v).toLinearMap - 1)).starProjection
      (∀ p, IsStarProjection (L.plaquetteOp T B b p * A)) ∧
        (∀ p q, Commute (L.plaquetteOp T B b p * A) (L.plaquetteOp T B b q * A)) ∧
        ∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p * A) := by
  obtain ⟨hV, hVV, hVB⟩ := L.vertexProj_projections T B b
  refine ⟨hV, hVV, hVB, ?_⟩
  intro A
  set S := ⨅ v, LinearMap.ker ((T.vertexProj Γ b v).toLinearMap - 1)
  have hS : ∀ z, z ∈ S ↔ ∀ v, T.vertexProj Γ b v z = z := by
    simp [S, Submodule.mem_iInf, sub_eq_zero]
  have hA : ∀ z, ∀ v, T.vertexProj Γ b v (A z) = A z := fun z =>
    (hS _).1 (S.starProjection_apply_mem z)
  have hAB : ∀ p z, A (L.plaquetteOp T B b p (A z)) = L.plaquetteOp T B b p (A z) := fun p z =>
    Submodule.starProjection_eq_self_iff.2 ((hS _).2 fun v => by
      rw [← mul_apply_eq_comp, (hVB v p).eq, mul_apply_eq_comp, hA z v])
  have hsym : ∀ x y, inner ℂ (A x) y = inner ℂ x (A y) := fun x y =>
    S.starProjection_isSymmetric x y
  refine ⟨fun p => ⟨?_, ?_⟩, fun p q => ?_, fun v p => ?_⟩
  · refine ContinuousLinearMap.ext fun z => ?_
    simp only [mul_apply_eq_comp, hAB]
    exact (h (A z) (A z) (hA z) (hA z) p).2.1
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp]
    calc inner ℂ (L.plaquetteOp T B b p (A x)) y
        = inner ℂ (L.plaquetteOp T B b p (A x)) (A y) := by rw [← hsym, hAB]
      _ = inner ℂ (A x) (L.plaquetteOp T B b p (A y)) := (h _ _ (hA x) (hA y) p).1
      _ = inner ℂ x (L.plaquetteOp T B b p (A y)) := by rw [hsym, hAB]
  · refine ContinuousLinearMap.ext fun z => ?_
    simp only [mul_apply_eq_comp, hAB]
    exact (h (A z) (A z) (hA z) (hA z) p).2.2 q
  · have hl : T.vertexProj Γ b v * A = A := ContinuousLinearMap.ext fun z => hA z v
    have hr : A * T.vertexProj Γ b v = A := by
      have := congrArg star hl
      rwa [star_mul, (hV v).isSelfAdjoint.star_eq,
        (isSelfAdjoint_starProjection S).star_eq] at this
    exact (hVB v p).mul_right (hl.trans hr.symm)

end LatticeConjectures.PlaquetteCurves
