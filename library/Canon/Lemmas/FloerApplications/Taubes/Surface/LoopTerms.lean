/-
Loops of matrices as terms of order zero over the circle.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.CylinderBound
import Canon.Lemmas.FloerApplications.Taubes.Surface.CircleLoops
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineCongr
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceTerms

/-!
# Loops of matrices as terms over the circle

A loop `A` of real endomorphisms of the plane acts on the functions on the circle of length one.
If it is symmetric and nondegenerate, then the operator `∂/∂s + i ∂/∂t + A` over the cylinder is
invertible.

## Main results

* `FarFloer.Taubes.isParallelSymbol_mulI`: the symbol of `i ∂/∂t`.
* `FarFloer.Taubes.isInvertible_cylinderLine`: operators which are bounded below on paths.
* `FarFloer.Taubes.exists_loopTerm`: the terms of loops.
-/

open Complex EmbeddedContact.Ends Function Manifold MeasureTheory Module Set UniformSpace
open FurtherProofs.InstantonKnot
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

/-- **The symbol of `i ∂/∂t`** is parallel. -/
theorem isParallelSymbol_mulI :
    IsParallelSymbol circleBundle circleBundle fun _ : Fin 1 => mulI where
  turn hk i p := by simp [isParallel_circleMetric.turn hk, Subsingleton.elim i 0]
  form hk i j p := by simp [isParallel_circleMetric.connection hk]

/-- **Operators over the cylinder which are bounded below on paths** are invertible. -/
theorem isInvertible_cylinderLine {b : CircleTerm} {c : ℝ} (hc : 0 < c)
    (h : IsHyperbolic isParallelSymbol_mulI.operator b c) :
    (cylinderLine (.const ℝ b)).IsInvertible := by
  have h1 (p q : ℂ) : ⟪mulI p, q⟫ = -⟪p, mulI q⟫ := by
    simp only [mulI, Complex.inner]
    simp
    ring
  have h2 (p : ℂ) : mulI (mulI p) = -p := by simp [mulI, ← mul_assoc]
  have h3 := isParallelSymbol_mulI.isInvertible_evolution (fun _ => h1) (fun i j p => by
    rw [Subsingleton.elim i j, if_pos rfl, h2, ← neg_add, ← two_smul ℝ p, neg_smul]) hc h
  have h4 : IsParallel (.trivial circleMetric.cylinder ℂ) circleBundle.cylinder
      (ContinuousLinearMap.id ℝ ℂ).toLinearMap :=
    ⟨fun _ _ => rfl, fun _ i _ => Fin.cases rfl (fun _ => rfl) i⟩
  have h5 : IsParallel circleBundle.cylinder (.trivial circleMetric.cylinder ℂ)
      (ContinuousLinearMap.id ℝ ℂ).toLinearMap :=
    ⟨fun _ _ => rfl, fun _ i _ => Fin.cases rfl (fun _ => rfl) i⟩
  obtain ⟨Φ, -, -, h6⟩ := MetricBundle.exists_evolution_eq (Ψ := circleEnd 1)
    (F := circleBundle) (F' := .trivial circleMetric.cylinder ℂ) (γ := ![.id ℝ ℂ, mulI])
    (β := fun _ => mulI) (ρ := .refl ℝ ℂ) (σ := .refl ℝ ℂ) h4 h5
    fun i p => Fin.cases rfl (fun i => by rw [Subsingleton.elim i 0]; rfl) i
  let Ψ : CylinderSquare ≃L[ℝ] CylinderSquare :=
    (ContinuousLinearEquiv.refl ℝ ℂ).compLpL circleMetric.cylinder.volume 2
  have h7 : circleBundle.evolution (fun _ => mulI) (.const ℝ b) ∘L Φ.toContinuousLinearMap =
      Ψ.toContinuousLinearMap ∘L cylinderLine (.const ℝ b) :=
    ContinuousLinearMap.ext fun K => h6 _ K
  have h8 := (ContinuousLinearMap.isInvertible_comp_equiv (e := Φ)).2 h3
  exact (ContinuousLinearMap.isInvertible_equiv_comp (e := Ψ)).1 (h7 ▸ h8)

/-- The action of a loop on functions. -/
private def loopMap {A : ℝ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ ∞ A) (hp : Periodic A 1) :
    End ℝ (SmoothSection circleBundle) :=
  sectionLoop.symm.toLinearEquiv.toLinearMap ∘ₗ loopProd hA hp ∘ₗ
    sectionLoop.toLinearEquiv.toLinearMap

private theorem sectionLoop_loopMap {A : ℝ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ ∞ A) (hp : Periodic A 1)
    (u : SmoothSection circleBundle) :
    sectionLoop (loopMap hA hp u) = loopProd hA hp (sectionLoop u) :=
  sectionLoop.apply_symm_apply _

private theorem exists_term (A : ℝ → ℂ →L[ℝ] ℂ) : ∃ b : CircleTerm,
    ∀ (hA : ContDiff ℝ ∞ A) (hp : Periodic A 1) (u : SmoothSection circleBundle),
      b u = loopMap hA hp u := by
  by_cases h : ContDiff ℝ ∞ A ∧ Periodic A 1
  · obtain ⟨C, -, hC⟩ := exists_norm_loopProd_le h.1 h.2
    refine ⟨((loopMap h.1 h.2).mkContinuous C fun u => ?_).completion, fun _ _ u =>
      ContinuousLinearMap.completion_apply_coe _ u⟩
    rw [← sectionLoop.norm_map, sectionLoop_loopMap, ← sectionLoop.norm_map u]
    exact hC _
  · exact ⟨0, fun hA hp => absurd ⟨hA, hp⟩ h⟩

/-- **Loops of matrices are terms of order zero** over the circle. -/
theorem exists_loopTerm : ∃ β : (ℝ → ℂ →L[ℝ] ℂ) → CircleTerm,
    (∀ A : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ A → Periodic A 1 →
      ∀ u w : SmoothSection circleBundle,
        (∀ t : ℝ, w (Circle.exp (2 * Real.pi * t)) = A t (u (Circle.exp (2 * Real.pi * t)))) →
          β A u = w) ∧
    (∀ A A' : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ A → Periodic A 1 → ContDiff ℝ ∞ A' → Periodic A' 1 →
      ∀ C, (∀ t, ‖A t - A' t‖ ≤ C) → ‖β A - β A'‖ ≤ C) ∧
    ∀ A, IsSymmetricLoop A → IsNondegeneratePotential A →
      (cylinderLine (.const ℝ (β A))).IsInvertible := by
  choose β hβ using exists_term
  refine ⟨β, fun A hA hp u w hw => ?_, fun A A' hA hp hA' hp' C hC => ?_, fun A hA hn => ?_⟩
  · have h1 : loopMap hA hp u = w := sectionLoop.injective ((sectionLoop_loopMap hA hp u).trans
      (Subtype.ext (funext fun t => (hw t).symm)))
    rw [hβ A hA hp, h1]
  · refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC 0)) fun x => ?_
    induction x using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih u =>
      rw [sub_apply, hβ A hA hp, hβ A' hA' hp', ← Completion.coe_sub, Completion.norm_coe,
        Completion.norm_coe, ← sectionLoop.norm_map, ← sectionLoop.norm_map u, map_sub,
        sectionLoop_loopMap, sectionLoop_loopMap]
      exact norm_le_mul_norm ((norm_nonneg _).trans (hC 0)) fun t =>
        ((A t - A' t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))
  · obtain ⟨m, hm, h1⟩ := exists_pos_le_norm_loopOperator hA hn
    set D := isParallelSymbol_mulI.operator
    set Q := loopMap hA.contDiff hA.periodic
    have h2 (u : SmoothSection circleBundle) :
        sectionLoop ((D + Q) u) = -loopOperator hA (sectionLoop u) := by
      have h3 : sectionLoop (D u) = loopI (loopDeriv (sectionLoop u)) :=
        Subtype.ext (funext fun t => (isParallelSymbol_mulI.operator_apply u _).trans
          ((Fin.sum_univ_one _).trans (congrArg mulI (loopDeriv_sectionLoop u t).symm)))
      rw [LinearMap.add_apply, map_add, h3, sectionLoop_loopMap, loopOperator_eq, neg_sub,
        sub_neg_eq_add, add_comm]
    have h3 : (D + Q).IsSymmetric := fun u w => by
      rw [← sectionLoop.inner_map_map, ← sectionLoop.inner_map_map, h2, h2, inner_neg_left,
        inner_neg_right, isSymmetric_loopOperator hA]
    refine isInvertible_cylinderLine hm (isHyperbolic_of_isSymmetric (Q := Q)
      (hβ A hA.contDiff hA.periodic) (fun u w => ?_)
        ((isNormalPair_of_isSymmetric h3 fun u => ?_).isPathBounded hm.le))
    · rw [← sectionLoop.inner_map_map, ← sectionLoop.inner_map_map, sectionLoop_loopMap,
        sectionLoop_loopMap]
      exact inner_loopProd _ _ _ _ hA.inner_apply _ _
    · rw [← sectionLoop.norm_map, ← sectionLoop.norm_map ((D + Q) u), h2, norm_neg]
      exact h1 _

end FarFloer.Taubes
