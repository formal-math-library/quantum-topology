/-
Isomorphic bundles over the orbifold of a web.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Paste
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Pullback
import Canon.Lemmas.FurtherProofs.WebHomology.Visible

/-!
# Isomorphic bundles over the orbifold of a web

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsCovered.onPart`: isomorphisms over open parts.
* `FurtherProofs.WebHomology.IsMarked.of_isCovered`: isomorphisms keep the marks.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs

open Orbifold TightWeb

/-- Isomorphisms of bundles restrict to open parts. -/
theorem Orbifold.MetricBundle.IsCovered.onPart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}
    {T T' : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    {R : X → V ≃ₗᵢ[ℝ] V} (h : F'.IsCovered F (.refl X) R) (O : TopologicalSpace.Opens X) :
    (F'.onPart O).IsCovered (F.onPart O) (.refl O) fun x => R x := by
  refine .of_forall fun x _ => ?_
  let i := O.openPartialHomeomorphSubtypeCoe ⟨x⟩
  refine ⟨_, ?_, _, ?_, ?_, ((F'.isIdentification_onPart (j := i) fun _ _ => rfl).isCovered.trans
    h).trans (F.isIdentification_onPart (j := i) fun _ _ => rfl).isCovered.symm⟩
  · exact .of_forall fun y => LinearIsometryEquiv.ext fun v => rfl
  · simp [i]
  · exact .of_forall fun y => i.left_inv (mem_univ y)

namespace WebHomology

/-- **Isomorphisms keep the marks.** -/
theorem IsMarked.of_isCovered {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [OrbifoldSpace (𝓡 3) N] {T : MetricFrame (𝓡 3) N 3} {F F₁ : QuaternionBundle T}
    {φ : OpenPartialHomeomorph N Space} (h : IsMarked F φ) {R : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hR : ∀ x p q, R x (p * q) = R x p * R x q)
    (hF : F₁.IsCovered F.toMetricBundle (.refl N) R) : IsMarked F₁ φ := by
  obtain ⟨ψ, h1, h2, U, hU⟩ := h
  exact ⟨ψ, h1, h2, _, hU.comp (j := .refl _) (fun x => hR x) (hF.onPart (unitPart φ)) rfl⟩

end WebHomology

end FurtherProofs

end
