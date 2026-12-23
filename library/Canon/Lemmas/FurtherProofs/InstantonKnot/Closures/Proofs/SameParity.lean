/-
Curves that agree on a sutured manifold have the same parity there.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SameParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Detecting

/-!
# Curves that agree on the sutured manifold

The parity of a curve in a closure on the closed surfaces in the sutured manifold depends only on
the part of the curve in the sutured manifold.

## Main result

* `InstantonKnot.meetSurfacesWithSameParity_congr`: curves that agree in the interior.
-/

open scoped Manifold ContDiff
open Set Sutured
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y Z : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {oY : Manifold.Orientation (𝓡 3) Y} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
  {oZ : Manifold.Orientation (𝓡 3) Z} {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'} {Y' : Type*} [TopologicalSpace Y']
  [ChartedSpace H' Y'] [IsManifold I' ∞ Y']

/-- **Curves that agree in the interior of the sutured manifold** have the same parity there. -/
theorem meetSurfacesWithSameParity_congr {C : γ.Closure oY} {D : γ.Closure oZ} {θ : Y → ℂ}
    {w : Set Y} (hw : IsTransverseCurve (𝓡 3) θ w) {η : Z → ℂ} {κ : Set Z}
    (hκ : IsTransverseCurve (𝓡 3) η κ) {j : M → Y'} {w' : Set Y'}
    (h : MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) I' C.inclM w j w')
    (hκw : ∀ x ∈ (𝓡∂ 3).interior M, D.inclM x ∈ κ ↔ C.inclM x ∈ w) :
    MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) I' D.inclM κ j w' := by
  obtain ⟨-, hj, m, n', L, L', rfl, rfl, h⟩ := h
  obtain ⟨n, N, rfl⟩ := hκ.exists_link
  refine ⟨contMDiffOn_inclM_interior D, hj, n, n', N, L', rfl, rfl, ?_⟩
  intro F _ _ _ _ _ f hf h1 h2
  have hM : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  have h3 : CrossesTransversely (𝓡 3) (D.inclM ∘ f) N.carrier := by
    refine crossesTransversely_of_exists hκ.isLocalCurve fun a ha => ?_
    obtain ⟨k, t, ht⟩ := mem_iUnion.1 ha
    exact ⟨N k, t, ht.symm, (N.contMDiff k).mdifferentiableAt (by simp),
      .of_forall fun r => mem_iUnion.2 ⟨k, r, rfl⟩, h1 k a t ht.symm⟩
  have h4 := crossesTransversely_of_eventually_iff D C hκ hw hf h3 fun a =>
    (hM.eventually_mem (hf ⟨a, rfl⟩)).mono fun x hx => (hκw x hx).symm
  have e : (D.inclM ∘ f) ⁻¹' N.carrier = (C.inclM ∘ f) ⁻¹' L.carrier :=
    ext fun a => hκw _ (hf ⟨a, rfl⟩)
  rw [e]
  exact h F f hf h4.transverse h2

end FurtherProofs.InstantonKnot

end
