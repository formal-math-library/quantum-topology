/-
Surfaces transverse to the immersed lines in a closed curve.
-/
import Canon.InstantonFloer.Admissible.SuturedMonopole

/-!
# Surfaces that cross closed curves

A surface crosses a closed curve transversely if it is transverse to every immersed line in it.  Then
it is transverse to every link with these points.

## Main results

* `InstantonKnot.CrossesTransversely`: transverse crossings.
* `InstantonFloer.Admissible.MeetSurfacesWithSameParity.even`: the parity of the crossings.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The map `g` of a surface crosses the curve `w` transversely: it is transverse to every smoothly
immersed line in `w`. -/
def CrossesTransversely {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    (g : F → Y) (w : Set Y) : Prop :=
  ∀ c : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, Y⟯, (∀ s, c s ∈ w) →
    (∀ s, mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ) ≠ 0) → Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I g c

theorem CrossesTransversely.transverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    {g : F → Y} {n : ℕ} {L : Knot.Link I Y n} (h : CrossesTransversely I g L.carrier) (k : Fin n) :
    Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I g (L k) :=
  h ⟨L k, L.contMDiff k⟩ (fun s => mem_iUnion.2 ⟨k, s, rfl⟩)
    fun s hs => L.mfderiv_ne_zero k s (ContinuousLinearMap.ext_ring hs)

end FurtherProofs.InstantonKnot

open FurtherProofs.InstantonKnot in
/-- Curves with the same parity cross a surface with this parity. -/
theorem InstantonFloer.Admissible.MeetSurfacesWithSameParity.even {HM : Type*} [TopologicalSpace HM]
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {H : Type*} [TopologicalSpace H] {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace H Y] {H' : Type*} [TopologicalSpace H'] {Y' : Type*}
    [TopologicalSpace Y'] [ChartedSpace H' Y'] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) HM}
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'} [IsManifold J ∞ M] [IsManifold I ∞ Y]
    [IsManifold I' ∞ Y'] {j : M → Y} {w : Set Y} {j' : M → Y'} {w' : Set Y'}
    (h : MeetSurfacesWithSameParity J I I' j w j' w') {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F]
    (f : C^∞⟮𝓡 2, F; J, M⟯) (hf : range f ⊆ J.interior M) (hw : CrossesTransversely I (j ∘ f) w)
    (hw' : CrossesTransversely I' (j' ∘ f) w') :
    Even (((j ∘ f) ⁻¹' w).ncard + ((j' ∘ f) ⁻¹' w').ncard) := by
  obtain ⟨-, -, n, n', L, L', rfl, rfl, h⟩ := h
  exact h F f hf hw.transverse hw'.transverse

end
