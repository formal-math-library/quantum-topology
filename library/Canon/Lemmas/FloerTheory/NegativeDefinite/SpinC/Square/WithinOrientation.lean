/-
The orientation carried by a differential within a set.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Orientations carried by differentials within a set

For a map which is continuously differentiable within a set with unique differentials, carrying
one orientation to another by the differential within the set is a relatively open condition.  At
a point which has the set as a neighbourhood it is preservation of the orientation.

## Main results

* `Manifold.Orientation.eventually_carriesOrientation_mfderivWithin`: the condition is open.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The differential within a set carries one orientation to the other at the nearby points of
the set. -/
theorem Orientation.eventually_carriesOrientation_mfderivWithin [FiniteDimensional ℝ E]
    {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'} {s : Set M} {x₀ : M}
    (hf : ContMDiffWithinAt I I' 1 f s x₀) (hs : UniqueMDiffOn I s) (hmem : x₀ ∈ s)
    (h : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f x₀))
      (mfderivWithin I I' f s x₀)) :
    ∀ᶠ x in 𝓝[s] x₀, CarriesOrientation (E := E) (E' := E') (o.toFun x) (o'.toFun (f x))
      (mfderivWithin I I' f s x) := by
  have hD : ContinuousWithinAt
      (inTangentCoordinates I I' id f (fun x => mfderivWithin I I' f s x) x₀) s x₀ :=
    (hf.mfderivWithin_const (m := 0) le_rfl hmem hs).continuousWithinAt
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hfx₀ : f x₀ ∈ (chartAt H' (f x₀)).source := mem_chart_source H' (f x₀)
  have hD₀ : inTangentCoordinates I I' id f (fun x => mfderivWithin I I' f s x) x₀ x₀ =
      mfderivWithin I I' f s x₀ := by
    refine (inTangentCoordinates_eq (I := I) (I' := I') id f
      (fun x => mfderivWithin I I' f s x) (x₀ := x₀) (x := x₀) hx₀ hfx₀).trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v :=
      tangentCoordChange_self (by rw [extChartAt_source]; exact hx₀)
    have h2 : ∀ u, tangentCoordChange I' (f x₀) (f x₀) (f x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderivWithin I I' f s x₀) h1)
  have h3 : ∀ᶠ x in 𝓝[s] x₀,
      CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f x₀))
        (inTangentCoordinates I I' id f (fun x => mfderivWithin I I' f s x) x₀ x) := by
    refine hD.eventually ?_
    rw [hD₀]
    exact CarriesOrientation.eventually h
  have h4 : ∀ᶠ x in 𝓝[s] x₀, x ∈ (chartAt H x₀).source :=
    nhdsWithin_le_nhds ((chartAt H x₀).open_source.mem_nhds hx₀)
  have h5 : ∀ᶠ x in 𝓝[s] x₀, f x ∈ (chartAt H' (f x₀)).source :=
    hf.continuousWithinAt.eventually ((chartAt H' (f x₀)).open_source.mem_nhds hfx₀)
  have h6 : ∀ᶠ x in 𝓝[s] x₀, _ := nhdsWithin_le_nhds (o.locally_const x₀)
  have h7 := hf.continuousWithinAt.eventually (o'.locally_const (f x₀))
  filter_upwards [h3, h4, h5, h6, h7] with x hx3 hx4 hx5 hx6 hx7
  obtain ⟨B, hB, hBo⟩ := hx6
  obtain ⟨B', hB', hB'o⟩ := hx7
  have hxx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have hx4' : x ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hx4
  have hDx : ∀ v, inTangentCoordinates I I' id f (fun x => mfderivWithin I I' f s x) x₀ x (B v) =
      B' (mfderivWithin I I' f s x v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') id f
      (fun x => mfderivWithin I I' f s x) (x₀ := x₀) (x := x) hx4 hx5
    have h8 : tangentCoordChange I x₀ x x (tangentCoordChange I x x₀ x v) = v :=
      (tangentCoordChange_comp (I := I) (w := x) (x := x₀) (y := x) (z := x) (v := v)
        ⟨⟨hxx, hx4'⟩, hxx⟩).trans (tangentCoordChange_self hxx)
    refine (congrArg (fun L : E →L[ℝ] E' => L (B v)) key).trans ?_
    rw [hB' (mfderivWithin I I' f s x v)]
    show tangentCoordChange I' (f x) (f x₀) (f x)
      (mfderivWithin I I' f s x (tangentCoordChange I x₀ x x (B v))) = _
    rw [hB v]
    exact congrArg (fun u => tangentCoordChange I' (f x) (f x₀) (f x)
      (mfderivWithin I I' f s x u)) h8
  exact CarriesOrientation.of_conj (E := E) (E' := E') B B' hBo hB'o hx3 hDx

end Manifold

end
