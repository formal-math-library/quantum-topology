/-
A Seifert surface of a knot in the three-sphere, pushed into the four-ball, is a slice surface.
-/
import Canon.Knot.Seifert
import Canon.Knot.Slice
import Canon.Lemmas.Manifold.PushIn
import Canon.Lemmas.Surface.DiscType

/-!
# The slice genus is at most the genus

A Seifert surface of a knot `K` in the three-sphere can be pushed into the four-ball, keeping its
boundary `K` fixed: the result is a slice surface of `K` of the same genus.  So the slice genus
of a knot is at most the genus of any of its Seifert surfaces, and at most its genus.

## Main results

* `Knot.isSurfaceWithEdgeAt_iff_exists_isEdgeChart`: the boundary condition of a Seifert surface
  in terms of the edge charts of `Manifold.IsEdgeChart`.
* `Knot.IsSeifertSurface.exists_isSliceSurface`: a knot with a Seifert surface of genus `g` has a
  slice surface of genus `g`.
* `Knot.sliceGenus_le_of_isSeifertSurface`, `Knot.sliceGenus_le_genus`: the resulting bounds on
  the slice genus.
-/

open scoped Manifold ContDiff

namespace Knot

/-- Near the point `p` the set `F` is a smooth surface with boundary curve `C` exactly if `p`
lies in the domain of an edge chart of the pair `(F, C)`. -/
theorem isSurfaceWithEdgeAt_iff_exists_isEdgeChart {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {F C : Set M} {p : M} :
    IsSurfaceWithEdgeAt F C p ↔ ∃ φ, Manifold.IsEdgeChart F C φ ∧ p ∈ φ.source := by
  constructor
  · rintro ⟨φ, hφ, hp, h1, h2⟩
    exact ⟨φ, ⟨hφ, h1, h2⟩, hp⟩
  · rintro ⟨φ, ⟨hφ, h1, h2⟩, hp⟩
    exact ⟨φ, hφ, hp, h1, h2⟩

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {g : ℕ}

/-- A knot in the three-sphere with a Seifert surface of genus `g` has a slice surface of genus
`g`: the Seifert surface, pushed into the ball. -/
theorem IsSeifertSurface.exists_isSliceSurface (hF : IsSeifertSurface K F)
    (hg : Surface.IsOfType F g 1 0) : ∃ S, IsSliceSurface K S g := by
  have hC : IsCompact K.carrier := by
    unfold Link.carrier
    refine isCompact_iUnion fun i => ?_
    have h := (K.periodic i).image_Icc Real.two_pi_pos 0
    rw [← h]
    exact isCompact_Icc.image (K.contMDiff i).continuous
  obtain ⟨S, hchart, hS, ⟨e⟩⟩ := Manifold.PushIn.exists_pushed_surface hC hF.2.1
    (fun p hp => isSurfaceWithEdgeAt_iff_exists_isEdgeChart.1 (hF.2.2 p hp))
  exact ⟨S, hchart, hS, hg.of_homeomorph e.symm⟩

/-- The slice genus of a knot in the three-sphere is at most the genus of any of its Seifert
surfaces. -/
theorem sliceGenus_le_of_isSeifertSurface (hF : IsSeifertSurface K F)
    (hg : Surface.IsOfType F g 1 0) : sliceGenus K ≤ g := by
  obtain ⟨S, hS⟩ := hF.exists_isSliceSurface hg
  exact Nat.sInf_le ⟨S, hS⟩

/-- The slice genus of a knot in the three-sphere that has a Seifert surface is at most its
genus. -/
theorem sliceGenus_le_genus (h : ∃ F, IsSeifertSurface K F) : sliceGenus K ≤ genus K := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨g, hg⟩ := hF.1
  obtain ⟨F', hF', hg'⟩ := Nat.sInf_mem
    (s := {g | ∃ F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSeifertSurface K F ∧ Surface.IsOfType F g 1 0}) ⟨g, F, hF, hg⟩
  exact sliceGenus_le_of_isSeifertSurface hF' hg'

end Knot
