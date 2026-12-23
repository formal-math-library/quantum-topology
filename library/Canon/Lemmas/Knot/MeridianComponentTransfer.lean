/-
A meridian component stays one under isotopies and in the 3-sphere.
-/
import Canon.Knot.MeridianComponent
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.TubeTransfer

/-!
# Meridian components under isotopy and stereographic projection

Being a meridian of another component depends on the isotopy class of the link alone, and a
meridian component of a link of `ℝ³` is one of the same link seen in the 3-sphere.

## Main results

* `Knot.Link.IsMeridianComponent.of_isotopicB`: invariance under isotopy.
* `Knot.Link.IsMeridianComponent.toSphere`: passage to the 3-sphere.
-/

open scoped Manifold

namespace Knot.Link.IsMeridianComponent

variable {n : ℕ} {i j : Fin n}

/-- A link isotopic to one with a meridian component has the same meridian component. -/
theorem of_isotopicB {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L L' : Link (𝓡 3) M n}
    (h' : L'.IsMeridianComponent i j) (h : L.IsotopicB L') : L.IsMeridianComponent i j := by
  obtain ⟨hij, L₀, T, hiso, hc, hd⟩ := h'
  exact ⟨hij, L₀, T, h.trans hiso, hc, hd⟩

/-- A meridian component of a link of `ℝ³` is a meridian component in the 3-sphere. -/
theorem toSphere {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsMeridianComponent i j) : L.toSphere.IsMeridianComponent i j := by
  obtain ⟨hij, L₀, T, hiso, hc, hd⟩ := h
  refine ⟨hij, L₀.toSphere, T.toSphere, hiso.toSphere, fun t => congrArg stereoInv (hc t),
    fun k hki hkj => ?_⟩
  have e : Set.range (L₀.toSphere k) = stereoInv '' Set.range (L₀ k) :=
    Set.range_comp stereoInv (L₀ k)
  rw [e]
  exact (Tube.closedTube_map T stereoInv contMDiff_stereoInv stereoInv_injective
    mfderiv_stereoInv_injective).symm ▸
      Set.disjoint_image_of_injective stereoInv_injective (hd k hki hkj)

end Knot.Link.IsMeridianComponent
