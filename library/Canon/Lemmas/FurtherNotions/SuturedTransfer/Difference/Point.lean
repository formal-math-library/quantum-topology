/-
The difference of a system of orientations and its twist by the multiplicity at a point.
-/
import Canon.Lemmas.FloerTheory.SuturedShellSigns.PointTwist
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Difference.Laws

/-!
# Twists by the multiplicity at a point

A point of the surface off the circles gives each map to the circle a sign, the parity of its turns
along the trajectory through the point.  It is the difference of each system of orientations and its
twist by the parity of the multiplicity at the point.

## Main results

* `FurtherNotions.SuturedTransfer.exists_pointSign`: the sign of a map.
* `FurtherNotions.SuturedTransfer.isDifference_pointTwist`: the difference.
-/

open scoped Manifold ContDiff Topology
open Set Sutured Manifold3 HeegaardFloer FloerAnalysis FloerTheory
open SurfaceFloerData (IsDifference)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {p q : D.Surface}

/-- **The sign of a point**: the parity of the domain of a map at a point off the circles. -/
theorem exists_pointSign (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ f : C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ, ∀ η P, IsMapDomain D η P →
      f η = (-1) ^ P p := by
  choose P hP using exists_isMapDomain D
  refine ⟨MonoidHom.mk' (fun η => (-1) ^ P η p) fun η ζ => ?_, fun η Q hQ => ?_⟩
  · rw [(hP (η * ζ)).eq ((hP η).mul (hP ζ)) hp, Pi.add_apply, zpow_add]
  · show (-1 : ℤˣ) ^ P η p = _
    rw [(hP η).eq hQ hp]

variable [Nonempty D.Surface] [PreconnectedSpace D.Surface] [T2Space D.SymProduct]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- **The difference** of a system and its twist by the multiplicity at a point. -/
theorem isDifference_pointTwist (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hq : q ∈ D.outerRegions) (or : T.Orientations)
    {f : C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ}
    (hf : ∀ η P, IsMapDomain D η P → f η = (-1) ^ P p) :
    IsDifference or (PointTwist.twist D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hp
      (D.outerRegions_subset_offCurves hq) or : T.Orientations) fun _ => f :=
  isDifference_iff.2 fun x s _ φ P η hφ hη J r _ _ b _ => by
    have h0 : P q = 0 := (isPeriodicDomain_of_loop hφ).2.1 q hq
    have := PointTwist.parity_eq hp (D.outerRegions_subset_offCurves hq) hφ
    rw [h0, sub_zero, ← hf η P hη] at this
    rw [← this]
    rfl

end FurtherNotions.SuturedTransfer

end
