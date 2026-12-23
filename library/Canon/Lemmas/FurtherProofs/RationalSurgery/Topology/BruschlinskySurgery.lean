/-
The Bruschlinsky group under a surgery and on a relatively clopen piece.
-/
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# The Bruschlinsky group under a surgery

The Bruschlinsky group `Bruschlinsky.H1` of a compact set does not grow when a piece of the set
is removed and the wound is closed by two caps, and it does not grow on passing to a relatively
open and closed part.  These are the two rank estimates behind the cut and paste of a spanning
surface along a plane: compressing the surface along a disc replaces an annulus by two discs.
-/

open Set Module Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Bruschlinsky

open _root_.Bruschlinsky

variable {Y : Type*} [TopologicalSpace Y]

/-- A continuous map on a subset is the restriction of a function of the whole space which is
continuous on the subset. -/
theorem exists_continuousOn_eq {Z : Type*} [TopologicalSpace Z] [Nonempty Z] {S : Set Y}
    (u : C(↥S, Z)) : ∃ U : Y → Z, ContinuousOn U S ∧ ∀ (y : Y) (hy : y ∈ S), U y = u ⟨y, hy⟩ := by
  classical
  refine ⟨fun y => if h : y ∈ S then u ⟨y, h⟩ else Classical.arbitrary Z, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : S.domRestrict (fun y => if h : y ∈ S then u ⟨y, h⟩ else Classical.arbitrary Z) = u := by
      funext x
      simp [Set.domRestrict, x.2]
    rw [this]
    exact u.continuous
  · simp [hy]

/-- A null map from a subset to the circle has a logarithm defined on the whole space and
continuous on the subset. -/
theorem IsNull.exists_continuousOn {S : Set Y} {u : C(↥S, Circle)} (hu : IsNull u) :
    ∃ F : Y → ℝ, ContinuousOn F S ∧ ∀ (y : Y) (hy : y ∈ S), u ⟨y, hy⟩ = Circle.exp (F y) := by
  obtain ⟨F, hF⟩ := hu
  obtain ⟨F', hF', hFF'⟩ := exists_continuousOn_eq F
  exact ⟨F', hF', fun y hy => by rw [hF, hFF' y hy]⟩

/-- Two logarithms of the same map on a preconnected set differ by a constant, which is a period
of the exponential. -/
theorem exists_sub_eq_of_isPreconnected {S : Set Y} (hS : IsPreconnected S) {F G : Y → ℝ}
    (hF : ContinuousOn F S) (hG : ContinuousOn G S)
    (h : ∀ y ∈ S, Circle.exp (F y) = Circle.exp (G y)) :
    ∃ c : ℝ, Circle.exp c = 1 ∧ ∀ y ∈ S, F y - G y = c := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, Circle.exp_zero, fun y hy => absurd hy (Set.notMem_empty y)⟩
  · have : PreconnectedSpace ↥S := isPreconnected_iff_preconnectedSpace.1 hS
    let D : C(↥S, ℝ) := ⟨fun x => F x - G x,
      (continuousOn_iff_continuous_domRestrict.1 hF).sub (continuousOn_iff_continuous_domRestrict.1
        hG)⟩
    have hD : ∀ x, Circle.exp (D x) = 1 := fun x => by
      show Circle.exp (F x - G x) = 1
      rw [Circle.exp_sub, h x x.2, div_self']
    obtain ⟨g, hg, hgD⟩ := exists_isLocallyConstant_of_exp_eq_one D hD
    refine ⟨F y₀ - G y₀, hD ⟨y₀, hy₀⟩, fun y hy => ?_⟩
    have e1 := hgD ⟨y, hy⟩
    have e2 := hgD ⟨y₀, hy₀⟩
    have e3 : g ⟨y, hy⟩ = g ⟨y₀, hy₀⟩ := hg.apply_eq_of_preconnectedSpace _ _
    show D ⟨y, hy⟩ = D ⟨y₀, hy₀⟩
    rw [e1, e2, e3]

end FurtherProofs.RationalSurgery.Bruschlinsky
