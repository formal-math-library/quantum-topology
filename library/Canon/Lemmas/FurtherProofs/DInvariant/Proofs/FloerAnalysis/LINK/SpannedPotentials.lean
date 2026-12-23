import Canon.Lemmas.FloerAnalysis.CLS.GeneratorsJoined
import Canon.Lemmas.FloerAnalysis.ISO.CutFamily

/-!
# Potentials of periodic domains from the span of the circles

When the circles of both families span the windings of the surface, a periodic domain is the
difference of a function constant on the pieces off the lower circles and one constant on the
pieces off the upper circles.  The map to the circle cut out by the coefficients along one family
has no winding along the circles of that family, nor along those of the other, as the two such
maps together have a logarithm; so it has none along any loop and has a logarithm itself.  This
is the vanishing of `H₂` of the manifold, seen on the surface.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Link.isNull_of_forall_degree`: a map without windings
  has a logarithm. -/

open Set Function Filter Topology Bruschlinsky

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Link

open _root_.FloerAnalysis

/-- A map to the circle of a path connected space with windings zero along all loops has a
logarithm. -/
theorem isNull_of_forall_degree {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {u : C(X, Circle)}
    (h : ∀ c : C(Circle, X), Circle.degree (u.comp c) = 0) : IsNull u := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨F, hF⟩ := Circle.exists_lift_of_forall_map_eq_one u x₀ fun α => by
    induction α using Quotient.inductionOn with
    | _ γ =>
      refine (Circle.fundamentalGroupEquiv (u x₀)).injective ?_
      obtain ⟨L, hL⟩ := Circle.exists_angle u γ
      obtain ⟨c, hc⟩ := Joined.exists_circle_degree γ
      have h0 : L 1 = L 0 := by
        have h1 := (Circle.displacement_eq u γ L hL).symm.trans
          ((hc u).trans (by rw [h c, Int.cast_zero]))
        rw [div_eq_zero_iff] at h1
        exact sub_eq_zero.1 (h1.resolve_right (by positivity))
      rw [map_one]
      exact (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map u.continuous) L hL 0).2 (by simp [h0])
  exact ⟨F, fun x => (hF x).symm⟩

namespace Cuts

open Isotopy

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι] (F : CutFamily X ι) (n : ι → ℤ)

/-- A combination of cut functions is continuous along each cut. -/
theorem continuousOn_combo_curve (i : ι) : ContinuousOn (F.combo n) (F.curve i) := by
  refine continuousOn_finsetSum _ fun j _ => ContinuousOn.mul continuousOn_const ?_
  rcases eq_or_ne j i with rfl | hne
  · intro p hp
    obtain ⟨U, Up, Um, g, hU, hpU, -, -, -, -, -, -, hun, -, -, hg, -, hgc⟩ :=
      (F.isCut j).sides p hp univ univ_mem
    refine (hg.continuousAt (hU.mem_nhds hpU)).continuousWithinAt.congr_of_eventuallyEq ?_
      (hgc p ⟨hpU, fun h => (hun.subset (Or.inl h)).2 hp⟩).symm
    filter_upwards [inter_mem_nhdsWithin _ (hU.mem_nhds hpU)] with x hx
    exact (hgc x ⟨hx.2, fun h => (hun.subset (Or.inl h)).2 hx.1⟩).symm
  · exact (F.isCut j).continuousOn.mono fun x hx hxj => hne (F.eq_of_mem hxj hx)

/-- The map to the circle of a combination of cuts. -/
def circleMap : C(X, Circle) :=
  ⟨fun x => AddCircle.toCircle ((F.combo n x : ℝ) : AddCircle (1 : ℝ)),
    AddCircle.continuous_toCircle.comp (F.continuous_coe_combo n)⟩

/-- Its angle is the combination. -/
theorem circleMap_apply (x : X) : circleMap F n x = Circle.exp (2 * Real.pi * F.combo n x) := by
  show AddCircle.toCircle ((F.combo n x : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.toCircle_apply_mk, div_one]

/-- Along a cut it winds zero times. -/
theorem degree_circleMap_curve {γ : C(Circle, X)} {i : ι} (hγ : range γ ⊆ F.curve i) :
    Circle.degree ((circleMap F n).comp γ) = 0 :=
  isNull_iff_degree_eq_zero.1 ⟨⟨fun z => 2 * Real.pi * F.combo n (γ z), continuous_const.mul
    ((continuousOn_combo_curve F n i).comp_continuous γ.continuous fun z => hγ ⟨z, rfl⟩)⟩,
    fun z => circleMap_apply F n (γ z)⟩

end Cuts

end FurtherProofs.DInvariant.FloerAnalysis.Link
