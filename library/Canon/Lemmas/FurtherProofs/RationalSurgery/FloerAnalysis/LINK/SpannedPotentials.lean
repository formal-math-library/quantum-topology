/-
Periodic domains of diagrams whose circles span.
-/
import Canon.Lemmas.FloerAnalysis.BP.RigidInvariance
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Spanned

/-!
# Potentials of periodic domains from the span of the circles

When the circles of both families span the windings of the surface, a periodic domain is the
difference of a function constant on the pieces off the lower circles and one constant on the
pieces off the upper circles.  The map to the circle cut out by the coefficients along one family
has no winding along the circles of that family, nor along those of the other, as the two such
maps together have a logarithm; so it has none along any loop and has a logarithm itself.  This
is the vanishing of `H₂` of the manifold, seen on the surface.

## Main results

* `FloerAnalysis.Link.isNull_of_forall_degree`: a map without windings has a logarithm.
* `FloerAnalysis.Link.exists_potentials_of_isSpanned`: the potentials.
-/

open Set Function Filter Topology Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Link

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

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

/-- A logarithm of the map differs from the combination by a number constant on the preconnected
sets off the cuts. -/
theorem eq_of_isPreconnected {L : C(X, ℝ)} (hL : ∀ x, circleMap F n x = Circle.exp (L x))
    {T : Set X} (hT : IsPreconnected T) (hTF : T ⊆ F.unionᶜ) {p q : X} (hp : p ∈ T) (hq : q ∈ T) :
    L p / (2 * Real.pi) - F.combo n p = L q / (2 * Real.pi) - F.combo n q := by
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1 hT
  refine Isotopy.eq_of_forall_exists_int (A := T)
    (v := fun x => L x / (2 * Real.pi) - F.combo n x) ?_ (fun x => ?_) ⟨p, hp⟩ ⟨q, hq⟩
  · exact ((L.continuous.comp continuous_subtype_val).div_const _).sub
      (continuous_iff_continuousAt.2 fun x => (F.continuousAt_combo_of_notMem n (hTF x.2)).comp
        continuous_subtype_val.continuousAt)
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hL x).symm.trans (circleMap_apply F n x))
    refine ⟨k, ?_⟩
    rw [hk]
    field_simp
    ring

end Cuts

open _root_.Manifold3 in
/-- **Potentials.**  When the circles span, a periodic domain is the difference of a function
constant on the preconnected sets off the lower circles and one constant on those off the upper
circles. -/
theorem exists_potentials_of_isSpanned {D : PointedDiagram} (hD : D.IsSpanned)
    {P : Set D.Surface} {φ : D.Surface → ℤ}
    (hφ : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) P φ) :
    ∃ a c : D.Surface → ℝ,
      (∀ T : Set D.Surface, IsPreconnected T → T ⊆ (circleSet D.lower)ᶜ →
        ∀ p ∈ T, ∀ q ∈ T, a p = a q) ∧
      (∀ T : Set D.Surface, IsPreconnected T → T ⊆ (circleSet D.upper)ᶜ →
        ∀ p ∈ T, ∀ q ∈ T, c p = c q) ∧
      ∀ q, q ∉ circleSet D.lower ∪ circleSet D.upper → (φ q : ℝ) = a q - c q := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : LocallyPathConnectedSpace D.Surface := ChartedSpace.locallyPathConnectedSpace ℂ D.Surface
  have : PathConnectedSpace D.Surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨F, hF⟩ := Isotopy.exists_cutFamily_of_circles D.lower_isSmoothEmbedding D.lower_disjoint
  obtain ⟨G, hG⟩ := Isotopy.exists_cutFamily_of_circles D.upper_isSmoothEmbedding D.upper_disjoint
  have hFu := BP.union_eq_circleSet hF
  have hGu := BP.union_eq_circleSet hG
  have hφ' : IsPeriodicDomain univ F.union G.union (∅ : Set D.Surface) φ := by
    rw [hFu, hGu]
    exact ⟨hφ.1, fun y hy => hy.elim, hφ.2.2⟩
  obtain ⟨n, m, L, hL, hv⟩ := Isotopy.exists_periodicLift_of_isPeriodicDomain (empty_subset _) hφ'
    (BP.exists_crossingChart_of_union hFu hGu)
  set u := Cuts.circleMap F n
  set v := Cuts.circleMap G m
  have huv : IsNull (u * v) := ⟨⟨fun x => 2 * Real.pi * L x, continuous_const.mul L.continuous⟩,
    fun x => by
      show AddCircle.toCircle ((F.combo n x : ℝ) : AddCircle (1 : ℝ)) *
        AddCircle.toCircle ((G.combo m x : ℝ) : AddCircle (1 : ℝ)) = _
      rw [← AddCircle.toCircle_add, ← AddCircle.coe_add, hL.1 x, AddCircle.toCircle_apply_mk,
        div_one]
      rfl⟩
  have hsum : ∀ γ : C(Circle, D.Surface), degree γ (cls u) + degree γ (cls v) = 0 := fun γ => by
    rw [← map_add, ← cls_mul, cls_eq_zero_iff.2 huv, map_zero]
  have hv0 : ∀ γ : C(Circle, D.Surface), degree γ (cls v) = 0 := by
    intro c
    refine (Submodule.span_le (p := LinearMap.ker (LinearMap.applyₗ (cls v)))).2 ?_ (hD c)
    rintro _ ⟨γ, -, hγ | hγ, rfl⟩ <;> obtain ⟨i, hi⟩ := hγ
    · have h0 : degree γ (cls u) = 0 := (degree_cls γ u).trans
        (Cuts.degree_circleMap_curve F n (i := i) (by rw [hF i]; exact hi.ge))
      exact (zero_add _).symm.trans ((congrArg (· + degree γ (cls v)) h0.symm).trans (hsum γ))
    · exact (degree_cls γ v).trans
        (Cuts.degree_circleMap_curve G m (i := i) (by rw [hG i]; exact hi.ge))
  obtain ⟨Lv, hLv⟩ : IsNull v := isNull_of_forall_degree fun c => by rw [← degree_cls]; exact hv0 c
  let Lu : C(D.Surface, ℝ) :=
    ⟨fun x => 2 * Real.pi * L x - Lv x, (continuous_const.mul L.continuous).sub Lv.continuous⟩
  have hLu : ∀ x, u x = Circle.exp (Lu x) := fun x => by
    have h1 := hL.1 x
    show _ = Circle.exp (2 * Real.pi * L x - Lv x)
    rw [Circle.exp_sub, ← hLv x, eq_div_iff_mul_eq']
    show AddCircle.toCircle ((F.combo n x : ℝ) : AddCircle (1 : ℝ)) *
      AddCircle.toCircle ((G.combo m x : ℝ) : AddCircle (1 : ℝ)) = _
    rw [← AddCircle.toCircle_add, ← AddCircle.coe_add, h1, AddCircle.toCircle_apply_mk, div_one]
  refine ⟨fun x => Lu x / (2 * Real.pi) - F.combo n x,
    fun x => -(Lv x / (2 * Real.pi) - G.combo m x),
    fun T hT hTA p hp q hq => Cuts.eq_of_isPreconnected F n hLu hT (hFu ▸ hTA) hp hq,
    fun T hT hTB p hp q hq => congrArg Neg.neg
      (Cuts.eq_of_isPreconnected G m hLv hT (hGu ▸ hTB) hp hq), fun q hq => ?_⟩
  rw [← hv q (by rwa [hFu, hGu]), Isotopy.liftValue]
  show L q - (F.combo n q + G.combo m q) =
    (2 * Real.pi * L q - Lv q) / (2 * Real.pi) - F.combo n q -
      -(Lv q / (2 * Real.pi) - G.combo m q)
  field_simp
  ring

end FurtherProofs.RationalSurgery.FloerAnalysis.Link
