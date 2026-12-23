/-
The moving map of a twisted curve is a curve inside.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Equicontinuity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Basic
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Setup

/-!
# The moving map of a twisted curve

The twist applied to the surface projection of a twisted curve, with the projection itself at the
punctures at `∓∞`, is continuous and solves the equation of the path of structures inside.  The
boundary goes to the curves of the diagram and the support of the twist, so the theory of curves
inside applies to it.

## Main definitions

* `BorderedFloer.Isotopy.TwistedDiagram.moving`: the moving map.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.continuous_moving`: the moving map is continuous.
* `BorderedFloer.Isotopy.IsCurveData.isStripMap`: the projection to the strip.
* `BorderedFloer.Isotopy.IsCurveData.isInsideCurve`: the moving map is a curve inside.
* `BorderedFloer.Isotopy.IsSimpleCurve.moving_facts`: what the theory of injective points asks for.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer DiscBranchedCover

noncomputable section

namespace BorderedFloer.Isotopy

/-- The support is kept by the twist. -/
theorem Twist.apply_mem_support {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
    (T : Twist H) (z : ℂ) {a : H.Surface} (ha : a ∈ T.support) : T z a ∈ T.support := by
  by_contra h
  exact h (by rwa [← T.inv_toFun z a, show T.inv z (T z a) = T z a from
    T.symm.toFun_of_notMem z _ h] at ha)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {X : Type}

open scoped Classical in
variable (H) in
/-- The moving map of a pair `(u, v)`: the twist over `v` applied to `u`, and `u` at the punctures
at `∓∞`. -/
def TwistedDiagram.moving (Pm Pp : Set X) (u : X → H.Surface) (v : X → ℂ) (q : X) : H.Surface :=
  if q ∈ Pm ∪ Pp then u q else H.twist (v q) (u q)

variable {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

theorem TwistedDiagram.moving_of_mem {q : X} (hq : q ∈ Pm ∪ Pp) : H.moving Pm Pp u v q = u q :=
  if_pos hq

theorem TwistedDiagram.moving_of_notMem {q : X} (hq : q ∉ Pm ∪ Pp) :
    H.moving Pm Pp u v q = H.twist (v q) (u q) :=
  if_neg hq

/-- Along a section of the projection the moving map is the twist applied to the surface
projection. -/
theorem TwistedDiagram.isSurfaceCurveOn_moving {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {O : Set ℂ}
    {s : ℂ → X} (h : CauchyTransform.IsSurfaceCurveOn J (fun z => H.twist z (u (s z))) id O)
    (hs : ∀ z ∈ O, s z ∉ Pm ∪ Pp ∧ v (s z) = z) :
    CauchyTransform.IsSurfaceCurveOn J (H.moving Pm Pp u v ∘ s) id O := by
  have heq : EqOn (H.moving Pm Pp u v ∘ s) (fun z => H.twist z (u (s z))) O := fun z hz => by
    rw [Function.comp_apply, TwistedDiagram.moving_of_notMem (hs z hz).1, (hs z hz).2]
  refine ⟨h.path, h.positive, h.isOpen, h.smooth.congr heq, h.holomorphic, h.strip, fun z hz => ?_⟩
  rw [(heq.eventuallyEq_of_mem (h.isOpen.mem_nhds hz)).mfderiv_eq, heq hz]
  exact h.equation z hz

variable [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

section Continuous

variable (hv : StripCover.IsStripMap v Pm Pp) (hu : Continuous u)
  (hfix : (∀ q ∈ Pm, ∀ᶠ a in 𝓝 (u q), ∀ z, H.twist.bot z a = a) ∧
    ∀ q ∈ Pp, ∀ᶠ a in 𝓝 (u q), ∀ z, H.twist.top z a = a)
include hv hu hfix

/-- The moving map is the surface projection near the punctures at `∓∞`, if the ends of the twist
do nothing near their values. -/
theorem TwistedDiagram.moving_eventually_eq {q : X} (hq : q ∈ Pm ∪ Pp) :
    H.moving Pm Pp u v =ᶠ[𝓝 q] u := by
  have key : ∀ᶠ r in 𝓝[≠] q, H.twist (v r) (u r) = u r := by
    rcases hq with hq | hq
    · filter_upwards [(hv.tendsto_bot q hq).eventually (eventually_le_atBot (-H.twist.height)),
        nhdsWithin_le_nhds (hu.continuousAt.eventually (hfix.1 q hq))] with r h1 h2
      rw [H.twist.apply_eq_bot h1, h2]
    · filter_upwards [(hv.tendsto_top q hq).eventually (eventually_ge_atTop H.twist.height),
        nhdsWithin_le_nhds (hu.continuousAt.eventually (hfix.2 q hq))] with r h1 h2
      rw [H.twist.apply_eq_top h1, h2]
  filter_upwards [eventually_nhdsWithin_iff.1 key] with r hr
  by_cases hrP : r ∈ Pm ∪ Pp
  · exact TwistedDiagram.moving_of_mem hrP
  · rw [TwistedDiagram.moving_of_notMem hrP, hr fun he => hrP (he ▸ hq)]

/-- The moving map is continuous, if the ends of the twist do nothing near the values at the
punctures at `∓∞`. -/
theorem TwistedDiagram.continuous_moving [T1Space X] : Continuous (H.moving Pm Pp u v) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q ∈ Pm ∪ Pp
  · exact hu.continuousAt.congr (TwistedDiagram.moving_eventually_eq hv hu hfix hq).symm
  have hP := (hv.finite.isClosed.isOpen_compl.mem_nhds hq)
  have hT : ContinuousAt (fun r => H.twist (v r) (u r)) q :=
    (H.twist.contMDiff_toFun.continuous.continuousAt (x := (v q, u q))).comp
      (f := fun r => (v r, u r)) ((hv.continuousOn.continuousAt hP).prodMk hu.continuousAt)
  refine hT.congr ?_
  filter_upwards [hP] with r hr
  exact (TwistedDiagram.moving_of_notMem hr).symm

end Continuous

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

namespace IsCurveData

/-- The projection of a twisted curve to the strip is a map to the strip. -/
theorem isStripMap (h : IsCurveData H J x y ρs Pm Pp E u v) : StripCover.IsStripMap v Pm Pp where
  finite := h.punctures.1.subset subset_union_left
  subset_boundary := subset_union_left.trans h.punctures.2.1
  disjoint := h.punctures.2.2.1
  continuousOn := h.continuous.2
  holomorphic e he := (h.holomorphic e he).2.1
  strip := h.strip
  boundary q hb hq := by
    by_cases hE : q ∈ E
    · obtain ⟨t, lab, -, -, hl⟩ := h.chords
      exact .inr (by rw [(hl ⟨q, hE⟩).1]; simp)
    · rcases h.boundary q ⟨hb, fun h' => h'.elim hq hE⟩ with h1 | h1
      exacts [.inr h1.1, .inl h1.1]
  tendsto_bot := h.tendsto.1
  tendsto_top := h.tendsto.2
  meets := h.branchedCover.1

/-- The moving map is the surface projection near the punctures at `∓∞`. -/
theorem moving_eventually_eq (h : IsCurveData H J x y ρs Pm Pp E u v) {q : X}
    (hq : q ∈ Pm ∪ Pp) : H.moving Pm Pp u v =ᶠ[𝓝 q] u :=
  TwistedDiagram.moving_eventually_eq h.isStripMap h.continuous.1 h.fixed hq

/-- The moving map is continuous. -/
theorem continuous_moving (h : IsCurveData H J x y ρs Pm Pp E u v) :
    Continuous (H.moving Pm Pp u v) :=
  have := h.source.2.toT2Space
  TwistedDiagram.continuous_moving h.isStripMap h.continuous.1 h.fixed

/-- **The moving map is a curve inside**, with the boundary in the curves of the diagram and the
support of the twist. -/
theorem isInsideCurve {V : Set H.Surface} (h : IsCurveData H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    IsInsideCurve (S := H.Surface) J Pm Pp (H.alphaSet ∪ H.betaSet ∪ H.twist.support)
      (H.moving Pm Pp u v) v where
  isStripMap := h.isStripMap
  continuous := h.continuous_moving
  curve e he := by
    have := h.source.2
    have hs : ∀ z ∈ {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target},
        param e z ∉ (𝓡∂ 2).boundary X := fun z hz hb => hz.1.ne' (by
      have hz' : z ∈ half e := ⟨hz.1.le, hz.2⟩
      rw [← coord_param e hz']
      exact (coord_im_eq_zero_iff he (param_mem_source e hz')).2 hb)
    have ho : IsOpen {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)
    have heq : EqOn (H.moving Pm Pp u v ∘ param e)
        (fun z => H.twist ((v ∘ param e) z) ((u ∘ param e) z))
        {z | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target} := fun z hz =>
      TwistedDiagram.moving_of_notMem fun hP => hs z hz (h.isStripMap.subset_boundary hP)
    obtain ⟨h1, h2, h3⟩ := h.holomorphic e he
    refine ⟨hJ.1, fun t ht a w hw => (hJ.2 t ht).1 a w hw, ho, h1.congr heq, h2,
      fun z hz => h.isStripMap.re_mem_Ioo (hs z hz), fun z hz => ?_⟩
    have hev := heq.eventuallyEq_of_mem (ho.mem_nhds hz)
    have h4 := h3 z hz
    rw [hev.mfderiv_eq]
    rw [heq hz]
    exact h4
  mem_of_boundary q hb := by
    by_cases hq : q ∈ Pm ∪ Pp
    · rw [TwistedDiagram.moving_of_mem hq]
      refine .inl (.inr ?_)
      rcases hq with hq | hq
      · exact (x.2.1 (h.asymptotic.1.2 ▸ mem_image_of_mem u hq)).2
      · exact (y.2.1 (h.asymptotic.2.2 ▸ mem_image_of_mem u hq)).2
    rw [TwistedDiagram.moving_of_notMem hq]
    by_cases hs : u q ∈ H.twist.support
    · exact .inr (H.twist.apply_mem_support _ hs)
    rw [H.twist.toFun_of_notMem _ _ hs]
    by_cases hE : q ∈ E
    · exact .inl (.inl (.inl (.inl ((h.eq_puncture_iff q).2 hE))))
    · exact .inl ((h.boundary q ⟨hb, fun h' => h'.elim hq hE⟩).imp And.right And.right)

end IsCurveData

variable (H) in
/-- The closed set off which the values of the moving map of a curve are free: the curves of the
diagram, the support of the twist and the closure of `V`. -/
def TwistedDiagram.boundSet (V : Set H.Surface) : Set H.Surface :=
  H.alphaSet ∪ H.betaSet ∪ H.twist.support ∪ closure V

theorem TwistedDiagram.isClosed_boundSet (V : Set H.Surface) : IsClosed (H.boundSet V) :=
  (((DomainFiniteness.isClosed_alphaSet (H : AnalyticBorderedDiagram Z)).union
    (DomainFiniteness.isClosed_betaSet (H : AnalyticBorderedDiagram Z))).union
      H.twist.isClosed_support).union isClosed_closure

/-- The crossings at which a twisted curve starts lie off the support of the twist. -/
theorem IsCurveData.notMem_support (h : IsCurveData H J x y ρs Pm Pp E u v) {q : X} (hq : q ∈ Pm) :
    u q ∉ H.twist.support :=
  have hx := x.2.1 (h.asymptotic.1.2 ▸ mem_image_of_mem u hq)
  TwistedDiagram.notMem_support hx.1.1 hx.2 ((h.fixed.1 q hq).self_of_nhds 0)

/-- **Injective points of the moving map.**  For a simple curve the moving map is injective on the
punctures at `-∞`, has finitely many double points inside, and takes at these punctures no value in
the closure of the interior of the bound set. -/
theorem IsSimpleCurve.moving_facts (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {V : Set H.Surface}
    (hV : closure V ⊆ H.endChart.source) :
    InjOn (H.moving Pm Pp u v) Pm ∧
      {q : X × X | q.1 ≠ q.2 ∧ q.1 ∈ (𝓡∂ 2).interior X ∧ q.2 ∈ (𝓡∂ 2).interior X ∧
        H.moving Pm Pp u v q.1 = H.moving Pm Pp u v q.2 ∧ v q.1 = v q.2}.Finite ∧
      ∀ q ∈ Pm, H.moving Pm Pp u v q ∉ closure (interior (H.boundSet V)) := by
  refine ⟨h.asymptotic.1.1.congr fun q hq => (TwistedDiagram.moving_of_mem (.inl hq)).symm,
    h.simple.subset ?_, fun q hq hcl => ?_⟩
  · rintro ⟨q, r⟩ ⟨hne, hq, hr, hqr, hv⟩
    have hn : ∀ {p}, p ∈ (𝓡∂ 2).interior X → p ∉ Pm ∪ Pp ∪ E := fun hp h' =>
      (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hp, h.punctures.2.1 h'⟩
    refine ⟨hne, hn hq, hn hr, ?_, hv⟩
    have h1 := hqr
    rw [TwistedDiagram.moving_of_notMem fun h' => hn hq (.inl h'),
      TwistedDiagram.moving_of_notMem fun h' => hn hr (.inl h'), hv] at h1
    rw [← H.twist.inv_toFun (v r) (u q), h1, H.twist.inv_toFun]
  have hqx : u q ∈ x.1 := h.asymptotic.1.2 ▸ mem_image_of_mem u hq
  rw [TwistedDiagram.moving_of_mem (.inl hq)] at hcl
  have hqV : u q ∉ closure V := fun hcl' => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (x.2.1 hqx).2
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj (hV hcl')
  obtain ⟨a, haN, haI⟩ := mem_closure_iff.1 hcl _
    (H.twist.isClosed_support.isOpen_compl.inter isClosed_closure.isOpen_compl)
    ⟨h.notMem_support hq, hqV⟩
  have h0 : a ∈ interior (H.alphaSet ∪ H.betaSet) := by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [mem_interior_iff_mem_nhds.1 haI,
      (H.twist.isClosed_support.isOpen_compl.inter isClosed_closure.isOpen_compl).mem_nhds haN]
      with b hb hb'
    exact (hb.resolve_right hb'.2).resolve_right hb'.1
  rw [Strips.interior_curves_eq_empty] at h0
  exact h0

end BorderedFloer.Isotopy
