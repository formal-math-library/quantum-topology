/-
Late terms of a perturbation of a twisted curve avoid the ray of the basepoint.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedAvoids
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.PerturbedReference

/-!
# Late terms of a perturbation of a twisted curve avoid the ray of the basepoint

Off the support of the twist a map to the surface and what the twist makes of it are the same.  So
if the latter solves the equation of a curve inside, the map takes the boundary to the curves of
the diagram and has a point of the boundary in each component, then it is open over the points off
the curves and the support, and a connected set of such points is either covered or missed.  The ray
of the basepoint is such a set, and late terms miss its middle.

## Main results

* `BorderedFloer.Isotopy.notMem_baseRay_of_open`: maps open over such points avoid the ray.
* `BorderedFloer.Isotopy.IsEmbeddedReference.eventually_ne_middle`: late terms miss its middle.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

open EuclideanHalfSpace DiscBranchedCover BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}

variable (H) in
/-- The ray of the basepoint lies off the curves of the diagram and the support of the twist. -/
theorem notMem_of_mem_baseRay {a : H.Surface} (ha : a ∈ H.baseRay) :
    a ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support := by
  obtain ⟨hsrc, hα⟩ := DomainFiniteness.baseRay_subset H.toAnalyticBorderedDiagram ha
  rintro ((h | h) | h)
  · exact hα h
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj hsrc
  · exact disjoint_left.1 H.twist.disjoint_support h hsrc

/-- A map of a compact space that is open over the points off the curves and the support and misses
the middle of the ray of the basepoint avoids the ray. -/
theorem notMem_baseRay_of_open {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {f : Y → H.Surface} (hf : Continuous f)
    (hopen : ∀ p, f p ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support → range f ∈ 𝓝 (f p))
    (hne : ∀ q, f q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) (q : Y) : f q ∉ H.baseRay := by
  intro hq
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hpre : IsPreconnected H.baseRay := by
    refine isPreconnected_Ioo.image _ (H.endChart.continuousOn_symm.comp
      Complex.continuous_ofReal.continuousOn fun r hr => ?_)
    rw [H.endChart_spec.2.2.1]
    simp [abs_lt, hr.2, show (-1 : ℝ) < r by linarith [hr.1]]
  have hopen' : ∀ p, f p ∈ H.baseRay → f p ∈ interior (range f) := fun p hp =>
    mem_interior_iff_mem_nhds.2 (hopen p (notMem_of_mem_baseRay H hp))
  obtain ⟨a, -, ha, ha'⟩ := hpre (interior (range f)) (range f)ᶜ isOpen_interior
    (isCompact_range hf).isClosed.isOpen_compl
    (fun a ha => by
      by_cases h : a ∈ range f
      · obtain ⟨p, rfl⟩ := h
        exact .inl (hopen' p ha)
      · exact .inr h)
    ⟨_, hq, hopen' q hq⟩
    ⟨H.endChart.symm ((1 / 2 : ℝ) : ℂ), ⟨1 / 2, by norm_num, rfl⟩, fun ⟨p, hp⟩ => hne p hp⟩
  exact ha' (interior_subset ha)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A map that takes the boundary to the curves, has a point of the boundary in each component, and
of which the twist makes a solution of the equation of a curve inside is open over the points off
the curves and the support. -/
theorem range_mem_nhds_of_notMem [BorderedRiemannSurface X] {v : X → ℂ} {J : H.StructureFamily}
    {f : X → H.Surface} (hf : Continuous f)
    (hhol : ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
      CauchyTransform.IsSurfaceCurveOn J (H.over v f ∘ param e) (fun z => v (param e z))
        {z | 0 < z.im ∧ ofComplex z ∈ e.target})
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X, f q ∈ H.alphaSet ∪ H.betaSet)
    (hmeet : ∀ q : X, (connectedComponent q ∩ (𝓡∂ 2).boundary X).Nonempty)
    {q : X} (hq : f q ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support) : range f ∈ 𝓝 (f q) := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  set a := f q
  have htri : ∀ p, f p = a → (∀ᶠ r in 𝓝 p, f r = a) ∨
      (∀ᶠ r in 𝓝[≠] p, f r ≠ a) ∧ range f ∈ 𝓝 a := fun p hp => by
    have hpb : p ∉ (𝓡∂ 2).boundary X := fun h => hq (.inl (hp ▸ hbd p h))
    set e := chartAt (EuclideanHalfSpace 2) p
    have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ p
    have hpe : p ∈ e.source := mem_chart_source _ p
    have hz : coord e p ∈ {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} :=
      ⟨(coord_im_nonneg e p).lt_of_ne' fun h => hpb ((coord_im_eq_zero_iff he hpe).1 h),
        (coord_mem_half e hpe).2⟩
    -- near `p` the twist does nothing
    have hsupp : ∀ᶠ r in 𝓝 p, f r ∉ H.twist.support := hf.continuousAt.eventually
      (H.twist.isClosed_support.isOpen_compl.mem_nhds fun h => hq (.inr (hp ▸ h)))
    have hover : ∀ {r}, f r ∉ H.twist.support → H.over v f r = f r := fun hr =>
      H.twist.toFun_of_notMem _ _ hr
    have hback : ∀ᶠ r in 𝓝 p, param e (coord e r) = r ∧ (coord e r = coord e p → r = p) ∧
        H.over v f r = f r := by
      filter_upwards [e.open_source.mem_nhds hpe, hsupp] with r hr hs
      exact ⟨param_coord e hr, fun h => by rw [← param_coord e hr, h, param_coord e hpe], hover hs⟩
    have hc : Tendsto (coord e) (𝓝 p) (𝓝 (coord e p)) :=
      (continuousOn_coord e).continuousAt (e.open_source.mem_nhds hpe)
    have hp' : H.over v f (param e (coord e p)) = a := by
      rw [param_coord e hpe, hback.self_of_nhds.2.2, hp]
    rcases CauchyTransform.surface_trichotomy (hhol e he) hz with h | ⟨h1, h2, -⟩
    · left
      filter_upwards [hc.eventually h, hback] with r hr hb
      rwa [Function.comp_apply, Function.comp_apply, hb.1, hb.2.2, hp'] at hr
    · refine .inr ⟨?_, ?_⟩
      · rw [eventually_nhdsWithin_iff] at h1 ⊢
        filter_upwards [hc.eventually h1, hback] with r hr hb hrp
        have := hr fun h => hrp (hb.2.1 h)
        rwa [Function.comp_apply, Function.comp_apply, hb.1, hb.2.2, hp'] at this
      · have hN : ∀ᶠ z in 𝓝 (coord e p), f (param e z) ∉ H.twist.support := by
          have h3 := (continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds hz.2)
          rw [ContinuousAt, param_coord e hpe] at h3
          exact h3.eventually hsupp
        have h3 := h2 _ hN
        rw [Function.comp_apply, hp'] at h3
        refine mem_of_superset h3 ?_
        rintro _ ⟨z, hz', rfl⟩
        exact ⟨param e z, (hover hz').symm⟩
  -- the interior of the fibre is closed
  set K := interior {p | f p = a}
  have hK : IsClopen K := by
    refine ⟨closure_subset_iff_isClosed.1 fun p hp => ?_, isOpen_interior⟩
    have hpa : f p = a := closure_minimal interior_subset (isClosed_eq hf continuous_const) hp
    rcases htri p hpa with h | ⟨h, -⟩
    · exact mem_interior_iff_mem_nhds.2 h
    · obtain ⟨N, hN, hNo, hpN⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
      obtain ⟨r, hrN, hrK⟩ := mem_closure_iff_nhds.1 hp N (hNo.mem_nhds hpN)
      rcases eq_or_ne r p with rfl | hrp
      · exact hrK
      · exact absurd (interior_subset hrK) (hN r hrN hrp)
  rcases htri q rfl with h | h
  · obtain ⟨r, hr, hrb⟩ := hmeet q
    have := hK.connectedComponent_subset (mem_interior_iff_mem_nhds.2 h) hr
    have hra : f r = a := (interior_subset this : r ∈ {p | f p = a})
    exact absurd (.inl (hbd r hrb)) (hra ▸ hq)
  · exact h.2

namespace IsEmbeddedReference

variable {v : X → ℂ} {ι κ : Type} [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {E' : ℕ → Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
  (hU : IsPerturbationFamily H.toAnalyticBorderedDiagram D V P₀ u Pm Pp E' P b U)
include hR hU

omit [Fintype κ] in
/-- Late terms miss the middle of the ray of the basepoint. -/
theorem eventually_ne_middle :
    ∀ᶠ n in atTop, ∀ q, U n q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ) := by
  have := hR.source.1
  have : T2Space H.Surface := RiemannSurface.toT2Space
  exact eventually_forall_of_compactSpace fun q => (hU.tendsto q).eventually_ne fun h =>
    hR.avoids q (h ▸ ⟨1 / 2, by norm_num, rfl⟩)

omit [Fintype κ] in
/-- Along the boundary the maps meet only the curves. -/
theorem mem_curves_of_mem_boundary {n : ℕ} {q : X} (hq : q ∈ (𝓡∂ 2).boundary X) :
    U n q ∈ H.alphaSet ∪ H.betaSet := by
  by_cases hP : q ∈ Pm ∪ Pp
  · rw [hU.eq_of_puncture n hP]
    rcases hP with h | h
    · exact .inl (x.2.1 (hR.asymptotic.1.2 ▸ mem_image_of_mem u h)).1.1
    · exact .inl (y.2.1 (hR.asymptotic.2.2 ▸ mem_image_of_mem u h)).1.1
  by_cases hE : q ∈ E' n
  · exact .inl (.inl (.inl ((hU.eq_puncture_iff n q).2 hE)))
  rcases hU.boundary n q ⟨hq, fun h => h.elim hP hE⟩ with h | h
  exacts [.inl h.2, .inr h.2]

end IsEmbeddedReference

end BorderedFloer.Isotopy
