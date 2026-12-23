/-
Tangles over embedded diagrams: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Skein.TangleDiagram.Fibres
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Heights
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport
import Canon.Other.Proofs.Skein.Stated.Simple
import Canon.Published2.TangleDiagram.Embedded

/-!
# Embedded diagrams

A stated tangle of framed curves has an embedded diagram in the sense of the proofs when its framing
is vertical and its projection to the surface has no double points.  Then the bands that stand
vertically over its curves form an official tangle over an embedded diagram, and conversely.

## Main definitions

* `Published2.Links.StatedTangle.IsVerticalBandsOf α T`: the official tangle `T` consists of
  vertical bands over the curves of `α`.

## Main results

* `Published2.Links.StatedTangle.isEmbeddedDiagram_iff`
-/

noncomputable section

open Set Filter Canon.Skein Skein
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The band of half-width `r` that stands vertically over a framed curve. -/
def uprightBand (r : ℝ) (γ : ℝ → FramedPoint F) : ℝ × ℝ → F × ℝ :=
  verticalBand (fun t => (γ t).proj.1) (fun t => (γ t).height) r

/-- The bands of the official tangle `T` stand vertically over the curves of `α`, all with the same
width, and the two ends of a curve have the states of the two ends of its band. -/
def IsVerticalBandsOf (α : Canon.Skein.StatedTangle F) (T : StatedSurfaceTangle (𝓡∂ 2) F) : Prop :=
  ∃ r > 0, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i => uprightBand r (α.loop i))
      (fun j => uprightBand r (α.arc j)) ∧
    T.1 = (bandSystemSet (fun i => uprightBand r (α.loop i)) fun j => uprightBand r (α.arc j),
      bandEnds (fun j => uprightBand r (α.arc j)) fun j b => α.state (j, b))

/-- The ends over one boundary edge have a positive distance in height. -/
theorem exists_pos_lt_heights (α : Tangle F) : ∃ r > (0 : ℝ), ∀ p q : α.End, p ≠ q →
    SameBoundaryEdge (α.endPoint p).proj.1 (α.endPoint q).proj.1 →
      r + r < |(α.endPoint p).height - (α.endPoint q).height| := by
  have h (p q : α.End) : ∀ᶠ r in 𝓝[>] (0 : ℝ), p ≠ q →
      SameBoundaryEdge (α.endPoint p).proj.1 (α.endPoint q).proj.1 →
        r + r < |(α.endPoint p).height - (α.endPoint q).height| := by
    by_cases hp : p ≠ q ∧ SameBoundaryEdge (α.endPoint p).proj.1 (α.endPoint q).proj.1
    · have h0 := abs_pos.2 (sub_ne_zero.2 (α.isTangleBand.heights_ne p q hp.1 hp.2))
      have hc : Tendsto (fun r : ℝ => r + r) (𝓝[>] 0) (𝓝 (0 + 0)) :=
        ((continuous_id.add continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [add_zero] at hc
      exact (hc.eventually_lt_const h0).mono fun r hr _ _ => hr
    · exact Eventually.of_forall fun r h1 h2 => (hp ⟨h1, h2⟩).elim
  obtain ⟨r, hr, h'⟩ := ((eventually_all.2 fun p => eventually_all.2 fun q => h p q).and
    self_mem_nhdsWithin).exists
  exact ⟨r, h', hr⟩

/-- The projection of a closed component with vertical framing is immersed. -/
theorem mfderiv_loop_ne_zero {α : Tangle F} (hα : α.IsVertical) (i : Fin α.numLoops) (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun u => (α.loop i u).proj.1) t ≠ 0 := by
  obtain ⟨c, hc, hv⟩ := hα.loop i t
  have h := α.isTangleBand.loops.independent i t
  have hs := α.isTangleBand.loops.smooth i
  have e := curveVelocity_prodMk_fst (t := t)
    ((contMDiff_shadow.comp hs).mdifferentiable (by simp) t)
    ((contMDiff_height.comp hs).mdifferentiable (by simp) t)
  change LinearIndependent ℝ ![_, (α.loop i t).vector] at h
  rw [hv] at h
  intro h0
  refine fst_ne_zero_of_linearIndependent hc.ne' h (e.trans ?_)
  exact congrArg (fun f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => f 1) h0

/-- The projection of an arc with vertical framing is immersed. -/
theorem mfderivWithin_arc_ne_zero {α : Tangle F} (hα : α.IsVertical) (i : Fin α.numArcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun u => (α.arc i u).proj.1) (Icc 0 1) t ≠ 0 := by
  obtain ⟨c, hc, hv⟩ := hα.arc i t ht
  have h := α.isTangleBand.independent i t ht
  have hs := α.isTangleBand.smooth i
  have e := arcVelocity_prodMk_fst ht
    ((contMDiff_shadow.comp_contMDiffOn hs).mdifferentiableOn (by simp) t ht)
    ((contMDiff_height.comp_contMDiffOn hs).mdifferentiableOn (by simp) t ht)
  rw [hv] at h
  intro h0
  refine fst_ne_zero_of_linearIndependent hc.ne' h (e.trans ?_)
  exact congrArg (fun f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => f 1) h0

/-- Vertical bands over an embedded diagram have the properties of a tangle, if they are so narrow
that they do not meet at the same height over one boundary edge. -/
theorem isTangleParam_uprightBand {α : Tangle F} (h : α.IsEmbeddedDiagram) {r : ℝ} (hr : 0 < r)
    (hends : ∀ p q : α.End, p ≠ q → SameBoundaryEdge (α.endPoint p).proj.1 (α.endPoint q).proj.1 →
      r + r < |(α.endPoint p).height - (α.endPoint q).height|) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i => uprightBand r (α.loop i))
      (fun j => uprightBand r (α.arc j)) := by
  obtain ⟨vl, va, ill, ila, iaa⟩ := h
  have hv : α.IsVertical := ⟨vl, va⟩
  have hloops : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) fun i => uprightBand r (α.loop i) :=
    isBandFamily_verticalBand (fun _ => hr)
      (fun i => contMDiff_shadow.comp (α.isTangleBand.loops.smooth i))
      (fun i => (contMDiff_height.comp (α.isTangleBand.loops.smooth i)).contDiff)
      (fun i t => congrArg (fun p : FramedPoint F => p.proj.1) (α.isTangleBand.loops.periodic i t))
      (fun i t => congrArg FramedPoint.height (α.isTangleBand.loops.periodic i t))
      (mfderiv_loop_ne_zero hv) (fun i j t t' e => Or.inl (ill i j t t' e))
      α.isTangleBand.loop_interior
  have hend {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) : ∃ b, endTime b = t := by
    rcases ht with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  refine isTangleParam_verticalArcs hloops ?_
    (fun j => contMDiff_shadow.comp_contMDiffOn (α.isTangleBand.smooth j))
    (fun j t ht => mfderivWithin_arc_ne_zero hv j ht)
    (fun j => (contMDiff_height.comp_contMDiffOn (α.isTangleBand.smooth j)).contDiffOn)
    (fun _ => hr) (fun j j' t ht t' ht' e => Or.inl (iaa j j' t ht t' ht' e)) (fun j t ht => ?_)
    (fun j => ⟨α.isTangleBand.end_boundary j false, α.isTangleBand.end_boundary j true⟩)
    fun j j' t ht t' ht' e => ?_
  · rw [Set.disjoint_left]
    rintro _ ⟨i, t, s, hs, rfl⟩ hx
    obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 hx
    exact ila i j t p.1 hp.1 (congrArg Prod.fst e).symm
  · constructor
    · intro hb
      obtain ⟨b, rfl⟩ := α.mem_endTimes_of_boundary j ht hb
      cases b
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [α.isTangleBand.end_boundary j false, α.isTangleBand.end_boundary j true]
  · obtain ⟨b, rfl⟩ := hend ht
    obtain ⟨b', rfl⟩ := hend ht'
    by_cases hjb : (j, b) = (j', b')
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hjb
      exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr (hends (j, b) (j', b') hjb ?_)
      exact e.ge (mem_connectedComponentIn (α.isTangleBand.end_boundary j' b'))

/-- Vertical bands over an embedded diagram are an official tangle over an embedded diagram. -/
theorem isEmbedded {α : Canon.Skein.StatedTangle F} (h : α.IsEmbeddedDiagram)
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (hT : IsVerticalBandsOf α T) :
    TangleDiagram.IsEmbedded T := by
  obtain ⟨vl, va, ill, ila, iaa⟩ := h
  have hv : α.IsVertical := ⟨vl, va⟩
  obtain ⟨r, hr, hparam, hT⟩ := hT
  have hno : ∀ κ κ', ∀ t ∈ coreDomain α.numLoops α.numArcs κ,
      ∀ t' ∈ coreDomain α.numLoops α.numArcs κ',
      coreShadow (fun i => uprightBand r (α.loop i)) (fun j => uprightBand r (α.arc j)) κ t =
        coreShadow (fun i => uprightBand r (α.loop i)) (fun j => uprightBand r (α.arc j)) κ' t' →
      (κ, t) = (κ', t') := by
    rintro (i | j) (i' | j') t ht t' ht' e
    · obtain ⟨rfl, k, rfl⟩ := ill i i' t t' e
      have hk : k = 0 := by
        have h1 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
        have h2 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
        have h3 : k < 1 := by exact_mod_cast h1
        have h4 : -1 < k := by exact_mod_cast h2
        omega
      simp [hk]
    · exact (ila i j' t t' ht' e).elim
    · exact (ila i' j t' t ht e.symm).elim
    · obtain ⟨rfl, rfl⟩ := iaa j j' t ht t' ht' e
      rfl
  have hpos : IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i => uprightBand r (α.loop i))
      (fun j => uprightBand r (α.arc j)) := by
    refine ⟨hparam, fun i t s _ => rfl, fun j p _ => rfl, ?_, ?_, ?_⟩
    · rintro (i | j) t ht h0
      · have e := mfderivWithin_eq_mfderiv
          (uniqueDiffOn_Icc zero_lt_one t (Ico_subset_Icc_self ht)).uniqueMDiffWithinAt
          ((contMDiff_shadow.comp (α.isTangleBand.loops.smooth i)).mdifferentiable (by simp) t)
        exact mfderiv_loop_ne_zero hv i t (e.symm.trans (ContinuousLinearMap.ext_ring h0))
      · exact mfderivWithin_arc_ne_zero hv j ht (ContinuousLinearMap.ext_ring h0)
    · exact finite_empty.subset fun z ⟨κ, κ', t, ht, t', ht', hne, hz, hz'⟩ =>
        hne (hno κ κ' t ht t' ht' (hz.trans hz'.symm))
    · exact fun κ κ' t ht t' ht' hne e => (hne (hno κ κ' t ht t' ht' e)).elim
  refine ⟨⟨_, _, _, _, fun j b => α.state (j, b), hpos, hT⟩, ?_⟩
  rw [hpos.doublePoints_eq (congrArg Prod.fst hT)]
  exact eq_empty_of_forall_notMem fun z ⟨κ, κ', t, ht, t', ht', hne, hz, hz'⟩ =>
    hne (hno κ κ' t ht t' ht' (hz.trans hz'.symm))

/-- A tangle with an embedded diagram is given by an official tangle over an embedded diagram. -/
theorem exists_isEmbedded {α : Canon.Skein.StatedTangle F} (h : α.IsEmbeddedDiagram) :
    ∃ T, IsVerticalBandsOf α T ∧ TangleDiagram.IsEmbedded T := by
  obtain ⟨r, hr, hends⟩ := exists_pos_lt_heights α.toTangle
  have hparam := isTangleParam_uprightBand h hr hends
  have hT : IsVerticalBandsOf α ⟨(bandSystemSet (fun i => uprightBand r (α.loop i))
      fun j => uprightBand r (α.arc j), bandEnds (fun j => uprightBand r (α.arc j))
        fun j b => α.state (j, b)), _, _, _, _, fun j b => α.state (j, b), hparam, rfl, rfl⟩ :=
    ⟨r, hr, hparam, rfl⟩
  exact ⟨_, hT, isEmbedded h hT⟩

/-- Two points of the curves with the same projection, whose vertical bands meet, are equal. -/
theorem proj_eq_of_abs_height_le {α : Tangle F} {r : ℝ} (hr : 0 < r)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i => uprightBand r (α.loop i))
      (fun j => uprightBand r (α.arc j))) {p q : α.Param}
    (e : (α.pointAt p).proj.1 = (α.pointAt q).proj.1)
    (hle : |(α.pointAt p).height - (α.pointAt q).height| ≤ r + r) :
    (α.pointAt p).proj = (α.pointAt q).proj := by
  obtain ⟨s, hs, hpq⟩ : ∃ s ∈ Icc (-1 : ℝ) 1,
      (α.pointAt p).height + r * s = (α.pointAt q).height + r * -s := by
    refine ⟨((α.pointAt q).height - (α.pointAt p).height) / (r + r), ?_, by field_simp; ring⟩
    rw [abs_le] at hle
    constructor
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
  have hs' : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hz : s = -s → (α.pointAt p).proj = (α.pointAt q).proj := fun h0 =>
    Prod.ext e (by rw [← h0] at hpq; exact add_right_cancel hpq)
  obtain ⟨hfam, -, -, hinj, -, hdisj⟩ := h.1
  rcases p with ⟨i, t⟩ | ⟨j, t⟩ <;> rcases q with ⟨i', t'⟩ | ⟨j', t'⟩
  · exact hz (hfam.2.2.2.1 i i' t s t' (-s) (abs_le.2 hs) (abs_le.2 hs') (Prod.ext e hpq)).2.1
  · exact (Set.disjoint_left.1 hdisj ⟨i, t, s, abs_le.2 hs, rfl⟩
      (mem_iUnion.2 ⟨j', (t', -s), ⟨t'.2, hs'⟩, Prod.ext e.symm hpq.symm⟩)).elim
  · exact (Set.disjoint_left.1 hdisj ⟨i', t', -s, abs_le.2 hs', rfl⟩
      (mem_iUnion.2 ⟨j, (t, s), ⟨t.2, hs⟩, Prod.ext e hpq⟩)).elim
  · exact hz (congrArg Prod.snd
      (hinj j j' (t, s) ⟨t.2, hs⟩ (t', -s) ⟨t'.2, hs'⟩ (Prod.ext e hpq)).2)

/-- The points of the vertical bands. -/
theorem mem_bandSystemSet_uprightBand {α : Tangle F} {r : ℝ} (hr : 0 < r) {x : F × ℝ} :
    x ∈ bandSystemSet (fun i => uprightBand r (α.loop i)) (fun j => uprightBand r (α.arc j)) ↔
      ∃ p : α.Param, (α.pointAt p).proj.1 = x.1 ∧ |x.2 - (α.pointAt p).height| ≤ r := by
  have h₁ {y s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : |y + r * s - y| ≤ r := by
    rw [add_sub_cancel_left, abs_le]
    constructor <;> nlinarith [hs.1, hs.2]
  have h₂ {y : ℝ} (hy : |x.2 - y| ≤ r) : (x.2 - y) / r ∈ Icc (-1 : ℝ) 1 := by
    rw [abs_le] at hy
    exact ⟨by rw [le_div_iff₀ hr]; linarith, by rw [div_le_iff₀ hr]; linarith⟩
  have h₃ {y : ℝ} : y + r * ((x.2 - y) / r) = x.2 := by
    field_simp
    ring
  constructor
  · rintro (⟨i, t, s, hs, rfl⟩ | hx)
    · exact ⟨.inl (i, t), rfl, h₁ (abs_le.1 hs)⟩
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
      exact ⟨.inr (j, ⟨z.1, hz.1⟩), rfl, h₁ hz.2⟩
  · rintro ⟨⟨i, t⟩ | ⟨j, t⟩, hx, hy⟩
    · exact Or.inl ⟨i, t, _, abs_le.2 (h₂ hy), Prod.ext hx h₃⟩
    · exact Or.inr (mem_iUnion.2 ⟨j, (t, _), ⟨t.2, h₂ hy⟩, Prod.ext hx h₃⟩)

/-- If the vertical bands over a tangle have no double points, neither has its projection. -/
theorem isEmbeddedDiagram {α : Canon.Skein.StatedTangle F} (hα : α.IsVertical)
    {T : StatedSurfaceTangle (𝓡∂ 2) F} (h : IsVerticalBandsOf α T) (hT : T.doublePoints = ∅) :
    α.IsEmbeddedDiagram := by
  obtain ⟨r, hr, hparam, hT'⟩ := h
  have key (p q : α.Param) (e : (α.pointAt p).proj.1 = (α.pointAt q).proj.1) :
      (α.pointAt p).proj = (α.pointAt q).proj := by
    wlog hlt : (α.pointAt p).height < (α.pointAt q).height generalizing p q
    · rcases (not_lt.1 hlt).eq_or_lt with h | h
      exacts [Prod.ext e h.symm, (this q p e.symm h).symm]
    have hsep {a b : α.Param} (ha : (α.pointAt a).proj.1 = (α.pointAt p).proj.1)
        (hb : (α.pointAt b).proj.1 = (α.pointAt p).proj.1)
        (hab : (α.pointAt a).height < (α.pointAt b).height) :
        (α.pointAt a).height + 2 * r < (α.pointAt b).height := by
      by_contra hn
      refine hab.ne (congrArg Prod.snd (proj_eq_of_abs_height_le hr hparam (ha.trans hb.symm) ?_))
      rw [abs_le]
      constructor <;> linarith
    have hcov {y : ℝ} (hy₁ : (α.pointAt p).height < y) (hy₂ : y < (α.pointAt q).height) :
        ∃ a : α.Param, (α.pointAt a).proj.1 = (α.pointAt p).proj.1 ∧
          |y - (α.pointAt a).height| ≤ r := by
      have hx (x : F × ℝ) : x ∈ T.1.1 ↔
          ∃ a : α.Param, (α.pointAt a).proj.1 = x.1 ∧ |x.2 - (α.pointAt a).height| ≤ r := by
        rw [hT']
        exact mem_bandSystemSet_uprightBand hr
      by_contra hn
      refine eq_empty_iff_forall_notMem.1 hT (α.pointAt p).proj.1
        ⟨_, y, _, hy₁, hy₂, (hx _).2 ⟨p, rfl, ?_⟩, fun h => hn ((hx _).1 h),
          (hx _).2 ⟨q, e.symm, ?_⟩⟩ <;> simp [hr.le]
    have hpq := hsep rfl e.symm hlt
    obtain ⟨a, ha, ha'⟩ := hcov (y := (α.pointAt p).height + 2 * r) (by linarith) hpq
    rw [abs_le] at ha'
    have hpa := hsep rfl ha (by linarith)
    obtain ⟨b, hb, hb'⟩ := hcov
      (y := ((α.pointAt p).height + (α.pointAt a).height) / 2) (by linarith) (by linarith)
    rw [abs_le] at hb'
    have hpb := hsep rfl hb (by linarith)
    have hba := hsep hb ha (by linarith)
    linarith
  refine ⟨hα.loop, hα.arc, fun i j s t e => ?_, fun i j s t ht e => ?_,
    fun i j s hs t ht e => ?_⟩
  · exact α.isTangleBand.loops.injective i j s t (key (.inl (i, s)) (.inl (j, t)) e)
  · exact α.isTangleBand.disjoint i j s t ht (key (.inl (i, s)) (.inr (j, ⟨t, ht⟩)) e)
  · exact α.isTangleBand.injective i j s hs t ht
      (key (.inr (i, ⟨s, hs⟩)) (.inr (j, ⟨t, ht⟩)) e)

/-- **Embedded diagrams.**  A tangle of framed curves has an embedded diagram exactly when its
framing points vertically upwards and the vertical bands over its curves form an official tangle
over an embedded diagram. -/
theorem isEmbeddedDiagram_iff (α : Canon.Skein.StatedTangle F) :
    α.IsEmbeddedDiagram ↔
      α.IsVertical ∧ ∃ T, IsVerticalBandsOf α T ∧ TangleDiagram.IsEmbedded T :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, exists_isEmbedded h⟩, fun ⟨h, _, hT, he⟩ => isEmbeddedDiagram h hT he.2⟩

end Published2.Links.StatedTangle
