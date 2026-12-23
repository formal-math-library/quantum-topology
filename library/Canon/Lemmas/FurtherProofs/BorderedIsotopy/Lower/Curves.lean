/-
The curves of a static twist are the curves of the diagram with the moved circles.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedAvoids
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Moving
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Lower.Basic

/-!
# The curves of the lower diagram

Let the twist be what it is far down.  A pair of maps obeys the fixed boundary conditions and is
twisted holomorphic exactly when the moving map is a curve of the lower diagram, and every curve of
the lower diagram is the moving map of a pair.

## Main definitions

* `BorderedFloer.Isotopy.TwistedDiagram.IsLowerMap`: the moving map of a pair, for the static twist.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.IsLowerMap.isCurve_iff`: moving maps are the curves of the
  lower diagram.
* `BorderedFloer.Isotopy.TwistedDiagram.isLowerMap_moving`,
  `BorderedFloer.Isotopy.TwistedDiagram.exists_isLowerMap`: moving maps and pairs exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer DiscBranchedCover

noncomputable section

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The chord at a puncture only depends on the map near it. -/
theorem AnalyticBorderedDiagram.HasChord.congr {H : AnalyticBorderedDiagram Z} {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {u u' : X → H.Surface} {q : X}
    {c : Fin (4 * k) × Fin (4 * k)} (hc : H.HasChord u q c) (h : u' =ᶠ[𝓝 q] u) :
    H.HasChord u' q c := by
  obtain ⟨hlt, U, hU, θ, hθ, hch, hends⟩ := hc
  refine ⟨hlt, U ∩ {r | u' r = u r}, inter_mem hU h, θ, hθ.mono fun r hr => ⟨hr.1.1, hr.2⟩,
    fun r hr => ?_, fun U' hU' a ha => ?_⟩
  · rw [show u' r = u r from hr.1.2]
    exact hch r ⟨hr.1.1, hr.2⟩
  · obtain ⟨r, hr, hra⟩ := hends _ (inter_mem hU' h) a ha
    exact ⟨r, ⟨⟨⟨hr.1.1.1.1, hr.1.1.2, hr.1.1.1.2⟩, hr.1.2⟩, hr.2⟩, hra⟩

namespace Isotopy

namespace Twist

variable {H : AnalyticBorderedDiagram Z} (T : Twist H)

/-- The static twist only depends on the abscissa. -/
theorem bot_apply_eq {z w : ℂ} (h : z.re = w.re) : T.bot z = T.bot w := by
  simp only [bot, slice, h]

/-- A point off the support is only reached by itself. -/
theorem apply_eq_iff {z : ℂ} {a b : H.Surface} (hb : b ∉ T.support) : T z a = b ↔ a = b :=
  ⟨fun h => T.injective z (h.trans (T.toFun_of_notMem z b hb).symm),
    fun h => h ▸ T.toFun_of_notMem z b hb⟩

end Twist

namespace TwistedDiagram

variable {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X] {Pm Pp E : Set X}
  {u U : X → H.Surface} {v : X → ℂ}

variable (H) in
/-- The map `U` is the static twist over `v` applied to `u`, and `u` near the punctures at `∓∞`. -/
structure IsLowerMap (Pm Pp : Set X) (u : X → H.Surface) (v : X → ℂ) (U : X → H.Surface) :
    Prop where
  /-- Off the punctures it is the twisted map. -/
  eq_apply : ∀ q ∉ Pm ∪ Pp, U q = H.twist.bot (v q) (u q)
  /-- Near them it is the given one. -/
  eventually_eq : ∀ q ∈ Pm ∪ Pp, U =ᶠ[𝓝 q] u

namespace IsLowerMap

variable (h : H.IsLowerMap Pm Pp u v U)

include h

/-- At the punctures the two maps agree. -/
theorem eq_of_mem {q : X} (hq : q ∈ Pm ∪ Pp) : U q = u q := (h.eventually_eq q hq).self_of_nhds

/-- Over the right edge they agree. -/
theorem eq_right {q : X} (hq : q ∉ Pm ∪ Pp) (h1 : (v q).re = 1) : U q = u q := by
  rw [h.eq_apply q hq]
  exact H.twist.bot.toFun_right _ (by rw [h1]; norm_num) _

/-- Over the left edge the twist far down is applied. -/
theorem mem_image_left_iff {q : X} (hq : q ∉ Pm ∪ Pp) (h0 : (v q).re = 0) {S : Set H.Surface} :
    U q ∈ H.twist.bot 0 '' S ↔ u q ∈ S := by
  rw [h.eq_apply q hq, H.twist.bot_apply_eq (z := v q) (w := 0) (by simpa using h0)]
  exact (H.twist.bot.injective 0).mem_set_image

/-- The two maps take a value off the support at the same points. -/
theorem eq_iff {q : X} {a : H.Surface} (ha : a ∉ H.twist.support) : U q = a ↔ u q = a := by
  by_cases hq : q ∈ Pm ∪ Pp
  · rw [h.eq_of_mem hq]
  · rw [h.eq_apply q hq]
    exact H.twist.bot.apply_eq_iff ha

/-- Where one of them leaves the support they agree. -/
theorem eventually_eq_of_notMem {q : X} (hu : ContinuousAt u q) (hq : u q ∉ H.twist.support) :
    U =ᶠ[𝓝 q] u := by
  filter_upwards [hu (H.twist.isClosed_support.isOpen_compl.mem_nhds hq)] with r hr
  exact (h.eq_iff hr).2 rfl

/-- Conversely. -/
theorem eventually_eq_of_notMem' {q : X} (hU : ContinuousAt U q) (hq : U q ∉ H.twist.support) :
    U =ᶠ[𝓝 q] u := by
  filter_upwards [hU (H.twist.isClosed_support.isOpen_compl.mem_nhds hq)] with r hr
  exact ((h.eq_iff hr).1 rfl).symm

/-- They are both continuous or both not. -/
theorem continuous_iff [T1Space X] (hv : ContinuousOn v (Pm ∪ Pp)ᶜ) (hP : (Pm ∪ Pp).Finite) :
    Continuous U ↔ Continuous u := by
  refine (continuous_iff_continuousAt.trans ?_).trans continuous_iff_continuousAt.symm
  refine forall_congr' fun q => ?_
  by_cases hq : q ∈ Pm ∪ Pp
  · exact continuousAt_congr (h.eventually_eq q hq)
  have hPo := hP.isClosed.isOpen_compl.mem_nhds hq
  have hvq := hv.continuousAt hPo
  have hU : U =ᶠ[𝓝 q] fun r => H.twist.bot (v r) (u r) := by
    filter_upwards [hPo] with r hr using h.eq_apply r hr
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have h1 := (H.twist.bot.contMDiff_inv.continuous.continuousAt (x := (v q, U q))).comp
      (f := fun r => (v r, U r)) (hvq.prodMk hc)
    refine h1.congr ?_
    filter_upwards [hPo] with r hr
    exact (congrArg (H.twist.bot.inv (v r)) (h.eq_apply r hr)).trans (H.twist.bot.inv_toFun _ _)
  · exact ((H.twist.bot.contMDiff_toFun.continuous.continuousAt (x := (v q, u q))).comp
      (f := fun r => (v r, u r)) (hvq.prodMk hc)).congr hU.symm

variable [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {V : Set H.Surface}

/-- **Moving maps are the curves of the lower diagram.** -/
theorem isCurve_iff (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {x' y' : H.lower.Generator} (hx : x'.1 = x.1) (hy : y'.1 = y.1) :
    H.bot.IsCurve J x y ρs Pm Pp E u v ↔
      H.lower.IsEmbeddedCurve J x' y' ρs Pm Pp E U v := by
  have hp : H.puncture ∉ H.twist.support := disjoint_right.1 H.twist.disjoint_support
    H.endChart_spec.1
  have hpunct : (∀ q, U q = H.puncture ↔ q ∈ E) ↔ ∀ q, u q = H.puncture ↔ q ∈ E :=
    forall_congr' fun q => iff_congr (h.eq_iff hp) .rfl
  have hbd : (∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ U q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ U q ∈ H.lower.betaSet)) ↔
      ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
        ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet) := by
    refine forall₂_congr fun q hq => ?_
    have hq' : q ∉ Pm ∪ Pp := fun h' => hq.2 (.inl h')
    refine or_congr (and_congr_right fun h1 => ?_) (and_congr_right fun h0 => ?_)
    · rw [h.eq_right hq' h1]
    · rw [betaSet_lower]
      exact h.mem_image_left_iff hq' h0
  have hasy : ((InjOn U Pm ∧ U '' Pm = x'.1) ∧ InjOn U Pp ∧ U '' Pp = y'.1) ↔
      (InjOn u Pm ∧ u '' Pm = x.1) ∧ InjOn u Pp ∧ u '' Pp = y.1 := by
    have himg : ∀ P ⊆ Pm ∪ Pp, EqOn U u P := fun P hP q hq => h.eq_of_mem (hP hq)
    have h1 := himg Pm subset_union_left
    have h2 := himg Pp subset_union_right
    rw [hx, hy, h1.injOn_iff, h2.injOn_iff, h1.image_eq, h2.image_eq]
  have hmono : ∀ t : ℝ, ((∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ v q = t * Complex.I ∧
        U q ∈ range (H.lower.beta j)) ∧
      (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ v q = 1 + t * Complex.I ∧ U q ∈ range (H.alpha i)) ∧
      ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧
        U q ∈ range (H.arc i)}.Subsingleton) ↔
      (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ v q = t * Complex.I ∧ u q ∈ range (H.beta j)) ∧
      (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.alpha i)) ∧
      ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧
        u q ∈ range (H.arc i)}.Subsingleton := fun t => by
    refine and_congr (forall_congr' fun j => existsUnique_congr fun q =>
      and_congr_right fun hq => and_congr_right fun hv => ?_) (and_congr
        (forall_congr' fun i => existsUnique_congr fun q =>
          and_congr_right fun hq => and_congr_right fun hv => ?_)
        (forall_congr' fun i => ?_))
    · exact (Eq.to_iff (congrArg (U q ∈ ·) (H.range_beta_lower j))).trans
        (h.mem_image_left_iff hq (by simp [hv]))
    · rw [h.eq_right hq (by simp [hv])]
    · refine Eq.to_iff (congrArg Set.Subsingleton (Set.ext fun q => and_congr_right fun hq =>
        and_congr_right fun hv => ?_))
      rw [h.eq_right (fun h' => hq (.inl h')) (by simp [hv])]
  have hemb : InjOn (fun q => (U q, v q)) (Pm ∪ Pp ∪ E)ᶜ ↔
      InjOn (fun q => (u q, v q)) (Pm ∪ Pp ∪ E)ᶜ := by
    refine forall₂_congr fun q hq => forall₂_congr fun r hr => imp_congr ?_ .rfl
    simp only [Prod.mk.injEq]
    refine and_congr_left fun hv => ?_
    rw [h.eq_apply q fun h' => hq (.inl h'), h.eq_apply r fun h' => hr (.inl h'), hv]
    exact (H.twist.bot.injective _).eq_iff
  have hchord : Continuous U ∨ Continuous u → (∀ q ∈ E, u q = H.puncture) → ∀ q ∈ E,
      U =ᶠ[𝓝 q] u := fun hc hE q hq => by
    have h1 : u q ∉ H.twist.support := hE q hq ▸ hp
    rcases hc with hc | hc
    · exact h.eventually_eq_of_notMem' hc.continuousAt ((h.eq_iff h1).2 rfl ▸ h1)
    · exact h.eventually_eq_of_notMem hc.continuousAt h1
  have hhol : BorderedRiemannSurface X → Pm ∪ Pp ⊆ (𝓡∂ 2).boundary X →
      ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
      let s := {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target}
      let W := v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
      let P := fun F : ℂ → H.Surface =>
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F s ∧ DifferentiableOn ℂ W s ∧ ∀ z ∈ s,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z Complex.I =
              J (W z).re (F z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z (1 : ℂ)) ∧
            ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z (1 : ℂ) : ℂ) ≠ 0 ∨ deriv W z ≠ 0)
      P (U ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) ↔
        P fun z => H.twist.bot ((v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z)
          ((u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z) := by
    intro _ hPb e he s W P
    have hs : ∀ z ∈ s, param e z ∉ (𝓡∂ 2).boundary X := fun z hz hb => hz.1.ne' (by
      have hz' : z ∈ half e := ⟨hz.1.le, hz.2⟩
      rw [← coord_param e hz']
      exact (coord_im_eq_zero_iff he (param_mem_source e hz')).2 hb)
    have ho : IsOpen s :=
      (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)
    have key : ∀ {F G : ℂ → H.Surface}, EqOn F G s → P F → P G := fun {F G} hFG hF => by
      refine ⟨hF.1.congr hFG.symm, hF.2.1, fun z hz => ?_⟩
      have h1 := hF.2.2 z hz
      rw [(hFG.eventuallyEq_of_mem (ho.mem_nhds hz)).mfderiv_eq, hFG hz] at h1
      exact h1
    have heq : EqOn (U ∘ e.symm ∘ EuclideanHalfSpace.ofComplex)
        (fun z => H.twist.bot ((v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z)
          ((u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex) z)) s := fun z hz =>
      h.eq_apply _ fun hP => hs z hz (hPb hP)
    exact ⟨key heq, key heq.symm⟩
  constructor
  · intro hc
    have := hc.source.1
    have := hc.source.2
    have hUc : Continuous U := (h.continuous_iff hc.continuous.2
      (hc.punctures.1.subset subset_union_left)).2 hc.continuous.1
    have hPb : Pm ∪ Pp ⊆ (𝓡∂ 2).boundary X := subset_union_left.trans hc.punctures.2.1
    have hbd' := hbd.2 hc.boundary
    have hE := hpunct.2 hc.eq_puncture_iff
    have hd := (isSimpleCurve_of_isCurve hc).toIsCurveData
    have hin := hd.isInsideCurve hJ
    have hUeq : H.bot.moving Pm Pp u v = U := funext fun q => by
      by_cases hq : q ∈ Pm ∪ Pp
      · exact (moving_of_mem (H := H.bot) hq).trans (h.eq_of_mem hq).symm
      · exact (moving_of_notMem (H := H.bot) hq).trans (h.eq_apply q hq).symm
    rw [hUeq] at hin
    have hbd'' : ∀ q ∈ (𝓡∂ 2).boundary X, U q ∈ H.lower.alphaSet ∪ H.lower.betaSet := by
      intro q hq
      by_cases hqE : q ∈ Pm ∪ Pp ∪ E
      · rcases hqE with (hqm | hqp) | hqE
        · have h1 := x'.2.1 ((hasy.2 hc.asymptotic).1.2 ▸ mem_image_of_mem U hqm)
          exact .inr h1.2
        · have h1 := y'.2.1 ((hasy.2 hc.asymptotic).2.2 ▸ mem_image_of_mem U hqp)
          exact .inr h1.2
        · exact .inl (.inl (.inl ((hE q).2 hqE)))
      · exact (hbd' q ⟨hq, hqE⟩).imp And.right And.right
    have hne : ∀ q, U q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ) := fun q hq => by
      have hray : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ H.baseRay := ⟨1 / 2, by norm_num, rfl⟩
      exact hc.avoids q ((h.eq_iff (disjoint_right.1 H.twist.disjoint_support
        (DomainFiniteness.baseRay_subset H.toAnalyticBorderedDiagram hray).1)).1 hq ▸ hray)
    exact
      { source := hc.source
        punctures := hc.punctures
        continuous := ⟨hUc, hc.continuous.2⟩
        holomorphic := fun e he => (hhol hc.source.2 hPb e he).2 (hc.holomorphic e he)
        strip := hc.strip
        boundary := hbd'
        eq_puncture_iff := hE
        tendsto := hc.tendsto
        asymptotic := hasy.2 hc.asymptotic
        branchedCover := hc.branchedCover
        monotone := fun t => (hmono t).2 (hc.monotone t)
        avoids := Strips.notMem_baseRegion_of_open (H := H.lower) hUc (fun p hp =>
          Strips.range_mem_nhds_of_notMem (H := H.lower) hUc (fun e he => hin.curve e he) hbd''
            (fun r => (hd.isStripMap.meets r).imp fun p hp =>
              ⟨hp.1, hd.isStripMap.subset_boundary (.inl hp.2)⟩) hp) hne
        embedded := hemb.2 hc.embedded
        nonempty_chords := hc.nonempty_chords
        chords := by
          obtain ⟨t, lab, ht, hl, hlab⟩ := hc.chords
          exact ⟨t, lab, ht, hl, fun q => ⟨(hlab q).1, AnalyticBorderedDiagram.HasChord.congr
            (H := H.lower) (u := u) (hlab q).2
              (hchord (.inr hc.continuous.1) (fun r hr => (hc.eq_puncture_iff r).2 hr) q q.2)⟩⟩ }
  · intro hc
    have := hc.source.1
    have := hc.source.2
    have huc : Continuous u := (h.continuous_iff hc.continuous.2
      (hc.punctures.1.subset subset_union_left)).1 hc.continuous.1
    have hPb : Pm ∪ Pp ⊆ (𝓡∂ 2).boundary X := subset_union_left.trans hc.punctures.2.1
    have hE := hpunct.1 hc.eq_puncture_iff
    have hfix : ∀ q, U q ∈ x'.1 ∪ y'.1 → ∀ᶠ a in 𝓝 (u q), a ∉ H.twist.support := by
      intro q hq
      have h1 : U q ∉ H.twist.support := hq.elim
        (fun h' => disjoint_left.1 (isGenerator_lower_iff.1 x'.2).2 h')
        fun h' => disjoint_left.1 (isGenerator_lower_iff.1 y'.2).2 h'
      rw [← (h.eq_iff h1).1 rfl] at h1
      exact H.twist.isClosed_support.isOpen_compl.mem_nhds h1
    refine
      { source := hc.source
        punctures := hc.punctures
        continuous := ⟨huc, hc.continuous.2⟩
        holomorphic := fun e he => (hhol hc.source.2 hPb e he).1 (hc.holomorphic e he)
        strip := hc.strip
        boundary := hbd.1 hc.boundary
        eq_puncture_iff := hE
        tendsto := hc.tendsto
        asymptotic := hasy.1 hc.asymptotic
        fixed := ⟨fun q hq => ?_, fun q hq => ?_⟩
        branchedCover := hc.branchedCover
        monotone := fun t => (hmono t).1 (hc.monotone t)
        avoids := fun q hq => ?_
        embedded := hemb.1 hc.embedded
        nonempty_chords := hc.nonempty_chords
        chords := ?_ }
    · filter_upwards [hfix q (.inl (hc.asymptotic.1.2 ▸ mem_image_of_mem U hq))] with a ha z
      exact H.bot.twist.bot.toFun_of_notMem z a ha
    · filter_upwards [hfix q (.inr (hc.asymptotic.2.2 ▸ mem_image_of_mem U hq))] with a ha z
      exact H.bot.twist.top.toFun_of_notMem z a ha
    · have h1 := DomainFiniteness.baseRay_subset H.toAnalyticBorderedDiagram hq
      have h2 : U q = u q := (h.eq_iff (disjoint_right.1 H.twist.disjoint_support h1.1)).2 rfl
      refine hc.avoids q (h2 ▸ mem_biUnion hq (mem_connectedComponentIn ?_))
      rintro (h3 | h3)
      · exact h1.2 h3
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h3
        exact disjoint_left.1 (H.lower.circle_spec.1 j).2 hj h1.1
    · obtain ⟨t, lab, ht, hl, hlab⟩ := hc.chords
      have hch : ∀ q : E, H.toAnalyticBorderedDiagram.HasChord u q (lab q).2 := fun q =>
        AnalyticBorderedDiagram.HasChord.congr (u := U) (hlab q).2
          (hchord (.inr huc) (fun r hr => (hE r).2 hr) q q.2).symm
      exact ⟨t, lab, ht, hl, fun q => ⟨(hlab q).1, hch q⟩⟩

end IsLowerMap

variable [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- The moving map of a twisted curve. -/
theorem isLowerMap_moving {x y : H.Generator} (h : H.bot.IsCurve J x y ρs Pm Pp E u v) :
    H.IsLowerMap Pm Pp u v (H.bot.moving Pm Pp u v) where
  eq_apply _ hq := moving_of_notMem (H := H.bot) hq
  eventually_eq _ hq := (isSimpleCurve_of_isCurve h).moving_eventually_eq hq

open scoped Classical in
/-- A curve of the lower diagram is the moving map of a pair. -/
theorem exists_isLowerMap {x y : H.lower.Generator}
    (h : H.lower.IsEmbeddedCurve J x y ρs Pm Pp E U v) :
    ∃ u, H.IsLowerMap Pm Pp u v U := by
  refine ⟨fun q => if q ∈ Pm ∪ Pp then U q else H.twist.bot.inv (v q) (U q), ⟨fun q hq => ?_,
    fun q hq => ?_⟩⟩
  · rw [if_neg hq]
    exact (H.twist.bot.toFun_inv _ _).symm
  · have h1 : U q ∉ H.twist.support := by
      rcases hq with hq | hq
      · exact disjoint_left.1 (isGenerator_lower_iff.1 x.2).2
          (h.asymptotic.1.2 ▸ mem_image_of_mem U hq)
      · exact disjoint_left.1 (isGenerator_lower_iff.1 y.2).2
          (h.asymptotic.2.2 ▸ mem_image_of_mem U hq)
    filter_upwards [h.continuous.1.continuousAt (H.twist.isClosed_support.isOpen_compl.mem_nhds h1)]
      with r hr
    split_ifs
    · rfl
    · exact (H.twist.bot.symm.toFun_of_notMem _ _ hr).symm

end TwistedDiagram

end Isotopy

end BorderedFloer
