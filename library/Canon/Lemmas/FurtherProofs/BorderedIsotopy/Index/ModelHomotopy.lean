/-
The index of the linearisation of a twisted model does not depend on the family.
-/
import Canon.Lemmas.BorderedFloer.Strips.Linear.TransferContinuity
import Canon.Lemmas.FloerAnalysis.CR.MovingRange
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ModelOperator

/-!
# The index along a family shrunk to the centre

Along the multiples `t η` of a small decaying family the coefficients of the linearisation of a
model depend continuously on `t`, uniformly on the strips, and so do the frames of values.  Hence
the index of the linearisation at a family is the index at the centre.

## Main results

* `BorderedFloer.Isotopy.CurveModel.index_operator_eq_centre`: the index at a family.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- A continuous function on the strip times a compact set that does not depend on the time
beyond `R` is uniformly continuous in the second variable, uniformly on the strip. -/
private theorem exists_uniform_of_static {Z F : Type*} [PseudoMetricSpace Z]
    [NormedAddCommGroup F] {K : Set Z} (hK : IsCompact K) {R : ℝ} {f : ℝ × ℝ → Z → F}
    (hf : ContinuousOn (fun q : (ℝ × ℝ) × Z => f q.1 q.2) (strip ×ˢ K))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, ∀ z ∈ K, f (s, t) z = f (s, R) z)
    (hneg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, ∀ z ∈ K, f (s, t) z = f (s, -R) z) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ strip, ∀ z ∈ K, ∀ z' ∈ K, dist z z' < δ →
      ‖f x z - f x z'‖ ≤ ε := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (((isCompact_Icc.prod isCompact_Icc).prod hK).uniformContinuousOn_of_continuous
      (hf.mono fun q hq => ⟨⟨hq.1.1, trivial⟩, hq.2⟩ : ContinuousOn _ (S ×ˢ K))) ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨s, t⟩ hx z hz z' hz' hd
  have hR : R ∈ Icc (-|R|) |R| ∧ -R ∈ Icc (-|R|) |R| :=
    ⟨abs_le.1 le_rfl, abs_le.1 (abs_neg R).le⟩
  obtain ⟨t', ht', he⟩ : ∃ t' ∈ Icc (-|R|) |R|, ∀ w ∈ K, f (s, t) w = f (s, t') w := by
    rcases le_or_gt R t with ht | ht
    · exact ⟨R, hR.1, hpos s hx.1 t ht⟩
    rcases le_or_gt t (-R) with ht' | ht'
    · exact ⟨-R, hR.2, hneg s hx.1 t ht'⟩
    · exact ⟨t, ⟨by linarith [le_abs_self R], by linarith [le_abs_self R]⟩, fun _ _ => rfl⟩
  rw [he z hz, he z' hz', ← dist_eq_norm]
  exact (hu ((s, t'), z) ⟨⟨hx.1, ht'⟩, hz⟩ ((s, t'), z') ⟨⟨hx.1, ht'⟩, hz'⟩
    (by rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg])).le

/-- At a fixed parameter the linearised coefficients of a static equation depend uniformly
continuously on the value and its derivative in `t`. -/
private theorem exists_uniform_linearisation {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {U : Set Q} {ρ R : ℝ} {a : TR.LeadCoeff 1 Q} {b : TR.ZeroCoeff 1 Q}
    (h : TR.IsSmoothStripCoeff U ρ R a b) {c : Q} (hc : c ∈ U) {r : ℝ} (hr : r < ρ) (B : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ strip, ∀ q ∈ closedBall (0 : Fin 1 → ℂ) r ×ˢ closedBall (0 : Fin 1 → ℂ) B,
      ∀ q' ∈ closedBall (0 : Fin 1 → ℂ) r ×ˢ closedBall (0 : Fin 1 → ℂ) B, dist q q' < δ →
        ‖a x (c, q.1) - a x (c, q'.1)‖ ≤ ε ∧
        ‖((ContinuousLinearMap.apply ℝ (Fin 1 → ℂ) q.2).comp (fderiv ℝ (a x) (c, q.1)) +
              fderiv ℝ (b x) (c, q.1)).comp (ContinuousLinearMap.inr ℝ Q (Fin 1 → ℂ)) -
            ((ContinuousLinearMap.apply ℝ (Fin 1 → ℂ) q'.2).comp (fderiv ℝ (a x) (c, q'.1)) +
              fderiv ℝ (b x) (c, q'.1)).comp (ContinuousLinearMap.inr ℝ Q (Fin 1 → ℂ))‖ ≤ ε := by
  set O : Set (Q × (Fin 1 → ℂ)) := U ×ˢ ball 0 ρ
  set K : Set ((Fin 1 → ℂ) × (Fin 1 → ℂ)) := closedBall 0 r ×ˢ closedBall 0 B
  have hOo : IsOpen O := h.isOpen.prod isOpen_ball
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨hDa, -⟩ := TR.continuousOn_fibreDeriv TR.uniqueDiffOn_strip hOo h.contDiffOn_lead
  obtain ⟨hDb, -⟩ := TR.continuousOn_fibreDeriv TR.uniqueDiffOn_strip hOo h.contDiffOn_zero
  have hsel : Continuous fun w : (ℝ × ℝ) × ((Fin 1 → ℂ) × (Fin 1 → ℂ)) => (w.1, (c, w.2.1)) :=
    continuous_fst.prodMk (continuous_const.prodMk (continuous_fst.comp continuous_snd))
  have hmaps : MapsTo (fun w : (ℝ × ℝ) × ((Fin 1 → ℂ) × (Fin 1 → ℂ)) => (w.1, (c, w.2.1)))
      (strip ×ˢ K) (strip ×ˢ O) := fun w hw =>
    ⟨hw.1, hc, closedBall_subset_ball hr hw.2.1⟩
  have hmem : ∀ q ∈ K, (c, q.1) ∈ O := fun q hq => ⟨hc, closedBall_subset_ball hr hq.1⟩
  have hst : ∀ (R' : ℝ) (s t : ℝ), (∀ q ∈ O, a (s, t) q = a (s, R') q ∧ b (s, t) q = b (s, R') q) →
      ∀ q ∈ K, fderiv ℝ (a (s, t)) (c, q.1) = fderiv ℝ (a (s, R')) (c, q.1) ∧
        fderiv ℝ (b (s, t)) (c, q.1) = fderiv ℝ (b (s, R')) (c, q.1) := fun R' s t he q hq =>
    ⟨Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem (hOo.mem_nhds (hmem q hq)) fun y hy => (he y hy).1),
      Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem (hOo.mem_nhds (hmem q hq)) fun y hy => (he y hy).2)⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_uniform_of_static hK (R := R)
    (f := fun x q => a x (c, q.1)) (h.contDiffOn_lead.continuousOn.comp hsel.continuousOn hmaps)
    (fun s hs t ht q hq => (h.static_pos s hs t ht _ (hmem q hq)).1)
    (fun s hs t ht q hq => (h.static_neg s hs t ht _ (hmem q hq)).1) hε
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_uniform_of_static hK (R := R)
    (f := fun x q => ((ContinuousLinearMap.apply ℝ (Fin 1 → ℂ) q.2).comp
      (fderiv ℝ (a x) (c, q.1)) + fderiv ℝ (b x) (c, q.1)).comp
        (ContinuousLinearMap.inr ℝ Q (Fin 1 → ℂ)))
    ((((((ContinuousLinearMap.apply ℝ (Fin 1 → ℂ)).continuous.comp
        (continuous_snd.comp continuous_snd)).continuousOn.clm_comp
      (hDa.comp hsel.continuousOn hmaps)).add (hDb.comp hsel.continuousOn hmaps)).clm_comp
        continuousOn_const))
    (fun s hs t ht q hq => by
      obtain ⟨e1, e2⟩ := hst R s t (h.static_pos s hs t ht) q hq
      simp only [e1, e2])
    (fun s hs t ht q hq => by
      obtain ⟨e1, e2⟩ := hst (-R) s t (h.static_neg s hs t ht) q hq
      simp only [e1, e2]) hε
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx q hq q' hq' hd =>
    ⟨h1 x hx q hq q' hq' (hd.trans_le (min_le_left _ _)),
      h2 x hx q hq q' hq' (hd.trans_le (min_le_right _ _))⟩⟩

/-- A multiple of a smooth decaying field is one. -/
private theorem isSmoothDecaying_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (h : IsSmoothDecaying f) (a : ℝ) : IsSmoothDecaying fun x => a • f x :=
  ⟨h.smooth.const_smul a, fun ε hε => (h.decay (ε / (|a| + 1)) (by positivity)).imp
    fun _ hT x hx hxT => by
      rw [fderivWithin_fun_const_smul (TR.uniqueDiffOn_strip x hx)
        (h.smooth.differentiableOn (by simp) x hx), norm_smul, norm_smul, Real.norm_eq_abs]
      have hb : |a| * (ε / (|a| + 1)) ≤ ε := by
        calc |a| * (ε / (|a| + 1)) ≤ (|a| + 1) * (ε / (|a| + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = ε := by field_simp
      exact ⟨(mul_le_mul_of_nonneg_left (hT x hx hxT).1 (abs_nonneg a)).trans hb,
        (mul_le_mul_of_nonneg_left (hT x hx hxT).2 (abs_nonneg a)).trans hb⟩⟩

/-- A smooth decaying field has bounded derivative on the strip. -/
private theorem exists_bound_of_isSmoothDecaying {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (h : IsSmoothDecaying f) :
    ∃ B, ∀ x ∈ strip, ‖fderivWithin ℝ f strip x‖ ≤ B := by
  obtain ⟨T, hT⟩ := h.decay 1 one_pos
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -|T|) (b := |T|))).exists_bound_of_continuousOn
      ((h.smooth.continuousOn_fderivWithin TR.uniqueDiffOn_strip (by simp)).mono
        fun x hx => ⟨hx.1, trivial⟩)
  refine ⟨max B 1, fun x hx => ?_⟩
  rcases le_or_gt T |x.2| with ht | ht
  · exact (hT x hx ht).2.trans (le_max_right _ _)
  · exact (hB x ⟨hx.1, abs_le.1 (ht.le.trans (le_abs_self _))⟩).trans (le_max_left _ _)

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  {η : Fin M.cover.size → TR.StripSections 1 p}

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The patched values of a multiple. -/
private theorem patch_smul (a : ℝ) (i : Fin M.cover.size) (q : X) :
    M.cover.patch (M.cover.frameChange M.centre) (a • η) i q =
      a • M.cover.patch (M.cover.frameChange M.centre) η i q := by
  simp only [SourceCover.patch, Pi.smul_apply, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The cut-off patched values of a multiple. -/
private theorem cutPatch_smul (a : ℝ) (i : Fin M.cover.size) (x : ℝ × ℝ) :
    M.cover.cutPatch (M.cover.frameChange M.centre) (a • η) i (M.cutoff i) x =
      a • M.cover.cutPatch (M.cover.frameChange M.centre) η i (M.cutoff i) x := by
  rw [SourceCover.cutPatch, SourceCover.cutPatch]
  by_cases hxt : toC x ∈ (M.cover.chart i).target
  · rw [chartField_of_mem _ _ hxt, chartField_of_mem _ _ hxt, M.patch_smul, smul_comm]
  · simp [chartField_of_notMem _ _ hxt]

/-- The readings of a multiple. -/
private theorem rep_reading_smul (a : ℝ) (j : Fin M.cover.size) :
    CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p (a • η) j) =
      a • CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η j) := by
  rw [map_smul, Pi.smul_apply, map_smul]

/-- The index at a family depends on the family alone, not on the proof that it gives a frame. -/
private theorem index_operator_congr {ξ ξ' : Fin M.cover.size → TR.StripSections 1 p}
    (he : ξ = ξ')
    (h : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure ξ)))
    (h' : M.cover.IsFrame
      (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure ξ'))) :
    ((M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv h) p
        (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv h) (M.operatorLead ξ)
        (M.operatorZero hv hbd ξ)).toLinearMap.index =
      ((M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv h') p
        (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv h') (M.operatorLead ξ')
        (M.operatorZero hv hbd ξ')).toLinearMap.index := by
  subst he
  rfl

/-- A multiple by a factor in `[0, 1]` stays in the glued domain. -/
private theorem smul_mem_gluedDomain
    (hz : (M.base, η) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain fun _ => M.radius)
    (a : Icc (0 : ℝ) 1) :
    (M.base, (a : ℝ) • η) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain fun _ => M.radius :=
  ⟨hz.1, fun j => ⟨hz.1, by
    obtain ⟨r, hr, hrb⟩ := (hz.2 j).2
    refine ⟨r, hr, fun x => ?_⟩
    rw [readAt_apply, M.rep_reading_smul hv hbd, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg a.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) a.2.2).trans (hrb x)⟩⟩

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hη : ∀ i, IsSmoothDecaying (CR.rep (η i)))
  (hz : (M.base, η) ∈
    gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain fun _ => M.radius)
  {c : ℝ} (hc0 : 0 ≤ c) (hc : c < M.radius)
  (hsmall : ∀ i, ∀ q ∈ (M.cover.chart i).source,
    ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ ≤ c)

include hη hz hc0 hc hsmall hp' in
/-- Along the multiples the coefficients depend continuously on the factor, uniformly. -/
private theorem eventually_operator_close (t : Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t' : Icc (0 : ℝ) 1 in 𝓝 t, ∀ j,
      (∀ x ∈ strip,
        ‖M.operatorLead ((t' : ℝ) • η) j x - M.operatorLead ((t : ℝ) • η) j x‖ ≤ ε ∧
          ‖M.operatorZero hv hbd ((t' : ℝ) • η) j x -
            M.operatorZero hv hbd ((t : ℝ) • η) j x‖ ≤ ε) ∧
      ∀ x ∈ strip, ∀ w : Fin 1 → ℂ, ‖w‖ ≤ c →
        ‖M.lead j x (M.base, (t' : ℝ) • w) - M.lead j x (M.base, (t : ℝ) • w)‖ ≤ ε := by
  have hL := M.isFrame hbd hv
  refine eventually_all.2 fun j => ?_
  obtain ⟨r, hr, hrb⟩ := (hz.2 j).2
  obtain ⟨B, hB⟩ :=
    exists_bound_of_isSmoothDecaying (M.cover.isSmoothDecaying_reading hv hL hp' hη j)
  set b := max c r
  have hb0 : 0 ≤ b := hc0.trans (le_max_left _ _)
  obtain ⟨δ, hδ, hu⟩ := exists_uniform_linearisation (M.isSmoothStripCoeff j) M.isOpen_domain.2
    (max_lt hc hr : b < M.radius) (max B 0) hε
  set m := b + max B 0 + 1
  have hm : 0 < m := by linarith [le_max_right B 0]
  filter_upwards [Metric.ball_mem_nhds t (div_pos hδ hm)] with t' ht'
  have habs : |(t' : ℝ) - t| < δ / m := ht'
  have hle : ∀ a : Icc (0 : ℝ) 1, |(a : ℝ)| ≤ 1 := fun a =>
    abs_le.2 ⟨by linarith [a.2.1], a.2.2⟩
  have hmem : ∀ (a : Icc (0 : ℝ) 1) (w z : Fin 1 → ℂ), ‖w‖ ≤ b → ‖z‖ ≤ max B 0 →
      ((a : ℝ) • w, (a : ℝ) • z) ∈ closedBall (0 : Fin 1 → ℂ) b ×ˢ
        closedBall (0 : Fin 1 → ℂ) (max B 0) := fun a w z hw hz =>
    ⟨mem_closedBall_zero_iff.2 (by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hle a)).trans hw),
    mem_closedBall_zero_iff.2 (by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hle a)).trans hz)⟩
  have hdist : ∀ w z : Fin 1 → ℂ, ‖w‖ ≤ b → ‖z‖ ≤ max B 0 →
      dist ((t' : ℝ) • w, (t' : ℝ) • z) ((t : ℝ) • w, (t : ℝ) • z) < δ := fun w z hw hz => by
    rw [dist_eq_norm, Prod.mk_sub_mk, ← sub_smul, ← sub_smul, ← Prod.smul_mk, norm_smul,
      Real.norm_eq_abs]
    calc |(t' : ℝ) - t| * ‖(w, z)‖ ≤ |(t' : ℝ) - t| * m :=
          mul_le_mul_of_nonneg_left (max_le (by linarith [le_max_right B 0]) (by linarith))
            (abs_nonneg _)
      _ < δ / m * m := mul_lt_mul_of_pos_right habs hm
      _ = δ := div_mul_cancel₀ _ hm.ne'
  have hlead : ∀ x ∈ strip, ∀ w : Fin 1 → ℂ, ‖w‖ ≤ c →
      ‖M.lead j x (M.base, (t' : ℝ) • w) - M.lead j x (M.base, (t : ℝ) • w)‖ ≤ ε :=
    fun x hx w hw => by
    have hw' : ‖w‖ ≤ b := hw.trans (le_max_left _ _)
    have hz0 : ‖(0 : Fin 1 → ℂ)‖ ≤ max B 0 := by simp
    exact (hu x hx _ (hmem t' w 0 hw' hz0) _ (hmem t w 0 hw' hz0) (hdist w 0 hw' hz0)).1
  refine ⟨fun x hx => ⟨?_, ?_⟩, hlead⟩
  · rw [operatorLead, operatorLead, M.cutPatch_smul, M.cutPatch_smul]
    refine hlead x hx _ ((M.norm_cutPatch_le η j x).trans ?_)
    by_cases hxt : toC x ∈ (M.cover.chart j).target
    · rw [chartField_of_mem _ _ hxt]
      exact hsmall j _ ((M.cover.chart j).map_target' hxt)
    · rw [chartField_of_notMem _ _ hxt, norm_zero]
      exact hc0
  · set R := combine (M.cover.reading hv hL) p η j
    have hd := (M.cover.isSmoothDecaying_reading hv hL hp' hη j).smooth.differentiableOn
      (by simp) x hx
    have hζ : ∀ a : ℝ, fderivWithin ℝ
        (CR.rep (combine (M.cover.reading hv hL) p (a • η) j)) strip x (0, 1) =
          a • fderivWithin ℝ (CR.rep R) strip x (0, 1) := fun a => by
      rw [M.rep_reading_smul hv hbd, fderivWithin_const_smul (TR.uniqueDiffOn_strip x hx) hd]
      rfl
    have hr' : ∀ a : ℝ, CR.rep (readAt (M.cover.reading hv hL) j (M.base, a • η)).2 x =
        a • CR.rep R x := fun a => by
      rw [readAt_apply, M.rep_reading_smul hv hbd]
      rfl
    have hw : ‖CR.rep R x‖ ≤ b := (hrb x).trans (le_max_right _ _)
    have hzz : ‖fderivWithin ℝ (CR.rep R) strip x (0, 1)‖ ≤ max B 0 := by
      refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans (le_max_left _ _)
      simpa using hB x hx
    simp only [operatorZero, TR.linZero, hζ, hr']
    rw [show (readAt (M.cover.reading hv hL) j (M.base, (t' : ℝ) • η)).1 = M.base from rfl,
      show (readAt (M.cover.reading hv hL) j (M.base, (t : ℝ) • η)).1 = M.base from rfl]
    exact (hu x hx _ (hmem t' _ _ hw hzz) _ (hmem t _ _ hw hzz) (hdist _ _ hw hzz)).2

include hη hz hc0 hc hsmall hp' in
/-- Along the multiples the matrices of the values vary continuously. -/
private theorem continuous_glueValue
    (hL' : ∀ t : Icc (0 : ℝ) 1, M.cover.IsFrame
      (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure ((t : ℝ) • η)))) :
    Continuous fun t => combineValue (M.cover.system hv (hL' t)).glue p := by
  have hL := M.isFrame hbd hv
  set σ := (M.cover.system hv hL).glue
  refine continuous_combineValue hp' σ (fun t k i => ?_) (fun t k i x hx h0 => ?_) fun t ε hε => ?_
  · exact (M.cover.transfer_map hv (hL' t) M.cover.isWeight_psi M.cover.isWeight_plateau k i).trans
      (M.cover.transfer_map hv hL M.cover.isWeight_psi M.cover.isWeight_plateau k i).symm
  · refine ContinuousLinearMap.ext fun w => ?_
    show (M.cover.transfer hv (hL' t)
      M.cover.isWeight_psi M.cover.isWeight_plateau k i).mult x w = _
    rw [M.cover.transfer_mult hv (hL' t) M.cover.isWeight_psi M.cover.isWeight_plateau k i hx]
    have h0' : chartField (M.cover.chart k) (M.cover.field (M.cover.frameChange M.centre)
        (fun i => ⇑(M.cover.psi i)) (fun i => ⇑(M.cover.plateau i)) k i) x = 0 :=
      (M.cover.transfer_mult hv hL M.cover.isWeight_psi M.cover.isWeight_plateau k i hx).symm.trans
        h0
    by_cases hxt : toC x ∈ (M.cover.chart k).target
    · rw [chartField_of_mem _ _ hxt] at h0' ⊢
      simp only [SourceCover.field, smul_apply,
        SourceCover.valueFrame_apply hL ((M.cover.chart k).map_target' hxt)]
      exact DFunLike.congr_fun h0' _
    · rw [chartField_of_notMem _ _ hxt]
  · set G := fun a : Fin M.cover.size × Fin M.cover.size => max (σ a.1 a.2).bound 0
    obtain ⟨B, hB, hB0⟩ : ∃ B, (∀ a, G a ≤ B) ∧ 0 ≤ B :=
      ⟨∑ a, G a, fun a => Finset.single_le_sum (f := G) (fun b _ => le_max_right _ _)
        (Finset.mem_univ a),
        Finset.sum_nonneg fun b _ => le_max_right _ _⟩
    filter_upwards [M.eventually_operator_close hv hbd hp' hη hz hc0 hc hsmall t
      (div_pos hε (show (0 : ℝ) < B * B + 1 by positivity))] with t' ht' k i x hx
    show ‖(M.cover.transfer hv (hL' t') M.cover.isWeight_psi M.cover.isWeight_plateau k i).mult x -
      (M.cover.transfer hv (hL' t) M.cover.isWeight_psi M.cover.isWeight_plateau k i).mult x‖ ≤ ε
    rw [M.cover.transfer_mult hv (hL' t') M.cover.isWeight_psi M.cover.isWeight_plateau k i hx,
      M.cover.transfer_mult hv (hL' t) M.cover.isWeight_psi M.cover.isWeight_plateau k i hx]
    by_cases hxt : toC x ∈ (M.cover.chart k).target
    swap
    · simp [chartField_of_notMem _ _ hxt, hε.le]
    rw [chartField_of_mem _ _ hxt, chartField_of_mem _ _ hxt]
    set q := (M.cover.chart k).invFun (toC x)
    have hqk : q ∈ (M.cover.chart k).source := (M.cover.chart k).map_target' hxt
    rcases eq_or_ne k i with rfl | hki
    · simp [SourceCover.field, SourceCover.valueFrame, hε.le]
    rcases eq_or_ne (M.cover.psi k q * M.cover.plateau i q) 0 with h0 | h0
    · refine le_of_eq_of_le ?_ hε.le
      rw [norm_eq_zero, sub_eq_zero]
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [SourceCover.field, h0, smul_apply, zero_smul]
    have hp1 : M.cover.plateau i q ≠ 0 := right_ne_zero_of_mul h0
    have hqi := M.cover.mem_source hqk (M.cover.plateau_subset i (subset_tsupport _ hp1))
    have hqE := M.cover.notMem_east hki (M.cover.mem_nbhd hqk) (M.cover.mem_nbhd hqi)
    set y := Complex.equivRealProdCLM ((M.cover.chart i).toFun q)
    have hK : ∀ a : Icc (0 : ℝ) 1, M.valueStructure ((a : ℝ) • η) i q =
        M.lead i y (M.base, (a : ℝ) • M.cover.patch (M.cover.frameChange M.centre) η i q) :=
      fun a => by
      rw [← M.patch_smul, M.lead_eq_valueStructure hv hqi hqE
        (M.cutoff_one i q hqi (subset_tsupport _ hp1))]
      rw [M.patch_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg a.2.1]
      exact ((mul_le_of_le_one_left (norm_nonneg _) a.2.2).trans (hsmall i q hqi)).trans_lt hc
    set d := M.cover.changeDeriv k i q
    set F := (σ k i).mult x
    have hF : ∀ z, F z = (M.cover.psi k q * M.cover.plateau i q) •
        M.cover.frameChange M.centre k i q z := fun z => by
      show (M.cover.transfer hv hL M.cover.isWeight_psi M.cover.isWeight_plateau k i).mult x z = _
      rw [M.cover.transfer_mult hv hL M.cover.isWeight_psi M.cover.isWeight_plateau k i hx,
        chartField_of_mem _ _ hxt]
      rfl
    have heq : M.cover.field (M.cover.valueFrame (M.cover.frameChange M.centre)
          (M.valueStructure ((t' : ℝ) • η))) (fun i => ⇑(M.cover.psi i))
          (fun i => ⇑(M.cover.plateau i)) k i q -
        M.cover.field (M.cover.valueFrame (M.cover.frameChange M.centre)
          (M.valueStructure ((t : ℝ) • η))) (fun i => ⇑(M.cover.psi i))
          (fun i => ⇑(M.cover.plateau i)) k i q = F.comp ((-d.im) •
            (M.lead i y (M.base, (t' : ℝ) • M.cover.patch (M.cover.frameChange M.centre) η i q) -
              M.lead i y (M.base,
                (t : ℝ) • M.cover.patch (M.cover.frameChange M.centre) η i q))) := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [SourceCover.field, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        SourceCover.valueFrame_apply hL hqk, hF, hK, map_sub, map_smul, smul_sub]
      module
    rw [heq]
    have hx' : (σ k i).mult x ≠ 0 := fun h => by
      have h1 := congrArg (fun T : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => T
        (M.cover.frameChange M.centre i k q fun _ => 1)) h
      simp only [show (σ k i).mult x = F from rfl, hF, zero_apply] at h1
      rw [← ContinuousLinearMap.comp_apply, M.cover.frame_comp hL hqk hqi hqk, hL.self k q hqk,
        smul_eq_zero] at h1
      exact h1.elim h0 fun h2 => one_ne_zero (congrFun h2 0)
    obtain ⟨hb1, -, hb3, -⟩ := (σ k i).bounded x ⟨subset_tsupport _ hx', hx⟩
    have hbB : (σ k i).bound ≤ B := (le_max_left _ _).trans (hB (k, i))
    have hd : |d.im| ≤ B := by
      refine (Complex.abs_im_le_norm _).trans (le_trans (le_of_eq ?_) (hb3.le.trans hbB))
      show ‖deriv (M.cover.chartChange k i) ((M.cover.chart k).toFun q)‖ = ‖deriv _ (toC x)‖
      rw [show (σ k i).map = _ from
        M.cover.transfer_map hv hL M.cover.isWeight_psi M.cover.isWeight_plateau k i,
        (M.cover.chart k).right_inv' hxt]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (hb1.trans hbB) ?_ (norm_nonneg _) hB0).trans
      (show B * (B * (ε / (B * B + 1))) ≤ ε from ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_mul hd ((ht' i).2 y (M.coord_mem hqi).1 _ (hsmall i q hqi))
        (norm_nonneg _) hB0
    · calc B * (B * (ε / (B * B + 1))) ≤ (B * B + 1) * (ε / (B * B + 1)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε := by field_simp

include hη hz hc0 hc hsmall hp hp' in
/-- Along the multiples the index is constant. -/
private theorem index_operator_smul_eq
    (hL' : ∀ t : Icc (0 : ℝ) 1, M.cover.IsFrame
      (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure ((t : ℝ) • η))))
    (hF : ∀ t : Icc (0 : ℝ) 1, IsFredholm ((M.cover.system hv (M.isFrame hbd hv)).operator
      (M.cover.system hv (hL' t)) p (M.cover.reading hv (M.isFrame hbd hv))
      (M.cover.cutoff hv (hL' t)) (M.operatorLead ((t : ℝ) • η))
      (M.operatorZero hv hbd ((t : ℝ) • η))))
    (hm : ∀ (t : Icc (0 : ℝ) 1) j, IsCoeff (M.operatorLead ((t : ℝ) • η) j)
      (M.operatorZero hv hbd ((t : ℝ) • η) j))
    (t₀ t : Icc (0 : ℝ) 1) :
    ((M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv (hL' t)) p
        (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv (hL' t))
        (M.operatorLead ((t : ℝ) • η)) (M.operatorZero hv hbd ((t : ℝ) • η))).toLinearMap.index =
      ((M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv (hL' t₀)) p
        (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv (hL' t₀))
        (M.operatorLead ((t₀ : ℝ) • η))
        (M.operatorZero hv hbd ((t₀ : ℝ) • η))).toLinearMap.index := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have := completeSpace_stripBoundarySpace (V := Fin 1 → ℂ) hp hp' (fun _ => CR.realSubspace 1)
    fun _ => CR.realSubspace 1
  have hL := M.isFrame hbd hv
  have := (M.cover.system hv hL).completeSpace_sections (p := p) hp hp'
  have hQ := M.continuous_glueValue hv hbd hp' hη hz hc0 hc hsmall hL'
  -- the cut-offs do not depend on the frame
  have hν : ∀ (t : Icc (0 : ℝ) 1) j, (M.cover.cutoff hv (hL' t) j).pullValue p =
      (M.cover.cutoff hv hL j).pullValue p := fun t j => ContinuousLinearMap.ext fun f => Lp.ext (by
    filter_upwards [(M.cover.cutoff hv (hL' t) j).coeFn_pullValue hp' f,
      (M.cover.cutoff hv hL j).coeFn_pullValue hp' f, CR.ae_mem_strip] with x h1 h2 hx
    rw [h1, h2]
    show (M.cover.transfer hv (hL' t) M.cover.isWeight_psi M.cover.isWeight_plateau j j).mult x
        (f (holoMap (M.cover.transfer hv (hL' t) M.cover.isWeight_psi M.cover.isWeight_plateau
          j j).map x)) =
      (M.cover.transfer hv hL M.cover.isWeight_psi M.cover.isWeight_plateau j j).mult x
        (f (holoMap (M.cover.transfer hv hL M.cover.isWeight_psi M.cover.isWeight_plateau
          j j).map x))
    rw [M.cover.transfer_mult hv (hL' t) M.cover.isWeight_psi M.cover.isWeight_plateau j j hx,
      M.cover.transfer_mult hv hL M.cover.isWeight_psi M.cover.isWeight_plateau j j hx,
      M.cover.transfer_map hv (hL' t) M.cover.isWeight_psi M.cover.isWeight_plateau,
      M.cover.transfer_map hv hL M.cover.isWeight_psi M.cover.isWeight_plateau]
    by_cases hxt : toC x ∈ (M.cover.chart j).target
    · simp only [chartField_of_mem _ _ hxt, SourceCover.field,
        (hL' t).self j _ ((M.cover.chart j).map_target' hxt),
        hL.self j _ ((M.cover.chart j).map_target' hxt)]
    · simp [chartField_of_notMem _ _ hxt])
  have hcont := continuous_piMap_chartOperator (p := p) (fun j => M.cover.cutoff hv hL j)
    (J := fun t : Icc (0 : ℝ) 1 => M.operatorLead ((t : ℝ) • η))
    (A := fun t : Icc (0 : ℝ) 1 => M.operatorZero hv hbd ((t : ℝ) • η)) hm fun t ε hε =>
      (M.eventually_operator_close hv hbd hp' hη hz hc0 hc hsmall t hε).mono fun t' h j => (h j).1
  refine index_eq_of_movingRange (fun t => (M.cover.system hv (hL' t)).isIdempotentElem_combineValue
    hp') hQ ?_ hF t₀ t
  refine (hQ.clm_comp (hcont.clm_comp (continuous_const (y := combine (M.cover.reading hv hL) p ∘L
    ((M.cover.system hv hL).sections p).subtypeL)))).congr fun t => ?_
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply]
  exact (congrArg _ (funext fun j => DFunLike.congr_fun (hν t j) _)).symm

/-- **The index at a family is the index at the centre**, for values so small that the changes of
frame keep their points. -/
theorem index_operator_eq_centre (hp : 2 < p) (hp' : p ≠ ⊤) {δ : ℝ}
    (hδ : M.IsChangeRadius δ)
    {η : Fin M.cover.size → TR.StripSections 1 p} (hη : ∀ i, IsSmoothDecaying (CR.rep (η i)))
    {c₀ : ℝ} (hc₀ : c₀ < δ)
    (hsmall₀ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ ≤ c₀)
    (hz : (M.base, η) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain fun _ => M.radius)
    (hL' : M.cover.IsFrame
      (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure η)))
    (hL₀ : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre)
      (M.valueStructure (0 : Fin M.cover.size → TR.StripSections 1 p)))) :
    ((M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv hL') p
        (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv hL') (M.operatorLead η)
        (M.operatorZero hv hbd η)).toLinearMap.index =
      ((M.cover.system hv (M.isFrame hbd hv)).operator (M.cover.system hv hL₀) p
        (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.cutoff hv hL₀)
        (M.operatorLead (0 : Fin M.cover.size → TR.StripSections 1 p))
        (M.operatorZero hv hbd
          (0 : Fin M.cover.size → TR.StripSections 1 p))).toLinearMap.index := by
  set c := max c₀ 0
  have hc : c < δ := max_lt hc₀ hδ.pos
  have hsmall := fun i q hq => (hsmall₀ i q hq).trans (le_max_left c₀ 0)
  have hdecay : ∀ (a : ℝ) i, IsSmoothDecaying (CR.rep ((a • η) i)) := fun a i => by
    rw [Pi.smul_apply, map_smul]
    exact isSmoothDecaying_const_smul (hη i) a
  have hsm : ∀ a : Icc (0 : ℝ) 1, ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) ((a : ℝ) • η) i q‖ < δ := fun a i q hq => by
    rw [M.patch_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg a.2.1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) a.2.2).trans (hsmall i q hq)).trans_lt hc
  have hzt := M.smul_mem_gluedDomain hv hbd hz
  choose hLt hFt using fun a : Icc (0 : ℝ) 1 =>
    M.exists_isFredholm_operator hv hbd hp hp' hδ (hdecay a) (hsm a) (hzt a)
  have key := M.index_operator_smul_eq hv hbd hp hp' hη hz (le_max_right c₀ 0)
    (hc.trans_le hδ.le_radius)
    hsmall hLt hFt (fun a j => (M.isModelCoeff_operator hv hbd (hdecay a) hp hp'
      (fun i q hq => (hsm a i q hq).trans_le hδ.le_radius) (hzt a) j).isCoeff)
    ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
  exact (((M.index_operator_congr hv hbd (one_smul ℝ η).symm hL'
      (hLt ⟨1, right_mem_Icc.2 zero_le_one⟩)).trans key).trans
    (M.index_operator_congr hv hbd (zero_smul ℝ η) (hLt ⟨0, left_mem_Icc.2 zero_le_one⟩) hL₀))

end CurveModel

end BorderedFloer.Isotopy
