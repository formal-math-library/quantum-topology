/-
The standard cobordism of an excision over other metrics of its two ends.
-/
import Canon.Lemmas.FurtherProofs.Excision.MatchedFields
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.MixedMetric

/-!
# Other metrics of the two ends

Over metrics and fields that fit, a standard cobordism has a metric and an almost complex structure.
Both ends may have any other metrics that are flat near the tori, too: the metric of the cobordism
changes to them between the times `-3 / 4` and `-1` and between the times `3 / 4` and `1`.  Only the
lengths of the fields change then, not their directions.

## Main result

* `FarTopology.Excision.TorusExcision.StandardCobordism.exists_frame_of_isFlatNear`
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis GaugeAnalysis.ProductField
open GaugeAnalysis.ExcisionDataExample (exists_torusCoord)
open GaugeAnalysis.WebProductCylinder (joinTime_spaceProj joinTime_time spaceProj_joinTime
  posDef_blockOne)

noncomputable section

namespace FarTopology.Excision

/-- The share of the second metric at a time. -/
def share (t : ℝ) : unitInterval :=
  ⟨Real.smoothTransition (4 * t - 3), Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩

theorem share_of_le {t : ℝ} (h : t ≤ 3 / 4) : share t = 0 :=
  Subtype.ext (Real.smoothTransition.zero_of_nonpos (by linarith))

theorem share_of_ge {t : ℝ} (h : 1 ≤ t) : share t = 1 :=
  Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith))

theorem contDiff_share : ContDiff ℝ ∞ fun t => (share t : ℝ) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- Two charts that meet still meet if they are changed away from the point. -/
theorem FramedChart.Meets.congr {n : ℕ} {W : Type} {c c' d d' : FramedChart n W}
    {x y : Coord n} (h : c.Meets d x y)
    (hc : ∀ᶠ r in 𝓝 x, c'.chart r = c.chart r ∧ c'.gram r = c.gram r ∧ c'.field r = c.field r)
    (hd : ∀ᶠ r in 𝓝 y, d'.chart r = d.chart r ∧ d'.gram r = d.gram r ∧ d'.field r = d.field r) :
    c'.Meets d' x y := by
  obtain ⟨ψ, rfl, hψ⟩ := h
  refine ⟨ψ, rfl, ?_⟩
  filter_upwards [hψ, hc, hψ.self_of_nhds.contDiffAt.continuousAt.eventually hd] with r h1 h2 h3
  exact ⟨⟨h1.contDiffAt, h3.1.trans (h1.chart_eq.trans h2.1.symm),
    by rw [h3.2.2, h2.2.2, h1.field_eq]⟩, by rw [h3.2.1, h2.2.1, h1.gram_eq]⟩

section Flat

variable {X : TwistedLink} {q : PositiveAtlas X.orientation X.link} {g g' : BifoldMetric q.atlas}
  {ξ : OrbifoldField g} {ξ' : OrbifoldField g'} {F : Finset (Circle × Circle)}
  {c : Fin 2 → TorusLine → X.Y}

/-- Metrics that are flat near the tori agree there. -/
theorem IsFlatNear.gram_eq (hc : IsCollarPair X F c) (h : IsFlatNear c ξ) (h' : IsFlatNear c ξ')
    {i : q.atlas.Index} {x : Coord 3} (hx : x ∈ q.atlas.domain i) {k : Fin 2} {r : Coord 3}
    (hr : |r 2| ≤ 1) (e : q.atlas.chart i x = c k (torusCoord r)) : g'.gram i x = g.gram i x := by
  have hC := (((isLocalDiffeomorph_torusCoord r).comp _ _ (hc.isLocalDiffeomorph k _))
    |>.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hs (G : BifoldMetric q.atlas) (a b : Fin 3) : G.gram i x a b = G.gram i x b a :=
    (G.posDef_gram i x hx).isHermitian.apply b a
  have h1 (v : Coord 3) : ∑ μ, ∑ ν, g'.gram i x μ ν * v μ * v ν =
      ∑ μ, ∑ ν, g.gram i x μ ν * v μ * v ν := by
    obtain ⟨w, hw⟩ := hC (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (q.atlas.chart i) x v)
    exact ((h' i x hx k r hr e).1 v w hw.symm).trans ((h i x hx k r hr e).1 v w hw.symm).symm
  have h2 (a b c : ℝ) := h1 (WithLp.toLp 2 ![a, b, c])
  simp only [Fin.sum_univ_three] at h2
  have h3 := h2 1 0 0
  have h4 := h2 0 1 0
  have h5 := h2 0 0 1
  have h6 := h2 1 1 0
  have h7 := h2 1 0 1
  have h8 := h2 0 1 1
  simp [hs g 1 0, hs g 2 0, hs g 2 1, hs g' 1 0, hs g' 2 0, hs g' 2 1] at h3 h4 h5 h6 h7 h8
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [hs g 1 0, hs g 2 0, hs g 2 1, hs g' 1 0, hs g' 2 0, hs g' 2 1] <;> linarith

/-- Before the change and near the tori the charts have the first metric. -/
theorem IsFlatNear.eventually_changingChart (hc : IsCollarPair X F c) (h : IsFlatNear c ξ)
    (h' : IsFlatNear c ξ') {W : Type} (E : ℝ × X.Y → W) {σ : ℝ → unitInterval} {j : q.atlas.Index}
    {w : Coord 4} (hw : spaceProj w ∈ q.atlas.domain j)
    (h0 : (∀ᶠ t in 𝓝 (w 0), σ t = 0) ∨ ∃ k, ∃ r : TorusLine, |r.2| < 1 ∧
      q.atlas.chart j (spaceProj w) = c k r) :
    ∀ᶠ r in 𝓝 w,
      (changingChart ξ g' σ j E).chart r = ((SpaceChart.ofField ξ j).timed E).chart r ∧
      (changingChart ξ g' σ j E).gram r = ((SpaceChart.ofField ξ j).timed E).gram r ∧
      (changingChart ξ g' σ j E).field r = ((SpaceChart.ofField ξ j).timed E).field r := by
  have hd : ∀ᶠ r in 𝓝 w, spaceProj r ∈ q.atlas.domain j :=
    spaceProj.continuous.continuousAt.eventually ((q.atlas.isOpen_domain j).mem_nhds hw)
  have key : ∀ᶠ r in 𝓝 w, (mixedMetric g g' (σ (r 0))).gram j (spaceProj r) =
      g.gram j (spaceProj r) := by
    rcases h0 with h0 | ⟨k, r, hr, e⟩
    · have h1 : Tendsto (fun r : Coord 4 => r 0) (𝓝 w) (𝓝 (w 0)) :=
        (PiLp.continuous_apply 2 _ 0).continuousAt
      filter_upwards [h1.eventually h0] with r hr
      simp [mixedMetric, hr]
    · have h1 : IsOpen (c k '' {q : TorusLine | |q.2| < 1}) :=
        (hc.1 k).1.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
      have h3 : ContinuousAt (q.atlas.chart j) (spaceProj w) :=
        (q.atlas.continuousOn_chart j).continuousAt ((q.atlas.isOpen_domain j).mem_nhds hw)
      filter_upwards [hd, spaceProj.continuous.continuousAt.eventually
        (h3.eventually (h1.mem_nhds ⟨r, hr, e.symm⟩))] with y hy ⟨r', hr', e'⟩
      obtain ⟨s, hs, rfl⟩ := exists_torusCoord r'
      show (1 - (σ (y 0) : ℝ)) • g.gram j (spaceProj y) + (σ (y 0) : ℝ) • g'.gram j (spaceProj y) =
        g.gram j (spaceProj y)
      rw [h.gram_eq hc h' hy (r := s) (hs ▸ hr'.le) e'.symm, ← add_smul, sub_add_cancel, one_smul]
  filter_upwards [hd, key] with r hr h1
  refine ⟨rfl, congrArg blockOne h1, ?_⟩
  show ExcisionCylinderDatum.structureOf _ _ = ExcisionCylinderDatum.structureOf _ _
  rw [h1, OrbifoldField.forMetric_toFun_eq ξ hr h1]
  rfl

end Flat

variable {X X' : TwistedLink} {D : TorusExcision X X'} (S : D.StandardCobordism)
  {p : PositiveAtlas X.orientation X.link} {p' : PositiveAtlas X'.orientation X'.link}
  {g g₁ : BifoldMetric p.atlas} {g' g₂ : BifoldMetric p'.atlas} (ξ : OrbifoldField g)
  (ξ' : OrbifoldField g')

variable (g₁ g₂) in
/-- The charts of the standard cobordism, with changing metrics on those of the two ends. -/
def otherChart : (p.atlas.Index ⊕ p'.atlas.Index) ⊕ Unit → FramedChart 4 S.W
  | .inl (.inl i) => changingChart ξ g₁ (fun t => share (-t)) i S.left
  | .inl (.inr j) => changingChart ξ' g₂ share j S.right
  | .inr u => modelChart S ξ ξ' (.inr u)

variable (p p' D) in
/-- The domains of the charts: those of the early end stop before the metric of the late end
changes. -/
def otherDomain : (p.atlas.Index ⊕ p'.atlas.Index) ⊕ Unit → Set (Coord 4)
  | .inl (.inl i) => {z ∈ modelDomain D p p' (.inl (.inl i)) | z 0 < 3 / 4}
  | .inl (.inr j) => modelDomain D p p' (.inl (.inr j))
  | .inr u => modelDomain D p p' (.inr u)

theorem otherDomain_subset (a) : otherDomain D p p' a ⊆ modelDomain D p p' a := by
  rcases a with (i | i) | ⟨⟩
  exacts [fun _ h => h.1, subset_rfl, subset_rfl]

variable {S ξ ξ'} {ξ₁ : OrbifoldField g₁} {ξ₂ : OrbifoldField g₂}

theorem meets_early_late (hm : D.IsMatched ξ ξ') (h₁ : IsFlatNear D.collar ξ₁)
    (h₂ : IsFlatNear D.collar' ξ₂) {i : p.atlas.Index} {j : p'.atlas.Index} {z w : Coord 4}
    (hz : z ∈ otherDomain D p p' (.inl (.inl i))) (hw : w ∈ otherDomain D p p' (.inl (.inr j)))
    (h : (otherChart S g₁ g₂ ξ ξ' (.inl (.inl i))).chart z =
      (otherChart S g₁ g₂ ξ ξ' (.inl (.inr j))).chart w) :
    (otherChart S g₁ g₂ ξ ξ' (.inl (.inl i))).Meets
      (otherChart S g₁ g₂ ξ ξ' (.inl (.inr j))) z w := by
  have h0 := (eq_of_left_eq_right S (left_mem hz.1.2) (show 0 < w 0 by linarith [hw.2]) h).1
  refine (meets_modelChart (a := .inl (.inl i)) (b := .inl (.inr j)) hm hz.1 hw h).congr
    (hm.isFlatNear.eventually_changingChart D.isCollarPair h₁ S.left (σ := fun t => share (-t))
      hz.1.1 (.inl ?_))
    (hm.isFlatNear'.eventually_changingChart D.isCollarPair' h₂ S.right (σ := share) hw.1 (.inl ?_))
  · filter_upwards [Ioi_mem_nhds (show 0 < z 0 by linarith [hw.2])] with t ht
    exact share_of_le (by linarith [show 0 < t from ht])
  · filter_upwards [Iio_mem_nhds (h0 ▸ hz.2)] with t ht
    exact share_of_le (le_of_lt ht)

theorem meets_neck_early (hm : D.IsMatched ξ ξ') (h₁ : IsFlatNear D.collar ξ₁)
    {j : p.atlas.Index} {z w : Coord 4}
    (hz : z ∈ otherDomain D p p' (.inr ())) (hw : w ∈ otherDomain D p p' (.inl (.inl j)))
    (h : (otherChart S g₁ g₂ ξ ξ' (.inr ())).chart z =
      (otherChart S g₁ g₂ ξ ξ' (.inl (.inl j))).chart w) :
    (otherChart S g₁ g₂ ξ ξ' (.inr ())).Meets (otherChart S g₁ g₂ ξ ξ' (.inl (.inl j))) z w := by
  have h0 : |(planePart z ^ 2).im| < 1 := by
    rw [im_sq_planePart]
    exact hz
  have h3 := hm.isFlatNear.eventually_changingChart D.isCollarPair h₁ S.left
    (σ := fun t => share (-t)) hw.1.1
    (.inr ⟨_, (_, (planePart z ^ 2).im), h0, (eq_of_neck_eq_left S (left_mem hw.1.2) h).2.2⟩)
  exact (meets_modelChart (a := .inr ()) (b := .inl (.inl j)) hm hz hw.1 h).congr
    (.of_forall fun _ => ⟨rfl, rfl, rfl⟩) h3

theorem meets_neck_late (hm : D.IsMatched ξ ξ') (h₂ : IsFlatNear D.collar' ξ₂)
    {j : p'.atlas.Index} {z w : Coord 4}
    (hz : z ∈ otherDomain D p p' (.inr ())) (hw : w ∈ otherDomain D p p' (.inl (.inr j)))
    (h : (otherChart S g₁ g₂ ξ ξ' (.inr ())).chart z =
      (otherChart S g₁ g₂ ξ ξ' (.inl (.inr j))).chart w) :
    (otherChart S g₁ g₂ ξ ξ' (.inr ())).Meets (otherChart S g₁ g₂ ξ ξ' (.inl (.inr j))) z w := by
  have h0 : |(planePart z ^ 2).im| < 1 := by
    rw [im_sq_planePart]
    exact hz
  have h3 := hm.isFlatNear'.eventually_changingChart D.isCollarPair' h₂ S.right (σ := share) hw.1
    (.inr ⟨_, (_, (planePart z ^ 2).im), h0,
      (eq_of_neck_eq_right S (show 0 < w 0 by linarith [hw.2]) h).2.2⟩)
  exact (meets_modelChart (a := .inr ()) (b := .inl (.inr j)) hm hz hw h).congr
    (.of_forall fun _ => ⟨rfl, rfl, rfl⟩) h3

/-- **Any two of the charts meet** over their common points. -/
theorem meets_otherChart (hm : D.IsMatched ξ ξ') (h₁ : IsFlatNear D.collar ξ₁)
    (h₂ : IsFlatNear D.collar' ξ₂) {a b : (p.atlas.Index ⊕ p'.atlas.Index) ⊕ Unit} {z w : Coord 4}
    (hz : z ∈ otherDomain D p p' a) (hw : w ∈ otherDomain D p p' b)
    (h : (otherChart S g₁ g₂ ξ ξ' a).chart z = (otherChart S g₁ g₂ ξ ξ' b).chart w) :
    (otherChart S g₁ g₂ ξ ξ' a).Meets (otherChart S g₁ g₂ ξ ξ' b) z w := by
  have hl : ∀ {i : p.atlas.Index} {w}, w ∈ otherDomain D p p' (.inl (.inl i)) →
      ∀ᶠ r in 𝓝 w, ((otherChart S g₁ g₂ ξ ξ' (.inl (.inl i))).gram r).PosDef := fun {i w} hw => by
    filter_upwards [((p.atlas.isOpen_domain i).preimage spaceProj.continuous).mem_nhds hw.1.1]
      with r hr
    exact posDef_blockOne ((mixedMetric g g₁ _).posDef_gram i _ hr)
  have hn : ∀ {w}, ∀ᶠ r in 𝓝 w, ((otherChart S g₁ g₂ ξ ξ' (.inr ())).gram r).PosDef :=
    Eventually.of_forall fun r =>
      (neckPiece S r le_rfl).posDef_gram r (Metric.mem_ball_self one_pos)
  rcases a with (i | i) | ⟨⟩ <;> rcases b with (j | j) | ⟨⟩
  · have he := Prod.mk_inj.1 ((isProductPart_left S).injOn (left_mem hz.1.2) (left_mem hw.1.2) h)
    exact meets_changingChart ξ g₁ (fun t => share (-t)) p.isOriented hz.1.1 hw.1.1 he.1 he.2
  · exact meets_early_late hm h₁ h₂ hz hw h
  · exact (meets_neck_early hm h₁ hw hz h.symm).symm hn
  · exact (meets_early_late hm h₁ h₂ hw hz h.symm).symm (hl hw)
  · have he := Prod.mk_inj.1 ((isProductPart_right S).injOn
      (show (0 : ℝ) < z 0 by linarith [hz.2]) (show (0 : ℝ) < w 0 by linarith [hw.2]) h)
    exact meets_changingChart ξ' g₂ share p'.isOriented hz.1 hw.1 he.1 he.2
  · exact (meets_neck_late hm h₂ hw hz h.symm).symm hn
  · exact meets_neck_early hm h₁ hz hw h
  · exact meets_neck_late hm h₂ hz hw h
  · exact meets_modelChart (a := .inr ()) (b := .inr ()) hm hz hw h

/-- Small products in the charts of the early end. -/
theorem exists_earlyPatch {i : p.atlas.Index} {z : Coord 4}
    (hz : z ∈ otherDomain D p p' (.inl (.inl i))) : ∃ (P : Patch p.atlas) (T : Set ℝ),
      P.index = i ∧ P.axes = {k ∈ p.atlas.axes i | spaceProj z k = 0} ∧ IsOpen T ∧ Convex ℝ T ∧
      z 0 ∈ T ∧ spaceProj z ∈ P.domain ∧ ∀ t ∈ T, ∀ x ∈ P.domain,
        (t < -(1 / 2) ∨ p.atlas.chart i x ∉ coreCollars D) ∧ t < 3 / 4 := by
  obtain ⟨⟨hx, h⟩, ht⟩ := hz
  rcases h with h | h
  · obtain ⟨P, rfl, hPa, hzP, -⟩ := Patch.exists_small i hx univ_mem
    exact ⟨P, Iio (-(1 / 2)), rfl, hPa, isOpen_Iio, convex_Iio _, h, hzP, fun t ht _ _ =>
      ⟨.inl ht, by linarith [show t < -(1 / 2) from ht]⟩⟩
  · obtain ⟨P, rfl, hPa, hzP, hP⟩ := Patch.exists_small i hx
      (((p.atlas.continuousOn_chart i).continuousAt ((p.atlas.isOpen_domain i).mem_nhds hx))
        (isClosed_coreCollars.isOpen_compl.mem_nhds h))
    exact ⟨P, Iio (3 / 4), rfl, hPa, isOpen_Iio, convex_Iio _, ht, hzP, fun t ht _ hx =>
      ⟨.inr (hP hx), ht⟩⟩

/-- Small parts of the charts of the early end. -/
theorem exists_earlyPiece {i : p.atlas.Index} {z : Coord 4}
    (hz : z ∈ otherDomain D p p' (.inl (.inl i))) : ∃ c : FramedPiece S.surface,
      c.toFramedChart = otherChart S g₁ g₂ ξ ξ' (.inl (.inl i)) ∧
      c.domain ⊆ otherDomain D p p' (.inl (.inl i)) ∧ z ∈ c.domain ∧
      c.axes = ({k ∈ p.atlas.axes i | spaceProj z k = 0} : Finset (Fin 3)).map (Fin.succEmb 3) := by
  obtain ⟨P, T, rfl, hPa, hT, hTc, hzT, hzP, h⟩ := exists_earlyPatch hz
  refine ⟨P.changingPiece ξ g₁ (σ := fun t => share (-t)) (contDiff_share.comp contDiff_neg)
    (isProductPart_left S) hT hTc fun t ht x hx => left_mem (h t ht x hx).1, rfl,
    fun w hw => ⟨⟨P.domain_subset hw.2, (h _ hw.1 _ hw.2).1⟩, (h _ hw.1 _ hw.2).2⟩,
    ⟨hzT, hzP⟩, ?_⟩
  rw [← hPa]
  rfl

/-- Small parts of the charts of the late end. -/
theorem exists_latePiece {j : p'.atlas.Index} {z : Coord 4}
    (hz : z ∈ otherDomain D p p' (.inl (.inr j))) : ∃ c : FramedPiece S.surface,
      c.toFramedChart = otherChart S g₁ g₂ ξ ξ' (.inl (.inr j)) ∧
      c.domain ⊆ otherDomain D p p' (.inl (.inr j)) ∧ z ∈ c.domain ∧
      c.axes =
        ({k ∈ p'.atlas.axes j | spaceProj z k = 0} : Finset (Fin 3)).map (Fin.succEmb 3) := by
  obtain ⟨P, rfl, hPa, hzP, -⟩ := Patch.exists_small j hz.1 univ_mem
  refine ⟨P.changingPiece ξ' g₂ contDiff_share (isProductPart_right S) (isOpen_Ioi (a := 1 / 2))
    (convex_Ioi _) fun t ht _ _ => show 0 < t by linarith [show 1 / 2 < t from ht], rfl,
    fun w hw => ⟨P.domain_subset hw.2, hw.1⟩, ⟨hz.2, hzP⟩, ?_⟩
  rw [← hPa]
  rfl

/-- The charts with the first metrics have small parts, too. -/
theorem exists_isModelPiece_of_mem {b : p.atlas.Index ⊕ p'.atlas.Index} {z : Coord 4}
    (hz : z ∈ otherDomain D p p' (.inl b)) : ∃ c : FramedPiece S.surface,
      IsModelPiece ξ ξ' c ∧ c.toFramedChart = modelChart S ξ ξ' (.inl b) ∧ z ∈ c.domain := by
  rcases b with i | j
  · obtain ⟨P, T, rfl, -, hT, hTc, hzT, hzP, h⟩ := exists_earlyPatch hz
    exact ⟨P.piece ξ (isProductPart_left S) hT hTc fun t ht x hx => left_mem (h t ht x hx).1,
      ⟨.inl (.inl _), rfl, fun w hw => ⟨P.domain_subset hw.2, (h _ hw.1 _ hw.2).1⟩⟩, rfl, hzT, hzP⟩
  · obtain ⟨P, rfl, -, hzP, -⟩ := Patch.exists_small j hz.1 univ_mem
    exact ⟨P.piece ξ' (isProductPart_right S) (isOpen_Ioi (a := 1 / 2)) (convex_Ioi _)
      fun t ht _ _ => show 0 < t by linarith [show 1 / 2 < t from ht],
      ⟨.inl (.inr _), rfl, fun w hw => ⟨P.domain_subset hw.2, hw.1⟩⟩, rfl, hz.2, hzP⟩

variable (S g₁ g₂ ξ ξ') in
/-- The piece `c` is a part of one of the charts. -/
def IsOtherPiece (c : FramedPiece S.surface) : Prop :=
  ∃ a, c.toFramedChart = otherChart S g₁ g₂ ξ ξ' a ∧ c.domain ⊆ otherDomain D p p' a

variable (ξ ξ' g₁ g₂) in
/-- The parts of the charts cover. -/
theorem exists_isOtherPiece (q : S.W) :
    ∃ c : FramedPiece S.surface, IsOtherPiece S g₁ g₂ ξ ξ' c ∧ ∃ z ∈ c.domain, c.chart z = q := by
  have hearly {i : p.atlas.Index} {z} (hz : z ∈ otherDomain D p p' (.inl (.inl i)))
      (hq : (modelChart S ξ ξ' (.inl (.inl i))).chart z = q) :
      ∃ c, IsOtherPiece S g₁ g₂ ξ ξ' c ∧ ∃ z ∈ c.domain, c.chart z = q := by
    obtain ⟨c, h1, h2, h3, -⟩ := exists_earlyPiece (g₁ := g₁) (g₂ := g₂) (S := S) (ξ := ξ)
      (ξ' := ξ') hz
    exact ⟨c, ⟨_, h1, h2⟩, z, h3, h1 ▸ hq⟩
  have hlate {j : p'.atlas.Index} {z} (hz : z ∈ otherDomain D p p' (.inl (.inr j)))
      (hq : (modelChart S ξ ξ' (.inl (.inr j))).chart z = q) :
      ∃ c, IsOtherPiece S g₁ g₂ ξ ξ' c ∧ ∃ z ∈ c.domain, c.chart z = q := by
    obtain ⟨c, h1, h2, h3, -⟩ := exists_latePiece (g₁ := g₁) (g₂ := g₂) (S := S) (ξ := ξ)
      (ξ' := ξ') hz
    exact ⟨c, ⟨_, h1, h2⟩, z, h3, h1 ▸ hq⟩
  obtain ⟨c, ⟨a, ha, hd⟩, z, hz, hq⟩ := exists_isModelPiece ξ ξ' q
  rw [ha] at hq
  rcases a with (i | j) | ⟨⟩
  · obtain ⟨hx, h⟩ := hd hz
    by_cases ht : z 0 < 3 / 4
    · exact hearly ⟨⟨hx, h⟩, ht⟩ hq
    · have hT : p.atlas.chart i (spaceProj z) ∉ D.tori :=
        (left_mem h).resolve_left (by linarith [not_lt.1 ht])
      obtain ⟨j, x, hx', e⟩ := p'.atlas.exists_chart (D.cut (p.atlas.chart i (spaceProj z)))
      refine hlate (j := j) (z := joinTime (z 0) x)
        ⟨by rwa [spaceProj_joinTime], by linarith [not_lt.1 ht, joinTime_time (z 0) x]⟩
        ((congrArg (fun y => S.right (z 0, p'.atlas.chart j y))
          (spaceProj_joinTime (z 0) x)).trans ?_)
      rw [e, right_of_off S _ (D.mapsTo_cut hT), D.uncut_cut _ hT, ← left_of_off S _ hT]
      exact hq
  · exact hlate (hd hz) hq
  · exact ⟨c, ⟨.inr (), ha, hd⟩, z, hz, ha ▸ hq⟩

variable (S g₁ g₂ ξ ξ') (hp : ∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (p.atlas.domain i))
  (hp' : ∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (p'.atlas.domain i))

/-- The charts of the bifold: those of the two ends over their half lines, and parts of the
others. -/
def otherPiece : (p.atlas.Index ⊕ p'.atlas.Index) ⊕
    {c : FramedPiece S.surface // IsOtherPiece S g₁ g₂ ξ ξ' c} → FramedPiece S.surface
  | .inl (.inl i) => (Patch.full i (hp i)).changingPiece ξ g₁ (σ := fun t => share (-t))
      (contDiff_share.comp contDiff_neg) (isProductPart_left S) isOpen_Iio
      (convex_Iio (-1)) fun t ht _ _ => Or.inl (show t < 0 by linarith [show t < -1 from ht])
  | .inl (.inr i) => (Patch.full i (hp' i)).changingPiece ξ' g₂ contDiff_share
      (isProductPart_right S) isOpen_Ioi
      (convex_Ioi 1) fun t ht _ _ => show 0 < t by linarith [show 1 < t from ht]
  | .inr c => c.1

theorem isOtherPiece_otherPiece (i) :
    IsOtherPiece S g₁ g₂ ξ ξ' (otherPiece S g₁ g₂ ξ ξ' hp hp' i) := by
  rcases i with (i | i) | c
  · exact ⟨.inl (.inl i), rfl, fun z hz => ⟨⟨hz.2, Or.inl (by linarith [show z 0 < -1 from hz.1])⟩,
      by linarith [show z 0 < -1 from hz.1]⟩⟩
  · exact ⟨.inl (.inr i), rfl, fun z hz => ⟨hz.2, by linarith [show 1 < z 0 from hz.1]⟩⟩
  · exact c.2

theorem exists_otherPiece (q : S.W) : ∃ i, ∃ z ∈ (otherPiece S g₁ g₂ ξ ξ' hp hp' i).domain,
    (otherPiece S g₁ g₂ ξ ξ' hp hp' i).chart z = q := by
  obtain ⟨c, hc, h⟩ := exists_isOtherPiece g₁ g₂ ξ ξ' q
  exact ⟨.inr ⟨c, hc⟩, h⟩

variable {g₁ g₂}

theorem meets_otherPiece (hm : D.IsMatched ξ ξ') (h₁ : IsFlatNear D.collar ξ₁)
    (h₂ : IsFlatNear D.collar' ξ₂) (i j) :
    ∀ x ∈ (otherPiece S g₁ g₂ ξ ξ' hp hp' i).domain,
      ∀ y ∈ (otherPiece S g₁ g₂ ξ ξ' hp hp' j).domain,
      (otherPiece S g₁ g₂ ξ ξ' hp hp' i).chart x = (otherPiece S g₁ g₂ ξ ξ' hp hp' j).chart y →
      (otherPiece S g₁ g₂ ξ ξ' hp hp' i).Meets
        (otherPiece S g₁ g₂ ξ ξ' hp hp' j).toFramedChart x y := by
  obtain ⟨a, ha, hda⟩ := isOtherPiece_otherPiece S g₁ g₂ ξ ξ' hp hp' i
  obtain ⟨b, hb, hdb⟩ := isOtherPiece_otherPiece S g₁ g₂ ξ ξ' hp hp' j
  rw [ha, hb]
  exact fun x hx y hy h => meets_otherChart hm h₁ h₂ (hda hx) (hdb hy) h

variable (hm : D.IsMatched ξ ξ') (h₁ : IsFlatNear D.collar ξ₁) (h₂ : IsFlatNear D.collar' ξ₂)
  (hξ₁ : ∀ i, ∀ x ∈ p.atlas.domain i, (ξ.forMetric g₁).toFun i x = ξ₁.toFun i x)
  (hξ₂ : ∀ i, ∀ x ∈ p'.atlas.domain i, (ξ'.forMetric g₂).toFun i x = ξ₂.toFun i x)

/-- The bifold, its metric and its almost complex structure. -/
def otherFrame : CobordismFrame ξ₁ ξ₂ S.left S.right S.surface where
  atlas := FramedPiece.atlas (otherPiece S g₁ g₂ ξ ξ' hp hp')
    (exists_otherPiece S g₁ g₂ ξ ξ' hp hp') (meets_otherPiece S ξ ξ' hp hp' hm h₁ h₂)
  convex_domain i := (otherPiece S g₁ g₂ ξ ξ' hp hp' i).convex_domain
  isOriented := FramedPiece.isOriented _ _ _
  metric := FramedPiece.metric _ _ _
  leftEnd :=
    { index := fun i => .inl (.inl i)
      index_injective := fun _ _ h => Sum.inl_injective (Sum.inl_injective h)
      injOn := (isProductPart_left S).injOn.mono fun q hq =>
        Or.inl (show q.1 < 0 by linarith [show q.1 < -1 from hq.1])
      axes_index := fun _ => rfl
      domain_index := fun _ => rfl
      chart_index := fun i t _ x _ =>
        congrArg (fun y => S.left (t, p.atlas.chart i y)) (spaceProj_joinTime t x)
      gram_index := fun i t ht x _ => (changingChart_of_eq_one ξ g₁ (fun t => share (-t)) i S.left
        (share_of_ge (by linarith [show t < -1 from ht])) x).1
      isHalfLine := ⟨-1, Or.inl rfl⟩ }
  rightEnd :=
    { index := fun i => .inl (.inr i)
      index_injective := fun _ _ h => Sum.inr_injective (Sum.inl_injective h)
      injOn := (isProductPart_right S).injOn.mono fun q hq =>
        show 0 < q.1 by linarith [show 1 < q.1 from hq.1]
      axes_index := fun _ => rfl
      domain_index := fun _ => rfl
      chart_index := fun i t _ x _ =>
        congrArg (fun y => S.right (t, p'.atlas.chart i y)) (spaceProj_joinTime t x)
      gram_index := fun i t ht x _ =>
        (changingChart_of_eq_one ξ' g₂ share i S.right (share_of_ge (le_of_lt ht)) x).1
      isHalfLine := ⟨1, Or.inr rfl⟩ }
  complexField := FramedPiece.complexField _ _ _
  hasField_left i t ht x hx := hξ₁ i x hx ▸ (changingChart_of_eq_one ξ g₁ (fun t => share (-t)) i
    S.left (share_of_ge (by linarith [show t < -1 from ht])) x).2
  hasField_right i t ht x hx := hξ₂ i x hx ▸
    (changingChart_of_eq_one ξ' g₂ share i S.right (share_of_ge (le_of_lt ht)) x).2

omit S ξ ξ' in
/-- The changing metric only stretches the image of the direction of time. -/
theorem exists_field_time_eq_smul {Y W : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Set Y} {A : BifoldAtlas 3 (𝓡 3) Y K}
    {γ γ' : BifoldMetric A} (η : OrbifoldField γ) (σ : ℝ → unitInterval) (i : A.Index)
    (E : ℝ × Y → W) {z : Coord 4} (hz : spaceProj z ∈ A.domain i) : ∃ c > (0 : ℝ),
      (WithLp.toLp 2 ((changingChart η γ' σ i E).field z *ᵥ
        fun μ => (EuclideanSpace.single 0 (1 : ℝ) : Coord 4) μ) : Coord 4) =
      c • WithLp.toLp 2 (((SpaceChart.ofField η i).timed E).field z *ᵥ
        fun μ => (EuclideanSpace.single 0 (1 : ℝ) : Coord 4) μ) := by
  obtain ⟨c, hc, h⟩ := η.exists_forMetric_eq_smul (mixedMetric γ γ' (σ (z 0))) hz
  have h1 := changingChart_field η γ' σ i E (z 0) (spaceProj z)
  have h2 := field_timed η i E (z 0) (spaceProj z)
  rw [joinTime_spaceProj] at h1 h2
  have h3 := ExcisionCylinderDatum.structureOf_time
    ((mixedMetric γ γ' (σ (z 0))).gram i (spaceProj z)) fun k =>
      (mixedField η γ' (σ (z 0))).toFun i (spaceProj z) k
  rw [← h1, h] at h3
  refine ⟨c, hc, ?_⟩
  rw [show (fun μ => (EuclideanSpace.single 0 (1 : ℝ) : Coord 4) μ) = Pi.single 0 1 from rfl,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  refine InstantonWeb.FlatModel.coord_ext fun μ => ?_
  cases μ using Fin.cases with
  | zero => exact h3.1.trans ((congrArg (c * ·) h2.1).trans (mul_zero c)).symm
  | succ k => exact (h3.2 k).trans (congrArg (c * ·) (h2.2 k)).symm

/-- The direction of time over the first piece. -/
theorem mfderiv_time {f : Coord 4 → S.W} {z : Coord 4} {y : X.Y} (hT : y ∉ D.tori)
    (hf : MDifferentiableAt 𝓘(ℝ, Coord 4) (𝓡 4) f z)
    (h : ∀ s : ℝ, f (z + s • (EuclideanSpace.single 0 (1 : ℝ) : Coord 4)) = S.body (z 0 + s, y)) :
    mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) f z (EuclideanSpace.single 0 (1 : ℝ)) =
      mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body (z 0, y) ((1 : ℝ), 0) := by
  have hl : HasFDerivAt (fun s : ℝ => s • (EuclideanSpace.single 0 (1 : ℝ) : Coord 4))
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 (1 : ℝ) : Coord 4)) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ _).hasFDerivAt
  have h1 : ∀ w, w = z → HasMFDerivAt 𝓘(ℝ, Coord 4) (𝓡 4) f w
      (mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) f z : Coord 4 →L[ℝ] Coord 4) := by
    rintro _ rfl
    exact hf.hasMFDerivAt
  have h2 : ∀ q, q = (z 0, y) → HasMFDerivAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body q
      (mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body (z 0, y) :
        (ℝ × Coord 3) →L[ℝ] Coord 4) := by
    rintro _ rfl
    exact ((S.isLocalDiffeomorphOn_body ⟨(z 0, y), ⟨trivial, hT⟩⟩).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h3 := (h1 _ (by simp)).comp (0 : ℝ) (hl.const_add z).hasMFDerivAt
  have h4 := (h2 _ (by simp)).comp (0 : ℝ) (((hasFDerivAt_id (0 : ℝ)).const_add
    (z 0)).hasMFDerivAt.prodMk (hasMFDerivAt_const (I' := 𝓡 3) y (0 : ℝ)))
  have e : f ∘ (fun s : ℝ => z + s • (EuclideanSpace.single 0 (1 : ℝ) : Coord 4)) =
      S.body ∘ fun s : ℝ => (z 0 + id s, y) := funext h
  have h5 := DFunLike.congr_fun (hasMFDerivAt_unique h3 (e ▸ h4)) (1 : ℝ)
  exact (congrArg _ (one_smul ℝ _).symm).trans h5

/-- Along the lines the charts of the two ends are the first piece. -/
theorem modelChart_add_time {b : p.atlas.Index ⊕ p'.atlas.Index} {z : Coord 4}
    (hz : z ∈ modelDomain D p p' (.inl b)) {t : ℝ} {y : X.Y} (hT : y ∉ D.tori)
    (h : (modelChart S ξ ξ' (.inl b)).chart z = S.body (t, y)) : z 0 = t ∧ ∀ s : ℝ,
      (modelChart S ξ ξ' (.inl b)).chart (z + s • (EuclideanSpace.single 0 (1 : ℝ) : Coord 4)) =
        S.body (z 0 + s, y) := by
  have h1 (s : ℝ) : spaceProj (z + s • (EuclideanSpace.single 0 (1 : ℝ) : Coord 4)) = spaceProj z :=
    InstantonWeb.FlatModel.coord_ext fun k => by simp [spaceProj_apply]
  have h2 (s : ℝ) : (z + s • (EuclideanSpace.single 0 (1 : ℝ) : Coord 4)) 0 = z 0 + s := by simp
  rcases b with i | j
  · obtain ⟨rfl, h3⟩ := Prod.mk_inj.1 ((isProductPart_left S).injOn (left_mem hz.2)
      (show (t, y) ∈ {q : ℝ × X.Y | q.1 < 0 ∨ q.2 ∉ D.tori} from .inr hT)
      (h.trans (left_of_off S t hT).symm))
    refine ⟨rfl, fun s => ?_⟩
    show S.left ((z + s • (EuclideanSpace.single 0 (1 : ℝ) : Coord 4)) 0, p.atlas.chart i _) = _
    rw [h1, h2, show p.atlas.chart i (spaceProj z) = y from h3, left_of_off S _ hT]
  · obtain ⟨rfl, -, h3⟩ := eq_of_left_eq_right S (.inr hT) (show 0 < z 0 by linarith [hz.2])
      ((left_of_off S t hT).trans h.symm)
    refine ⟨rfl, fun s => ?_⟩
    show S.right ((z + s • (EuclideanSpace.single 0 (1 : ℝ) : Coord 4)) 0, p'.atlas.chart j _) = _
    rw [h1, h2, show p'.atlas.chart j (spaceProj z) = D.cut y from h3,
      right_of_off S _ (D.mapsTo_cut hT), D.uncut_cut _ hT]

/-- The structure continues the direction of the field along the lines. -/
theorem isCarriedAlong_otherFrame :
    TorusExcision.StandardCobordism.IsProductField.IsCarriedAlong S.body D.tori
      (otherFrame S ξ ξ' hp hp' hm h₁ h₂ hξ₁ hξ₂).complexField ξ₁ := by
  intro i z hz j x hx t hT hK he v hv
  have key := isCarriedAlong_standardFrame S ξ ξ' hp hp' hm
  obtain ⟨k, hk, h0⟩ := ξ.exists_forMetric_eq_smul g₁ hx
  rw [hξ₁ j x hx] at h0
  let L : Coord 3 →L[ℝ] Coord 4 :=
    (mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body (t, p.atlas.chart j x)).comp
      ((ContinuousLinearMap.inr ℝ ℝ (Coord 3)).comp
        (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (p.atlas.chart j) x))
  have h3 : L (ξ.toFun j x) = k⁻¹ • L (ξ₁.toFun j x) := by
    rw [h0, map_smul, inv_smul_smul₀ hk.ne']
  suffices h : ∃ c > (0 : ℝ), mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (otherPiece S g₁ g₂ ξ ξ' hp hp' i).chart z
      (WithLp.toLp 2 ((otherPiece S g₁ g₂ ξ ξ' hp hp' i).field z *ᵥ fun μ => v μ)) =
        c • L (ξ.toFun j x) by
    obtain ⟨c, hc, h⟩ := h
    exact ⟨c * k⁻¹, mul_pos hc (inv_pos.2 hk), h.trans (by rw [h3, mul_smul]; rfl)⟩
  obtain ⟨a, ha, hd⟩ := isOtherPiece_otherPiece S g₁ g₂ ξ ξ' hp hp' i
  rcases a with b | ⟨⟩
  swap
  · exact key (.inr ⟨_, .inr (), ha, hd⟩) z hz j x hx t hT hK he v hv
  obtain ⟨c, hc, hc', hzc⟩ := exists_isModelPiece_of_mem (S := S) (ξ := ξ) (ξ' := ξ') (hd hz)
  have e : (otherPiece S g₁ g₂ ξ ξ' hp hp' i).chart = c.chart := by
    rw [ha, hc']
    rcases b with _ | _ <;> rfl
  have hz' : c.chart z = S.body (t, p.atlas.chart j x) := (congrFun e z).symm.trans he
  have hv' : ∀ f : Coord 4 → S.W, (otherPiece S g₁ g₂ ξ ξ' hp hp' i).chart = f →
      mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) f z v = mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4)
        S.body (t, p.atlas.chart j x) ((1 : ℝ), 0) := by
    rintro _ rfl
    exact hv
  obtain ⟨r, hr, h⟩ := key (.inr ⟨c, hc⟩) z hzc j x hx t hT hK hz' v (hv' _ e)
  have hf : IsFree c.axes z := by
    by_contra hf
    exact hK ((body_mem_surface_iff S hT).1 (hz' ▸ (c.chart_mem_iff z hzc).2 hf))
  obtain rfl : v = EuclideanSpace.single 0 (1 : ℝ) := by
    refine (c.bijective_mfderiv z hzc hf).1 ((hv' _ e).trans ?_)
    obtain ⟨rfl, h4⟩ := modelChart_add_time S ξ ξ' (otherDomain_subset _ (hd hz)) hT (hc' ▸ hz')
    exact (mfderiv_time S hT ((c.contMDiffAt_chart z hzc hf).mdifferentiableAt (by simp))
      (hc' ▸ h4)).symm
  obtain ⟨s, hs, h5⟩ : ∃ s > (0 : ℝ), (WithLp.toLp 2 ((otherPiece S g₁ g₂ ξ ξ' hp hp' i).field z *ᵥ
      fun μ => (EuclideanSpace.single 0 (1 : ℝ) : Coord 4) μ) : Coord 4) = s • WithLp.toLp 2
        (c.field z *ᵥ fun μ => (EuclideanSpace.single 0 (1 : ℝ) : Coord 4) μ) := by
    rw [ha, hc']
    rcases b with i' | j'
    · exact exists_field_time_eq_smul ξ (fun t => share (-t)) i' S.left (hd hz).1.1
    · exact exists_field_time_eq_smul ξ' share j' S.right (hd hz).1
  have h6 : ∀ f : Coord 4 → S.W, c.chart = f → mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) f z
      (WithLp.toLp 2 (c.field z *ᵥ fun μ => (EuclideanSpace.single 0 (1 : ℝ) : Coord 4) μ)) =
        r • L (ξ.toFun j x) := by
    rintro _ rfl
    exact h
  refine ⟨s * r, mul_pos hs hr, (congrArg (mfderiv 𝓘(ℝ, Coord 4) (𝓡 4)
    (otherPiece S g₁ g₂ ξ ξ' hp hp' i).chart z) h5).trans ((map_smul _ s _).trans ?_)⟩
  rw [mul_smul]
  exact congrArg (s • ·) (h6 _ e.symm)

/-- The structure is a product near the core of the neck. -/
theorem isNearCore_otherFrame :
    TorusExcision.StandardCobordism.IsProductField.IsNearCore S.neck
      (otherFrame S ξ ξ' hp hp' hm h₁ h₂ hξ₁ hξ₂).complexField :=
  isNearCore_of_meetsComplex S fun i z hz y hy he => by
    obtain ⟨a, ha, hd⟩ := isOtherPiece_otherPiece S g₁ g₂ ξ ξ' hp hp' i
    rw [ha] at he ⊢
    exact (meets_otherChart hm h₁ h₂ (hd hz) (b := .inr ()) hy he).complex

/-- Over bifolds in normal coordinates the bifold is in normal coordinates. -/
theorem isConicalAt_otherFrame (h : ∀ y ∈ X.link, p.atlas.IsConicalAt y)
    (h' : ∀ y ∈ X'.link, p'.atlas.IsConicalAt y) :
    ∀ q ∈ S.surface, (otherFrame S ξ ξ' hp hp' hm h₁ h₂ hξ₁ hξ₂).atlas.IsConicalAt q := by
  rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩
  have hT := D.isCollarPair.notMem_coreTori_of_mem_link hy
  by_cases ht : t < 3 / 4
  · rw [← left_of_off S t hT]
    refine StatementNotions.ConicalBifold.isConicalAt_product (h y hy)
      ((isProductPart_left S).isLocalDiffeomorphAt _ (Or.inr hT)) fun i x hx hxy => ?_
    obtain ⟨c, hc, hd, hz, ha⟩ := exists_earlyPiece (S := S) (ξ := ξ) (ξ' := ξ') (g₁ := g₁)
      (g₂ := g₂) (i := i) (z := joinTime t x) ⟨⟨by rwa [spaceProj_joinTime], .inr (by
        rw [spaceProj_joinTime]
        exact notMem_coreCollars_of_mem_link (hxy ▸ hy))⟩, ht⟩
    rw [spaceProj_joinTime] at ha
    exact ⟨.inr ⟨c, _, hc, hd⟩, (congrArg (Finset.filter _) ha).trans (filter_map_joinTime _ t x),
      hz, Eventually.of_forall fun z => congrFun (congrArg FramedChart.chart hc) z⟩
  · have e : S.body (t, y) = S.right (t, D.cut y) := by
      rw [right_of_off S _ (D.mapsTo_cut hT), D.uncut_cut _ hT]
    rw [e]
    refine StatementNotions.ConicalBifold.isConicalAt_product
      (h' _ (D.image_link.subset ⟨y, hy, rfl⟩))
      ((isProductPart_right S).isLocalDiffeomorphAt _ (show 0 < t by linarith)) fun i x hx _ => ?_
    obtain ⟨c, hc, hd, hz, ha⟩ := exists_latePiece (S := S) (ξ := ξ) (ξ' := ξ') (g₁ := g₁)
      (g₂ := g₂) (p := p) (j := i) (z := joinTime t x)
      ⟨by rwa [spaceProj_joinTime], show 1 / 2 < t by linarith⟩
    rw [spaceProj_joinTime] at ha
    exact ⟨.inr ⟨c, _, hc, hd⟩, (congrArg (Finset.filter _) ha).trans (filter_map_joinTime _ t x),
      hz, Eventually.of_forall fun z => congrFun (congrArg FramedChart.chart hc) z⟩

variable {ξ ξ'}

include hp hp' hm h₁ h₂ in
/-- **The standard cobordism over other metrics of its ends.**  Over charts with metrics and fields
that fit, both ends may have any other metrics and fields that are flat near the tori, if these
fields have the same directions. -/
theorem TorusExcision.StandardCobordism.exists_frame_of_isFlatNear
    (hc : IsTransported.IsCarriedField D.cut D.tori ξ ξ₂)
    (hc' : IsTransported.IsCarriedField D.symm.cut D.symm.tori ξ' ξ₁) :
    ∃ F : CobordismFrame ξ₁ ξ₂ S.left S.right S.surface,
      ((∀ y ∈ X.link, p.atlas.IsConicalAt y) → (∀ y ∈ X'.link, p'.atlas.IsConicalAt y) →
        ∀ q ∈ S.surface, F.atlas.IsConicalAt q) ∧
      IsProductField.IsCarriedAlong S.body D.tori F.complexField ξ₁ ∧
      IsProductField.IsNearCore S.neck F.complexField := by
  have hξ₁ : ∀ i, ∀ x ∈ p.atlas.domain i, (ξ.forMetric g₁).toFun i x = ξ₁.toFun i x :=
    fun i x hx => (hm.symm.isCarriedField.forMetric g₁).toFun_eq hc' hx
  have hξ₂ : ∀ i, ∀ x ∈ p'.atlas.domain i, (ξ'.forMetric g₂).toFun i x = ξ₂.toFun i x :=
    fun i x hx => (hm.isCarriedField.forMetric g₂).toFun_eq hc hx
  exact ⟨otherFrame S ξ ξ' hp hp' hm h₁ h₂ hξ₁ hξ₂,
    isConicalAt_otherFrame S ξ ξ' hp hp' hm h₁ h₂ hξ₁ hξ₂,
    isCarriedAlong_otherFrame S ξ ξ' hp hp' hm h₁ h₂ hξ₁ hξ₂,
    isNearCore_otherFrame S ξ ξ' hp hp' hm h₁ h₂ hξ₁ hξ₂⟩

end FarTopology.Excision
