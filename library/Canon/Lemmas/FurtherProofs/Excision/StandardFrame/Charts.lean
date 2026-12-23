/-
The bifold of a standard cobordism over metrics and fields that fit.
-/
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.Models

/-!
# The bifold of a standard cobordism

The convex charts of the two ends over their half lines, together with all convex parts of the
charts of a standard cobordism, form its bifold atlas, with a metric and an almost complex
structure.

## Main definitions

* `FarTopology.Excision.FrameIndex`, `FarTopology.Excision.framePiece`: the charts.

## Main results

* `FarTopology.Excision.exists_framePiece`: the charts cover.
* `FarTopology.Excision.meets_framePiece`: any two of them meet over their common points.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis GaugeAnalysis.ProductField
open GaugeAnalysis.WebProductCylinder (joinTime_spaceProj spaceProj_joinTime)

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink} {D : TorusExcision X X'} {S : D.StandardCobordism}
  {p : PositiveAtlas X.orientation X.link} {p' : PositiveAtlas X'.orientation X'.link}
  {g : BifoldMetric p.atlas} {g' : BifoldMetric p'.atlas} (ξ : OrbifoldField g)
  (ξ' : OrbifoldField g')

/-- The piece `c` is a part of one of the charts of the standard cobordism. -/
def IsModelPiece (c : FramedPiece S.surface) : Prop :=
  ∃ a, c.toFramedChart = modelChart S ξ ξ' a ∧ c.domain ⊆ modelDomain D p p' a

/-- Small parts of the charts of the early end off the core of the neck, at all times. -/
theorem exists_leftPiece {i : p.atlas.Index} {x : Coord 3} (hx : x ∈ p.atlas.domain i)
    (h : p.atlas.chart i x ∉ coreCollars D) : ∃ c : FramedPiece S.surface,
      c.toFramedChart = modelChart S ξ ξ' (.inl (.inl i)) ∧
      c.domain ⊆ modelDomain D p p' (.inl (.inl i)) ∧ (∀ t, joinTime t x ∈ c.domain) ∧
      c.axes = ({k ∈ p.atlas.axes i | x k = 0} : Finset (Fin 3)).map (Fin.succEmb 3) := by
  have hV : p.atlas.chart i ⁻¹' (coreCollars D)ᶜ ∈ 𝓝 x :=
    ((p.atlas.continuousOn_chart i).continuousAt ((p.atlas.isOpen_domain i).mem_nhds hx))
      (isClosed_coreCollars.isOpen_compl.mem_nhds h)
  obtain ⟨P, rfl, hPa, hxP, hPV⟩ := Patch.exists_small i hx hV
  refine ⟨P.piece ξ (isProductPart_left S) isOpen_univ convex_univ
    fun t _ y hy => left_mem (Or.inr (hPV hy)), rfl,
    fun z hz => ⟨P.domain_subset hz.2, Or.inr (hPV hz.2)⟩,
    fun t => ⟨trivial, (spaceProj_joinTime t x).symm ▸ hxP⟩, ?_⟩
  rw [← hPa]
  rfl

/-- Small parts of the chart of the neck. -/
theorem exists_neckPiece {z : Coord 4} (hz : z ∈ modelDomain D p p' (.inr ())) :
    ∃ c : FramedPiece S.surface, c.toFramedChart = modelChart S ξ ξ' (.inr ()) ∧
      c.domain ⊆ modelDomain D p p' (.inr ()) ∧ z ∈ c.domain := by
  have ho : IsOpen (modelDomain D p p' (.inr ())) :=
    isOpen_lt (f := fun z : Coord 4 => |2 * z 0 * z 1|) (by fun_prop) continuous_const
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 ho z hz
  exact ⟨neckPiece S z (min_le_right ε 1), rfl,
    (Metric.ball_subset_ball (min_le_left ε 1)).trans h, Metric.mem_ball_self (lt_min hε one_pos)⟩

/-- The parts of the charts cover. -/
theorem exists_isModelPiece (q : S.W) :
    ∃ c : FramedPiece S.surface, IsModelPiece ξ ξ' c ∧ ∃ z ∈ c.domain, c.chart z = q := by
  have hneck : ∀ θ (u : ℂ), |(u ^ 2).im| < 1 → ∃ c : FramedPiece S.surface, IsModelPiece ξ ξ' c ∧
      ∃ z ∈ c.domain, c.chart z = S.neck (θ, u) := fun θ u hu => by
    obtain ⟨r, hr⟩ := exists_neckParam_eq (θ, u)
    have hp : planePart r = u := congrArg Prod.snd hr
    obtain ⟨c, hc, hd, hrc⟩ := exists_neckPiece ξ ξ' (S := S) (z := r) (show |2 * r 0 * r 1| < 1 by
      rwa [← im_sq_planePart, hp])
    refine ⟨c, ⟨_, hc, hd⟩, r, hrc, ?_⟩
    rw [hc]
    exact congrArg S.neck hr
  have hbody : ∀ t y, y ∉ D.tori → ∃ c : FramedPiece S.surface, IsModelPiece ξ ξ' c ∧
      ∃ z ∈ c.domain, c.chart z = S.body (t, y) := fun t y hy => by
    by_cases hc : y ∈ coreCollars D
    · obtain ⟨k, ⟨θ, s⟩, ⟨-, hs⟩, rfl⟩ := mem_iUnion.1 hc
      have hs0 : s ≠ 0 := fun h0 => hy (mem_iUnion.2 ⟨k, θ, by rw [h0]⟩)
      obtain ⟨u, hu, hk⟩ := exists_root_side (w := ⟨t, s⟩) hs0 k
      have h := hneck θ u (by rw [hu]; exact (abs_le.2 hs).trans_lt (by norm_num))
      rwa [S.neck_eq θ u (by rw [hu]; exact hs0), hk, hu] at h
    · obtain ⟨i, x, hx, rfl⟩ := p.atlas.exists_chart y
      obtain ⟨c, hc', hd, ht, -⟩ := exists_leftPiece ξ ξ' (S := S) hx hc
      refine ⟨c, ⟨_, hc', hd⟩, _, ht t, ?_⟩
      rw [hc']
      exact (congrArg (fun x => S.left (t, p.atlas.chart i x)) (spaceProj_joinTime t x)).trans
        (left_of_off S t hy)
  rcases (S.cover ▸ mem_univ q : q ∈ S.body '' (univ ×ˢ D.toriᶜ) ∪ range S.neck) with
    ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ | ⟨⟨θ, u⟩, rfl⟩
  · exact hbody t y hy
  · by_cases hu : |(u ^ 2).im| < 1
    · exact hneck θ u hu
    · have h0 : (u ^ 2).im ≠ 0 := fun h0 => hu (by simp [h0])
      rw [S.neck_eq θ u h0]
      exact hbody _ _ (D.isCollarPair.notMem_coreTori _ θ h0)

variable (S) in
/-- The charts of the bifold: those of the two ends over their half lines, and the parts of the
charts of the standard cobordism. -/
abbrev FrameIndex : Type :=
  (p.atlas.Index ⊕ p'.atlas.Index) ⊕ {c : FramedPiece S.surface // IsModelPiece ξ ξ' c}

variable (hp : ∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (p.atlas.domain i))
  (hp' : ∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (p'.atlas.domain i))

/-- The charts of the bifold. -/
def framePiece : FrameIndex S ξ ξ' → FramedPiece S.surface
  | .inl (.inl i) => (Patch.full i (hp i)).piece ξ (isProductPart_left S) isOpen_Iio
      (convex_Iio (-1)) fun t ht _ _ => Or.inl (show t < 0 by linarith [show t < -1 from ht])
  | .inl (.inr i) => (Patch.full i (hp' i)).piece ξ' (isProductPart_right S) isOpen_Ioi
      (convex_Ioi 1) fun t ht _ _ => show 0 < t by linarith [show 1 < t from ht]
  | .inr c => c.1

theorem isModelPiece_framePiece (i : FrameIndex S ξ ξ') :
    IsModelPiece ξ ξ' (framePiece ξ ξ' hp hp' i) := by
  rcases i with (i | i) | c
  · exact ⟨.inl (.inl i), rfl, fun z hz => ⟨hz.2, Or.inl (by linarith [show z 0 < -1 from hz.1])⟩⟩
  · exact ⟨.inl (.inr i), rfl, fun z hz => ⟨hz.2, by linarith [show 1 < z 0 from hz.1]⟩⟩
  · exact c.2

theorem exists_framePiece (q : S.W) : ∃ i, ∃ z ∈ (framePiece (S := S) ξ ξ' hp hp' i).domain,
    (framePiece ξ ξ' hp hp' i).chart z = q := by
  obtain ⟨c, hc, h⟩ := exists_isModelPiece ξ ξ' q
  exact ⟨.inr ⟨c, hc⟩, h⟩

theorem meets_framePiece (hm : D.IsMatched ξ ξ') (i j : FrameIndex S ξ ξ') :
    ∀ x ∈ (framePiece ξ ξ' hp hp' i).domain, ∀ y ∈ (framePiece ξ ξ' hp hp' j).domain,
      (framePiece ξ ξ' hp hp' i).chart x = (framePiece ξ ξ' hp hp' j).chart y →
      (framePiece ξ ξ' hp hp' i).Meets (framePiece ξ ξ' hp hp' j).toFramedChart x y := by
  obtain ⟨a, ha, hda⟩ := isModelPiece_framePiece ξ ξ' hp hp' i
  obtain ⟨b, hb, hdb⟩ := isModelPiece_framePiece ξ ξ' hp hp' j
  rw [ha, hb]
  exact fun x hx y hy h => meets_modelChart hm (hda hx) (hdb hy) h

end FarTopology.Excision
