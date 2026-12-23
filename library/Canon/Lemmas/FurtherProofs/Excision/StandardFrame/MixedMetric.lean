/-
Metrics on the line times a bifold that change with time.
-/
import Canon.Lemmas.TopologicalTheories.Excision.TransportedMetric
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.ProductPiece

/-!
# Metrics that change with time

Between two metrics `g` and `g'` of a bifold lie the metrics `(1 - s) g + s g'`.  A unit field of
`g` gives a unit field of the same direction for each of them.  On the line times the bifold the
metric may change from `g` to `g'` with time, with the almost complex structure that sends time to
the field of the slice.

## Main definitions

* `FarTopology.Excision.mixedMetric`, `FarTopology.Excision.mixedField`: the metrics and fields.
* `FarTopology.Excision.changingChart`: a chart of time and space with the changing metric.
* `FarTopology.Excision.Patch.changingPiece`: the orbifold chart.

## Main results

* `FarTopology.Excision.meets_changingChart`: the changes of these charts.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis GaugeAnalysis.TwistedLinkAtlas
open GaugeAnalysis.ExcisionCylinderDatum
open GaugeAnalysis.WebProductCylinder (joinTime_spaceProj joinTime_time spaceProj_joinTime
  jacobian_joinTime)

noncomputable section

namespace FarTopology.Excision

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Set M}
  {A : BifoldAtlas 3 (𝓡 3) M K} {g : BifoldMetric A}

/-- The metric `(1 - s) g + s g'`. -/
def mixedMetric (g g' : BifoldMetric A) (s : unitInterval) : BifoldMetric A where
  gram i x := (1 - s : ℝ) • g.gram i x + (s : ℝ) • g'.gram i x
  contDiffOn_gram i μ ν := (contDiffOn_const.mul (g.contDiffOn_gram i μ ν)).add
    (contDiffOn_const.mul (g'.contDiffOn_gram i μ ν))
  posDef_gram i x hx := by
    have h1 := g.posDef_gram i x hx
    have h2 := g'.posDef_gram i x hx
    rcases s.2.1.eq_or_lt with hs | hs
    · simpa [← hs] using h1
    · exact (h2.smul hs).posSemidef_add (h1.posSemidef.smul (sub_nonneg.2 s.2.2))
  gram_lift i j U ψ h r hr := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, g.gram_lift i j U ψ h r hr, g'.gram_lift i j U ψ h r hr]

variable (ξ : OrbifoldField g) (g' : BifoldMetric A)

/-- Where the metrics agree the field is `ξ`. -/
theorem OrbifoldField.forMetric_toFun_eq {g' : BifoldMetric A} {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (h : g'.gram i x = g.gram i x) :
    (ξ.forMetric g').toFun i x = ξ.toFun i x := by
  show (√(∑ μ, ∑ ν, g'.gram i x μ ν * ξ.toFun i x μ * ξ.toFun i x ν))⁻¹ • ξ.toFun i x = ξ.toFun i x
  rw [h, ξ.unit i x hx, Real.sqrt_one, inv_one, one_smul]

/-- The unit field of the metric `(1 - s) g + s g'` in the direction of `ξ`. -/
abbrev mixedField (s : unitInterval) : OrbifoldField (mixedMetric g g' s) :=
  ξ.forMetric _

variable {W : Type} (σ : ℝ → unitInterval)

/-- The chart of time and space with the metric `(1 - σ) g + σ g'` at the time `t`, where `σ` is the
value at `t`, and the structure that sends time to the field in the direction of `ξ`. -/
def changingChart (i : A.Index) (E : ℝ × M → W) : FramedChart 4 W where
  chart z := E (z 0, A.chart i (spaceProj z))
  gram z := blockOne ((mixedMetric g g' (σ (z 0))).gram i (spaceProj z))
  field z := structureOf ((mixedMetric g g' (σ (z 0))).gram i (spaceProj z))
    fun k => (mixedField ξ g' (σ (z 0))).toFun i (spaceProj z) k

theorem changingChart_gram (i : A.Index) (E : ℝ × M → W) (t : ℝ) (x : Coord 3) :
    (changingChart ξ g' σ i E).gram (joinTime t x) = blockOne ((mixedMetric g g' (σ t)).gram i x) :=
  congrArg₂ (fun t x => blockOne ((mixedMetric g g' (σ t)).gram i x)) (joinTime_time t x)
    (spaceProj_joinTime t x)

theorem changingChart_field (i : A.Index) (E : ℝ × M → W) (t : ℝ) (x : Coord 3) :
    (changingChart ξ g' σ i E).field (joinTime t x) =
      structureOf ((mixedMetric g g' (σ t)).gram i x)
        fun k => (mixedField ξ g' (σ t)).toFun i x k :=
  congrArg₂ (fun t x => structureOf ((mixedMetric g g' (σ t)).gram i x)
    fun k => (mixedField ξ g' (σ t)).toFun i x k) (joinTime_time t x) (spaceProj_joinTime t x)

/-- When the metric has changed it is the second one. -/
theorem changingChart_of_eq_one (i : A.Index) (E : ℝ × M → W) {t : ℝ} (h : σ t = 1) (x : Coord 3) :
    (changingChart ξ g' σ i E).gram (joinTime t x) = blockOne (g'.gram i x) ∧
      (changingChart ξ g' σ i E).field (joinTime t x) 0 0 = 0 ∧
      ∀ k : Fin 3, (changingChart ξ g' σ i E).field (joinTime t x) k.succ 0 =
        (ξ.forMetric g').toFun i x k := by
  have h1 : (mixedMetric g g' (σ t)).gram i x = g'.gram i x := by simp [mixedMetric, h]
  have h2 : (mixedField ξ g' (σ t)).toFun i x = (ξ.forMetric g').toFun i x := by
    show (√_)⁻¹ • ξ.toFun i x = (√_)⁻¹ • ξ.toFun i x
    rw [h1]
  rw [changingChart_gram, changingChart_field, h1, h2]
  exact ⟨rfl, structureOf_time _ _⟩

/-- Changes of the charts of the bifold give changes of the charts of time and space. -/
theorem meets_changingChart (hA : A.IsOriented) {E : ℝ × M → W} {i j : A.Index} {z w : Coord 4}
    (hz : spaceProj z ∈ A.domain i) (hw : spaceProj w ∈ A.domain j) (h0 : z 0 = w 0)
    (h : A.chart i (spaceProj z) = A.chart j (spaceProj w)) :
    (changingChart ξ g' σ i E).Meets (changingChart ξ g' σ j E) z w := by
  obtain ⟨U, φ, hU, hzU, hUd, hφz, hm, hφ, hc⟩ := A.exists_lift i j _ hz _ hw h
  have hl : A.IsLift i j U φ := ⟨hU, hUd, hm, hφ, hc⟩
  refine ⟨fun r => joinTime (r 0) (φ (spaceProj r)), ?_, ?_⟩
  · show joinTime (z 0) (φ (spaceProj z)) = w
    rw [hφz, h0, joinTime_spaceProj]
  filter_upwards [spaceProj.continuous.continuousAt.eventually (hU.mem_nhds hzU)] with r hr
  have hφr := hφ.contDiffAt (hU.mem_nhds hr)
  have hj := jacobian_joinTime (hφr.differentiableAt (by simp))
  have hg := (mixedMetric g g' (σ (r 0))).gram_lift i j U φ hl _ hr
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact contDiff_joinTime.contDiffAt.comp r
      ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ)).contDiffAt.prodMk
        (hφr.comp r spaceProj.contDiff.contDiffAt))
  · simp only [changingChart, spaceProj_joinTime, joinTime_time, hc _ hr]
  · rw [changingChart_field, hj]
    refine (blockOne_mul_structureOf ((mixedMetric g g' (σ (r 0))).posDef_gram j _ (hm hr))
      (hA i j U φ hl _ hr) hg _).trans ?_
    rw [jacobian_mulVec, (mixedField ξ g' (σ (r 0))).fderiv_lift i j U φ hl _ hr]
  · rw [changingChart_gram, hj, blockOne_transpose, blockOne_mul, blockOne_mul, hg]
    rfl

section Smooth

variable {σ} (hσ : ContDiff ℝ ∞ fun t => (σ t : ℝ)) (P : Patch A) (T : Set ℝ)

include hσ

theorem contDiffOn_mixedGram (a b : Fin 3) : ContDiffOn ℝ ∞
    (fun z : Coord 4 => (mixedMetric g g' (σ (z 0))).gram P.index (spaceProj z) a b)
    {z | z 0 ∈ T ∧ spaceProj z ∈ P.domain} := by
  have hs : MapsTo spaceProj {z : Coord 4 | z 0 ∈ T ∧ spaceProj z ∈ P.domain}
    (A.domain P.index) := fun z hz => P.domain_subset hz.2
  have ht : ContDiff ℝ ∞ fun z : Coord 4 => (σ (z 0) : ℝ) :=
    hσ.comp (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ))
  exact ((contDiff_const.sub ht).contDiffOn.mul
    ((g.contDiffOn_gram P.index a b).comp spaceProj.contDiff.contDiffOn hs)).add
    (ht.contDiffOn.mul ((g'.contDiffOn_gram P.index a b).comp spaceProj.contDiff.contDiffOn hs))

theorem contDiffOn_mixedField (k : Fin 3) : ContDiffOn ℝ ∞
    (fun z : Coord 4 => (mixedField ξ g' (σ (z 0))).toFun P.index (spaceProj z) k)
    {z | z 0 ∈ T ∧ spaceProj z ∈ P.domain} := by
  have hξ (k) : ContDiffOn ℝ ∞ (fun z => ξ.toFun P.index (spaceProj z) k)
      {z : Coord 4 | z 0 ∈ T ∧ spaceProj z ∈ P.domain} :=
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := k)).comp_contDiffOn
      ((ξ.contDiffOn_toFun P.index).comp spaceProj.contDiff.contDiffOn
        fun z hz => P.domain_subset hz.2)
  have hp (z : Coord 4) (hz : z ∈ {z : Coord 4 | z 0 ∈ T ∧ spaceProj z ∈ P.domain}) :=
    sum_gram_pos (mixedMetric g g' (σ (z 0))) (P.domain_subset hz.2)
      (ξ.ne_zero (P.domain_subset hz.2))
  exact (((ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
    ((contDiffOn_mixedGram g' hσ P T μ ν).mul (hξ μ)).mul (hξ ν)).sqrt
      fun z hz => (hp z hz).ne').inv fun z hz => (Real.sqrt_pos.2 (hp z hz)).ne').mul (hξ k)

end Smooth

section Piece

variable [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S : Set W} [T2Space M]
  [IsManifold (𝓡 3) ∞ M] {σ} (hσ : ContDiff ℝ ∞ fun t => (σ t : ℝ)) (P : Patch A) {E : ℝ × M → W}
  {Ω : Set (ℝ × M)} (hE : IsProductPart E Ω K S) {T : Set ℝ} (hT : IsOpen T) (hTc : Convex ℝ T)
  (hP : ∀ t ∈ T, ∀ x ∈ P.domain, (t, A.chart P.index x) ∈ Ω)

/-- The product of a part of a chart with an interval, with the changing metric. -/
def Patch.changingPiece : FramedPiece S :=
  { P.piece ξ hE hT hTc hP with
    toFramedChart := changingChart ξ g' σ P.index E
    contDiffOn_gram := fun μ ν => by
      cases μ using Fin.cases <;> cases ν using Fin.cases <;>
        simp only [changingChart, blockOne, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
          Pi.zero_apply]
      exacts [contDiffOn_const, contDiffOn_const, contDiffOn_const,
        contDiffOn_mixedGram g' hσ P T _ _]
    posDef_gram := fun z hz =>
      (P.piece (mixedField ξ g' (σ (z 0))) hE hT hTc hP).posDef_gram z hz
    contDiffOn_field := contDiffOn_structureOf (contDiffOn_mixedGram g' hσ P T)
      (fun z hz => (mixedMetric g g' (σ (z 0))).posDef_gram _ _ (P.domain_subset hz.2))
      (contDiffOn_mixedField ξ g' hσ P T)
    square := fun z hz => (P.piece (mixedField ξ g' (σ (z 0))) hE hT hTc hP).square z hz
    orthogonal := fun z hz =>
      (P.piece (mixedField ξ g' (σ (z 0))) hE hT hTc hP).orthogonal z hz
    positive := fun z hz =>
      (P.piece (mixedField ξ g' (σ (z 0))) hE hT hTc hP).positive z hz }

end Piece

end FarTopology.Excision
