/-
Flat connections of bifold bundles over convex chart domains.
-/
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.FurtherTheory.FloerNaturality.LocallyConstantCocycle
import Canon.Lemmas.GaugeAnalysis.Irreducible.Frames

/-!
# Flat gauges on convex chart domains

The gauges of a flat connection on small balls of a chart differ by locally constant unit
quaternions.  If the domain of the chart is convex, they can be turned to one gauge.

## Main result

* `GaugeAnalysis.exists_isFlatGauge_of_convex`: a gauge on the whole domain.
-/

open scoped Quaternion Topology
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {B : FrameOneForm A} {i : A.Index}

open Classical in
/-- A quaternion of length one as a unitary element. -/
private def toUnitary (q : ℍ[ℝ]) : unitary ℍ[ℝ] :=
  if h : ‖q‖ = 1 then ⟨q, Unitary.mem_iff.2 ⟨(unit_mul_star h).2, (unit_mul_star h).1⟩⟩ else 1

private theorem coe_toUnitary {q : ℍ[ℝ]} (h : ‖q‖ = 1) : (toUnitary q : ℍ[ℝ]) = q := by
  rw [toUnitary, dif_pos h]

/-- A fixed unit quaternion times a flat gauge is a flat gauge. -/
theorem IsFlatGauge.const_mul {D : Set (Coord 3)} {g : Coord 3 → ℍ[ℝ]} (hg : IsFlatGauge B i D g)
    {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : IsFlatGauge B i D fun x => q * g x := fun x hx => by
  refine ⟨by rw [norm_mul, hq, (hg x hx).1, one_mul], ((hg x hx).2.const_mul q).congr_fderiv ?_⟩
  ext v : 1
  simp [mul_assoc]

/-- Two flat gauges differ by a locally constant quaternion. -/
theorem IsFlatGauge.eventually_mul_star_eq {D D' : Set (Coord 3)} {g g' : Coord 3 → ℍ[ℝ]}
    (hg : IsFlatGauge B i D g) (hg' : IsFlatGauge B i D' g') {x : Coord 3} (hx : D ∈ 𝓝 x)
    (hx' : D' ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, g' y * star (g y) = g' x * star (g x) := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hx hx')
  have hd : ∀ y ∈ ball x r, HasFDerivAt (fun y => g' y * star (g y)) (0 : Coord 3 →L[ℝ] ℍ[ℝ]) y :=
    fun y hy => by
      refine ((hg' y (hb hy).2).2.mul' (hg y (hb hy).1).2.star).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp [star_spinForm, mul_assoc]
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hd t ht).fderiv)
    hy (mem_ball_self hr)

/-- **A flat connection has a flat gauge on a convex chart domain.** -/
theorem exists_isFlatGauge_of_convex (hB : P.IsConnection B)
    (hflat : ∀ x ∈ A.domain i, ∀ μ ν, curvature B i x μ ν = 0) (hc : Convex ℝ (A.domain i)) :
    ∃ g, IsFlatGauge B i (A.domain i) g := by
  rcases (A.domain i).eq_empty_or_nonempty with h0 | h0
  · exact ⟨0, by simp [h0, IsFlatGauge]⟩
  have _ := hc.contractibleSpace h0
  have _ := (A.isOpen_domain i).locallyPathConnectedSpace
  let ι := {p : Set (Coord 3) × (Coord 3 → ℍ[ℝ]) // IsOpen p.1 ∧ IsFlatGauge B i p.1 p.2}
  have hι (x : A.domain i) : ∃ p : ι, (x : Coord 3) ∈ p.1.1 := by
    obtain ⟨r, hr, g, -, hg, -⟩ := exists_flatGauge hB hflat univ_mem x.2
    exact ⟨⟨(ball x r, g), isOpen_ball, hg⟩, mem_ball_self hr⟩
  have hn (p p' : ι) (x : Coord 3) (hx : x ∈ p.1.1) (hx' : x ∈ p'.1.1) :
      ‖p'.1.2 x * star (p.1.2 x)‖ = 1 := by
    rw [norm_mul, norm_star, (p.2.2 x hx).1, (p'.2.2 x hx').1, one_mul]
  obtain ⟨c, hc, hgc⟩ := FurtherTheory.FloerNaturality.exists_mul_eq_of_cocycle
    (U := fun p : ι => (Subtype.val ⁻¹' p.1.1 : Set (A.domain i)))
    (fun p => p.2.1.preimage continuous_subtype_val) hι
    (g := fun p p' x => toUnitary (p'.1.2 x * star (p.1.2 x))) (fun p p' x hx => by
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (p.2.2.eventually_mul_star_eq p'.2.2 (p.2.1.mem_nhds hx.1) (p'.2.1.mem_nhds hx.2))]
        with y hy
      rw [hy])
    fun p p' p'' x hx => Subtype.ext <| by
      rw [Submonoid.coe_mul, coe_toUnitary (hn _ _ _ hx.1.2 hx.2),
        coe_toUnitary (hn _ _ _ hx.1.1 hx.1.2), coe_toUnitary (hn _ _ _ hx.1.1 hx.2), mul_assoc,
        ← mul_assoc (star _), (unit_mul_star (p'.2.2 x hx.1.2).1).2, one_mul]
  choose k hk using hι
  have h1 (p p' : ι) (x : A.domain i) (hx : (x : Coord 3) ∈ p.1.1) (hx' : (x : Coord 3) ∈ p'.1.1) :
      star (c p' x : ℍ[ℝ]) * p'.1.2 x = star (c p x : ℍ[ℝ]) * p.1.2 x := by
    rw [← hgc p p' x ⟨hx, hx'⟩, Submonoid.coe_mul, coe_toUnitary (hn _ _ _ hx hx')]
    simp only [star_mul, star_star, mul_assoc]
    rw [(unit_mul_star (p'.2.2 x hx').1).2, mul_one]
  classical
  refine ⟨fun x => if h : x ∈ A.domain i then star (c (k ⟨x, h⟩) ⟨x, h⟩ : ℍ[ℝ]) *
    (k ⟨x, h⟩).1.2 x else 1, fun x hx => ?_⟩
  set p := k ⟨x, hx⟩
  have hq : ‖star (c p ⟨x, hx⟩ : ℍ[ℝ])‖ = 1 := by
    rw [norm_star]
    exact CStarRing.norm_of_mem_unitary (c p ⟨x, hx⟩).2
  have h2 := (p.2.2.const_mul hq) x (hk ⟨x, hx⟩)
  have h3 : (fun x => if h : x ∈ A.domain i then star (c (k ⟨x, h⟩) ⟨x, h⟩ : ℍ[ℝ]) *
      (k ⟨x, h⟩).1.2 x else 1) =ᶠ[𝓝 x] fun y => star (c p ⟨x, hx⟩ : ℍ[ℝ]) * p.1.2 y := by
    have h4 := hc p ⟨x, hx⟩ (hk ⟨x, hx⟩)
    have h5 := (A.isOpen_domain i).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩
    show ∀ᶠ y in 𝓝 x, _
    rw [← h5, eventually_map]
    filter_upwards [h4, (p.2.1.preimage continuous_subtype_val).mem_nhds (hk ⟨x, hx⟩)] with y hy hyp
    rw [dif_pos y.2, ← hy]
    exact h1 p (k y) y hyp (hk y)
  refine ⟨by rw [h3.self_of_nhds]; exact h2.1, ?_⟩
  rw [h3.self_of_nhds]
  exact h2.2.congr_of_eventuallyEq h3

end GaugeAnalysis

end
