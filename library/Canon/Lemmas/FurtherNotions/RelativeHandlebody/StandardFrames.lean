/-
The cores of the bands of the standard form, with their framing vectors.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.Floor
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.FromBands
import Canon.Lemmas.Tangle.WidenBox

/-!
# The cores of the standard form

The framed link of a relative 2-handlebody in standard form is swept out by bands whose cores run
along the middle lines of the legs, with framing vectors that point to the viewer, and along the
framed tangle.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsCollared`: framed tangles with long vertical ends.

## Main results

* `FurtherNotions.RelativeHandlebody.IsPlaced.exists_followsLegs`: the bands of the standard form.
* `FurtherNotions.RelativeHandlebody.IsPlaced.exists_isCollared`: every framed tangle in place may be
  stretched so that it has long vertical ends.
-/

open Set Function Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The framing vector of a band is the velocity of the drawing of its transversal. -/
theorem Region.fderiv_eq_of_transversal {R : Region} {x₀ : R.Front} {g : ℝ × ℝ → R.Front}
    {f : ℝ × ℝ → Space} {y : ℝ} (hf : DifferentiableAt ℝ f (y, 0))
    (hfg : ∀ᶠ q in 𝓝 (y, 0), f q ∈ R.trace {g q}) {γ : ℝ → Space} {v : Space}
    (hγ : HasDerivAt γ v 0) (h0 : γ 0 = f (y, 0)) (h : ∀ r, |r| ≤ 1 → g (y, r) = R.point x₀ (γ r)) :
    fderiv ℝ f (y, 0) (0, 1) = v := by
  have h1 : HasDerivAt (fun r : ℝ => ((y, r) : ℝ × ℝ)) (0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have h2 := hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 := h1.continuousAt.eventually hfg
  have h4 : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ R.trace {g (y, r)} := by
    filter_upwards [hγ.continuousAt.eventually_mem (R.outside.isOpen.mem_nhds
      (h0 ▸ hfg.self_of_nhds.1)), Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with r h5 h6
    rw [mem_trace_iff_point (x₀ := x₀) h5, mem_singleton_iff, h r (abs_le.2 h6)]
  have h6 : Filter.Tendsto γ (𝓝 0) (𝓝 (f (y, 0))) := h0 ▸ hγ.continuousAt
  have h5 := eventuallyEq_of_lift h2.continuousAt h6 h3 h4
  exact (h2.congr_of_eventuallyEq h5.symm).unique hγ

variable {a c s m t n : ℕ} {k : ℕ → ℕ} {h ε w : ℝ} {S : FramedTangleB a c}

/-- The transversals of the strands are drawn by curves that leave the legs to the viewer. -/
theorem exists_transversal_of_mem (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front)
    (hε : 0 < ε) (σ : Strand s m t k) {x : ℝ} (hx : x ∈ Icc 0 (2 * σ.1.depth)) {p : Space}
    (hp : p ∈ (standingBase s m t hh).region.outside)
    (e : (standingBase s m t hh).region.point x₀ p = strandStrip hh x₀ ε σ (x, 0)) :
    p ∈ lowerLegs s m k 0 ∪ upperLegs t h 0 ∧ ∃ (γ : ℝ → Space) (y : ℝ), 0 < y ∧ γ 0 = p ∧
      HasDerivAt γ (-EuclideanSpace.single 1 y) 0 ∧
      ∀ r, strandStrip hh x₀ ε σ (x, r) = (standingBase s m t hh).region.point x₀ (γ r) := by
  have hc := isCable_stand hh σ.1
  obtain ⟨b, u, hu, hu', hxu, h1⟩ := exists_strandStrip_eq (ε := ε) hh x₀ σ hx 0
  rw [mul_zero, neg_zero] at h1
  have hq := σ.mem_cableDomain 0 (by linarith) hu'
  have h2 := (Region.point_eq_point_iff hp (hc.mem_outside b _ hq)).1 (e.trans h1)
  obtain ⟨b', u', hv, hv', hxv, h3⟩ : ∃ (b' : Bool) (u' : ℝ), -1 < u' ∧ u' ≤ σ.1.depth ∧
      σ.1.depth - x = (if b' then -u' else u') ∧ p = standCable h σ.1 b' ((σ.shift, 0), u') := by
    obtain h3 | ⟨h3, h4⟩ := (hc.rel_iff b _ hq p).1 h2.symm
    · exact ⟨b, u, by linarith, hu', by rw [hxu]; cases b <;> simp, h3⟩
    · exact ⟨!b, -u, neg_lt_neg h3, by linarith, by rw [hxu]; cases b <;> simp, h4⟩
  refine ⟨mem_legs_union_iff.2 ⟨σ, b', h3 ▸ standCable_mem_strandLeg σ b' (by simp) hv hv'⟩,
    fun r => standCable h σ.1 b' ((σ.shift, -(ε * r)), u'), _,
    mul_pos hε (spread_pos (cableHeight_pos hv)), ?_, hasDerivAt_standCable σ.1 b' σ.shift u' ε,
    fun r => ?_⟩
  · beta_reduce
    rw [mul_zero, neg_zero, h3]
  · refine Eq.trans ?_ (hc.cableChart_cableTurn x₀ b' (σ.mem_cableDomain (-(ε * r)) hv hv'))
    rw [strandStrip, hxv]
    cases b' <;> rfl

variable {hh : 2 < h} {x₀ : (standingBase s m t hh).region.Front}
  {b : Fin n → ℝ × ℝ → (standingBase s m t hh).region.Front}

/-- The framing vectors of bands with the transversals of the standard form. -/
theorem eq_of_isFrame (hε : IsThin ε S) (hSh : S.height + 2 = h)
    (h1 : ∀ i y, ∃ g ∈ transversals hh x₀ ε k S, ∀ r, |r| ≤ 1 → b i (y, r) = g r) {p τ ν : Space}
    (hF : (standingBase s m t hh).region.IsFrame id b p τ ν) :
    (∃ q ∈ S.framing, p = boxPoint q.1 ∧ ν = ε • !₂[q.2.1, q.2.2.1, q.2.2.2]) ∨
      p ∈ lowerLegs s m k 0 ∪ upperLegs t h 0 ∧
        ∃ y > 0, ν = -EuclideanSpace.single 1 y := by
  obtain ⟨i, y, f, hf, hfb, rfl, -, rfl⟩ := hF
  have hd := hf.differentiableAt (by simp)
  have hp : f (y, 0) ∈ (standingBase s m t hh).region.trace {b i (y, 0)} := hfb.self_of_nhds
  have hp' : (standingBase s m t hh).region.point x₀ (f (y, 0)) = b i (y, 0) :=
    (Region.point_of_mem hp.1).trans hp.2
  obtain ⟨g, ⟨q, hq, rfl⟩ | ⟨σ, x, hx, rfl⟩, hg⟩ := h1 i y
  · have hz : ∀ P : ℝ × ℝ × ℝ, boxPoint P 2 = P.2.2 + 1 := fun _ => rfl
    have h2 := hε.height_mem hq (r := 0) (by simpa using hε.pos.le)
    rw [zero_smul, add_zero] at h2
    have h3 : boxPoint q.1 = f (y, 0) := by
      refine (rel_iff_of_between hh (by rw [hz]; linarith) (by rw [hz]; linarith)).1
        ((Region.point_eq_point_iff (x₀ := x₀) (mem_outside_of_between hh (by rw [hz]; linarith)
          (by rw [hz]; linarith)) hp.1).1 ?_)
      rw [hp', hg 0 (by simp)]
      simp
    refine Or.inl ⟨q, hq, h3.symm, Region.fderiv_eq_of_transversal hd hfb
      (γ := fun r => boxPoint (q.1 + (ε * r) • q.2)) ?_ (by simpa using h3) hg⟩
    have h4 : (fun r : ℝ => boxPoint (q.1 + (ε * r) • q.2)) = fun r =>
        boxPoint q.1 + r • ε • !₂[q.2.1, q.2.2.1, q.2.2.2] := by
      funext r
      ext j
      fin_cases j <;> simp [boxPoint] <;> ring
    rw [h4]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ε • !₂[q.2.1, q.2.2.1, q.2.2.2])).const_add
      (boxPoint q.1)
  · obtain ⟨h2, γ, z, hz, h0, hγ, h3⟩ := exists_transversal_of_mem hh x₀ hε.pos σ hx hp.1
      (hp'.trans (hg 0 (by simp)))
    exact Or.inr ⟨h2, z, hz, Region.fderiv_eq_of_transversal hd hfb hγ h0 fun r hr =>
      (hg r hr).trans (h3 r)⟩

/-- Between the heights `1` and `h - 1` the framing vectors are those of the tangle. -/
theorem IsPlaced.exists_mem_framing (hS : IsPlaced s t m k S) (hε : IsThin ε S)
    (hSh : S.height + 2 = h)
    (h1 : ∀ i y, ∃ g ∈ transversals hh x₀ ε k S, ∀ r, |r| ≤ 1 → b i (y, r) = g r) {p τ ν : Space}
    (hF : (standingBase s m t hh).region.IsFrame id b p τ ν) (hp : 1 ≤ p 2) (hp' : p 2 ≤ h - 1) :
    ∃ q ∈ S.framing, p = boxPoint q.1 ∧ ∃ y > (0 : ℝ), ν = y • !₂[q.2.1, q.2.2.1, q.2.2.2] := by
  obtain ⟨q, hq, h2, h3⟩ | ⟨h2, y, hy, h3⟩ := eq_of_isFrame hε hSh h1 hF
  · exact ⟨q, hq, h2, ε, hε.pos, h3⟩
  have key : ∀ z : ℝ, z = 0 ∨ z = S.height → (p 0, 0, z) ∈ S.carrier →
      ((p 0, 0, z), (0, -1, 0)) ∈ S.framing := fun z hz h4 => by
    obtain ⟨δ, hδ, h5⟩ := hS.hasBlackboardEnds.isFlatAt hz
    rw [← S.toTangleB.image_fst_orientedCarrier] at h4
    obtain ⟨v, hv, h4⟩ := h4
    obtain ⟨μ, h6⟩ := (KirbySteps.exists_mem_framing_iff S).2 ⟨v.2, hv⟩
    rw [h4] at h6
    have h7 := h5 _ h6 (by simpa using hδ)
    rwa [show μ = (0, -1, 0) from h7] at h6
  have h0 := (bounds_of_mem_legs h2).1
  have h4 : ν = y • !₂[(0 : ℝ), -1, 0] := by
    rw [h3]
    ext j
    fin_cases j <;> simp
  have h5 : ∀ z : ℝ, p 2 = z + 1 → p = boxPoint (p 0, 0, z) := fun z hz => by
    ext j
    fin_cases j
    exacts [rfl, h0, hz]
  rcases h2 with h2 | h2
  · have h6 : p 2 = 1 := le_antisymm h2.1 hp
    refine ⟨_, key 0 (Or.inl rfl) ((hS.bottom _).2 ?_), h5 0 (by rw [h6, zero_add]), y, hy, h4⟩
    have h7 := (mem_lowerLegs_iff_of_apply_one h0 le_rfl zero_le_one).1 h2
    rwa [h5 0 (by rw [h6, zero_add]), boxPoint, zero_add] at h7
  · have h6 : p 2 = S.height + 1 := le_antisymm (by linarith) (by linarith [h2.1])
    refine ⟨_, key _ (Or.inr rfl) ((hS.top _).2 ?_), h5 _ h6, y, hy, h4⟩
    have h7 := (mem_upperLegs_iff_of_apply_one h0 le_rfl zero_le_one).1 h2
    rwa [h5 _ h6, ← hSh] at h7

/-- Every framing vector of the tangle is one of the bands. -/
theorem IsPlaced.exists_isFrame (hS : IsPlaced s t m k S) (hε : IsThin ε S)
    (hSh : S.height + 2 = h) (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (b i))
    (h1 : ∀ i y, ∃ g ∈ transversals hh x₀ ε k S, ∀ r, |r| ≤ 1 → b i (y, r) = g r)
    (h2 : ∀ g ∈ transversals hh x₀ ε k S, ∀ r, |r| ≤ 1 → ∃ i y, b i (y, r) = g r)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ S.framing) : ∃ τ, ∃ y > (0 : ℝ),
      (standingBase s m t hh).region.IsFrame id b (boxPoint q.1) τ
        (y • !₂[q.2.1, q.2.2.1, q.2.2.2]) := by
  have h3 := hε.height_mem hq (r := 0) (by simpa using hε.pos.le)
  rw [zero_smul, add_zero] at h3
  have hz : boxPoint q.1 2 = q.1.2.2 + 1 := rfl
  obtain ⟨i, y, h4⟩ := h2 _ (Or.inl ⟨q, hq, rfl⟩) 0 (by simp)
  have h5 : boxPoint q.1 ∈ (standingBase s m t hh).region.trace {b i (y, 0)} := by
    rw [Region.mem_trace_iff_point (x₀ := x₀) (mem_outside_of_between hh (by rw [hz]; linarith)
      (by rw [hz]; linarith)), mem_singleton_iff, h4, mul_zero, zero_smul, add_zero]
  obtain ⟨f, hf, hf'⟩ := Region.exists_lift (hb i) h5
  have h6 : (standingBase s m t hh).region.IsFrame id b (boxPoint q.1) _ _ :=
    ⟨i, y, f, hf'.self_of_nhds.1, hf'.mono fun z hz => hz.2, hf, rfl, rfl⟩
  obtain ⟨q', hq', h7, z, hz', h8⟩ := hS.exists_mem_framing hε hSh h1 h6 (by rw [hz]; linarith)
    (by rw [hz]; linarith)
  obtain ⟨rfl, -⟩ := hε.injective q hq q' hq' 0 0 (by simpa using hε.pos.le)
    (by simpa using hε.pos.le) (by simpa using boxPoint_injective h7)
  exact ⟨_, z, hz', h8 ▸ h6⟩

/-- Up to the distance `ζ` from the faces of its box the framed tangle `S` consists of vertical
strands with the framing `(0, -1, 0)`. -/
structure IsCollared (ζ : ℝ) (S : FramedTangleB a c) : Prop where
  bottom : ∀ q ∈ S.framing, q.1.2.2 ≤ ζ →
    (q.1.1, 0, 0) ∈ S.carrier ∧ q.1.2.1 = 0 ∧ q.2 = (0, -1, 0)
  top : ∀ q ∈ S.framing, S.height - ζ ≤ q.1.2.2 →
    (q.1.1, 0, S.height) ∈ S.carrier ∧ q.1.2.1 = 0 ∧ q.2 = (0, -1, 0)

/-- The bands follow the legs of the standard form when the tangle is vertical near its ends. -/
theorem IsPlaced.followsLegs (hS : IsPlaced s t m k S) (hε : IsThin ε S)
    (hSc : IsCollared (1 / 10) S) (hSh : S.height + 2 = h)
    (h1 : ∀ i y, ∃ g ∈ transversals hh x₀ ε k S, ∀ r, |r| ≤ 1 → b i (y, r) = g r)
    (h2 : ∀ g ∈ transversals hh x₀ ε k S, ∀ r, |r| ≤ 1 → ∃ i y, b i (y, r) = g r) :
    (standingBase s m t hh).region.FollowsLegs s m t k h S.width b where
  exists_core p hp hleg := by
    obtain ⟨σ, x, hx, h3⟩ := exists_strandStrip_eq_of_mem_legs hh x₀ ε hp hleg
    obtain ⟨i, u, h4⟩ := h2 _ (Or.inr ⟨σ, x, hx, rfl⟩) 0 (by simp)
    exact ⟨i, u, (Region.mem_trace_iff_point hp).2 (h3.symm.trans h4.symm)⟩
  of_isFrame p τ ν hF := by
    have hh' := S.height_pos
    have hp : !₂[p 0, p 1, p 2] = p := by
      ext j
      fin_cases j <;> rfl
    obtain ⟨q, hq, rfl, rfl⟩ | ⟨h3 | h3, y, hy, rfl⟩ := eq_of_isFrame hε hSh h1 hF
    · have hν : q.2 = (0, -1, 0) → ∃ x y : ℝ, 0 < y ∧ ε • !₂[q.2.1, q.2.2.1, q.2.2.2] =
          x • τ - EuclideanSpace.single 1 y := fun h4 => by
        refine ⟨0, ε, hε.pos, ?_⟩
        rw [h4]
        ext j
        fin_cases j <;> simp
      have hbox : 0 < q.1.1 ∧ q.1.1 < S.width ∧ |q.1.2.1| < 1 ∧ 0 ≤ q.1.2.2 ∧ q.1.2.2 ≤ S.height :=
        hε.mem_box !₂[q.1.1, q.1.2.1, q.1.2.2] ⟨q, hq, 0, by simpa using hε.pos.le, by simp⟩
      show (q.1.2.2 + 1 ≤ 11 / 10 ∧ !₂[q.1.1, q.1.2.1, min (q.1.2.2 + 1) 1] ∈ _ ∧ _) ∨
        (h - 11 / 10 ≤ q.1.2.2 + 1 ∧ !₂[q.1.1, q.1.2.1, max (q.1.2.2 + 1) (h - 1)] ∈ _ ∧ _) ∨
          0 < q.1.1 ∧ q.1.1 < S.width ∧ |q.1.2.1| < 1 ∧ 11 / 10 < q.1.2.2 + 1 ∧
            q.1.2.2 + 1 < h - 11 / 10
      by_cases h4 : q.1.2.2 ≤ 1 / 10
      · obtain ⟨h5, h6, h7⟩ := hSc.bottom q hq h4
        refine Or.inl ⟨by linarith, ?_, hν h7⟩
        rw [h6, min_eq_right (by linarith)]
        exact (mem_lowerLegs_iff_of_apply_one rfl le_rfl zero_le_one).2 ((hS.bottom _).1 h5)
      by_cases h5 : S.height - 1 / 10 ≤ q.1.2.2
      · obtain ⟨h5', h6, h7⟩ := hSc.top q hq h5
        refine Or.inr (Or.inl ⟨by linarith, ?_, hν h7⟩)
        rw [h6, max_eq_right (by linarith), show h - 1 = S.height + 1 by linarith, ← hSh]
        exact (mem_upperLegs_iff_of_apply_one rfl le_rfl zero_le_one).2 ((hS.top _).1 h5')
      · exact Or.inr (Or.inr ⟨hbox.1, hbox.2.1, hbox.2.2.1, by linarith, by linarith⟩)
    · refine Or.inl ⟨h3.1.trans (by norm_num), ?_, 0, y, hy, by simp⟩
      rwa [min_eq_left h3.1, hp]
    · refine Or.inr (Or.inl ⟨by linarith [h3.1], ?_, 0, y, hy, by simp⟩)
      rwa [max_eq_left h3.1, hp]

/-! ### Long vertical ends -/

/-- Near a face of its box a framed tangle in normal form near its ends is vertical. -/
theorem exists_collar (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) {z₀ : ℝ}
    (hz₀ : z₀ = 0 ∨ z₀ = S.height) : ∃ δ > 0, ∀ q ∈ S.framing, |q.1.2.2 - z₀| < δ →
      (q.1.1, 0, z₀) ∈ S.carrier ∧ q.1.2.1 = 0 ∧ q.2 = (0, -1, 0) := by
  obtain ⟨δ, hδ, h1⟩ := hv.exists_collar hz₀
  obtain ⟨δ', hδ', h2⟩ := hb.isFlatAt hz₀
  refine ⟨min δ δ', lt_min hδ hδ', fun q hq hz => ?_⟩
  obtain ⟨v, hv⟩ := (KirbySteps.exists_mem_framing_iff S).1 ⟨q.2, hq⟩
  obtain ⟨h3, -, -, e, h4, h5⟩ := h1 _ hv (hz.trans_le (min_le_left _ _))
  refine ⟨?_, h3, h2 q hq (hz.trans_le (min_le_right _ _))⟩
  obtain ⟨v', hv'⟩ := S.toTangleB.exists_endPoint_mem_orientedCarrier e
  rw [← S.toTangleB.image_fst_orientedCarrier]
  refine ⟨_, hv', Prod.ext h5.symm (Prod.ext (S.endPoint_mem_endLines e).2.2.1 h4)⟩

/-- **A framed tangle in place may be stretched**, so that it has long vertical ends. -/
theorem IsPlaced.exists_isCollared (hS : IsPlaced s t m k S) (ζ : ℝ) :
    ∃ S' : FramedTangleB a c, S.FreeEndIsotopic S' ∧ IsPlaced s t m k S' ∧ IsCollared ζ S' ∧
      2 ≤ S'.height := by
  obtain ⟨δ, hδ, h1⟩ := exists_collar hS.hasVerticalEnds hS.hasBlackboardEnds (Or.inl rfl)
  obtain ⟨δ', hδ', h2⟩ := exists_collar hS.hasVerticalEnds hS.hasBlackboardEnds (Or.inr rfl)
  have hh := S.height_pos
  obtain ⟨r, hr, hr1, hr2, hr3⟩ : ∃ r > 0, ζ < r * δ ∧ ζ < r * δ' ∧ 2 ≤ r * S.height := by
    have h3 {x : ℝ} (hx : 0 < x) (z : ℝ) : ∀ᶠ r : ℝ in Filter.atTop, z < r * x :=
      (Filter.tendsto_id.atTop_mul_const hx).eventually_gt_atTop z
    obtain ⟨r, h4, h5, h6, h7⟩ := ((Filter.eventually_gt_atTop 0).and ((h3 hδ ζ).and
      ((h3 hδ' ζ).and (h3 hh 2)))).exists
    exact ⟨r, h4, h5, h6, h7.le⟩
  have hd : ∀ x : ℝ, deriv (fun z : ℝ => r * z) x = r := fun x => by simp
  have hg := FramedTangleB.isIncrDiffeo_const_mul hr
  set S' := S.rescale (fun x => x) (fun z => r * z) TangleB.isIncrDiffeo_id hg rfl (mul_zero _)
    with hS'
  have hh' : S'.height = r * S.height := rfl
  have hcar (x z : ℝ) : (x, 0, r * z) ∈ S'.carrier ↔ (x, 0, z) ∈ S.carrier := by
    have h3 : S'.carrier = (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, r * p.2.2)) '' S.carrier :=
      S.toTangleB.image_carrier_rescale TangleB.isIncrDiffeo_id hg rfl (mul_zero _)
    rw [h3]
    constructor
    · rintro ⟨p, hp, e⟩
      rwa [← show p = (x, 0, z) from Prod.ext (congrArg (·.1) e) (Prod.ext (congrArg (·.2.1) e)
        (mul_left_cancel₀ hr.ne' (congrArg (·.2.2) e)))]
    · exact fun hp => ⟨_, hp, rfl⟩
  have hfr : ∀ q ∈ S'.framing, ∃ q' ∈ S.framing, q = ((q'.1.1, q'.1.2.1, r * q'.1.2.2),
      (q'.2.1, q'.2.2.1, r * q'.2.2.2)) := fun q hq => by
    rw [hS', FramedTangleB.framing_rescale] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    exact ⟨q', hq', by simp [hd]⟩
  have hbox : ∀ q ∈ S.framing, q.1.2.2 ∈ Icc 0 S.height := fun q hq => by
    obtain ⟨v, hv⟩ := (KirbySteps.exists_mem_framing_iff S).1 ⟨q.2, hq⟩
    exact S.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier (q := (q.1, v)) hv
  refine ⟨S', (S.isotopic_rescale _ _ _ _).freeEndIsotopic,
    ⟨TangleB.HasVerticalEnds.rescale hS.hasVerticalEnds TangleB.isIncrDiffeo_id hg rfl
      (mul_zero _), hS.hasBlackboardEnds.rescale _ _ _ _, fun x => ?_, fun x => ?_⟩,
    ⟨fun q hq hz => ?_, fun q hq hz => ?_⟩, hr3⟩
  · rw [← hS.bottom, ← hcar, mul_zero]
  · have h3 (z : ℝ) : !₂[x, 0, z + 1] ∈ upperLegs t (z + 2) 1 ↔
        ∃ i < t, !₂[x, 0, 1] ∈ legs i 1 1 := by
      have h4 : z + 2 - (z + 1) = 1 := by ring
      refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
      · simpa [h4] using h.2
      · show z + 2 - 1 ≤ z + 1
        linarith
      · simpa [h4] using h
    rw [h3, ← h3 S.height, ← hS.top, ← hcar, hh']
  · obtain ⟨q, hq', rfl⟩ := hfr q hq
    have h3 : r * q.1.2.2 ≤ ζ := hz
    obtain ⟨h4, h5, h6⟩ := h1 q hq' <| by
      rw [sub_zero, abs_of_nonneg (hbox q hq').1]
      exact lt_of_mul_lt_mul_left (h3.trans_lt hr1) hr.le
    refine ⟨?_, h5, by simp [h6]⟩
    rw [← hcar, mul_zero] at h4
    exact h4
  · obtain ⟨q, hq', rfl⟩ := hfr q hq
    have h3 : r * S.height - ζ ≤ r * q.1.2.2 := hz
    obtain ⟨h4, h5, h6⟩ := h2 q hq' <| by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hbox q hq').2)]
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (by linarith) hr2) hr.le
    refine ⟨?_, h5, by simp [h6]⟩
    rw [← hcar] at h4
    exact h4

/-- **The bands of the standard form.**  A framed tangle in place with long vertical ends is the
tangle of a relative 2-handlebody in standard form whose framed link is swept out by bands that
follow the legs.  Between the heights `1` and `h - 1` the cores with their framing vectors are those
of the tangle. -/
theorem IsPlaced.exists_followsLegs (hS : IsPlaced s t m k S) (hSc : IsCollared (1 / 10) S) :
    ∃ (W : Handlebody s t) (n : ℕ) (b : Fin n → ℝ × ℝ → W.region.Front), W.IsBuiltFrom m k S ∧
      IsBandFamily (𝓡 3) b ∧ (W.link : Set W.region.Front) = bandSet b ∧
      W.region.FollowsLegs s m t k W.height S.width b ∧
      (∀ p τ ν, W.region.IsFrame id b p τ ν → 1 ≤ p 2 → p 2 ≤ W.height - 1 → ∃ q ∈ S.framing,
        p = boxPoint q.1 ∧ ∃ y > (0 : ℝ), ν = y • !₂[q.2.1, q.2.2.1, q.2.2.2]) ∧
      ∀ q ∈ S.framing, ∃ τ, ∃ y > (0 : ℝ),
        W.region.IsFrame id b (boxPoint q.1) τ (y • !₂[q.2.1, q.2.2.1, q.2.2.2]) := by
  obtain ⟨ε, hε, hthin⟩ := exists_isThin hS.hasBlackboardEnds
  replace hε := hthin ε hε le_rfl
  have hh : 2 < S.height + 2 := by linarith [S.height_pos]
  have hx₀ : boxPoint 0 ∈ (standingBase s m t hh).region.outside :=
    mem_outside_of_between hh (show 3 / 4 < (0 : ℝ) + 1 by norm_num)
      (show (0 : ℝ) + 1 < S.height + 2 - 1 / 4 by linarith)
  obtain ⟨n, b, hb, h1, h2⟩ := hS.exists_transversals hε rfl hh
    ((standingBase s m t hh).region.toFront ⟨_, hx₀⟩)
  have h3 := trace_bandSet_thinBand hε rfl h1 h2 one_pos le_rfl
  rw [thinBand_one, mul_one] at h3
  exact ⟨⟨standingBase s m t hh, ⟨bandSet b, n, b, hb, rfl⟩⟩, n, b, ⟨hS, rfl, rfl, ε, hε, h3⟩, hb,
    rfl, hS.followsLegs hε hSc rfl h1 h2, fun p τ ν hF => hS.exists_mem_framing hε rfl h1 hF,
    fun q hq => hS.exists_isFrame hε rfl hb.1 h1 h2 hq⟩

end FurtherNotions.RelativeHandlebody

end
