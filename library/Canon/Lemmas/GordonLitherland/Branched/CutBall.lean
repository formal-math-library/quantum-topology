/-
The ball cut along the trace of a pushed-in surface.
-/
import Canon.Knot.SpanningSurface
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Knot.SeifertInteriorConnected
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.Convex.Star

/-!
# The ball cut along the trace of a push-in

A surface `F` in `ℝ³` is pushed into the ball to the depth `f`.  The cut is the set of the points
`ρ σ(x)` with `x` in `F` and `1 - f x ≤ ρ ≤ 1` that the push runs through; its part with
`ρ = 1 - f x` is the pushed surface.  What is left of the ball is star-shaped about its centre,
also after adding the pushed surface.

## Main definitions

* `Knot.GordonLitherland.cutSet`, `Knot.GordonLitherland.branchSet`,
  `Knot.GordonLitherland.cutBall`: the cut, the pushed surface, and the cut ball.
* `Knot.GordonLitherland.radialPoint`: the point of `ℝ³` in the direction of a point of `ℝ⁴`.
* `Knot.GordonLitherland.IsDepth`: a continuous depth.

## Main results

* `Knot.GordonLitherland.starConvex_cutBall_union_branchSet`,
  `Knot.GordonLitherland.IsDepth.starConvex_cutBall`.
* `Knot.GordonLitherland.IsDepth.isPreconnected_cutSet_diff`: the cut without the pushed surface
  is connected.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Knot.GordonLitherland

/-- The point of `ℝ³` under the direction of the point `y` of `ℝ⁴`. -/
def radialPoint (y : E4) : E3 := stereoProj (‖y‖⁻¹ • y)

/-- The cut: the trace of the push of `F` to the depth `f`. -/
def cutSet (F : Set E3) (f : E3 → ℝ) : Set E4 :=
  (fun p : E3 × ℝ => p.2 • (stereoInv p.1 : E4)) ''
    {p : E3 × ℝ | p.1 ∈ F ∧ 1 - f p.1 ≤ p.2 ∧ p.2 ≤ 1}

/-- The surface pushed to the depth `f`. -/
def branchSet (F : Set E3) (f : E3 → ℝ) : Set E4 :=
  (fun x => (1 - f x) • (stereoInv x : E4)) '' F

/-- The closed ball without the cut. -/
def cutBall (F : Set E3) (f : E3 → ℝ) : Set E4 := closedBall 0 1 \ cutSet F f

/-- The function `f` is a depth for pushing `F` off its edge `C`. -/
structure IsDepth (F C : Set E3) (f : E3 → ℝ) : Prop where
  /-- The edge lies in the surface. -/
  subset : C ⊆ F
  /-- The depth is continuous. -/
  continuous : Continuous f
  /-- The edge stays. -/
  eq_zero : ∀ p ∈ C, f p = 0
  /-- The rest of the surface goes into the interior, short of the centre. -/
  mem_Ioo : ∀ p ∈ F \ C, f p ∈ Ioo (0 : ℝ) 1

variable {F C : Set E3} {f : E3 → ℝ}

/-- The norm of a point on a ray. -/
theorem norm_smul_stereoInv {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E3) : ‖ρ • (stereoInv x : E4)‖ = ρ := by
  rw [norm_smul, Real.norm_of_nonneg hρ, mem_sphere_zero_iff_norm.1 (stereoInv x).2, mul_one]

/-- The radial point of a point on a ray. -/
theorem radialPoint_smul {ρ : ℝ} (hρ : 0 < ρ) (x : E3) :
    radialPoint (ρ • (stereoInv x : E4)) = x := by
  rw [radialPoint, norm_smul_stereoInv hρ.le, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul,
    stereoProj_stereoInv]

/-- Points on two rays are equal only when their data are. -/
theorem smul_stereoInv_inj {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 ≤ ρ') {x x' : E3}
    (h : ρ • (stereoInv x : E4) = ρ' • (stereoInv x' : E4)) : ρ = ρ' ∧ x = x' := by
  have he : ρ = ρ' := by simpa [norm_smul_stereoInv, hρ.le, hρ'] using congrArg norm h
  subst he
  exact ⟨rfl, by simpa [radialPoint_smul hρ] using congrArg radialPoint h⟩

/-- The branch set lies in the cut. -/
theorem branchSet_subset_cutSet (hf : ∀ x ∈ F, 0 ≤ f x) : branchSet F f ⊆ cutSet F f := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(x, 1 - f x), ⟨hx, le_rfl, by linarith [hf x hx]⟩, rfl⟩

namespace IsDepth

variable (h : IsDepth F C f)
include h

/-- The depth is at least `0` and less than `1`. -/
theorem mem_Ico {x : E3} (hx : x ∈ F) : f x ∈ Ico (0 : ℝ) 1 := by
  by_cases hC : x ∈ C
  · simp [h.eq_zero x hC]
  · exact ⟨(h.mem_Ioo x ⟨hx, hC⟩).1.le, (h.mem_Ioo x ⟨hx, hC⟩).2⟩

/-- The radius of a point of the cut is positive. -/
theorem pos_of_le {x : E3} (hx : x ∈ F) {ρ : ℝ} (hρ : 1 - f x ≤ ρ) : 0 < ρ := by
  linarith [(h.mem_Ico hx).2]

/-- The points of the cut. -/
theorem mem_cutSet_iff {y : E4} : y ∈ cutSet F f ↔
    ∃ x ∈ F, 1 - f x ≤ ‖y‖ ∧ ‖y‖ ≤ 1 ∧ y = ‖y‖ • (stereoInv x : E4) := by
  constructor
  · rintro ⟨⟨x, ρ⟩, ⟨hx, h1, h2⟩, rfl⟩
    rw [norm_smul_stereoInv (h.pos_of_le hx h1).le]
    exact ⟨x, hx, h1, h2, rfl⟩
  · rintro ⟨x, hx, h1, h2, he⟩
    exact ⟨(x, ‖y‖), ⟨hx, h1, h2⟩, he.symm⟩

/-- A point on a ray is in the cut exactly when it is between the surface and the sphere. -/
theorem smul_mem_cutSet_iff {ρ : ℝ} (hρ : 0 < ρ) {x : E3} :
    ρ • (stereoInv x : E4) ∈ cutSet F f ↔ x ∈ F ∧ 1 - f x ≤ ρ ∧ ρ ≤ 1 := by
  constructor
  · rintro ⟨⟨x', ρ'⟩, ⟨hx, h1, h2⟩, he⟩
    obtain ⟨rfl, rfl⟩ := smul_stereoInv_inj (h.pos_of_le hx h1) hρ.le he
    exact ⟨hx, h1, h2⟩
  · rintro ⟨hx, h1, h2⟩
    exact ⟨(x, ρ), ⟨hx, h1, h2⟩, rfl⟩

/-- A point on a ray is on the pushed surface exactly when it is at the depth. -/
theorem smul_mem_branchSet_iff {ρ : ℝ} (hρ : 0 < ρ) {x : E3} :
    ρ • (stereoInv x : E4) ∈ branchSet F f ↔ x ∈ F ∧ ρ = 1 - f x := by
  constructor
  · rintro ⟨x', hx, he⟩
    obtain ⟨h1, rfl⟩ := smul_stereoInv_inj (h.pos_of_le hx le_rfl) hρ.le he
    exact ⟨hx, h1.symm⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- The cut is compact. -/
theorem isCompact_cutSet (hF : IsCompact F) : IsCompact (cutSet F f) := by
  refine IsCompact.image ?_ ((continuous_snd).smul
    (continuous_subtype_val.comp (continuous_stereoInv.comp continuous_fst)))
  refine (hF.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset ?_
    fun p hp => ⟨hp.1, (h.pos_of_le hp.1 hp.2.1).le, hp.2.2⟩
  have hcf := h.continuous
  simp only [Set.ofPred_and]
  exact (hF.isClosed.preimage continuous_fst).inter
    ((isClosed_le (by fun_prop) continuous_snd).inter (isClosed_le continuous_snd continuous_const))

/-- The centre is not in the cut. -/
theorem zero_notMem_cutSet : (0 : E4) ∉ cutSet F f := fun h0 => by
  obtain ⟨x, hx, h1, -⟩ := h.mem_cutSet_iff.1 h0
  simpa using h.pos_of_le hx h1

/-- The cut lies in the ball. -/
theorem cutSet_subset_closedBall : cutSet F f ⊆ closedBall 0 1 := fun y hy => by
  obtain ⟨x, -, -, h2, -⟩ := h.mem_cutSet_iff.1 hy
  simpa using h2

/-- The centre is in the cut ball. -/
theorem zero_mem_cutBall : (0 : E4) ∈ cutBall F f := ⟨by simp, h.zero_notMem_cutSet⟩

/-- Shrinking a point towards the centre takes it off the cut, unless it was above the pushed
surface. -/
theorem smul_notMem_cutSet {y : E4} (hy : y ∈ closedBall (0 : E4) 1)
    (hoff : y ∈ cutSet F f → y ∈ branchSet F f) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    t • y ∉ cutSet F f := by
  intro hc
  obtain ⟨x, hx, h1, -, he⟩ := h.mem_cutSet_iff.1 hc
  have hn : ‖t • y‖ = t * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
  have hpos := h.pos_of_le hx h1
  have ht0 : 0 < t := ht.lt_of_ne (by rintro rfl; simp at hpos)
  have hy' : y = ‖y‖ • (stereoInv x : E4) := by
    apply smul_right_injective E4 ht0.ne'
    simp only
    rw [smul_smul, ← hn]
    exact he
  have hb : y ∈ branchSet F f := hoff (h.mem_cutSet_iff.2
    ⟨x, hx, by nlinarith [norm_nonneg y], by simpa using hy, hy'⟩)
  obtain ⟨x', hx', he'⟩ := hb
  obtain ⟨h2, rfl⟩ := smul_stereoInv_inj (h.pos_of_le hx' le_rfl) (norm_nonneg _) (he'.trans hy')
  rw [h2] at h1
  nlinarith [h.pos_of_le hx' le_rfl]

/-- The cut ball is star-shaped about the centre. -/
theorem starConvex_cutBall : StarConvex ℝ 0 (cutBall F f) := by
  rw [starConvex_zero_iff]
  rintro y ⟨hy, hyc⟩ t ht0 ht1
  rcases ht1.eq_or_lt with rfl | ht1
  · rw [one_smul]
    exact ⟨hy, hyc⟩
  exact ⟨mem_closedBall_zero_iff.2 ((norm_smul t y).le.trans (mul_le_one₀
    (by rw [Real.norm_of_nonneg ht0]; exact ht1.le) (norm_nonneg _) (by simpa using hy))),
    h.smul_notMem_cutSet hy (fun hc => absurd hc hyc) ht0 ht1⟩

/-- A point of the cut off the pushed surface. -/
theorem exists_of_mem_cutSet_diff {y : E4} (hy : y ∈ cutSet F f \ branchSet F f) :
    ∃ x ∈ F \ C, 1 - f x < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ y = ‖y‖ • (stereoInv x : E4) := by
  obtain ⟨x, hx, h1, h2, he⟩ := h.mem_cutSet_iff.1 hy.1
  have hlt : 1 - f x < ‖y‖ := h1.lt_of_ne fun e => hy.2 ⟨x, hx, by
    show (1 - f x) • _ = y
    rw [e]
    exact he.symm⟩
  exact ⟨x, ⟨hx, fun hC => by rw [h.eq_zero x hC] at hlt; linarith⟩, hlt, h2, he⟩

/-- **The cut without the pushed surface is connected.** -/
theorem isPreconnected_cutSet_diff (hconn : IsPreconnected (F \ C)) :
    IsPreconnected (cutSet F f \ branchSet F f) := by
  have e : cutSet F f \ branchSet F f =
      (fun p : E3 × ℝ => (1 - f p.1 + p.2 * f p.1) • (stereoInv p.1 : E4)) ''
        ((F \ C) ×ˢ Ioc (0 : ℝ) 1) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, h1, h2, he⟩ := h.exists_of_mem_cutSet_diff hy
      obtain ⟨hf0, -⟩ := h.mem_Ioo x hx
      refine ⟨(x, (‖y‖ - (1 - f x)) / f x), ⟨hx, div_pos (by linarith) hf0,
        (div_le_one hf0).2 (by linarith)⟩, ?_⟩
      simp only
      rw [div_mul_cancel₀ _ hf0.ne', add_sub_cancel]
      exact he.symm
    · rintro ⟨⟨x, s⟩, ⟨hx, hs0, hs1⟩, rfl⟩
      obtain ⟨hf0, hf1⟩ := h.mem_Ioo x hx
      have hp : 0 < 1 - f x + s * f x := by nlinarith
      refine ⟨(h.smul_mem_cutSet_iff hp).2 ⟨hx.1, by nlinarith, by nlinarith⟩, fun hb => ?_⟩
      have := ((h.smul_mem_branchSet_iff hp).1 hb).2
      nlinarith
  rw [e]
  have hcf := h.continuous
  exact (hconn.prod isPreconnected_Ioc).image _ ((by fun_prop :
    Continuous fun p : E3 × ℝ => 1 - f p.1 + p.2 * f p.1).smul (continuous_subtype_val.comp
      (continuous_stereoInv.comp continuous_fst))).continuousOn

end IsDepth

/-- The cut ball with the pushed surface is star-shaped about the centre. -/
theorem starConvex_cutBall_union_branchSet (h : IsDepth F C f) :
    StarConvex ℝ 0 (cutBall F f ∪ branchSet F f) := by
  rw [starConvex_zero_iff]
  rintro y hy t ht0 ht1
  rcases ht1.eq_or_lt with rfl | ht1
  · rwa [one_smul]
  have hball : y ∈ closedBall (0 : E4) 1 := hy.elim (fun hy => hy.1) fun hy =>
    h.cutSet_subset_closedBall (branchSet_subset_cutSet (fun x hx => (h.mem_Ico hx).1) hy)
  refine Or.inl ⟨mem_closedBall_zero_iff.2 ((norm_smul t y).le.trans (mul_le_one₀
    (by rw [Real.norm_of_nonneg ht0]; exact ht1.le) (norm_nonneg _) (by simpa using hball))),
    h.smul_notMem_cutSet hball (fun hc => hy.resolve_left fun hy => hy.2 hc) ht0 ht1⟩

/-- A push-in has a depth. -/
theorem exists_isDepth {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {F' : Set E4}
    (hF : L.IsSpanningSurface F) (h : L.IsPushedIn F F') :
    ∃ f : E3 → ℝ, ContDiff ℝ ∞ f ∧ IsDepth F L.carrier f ∧ F' = branchSet F f := by
  obtain ⟨f, hf, h0, h1, -, h2⟩ := h
  refine ⟨f, hf, ⟨fun p hp => ?_, hf.continuous, h0, h1⟩, h2⟩
  obtain ⟨φ, -, hps, hφF, hφC⟩ := hF.2.2.2 p hp
  have hpC := hφC ▸ mem_image_of_mem φ (show p ∈ φ.source ∩ L.carrier from ⟨hps, hp⟩)
  obtain ⟨q, ⟨hq, hqF⟩, he⟩ : φ p ∈ φ '' (φ.source ∩ F) := by
    rw [hφF]
    exact ⟨φ.map_source hps, hpC.2.1, hpC.2.2.ge⟩
  rwa [φ.injOn hq hps he] at hqF

end Knot.GordonLitherland
