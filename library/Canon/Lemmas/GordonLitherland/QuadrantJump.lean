/-
The jump of a potential across a crossing circle, between the two quadrants of one colour.
-/
import Canon.Lemmas.GordonLitherland.JumpSum
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.GordonLitherland.Potential

/-!
# Jumps between opposite quadrants

Near a point of a circle in which the surfaces `F` and `S` cross, the colour `C` fills two
opposite quadrants of a chart.  A circle-valued function `Φ` that is continuous near the point and
has a real potential `f` on `C` has a lift `θ` near the point, and `f - θ` is a constant on each
of the quadrants.  The difference of the two constants is the jump of the potential.

## Main definitions

* `Knot.GordonLitherland.IsCrossingChart`: a chart with convex range in which the surfaces are
  two coordinate planes and the colours are the quadrant pairs.
* `Knot.GordonLitherland.IsPotentialOn`, `Knot.GordonLitherland.IsQuadrantJump`.

## Main results

* `Knot.GordonLitherland.IsCrossingChart.exists_isQuadrantJump`,
  `Knot.GordonLitherland.IsQuadrantJump.liftIncrease_eq`.
* `Knot.GordonLitherland.IsQuadrantJump.mul_eq_mul`: the product of two jumps does not depend on
  the chart.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace AddCircle

variable {p : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a nonempty convex set a continuous circle-valued function has a real lift. -/
theorem exists_continuousOn_lift_convex {U : Set E} (hU : Convex ℝ U) (hne : U.Nonempty)
    {Φ : E → AddCircle p} (hΦ : ContinuousOn Φ U) :
    ∃ θ : E → ℝ, ContinuousOn θ U ∧ ∀ y ∈ U, (θ y : AddCircle p) = Φ y := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have : ContractibleSpace U := hU.contractibleSpace ⟨x₀, hx₀⟩
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (Φ x₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe p).existsUnique_continuousMap_lifts
    ⟨fun y : U => Φ y, continuousOn_iff_continuous_domRestrict.1 hΦ⟩ (a₀ := ⟨x₀, hx₀⟩) (e₀ := r) hr
  have hres : U.domRestrict (fun y => if h : y ∈ U then F ⟨y, h⟩ else 0) = F :=
    funext fun y => dif_pos y.2
  refine ⟨fun y => if h : y ∈ U then F ⟨y, h⟩ else 0, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, hres]
    exact F.continuous
  · simp only [dif_pos hy]
    exact congrFun hF ⟨y, hy⟩

end AddCircle

namespace Knot.GordonLitherland

/-- The chart `φ` of space, with convex range, shows the surfaces `F` and `S` as the planes
`y₀ = 0` and `y₁ = 0`, the circles `X` as their line of intersection, and the colours `B` and `C`
as the quadrants with `y₀ y₁ < 0` and with `0 < y₀ y₁`. -/
structure IsCrossingChart (F S X B C : Set E3) (φ : OpenPartialHomeomorph E3 E3) : Prop where
  /-- The chart belongs to the smooth structure. -/
  mem_maximalAtlas : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3
  /-- The range of the chart is convex. -/
  convex_target : Convex ℝ φ.target
  /-- The first surface is the plane `y₀ = 0`. -/
  mem_left_iff : ∀ q ∈ φ.source, q ∈ F ↔ φ q 0 = 0
  /-- The second surface is the plane `y₁ = 0`. -/
  mem_right_iff : ∀ q ∈ φ.source, q ∈ S ↔ φ q 1 = 0
  /-- The circles are the line of intersection. -/
  mem_circles_iff : ∀ q ∈ φ.source, q ∈ X ↔ φ q 0 = 0 ∧ φ q 1 = 0
  /-- The second colour fills the quadrants where the coordinates have one sign. -/
  mem_colour_iff : ∀ q ∈ φ.source, q ∈ C ↔ 0 < φ q 0 * φ q 1
  /-- The first colour fills the other two quadrants. -/
  mem_other_colour_iff : ∀ q ∈ φ.source, q ∈ B ↔ φ q 0 * φ q 1 < 0

/-- The real function `f` is a potential of the circle-valued function `Φ` on `C`. -/
def IsPotentialOn {p : ℝ} (C : Set E3) (Φ : E3 → AddCircle p) (f : E3 → ℝ) : Prop :=
  ContinuousOn f C ∧ ∀ q ∈ C, (f q : AddCircle p) = Φ q

/-- The number `g` is the difference of the constants `f - θ` on the quadrant where both
coordinates are positive and on the opposite one, for every lift `θ` of `Φ` on the chart. -/
def IsQuadrantJump {p : ℝ} (Φ : E3 → AddCircle p) (f : E3 → ℝ)
    (φ : OpenPartialHomeomorph E3 E3) (g : ℝ) : Prop :=
  ∀ θ : E3 → ℝ, ContinuousOn θ φ.source → (∀ q ∈ φ.source, (θ q : AddCircle p) = Φ q) →
    ∀ q ∈ φ.source, ∀ q' ∈ φ.source, 0 < φ q 0 → 0 < φ q 1 → φ q' 0 < 0 → φ q' 1 < 0 →
      f q - θ q - (f q' - θ q') = g

variable {F S X B C : Set E3} {φ φ' : OpenPartialHomeomorph E3 E3} {p : ℝ}
  {Φ Φ₁ Φ₂ : E3 → AddCircle p} {f f₁ f₂ : E3 → ℝ} {g g₁ g₂ g₁' g₂' : ℝ}

/-- The domain of a chart with convex range is preconnected. -/
theorem IsCrossingChart.isPreconnected_source (h : IsCrossingChart F S X B C φ) :
    IsPreconnected φ.source := by
  rw [← φ.symm_image_target_eq_source]
  exact h.convex_target.isPreconnected.image _ φ.continuousOn_symm

/-- A quadrant of the chart is preconnected. -/
theorem IsCrossingChart.isPreconnected_quadrant (h : IsCrossingChart F S X B C φ) (σ : ℝ) :
    IsPreconnected (φ.symm '' (φ.target ∩ {y | 0 < σ * y 0 ∧ 0 < σ * y 1})) := by
  have hc : Convex ℝ {y : E3 | 0 < σ * y 0 ∧ 0 < σ * y 1} := by
    refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb _ => ?_
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
      mul_left_comm σ]
    exact ⟨add_pos (mul_pos ha hx.1) (mul_pos hb hy.1), add_pos (mul_pos ha hx.2) (mul_pos hb hy.2)⟩
  exact (h.convex_target.inter hc).isPreconnected.image _
    (φ.continuousOn_symm.mono inter_subset_left)

/-- A lift on the domain of the chart exists. -/
theorem IsCrossingChart.exists_lift (h : IsCrossingChart F S X B C φ)
    (hΦ : ContinuousOn Φ φ.source) :
    ∃ θ : E3 → ℝ, ContinuousOn θ φ.source ∧ ∀ q ∈ φ.source, (θ q : AddCircle p) = Φ q := by
  rcases φ.target.eq_empty_or_nonempty with hT | hT
  · refine ⟨fun _ => 0, continuousOn_const, fun q hq => ?_⟩
    have := φ.map_source hq
    rw [hT] at this
    exact this.elim
  obtain ⟨θ, hθ, hlift⟩ := AddCircle.exists_continuousOn_lift_convex (p := p) h.convex_target hT
    (Φ := fun y => Φ (φ.symm y)) (hΦ.comp φ.continuousOn_symm φ.mapsTo_symm)
  exact ⟨fun q => θ (φ q), hθ.comp φ.continuousOn φ.mapsTo, fun q hq => by
    rw [hlift _ (φ.map_source hq), φ.left_inv hq]⟩

/-- On one quadrant of the colour the potential differs from a lift by a constant. -/
theorem IsCrossingChart.sub_eq_sub_of_mem_quadrant (h : IsCrossingChart F S X B C φ)
    (hf : IsPotentialOn C Φ f) {θ : E3 → ℝ} (hθ : ContinuousOn θ φ.source)
    (hlift : ∀ q ∈ φ.source, (θ q : AddCircle p) = Φ q) {σ : ℝ} {q q' : E3} (hq : q ∈ φ.source)
    (hq' : q' ∈ φ.source) (h0 : 0 < σ * φ q 0) (h1 : 0 < σ * φ q 1) (h0' : 0 < σ * φ q' 0)
    (h1' : 0 < σ * φ q' 1) : f q - θ q = f q' - θ q' := by
  set Q := φ.symm '' (φ.target ∩ {y | 0 < σ * y 0 ∧ 0 < σ * y 1})
  have hsub : Q ⊆ φ.source ∩ C := by
    rintro _ ⟨y, ⟨hy, hy0, hy1⟩, rfl⟩
    refine ⟨φ.map_target hy, (h.mem_colour_iff _ (φ.map_target hy)).2 ?_⟩
    rw [φ.right_inv hy]
    nlinarith [mul_pos hy0 hy1, sq_nonneg σ]
  have hmem : ∀ {z}, z ∈ φ.source → 0 < σ * φ z 0 → 0 < σ * φ z 1 → z ∈ Q :=
    fun {z} hz hz0 hz1 => ⟨φ z, ⟨φ.map_source hz, hz0, hz1⟩, φ.left_inv hz⟩
  exact AddCircle.sub_eq_sub_of_coe_sub_eq (p := p) (c := 0) (h.isPreconnected_quadrant σ)
    (hf.1.mono fun z hz => (hsub hz).2) (hθ.mono fun z hz => (hsub hz).1)
    (fun z hz => by rw [hf.2 z (hsub hz).2, hlift z (hsub hz).1, sub_self])
    (hmem hq h0 h1) (hmem hq' h0' h1')

/-- Two lifts on the chart differ by a constant. -/
theorem IsCrossingChart.lift_sub_eq (h : IsCrossingChart F S X B C φ) {θ θ' : E3 → ℝ}
    (hθ : ContinuousOn θ φ.source) (hlift : ∀ q ∈ φ.source, (θ q : AddCircle p) = Φ q)
    (hθ' : ContinuousOn θ' φ.source) (hlift' : ∀ q ∈ φ.source, (θ' q : AddCircle p) = Φ q)
    {q q' : E3} (hq : q ∈ φ.source) (hq' : q' ∈ φ.source) : θ q - θ' q = θ q' - θ' q' :=
  AddCircle.sub_eq_sub_of_coe_sub_eq (p := p) (c := 0) h.isPreconnected_source hθ hθ'
    (fun z hz => by rw [hlift z hz, hlift' z hz, sub_self]) hq hq'

/-- **The jump exists.** -/
theorem IsCrossingChart.exists_isQuadrantJump (h : IsCrossingChart F S X B C φ)
    (hΦ : ContinuousOn Φ φ.source) (hf : IsPotentialOn C Φ f) :
    ∃ g, IsQuadrantJump Φ f φ g := by
  by_cases hne : ∃ q ∈ φ.source, ∃ q' ∈ φ.source,
      0 < φ q 0 ∧ 0 < φ q 1 ∧ φ q' 0 < 0 ∧ φ q' 1 < 0
  · obtain ⟨θ₀, hθ₀, hlift₀⟩ := h.exists_lift hΦ
    obtain ⟨a, ha, b, hb, ha0, ha1, hb0, hb1⟩ := hne
    refine ⟨f a - θ₀ a - (f b - θ₀ b), fun θ hθ hlift q hq q' hq' h0 h1 h0' h1' => ?_⟩
    have e1 := h.sub_eq_sub_of_mem_quadrant hf hθ hlift (σ := 1) hq ha (by linarith) (by linarith)
      (by linarith) (by linarith)
    have e2 := h.sub_eq_sub_of_mem_quadrant hf hθ hlift (σ := -1) hq' hb (by linarith)
      (by linarith) (by linarith) (by linarith)
    have e3 := h.lift_sub_eq hθ hlift hθ₀ hlift₀ ha hb
    linarith
  · exact ⟨0, fun θ _ _ q hq q' hq' h0 h1 h0' h1' =>
      absurd ⟨q, hq, q', hq', h0, h1, h0', h1'⟩ hne⟩

/-- **The increase along a path through the chart.**  From a negative quadrant to a positive one
the increase is the change of the potential less the jump; within one quadrant it is the change
of the potential. -/
theorem IsQuadrantJump.liftIncrease_eq (hg : IsQuadrantJump Φ f φ g)
    (h : IsCrossingChart F S X B C φ) (hΦ : ContinuousOn Φ φ.source) {z : ℝ → E3} {a b : ℝ}
    (hz : ContinuousOn z (uIcc a b)) (hmem : MapsTo z (uIcc a b) φ.source) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ha0 : σ * φ (z a) 0 < 0) (ha1 : σ * φ (z a) 1 < 0)
    (hb0 : 0 < σ * φ (z b) 0) (hb1 : 0 < σ * φ (z b) 1) :
    AddCircle.liftIncrease (fun t => Φ (z t)) a b = f (z b) - f (z a) - σ * g := by
  obtain ⟨θ, hθ, hlift⟩ := h.exists_lift hΦ
  rw [AddCircle.liftIncrease_comp_eq (c := 0) hθ (fun q hq => by rw [hlift q hq, add_zero]) hz
    hmem]
  rcases hσ with rfl | rfl
  · have := hg θ hθ hlift (z b) (hmem right_mem_uIcc) (z a) (hmem left_mem_uIcc) (by linarith)
      (by linarith) (by linarith) (by linarith)
    linarith
  · have := hg θ hθ hlift (z a) (hmem left_mem_uIcc) (z b) (hmem right_mem_uIcc) (by linarith)
      (by linarith) (by linarith) (by linarith)
    linarith

/-- Every neighbourhood of a crossing point meets both quadrants of the colour. -/
theorem IsCrossingChart.exists_mem_quadrant (h : IsCrossingChart F S X B C φ) {x : E3}
    (hx : x ∈ φ.source) (hxX : x ∈ X) {V : Set E3} (hV : V ∈ 𝓝 x) (σ : ℝ) (hσ : σ ≠ 0) :
    ∃ q ∈ V ∩ φ.source, 0 < σ * φ q 0 ∧ 0 < σ * φ q 1 := by
  obtain ⟨h0, h1⟩ := (h.mem_circles_iff x hx).1 hxX
  set d : E3 := EuclideanSpace.single 0 σ + EuclideanSpace.single 1 σ with hd
  have hline : Tendsto (fun s : ℝ => φ x + s • d) (𝓝 0) (𝓝 (φ x)) := by
    have : Continuous fun s : ℝ => φ x + s • d := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), φ x + s • d ∈ φ.target ∧ φ.symm (φ x + s • d) ∈ V :=
    (hline.eventually (φ.open_target.mem_nhds (φ.map_source hx))).and
      (hline.eventually ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds
        (by rwa [φ.left_inv hx])))
  obtain ⟨s, ⟨hs, hsV⟩, hs0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨φ.symm (φ x + s • d), ⟨hsV, φ.map_target hs⟩, ?_⟩
  rw [φ.right_inv hs]
  have hsq : 0 < σ * σ := mul_self_pos.2 hσ
  constructor <;> simp [hd, h0, h1] <;> nlinarith [mul_pos (show (0 : ℝ) < s from hs0) hsq]

/-- For two points of the colour in the chart the difference of the potential less the lift is
`0`, `1` or `-1` times the jump, the same multiple for all potentials. -/
theorem IsCrossingChart.exists_sub_eq_mul (h : IsCrossingChart F S X B C φ) {a b : E3}
    (ha : a ∈ φ.source) (hb : b ∈ φ.source) (haC : a ∈ C) (hbC : b ∈ C) :
    ∃ k : ℝ, (k ^ 2 = 0 ∨ k ^ 2 = 1) ∧ ∀ (Φ : E3 → AddCircle p) (f θ : E3 → ℝ) (g : ℝ),
      IsPotentialOn C Φ f → IsQuadrantJump Φ f φ g → ContinuousOn θ φ.source →
      (∀ q ∈ φ.source, (θ q : AddCircle p) = Φ q) → f a - θ a - (f b - θ b) = k * g := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos ((h.mem_colour_iff a ha).1 haC) with
    ⟨i, j⟩ | ⟨i, j⟩ <;>
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos ((h.mem_colour_iff b hb).1 hbC) with
      ⟨i', j'⟩ | ⟨i', j'⟩
  · refine ⟨0, Or.inl (by norm_num), fun Φ f θ g hf _ hθ hl => ?_⟩
    rw [zero_mul, sub_eq_zero]
    exact h.sub_eq_sub_of_mem_quadrant hf hθ hl (σ := 1) ha hb (by linarith) (by linarith)
      (by linarith) (by linarith)
  · exact ⟨1, Or.inr (by norm_num), fun Φ f θ g _ hg hθ hl => by
      rw [one_mul]; exact hg θ hθ hl a ha b hb i j i' j'⟩
  · refine ⟨-1, Or.inr (by norm_num), fun Φ f θ g _ hg hθ hl => ?_⟩
    have := hg θ hθ hl b hb a ha i' j' i j
    linarith
  · refine ⟨0, Or.inl (by norm_num), fun Φ f θ g hf _ hθ hl => ?_⟩
    rw [zero_mul, sub_eq_zero]
    exact h.sub_eq_sub_of_mem_quadrant hf hθ hl (σ := -1) ha hb (by linarith) (by linarith)
      (by linarith) (by linarith)

/-- Near a common point, the jumps in one chart are one multiple of those in another. -/
theorem IsCrossingChart.exists_jump_eq_mul (h : IsCrossingChart F S X B C φ)
    (h' : IsCrossingChart F S X B C φ') {x : E3} (hx : x ∈ φ.source) (hx' : x ∈ φ'.source)
    (hxX : x ∈ X) :
    ∃ k : ℝ, (k ^ 2 = 0 ∨ k ^ 2 = 1) ∧ ∀ (Φ : E3 → AddCircle p) (f : E3 → ℝ) (g g' : ℝ),
      ContinuousOn Φ φ.source → ContinuousOn Φ φ'.source → IsPotentialOn C Φ f →
      IsQuadrantJump Φ f φ g → IsQuadrantJump Φ f φ' g' → g' = k * g := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (φ.open_source.mem_nhds hx) (φ'.open_source.mem_nhds hx'))
  obtain ⟨a, ⟨haV, ha⟩, a0, a1⟩ :=
    h'.exists_mem_quadrant hx' hxX (Metric.ball_mem_nhds x hε) 1 one_ne_zero
  obtain ⟨b, ⟨hbV, hb⟩, b0, b1⟩ :=
    h'.exists_mem_quadrant hx' hxX (Metric.ball_mem_nhds x hε) (-1) (by norm_num)
  simp only [one_mul] at a0 a1
  simp only [neg_mul, one_mul, neg_pos] at b0 b1
  obtain ⟨k, hk, hval⟩ := h.exists_sub_eq_mul (p := p) (hball haV).1 (hball hbV).1
    ((h'.mem_colour_iff a ha).2 (mul_pos a0 a1))
    ((h'.mem_colour_iff b hb).2 (mul_pos_of_neg_of_neg b0 b1))
  refine ⟨k, hk, fun Φ f g g' hΦ hΦ' hf hg hg' => ?_⟩
  obtain ⟨θ, hθ, hl⟩ := h.exists_lift hΦ
  obtain ⟨θ', hθ', hl'⟩ := h'.exists_lift hΦ'
  have e := hval Φ f θ g hf hg hθ hl
  have e' := hg' θ' hθ' hl' a ha b hb a0 a1 b0 b1
  have s := AddCircle.sub_eq_sub_of_coe_sub_eq (p := p) (c := 0) (convex_ball x ε).isPreconnected
    (hθ.mono fun z hz => (hball hz).1) (hθ'.mono fun z hz => (hball hz).2)
    (fun z hz => by rw [hl z (hball hz).1, hl' z (hball hz).2, sub_self]) haV hbV
  linarith

/-- **The product of two jumps does not depend on the chart.** -/
theorem IsQuadrantJump.mul_eq_mul (h : IsCrossingChart F S X B C φ)
    (h' : IsCrossingChart F S X B C φ') {x : E3} (hx : x ∈ φ.source) (hx' : x ∈ φ'.source)
    (hxX : x ∈ X) (hΦ₁ : ContinuousOn Φ₁ φ.source) (hΦ₁' : ContinuousOn Φ₁ φ'.source)
    (hΦ₂ : ContinuousOn Φ₂ φ.source) (hΦ₂' : ContinuousOn Φ₂ φ'.source)
    (hf₁ : IsPotentialOn C Φ₁ f₁) (hf₂ : IsPotentialOn C Φ₂ f₂)
    (hg₁ : IsQuadrantJump Φ₁ f₁ φ g₁) (hg₂ : IsQuadrantJump Φ₂ f₂ φ g₂)
    (hg₁' : IsQuadrantJump Φ₁ f₁ φ' g₁') (hg₂' : IsQuadrantJump Φ₂ f₂ φ' g₂') :
    g₁ * g₂ = g₁' * g₂' := by
  obtain ⟨k, hk, hv⟩ := h.exists_jump_eq_mul (p := p) h' hx hx' hxX
  obtain ⟨k', -, hv'⟩ := h'.exists_jump_eq_mul (p := p) h hx' hx hxX
  have e₁ := hv Φ₁ f₁ g₁ g₁' hΦ₁ hΦ₁' hf₁ hg₁ hg₁'
  have e₂ := hv Φ₂ f₂ g₂ g₂' hΦ₂ hΦ₂' hf₂ hg₂ hg₂'
  have d₁ := hv' Φ₁ f₁ g₁' g₁ hΦ₁' hΦ₁ hf₁ hg₁' hg₁
  rcases hk with hk | hk
  · obtain rfl : g₁' = 0 := by rw [e₁, eq_zero_of_pow_eq_zero hk, zero_mul]
    rw [d₁, mul_zero, zero_mul, zero_mul]
  · rw [e₁, e₂]
    linear_combination (-(g₁ * g₂)) * hk

end Knot.GordonLitherland
