/-
The periodic domain dual to a map to the circle.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.SideLift

/-!
# The domain dual to a map to the circle

A map `θ` from a sutured manifold to the circle that is `1` on the boundary has a dual domain on
every balanced diagram: its multiplicity at a point of the surface is the winding number of `θ`
along the trajectory through the point.  It is the difference of the two real lifts of `θ` on the
surface, one off the lower and one off the upper circles, that tend to zero at its ends.

## Main definitions

* `FurtherNotions.SuturedTransfer.IsEndLift D θ C f`: `f` is the lift of `θ` off the curves `C`.
* `FurtherNotions.SuturedTransfer.IsDualDomain D θ P`: `P` is the domain dual to `θ`.

## Main results

* `FurtherNotions.SuturedTransfer.exists_isDualDomain`: every such map has a dual domain.
* `FurtherNotions.SuturedTransfer.IsDualDomain.eq`: it is unique off the circles.
* `FurtherNotions.SuturedTransfer.IsDualDomain.isPeriodicDomain`: it is a periodic domain.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology Sutured Manifold3

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The function `f` on the surface of the diagram is, off the closed set `C`, the real lift of `θ`
that tends to zero at the ends of the surface. -/
def IsEndLift (D : BalancedDiagram γ) (θ : C(M, Circle)) (C : Set D.Surface) (f : D.Surface → ℝ) :
    Prop :=
  ContinuousOn f Cᶜ ∧ (∀ z ∉ C, Circle.exp (2 * π * f z) = θ (D.inclusion z)) ∧
    Tendsto f (cocompact D.Surface) (𝓝 0)

/-- The function `P` is, off the circles of the diagram, the *domain dual to* `θ`: its value at a
point is the winding number of `θ` along the trajectory from `R₋` to `R₊` through the point. -/
def IsDualDomain (D : BalancedDiagram γ) (θ : C(M, Circle)) (P : D.Surface → ℤ) : Prop :=
  ∃ f g : D.Surface → ℝ, IsEndLift D θ (circleSet D.lower) f ∧
    IsEndLift D θ (circleSet D.upper) g ∧
    ∀ z ∉ circleSet D.lower ∪ circleSet D.upper, (P z : ℝ) = f z - g z

variable {D : BalancedDiagram γ} {θ η : C(M, Circle)} {C : Set D.Surface} {f f' g : D.Surface → ℝ}
  {P Q : D.Surface → ℤ}

/-- A function that tends to zero at the ends of the surface and is constant on a set that reaches
the boundary is zero on it. -/
theorem eq_zero_of_reaches {K : Set D.Surface}
    (hK : (closure (D.inclusion '' K) ∩ (𝓡∂ 3).boundary M).Nonempty)
    (hf : Tendsto f (cocompact D.Surface) (𝓝 0)) {r : ℝ} (hr : ∀ z ∈ K, f z = r) : r = 0 := by
  by_contra h0
  have hev := hf.eventually (Metric.ball_mem_nhds 0 (abs_pos.2 h0))
  obtain ⟨L, hL, hLK⟩ := mem_cocompact.1 hev
  obtain ⟨q, hq, hqb⟩ := hK
  have hsub : K ⊆ L := fun z hz => by
    by_contra hzL
    have := hLK hzL
    simp only [mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs, hr z hz, lt_self_iff_false] at this
  have hq' : q ∈ D.inclusion '' L :=
    closure_minimal (image_mono hsub) (hL.image D.isEmbedding.continuous).isClosed hq
  obtain ⟨z, -, rfl⟩ := hq'
  rw [← ModelWithCorners.compl_interior] at hqb
  exact hqb (D.range_inclusion.subset (mem_range_self z)).1

/-- Two lifts differ by a constant on a connected set. -/
theorem sub_eq_of_lifts {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {f g : X → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (h : ∀ z ∈ s, Circle.exp (2 * π * f z) = Circle.exp (2 * π * g z)) {z w : X} (hz : z ∈ s)
    (hw : w ∈ s) : f z - g z = f w - g w := by
  have h1 : ContinuousOn (fun z => 2 * π * (f z - g z)) s := continuousOn_const.mul (hf.sub hg)
  have h2 : ∀ z ∈ s, Circle.exp (2 * π * (f z - g z)) = 1 := fun z hz => by
    rw [mul_sub, Circle.exp_sub, h z hz, div_self']
  have := Circle.isCoveringMap_exp.constOn_of_comp hs h1
    (fun a ha a' ha' => (h2 a ha).trans (h2 a' ha').symm) hz hw
  exact mul_left_cancel₀ (by positivity) this

/-- Lifts with equal values on the circle differ by an integer. -/
theorem exists_int_sub {x y : ℝ} (h : Circle.exp (2 * π * x) = Circle.exp (2 * π * y)) :
    ∃ n : ℤ, x - y = n := by
  have h1 : Circle.exp (2 * π * (x - y)) = 1 := by rw [mul_sub, Circle.exp_sub, h, div_self']
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
  exact ⟨n, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (hn.trans (mul_comm _ _))⟩

/-- Lifts that tend to zero agree where the components of the complement of the curves reach the
boundary. -/
theorem IsEndLift.eq (hf : IsEndLift D θ C f) (hf' : IsEndLift D θ C f')
    (hC : ∀ p ∉ C, (closure (D.inclusion '' connectedComponentIn Cᶜ p) ∩
      (𝓡∂ 3).boundary M).Nonempty) {z : D.Surface} (hz : z ∉ C) : f z = f' z := by
  have hlim : Tendsto (fun z => f z - f' z) (cocompact D.Surface) (𝓝 0) := by
    simpa using hf.2.2.sub hf'.2.2
  refine sub_eq_zero.1 (eq_zero_of_reaches (hC z hz) hlim fun w hw => ?_)
  exact sub_eq_of_lifts isPreconnected_connectedComponentIn
    (hf.1.mono (connectedComponentIn_subset _ _)) (hf'.1.mono (connectedComponentIn_subset _ _))
    (fun u hu => (hf.2.1 u (connectedComponentIn_subset _ _ hu)).trans
      (hf'.2.1 u (connectedComponentIn_subset _ _ hu)).symm) hw (mem_connectedComponentIn hz)

variable {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {h : M → ℝ} {Θ : ℝ → M → M} {d : ℕ}
  {c : Fin d → Circle → D.Surface} {a : Fin d → M}

/-- A lift from the bottom level is an end lift on the middle level. -/
theorem isEndLift_of_below (H : Slides.IsSideFlow D.inclusion c a v h Θ) {b : ℝ} (hb : -1 < b)
    {F : M → ℝ} (hF : ContinuousOn F {q | ∃ t, h (Θ t q) < b})
    (hFθ : ∀ q t, h (Θ t q) < b → Circle.exp (F q) = θ q)
    (hFb : ∀ q ∈ (𝓡∂ 3).boundary M, ∀ t, h (Θ t q) < b → F q = 0) :
    IsEndLift D θ (circleSet c) fun z => F (D.inclusion z) / (2 * π) := by
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have hU : ∀ z ∉ circleSet c, D.inclusion z ∈ {q | ∃ t, h (Θ t q) < b} := fun z hz =>
    exists_time_lt_of_notMem H hz hb
  have hlim := tendsto_cocompact_level H hF hU fun q hq hg => by
    obtain ⟨t, ht⟩ := exists_time_lt_of_boundary H hq hg.le hb
    exact ⟨⟨t, ht⟩, hFb q hq t ht⟩
  refine ⟨(hF.comp D.isEmbedding.continuous.continuousOn hU).div_const _, fun z hz => ?_,
    by simpa using hlim.div_const (2 * π)⟩
  obtain ⟨t, ht⟩ := hU z hz
  rw [mul_div_cancel₀ _ (by positivity), hFθ _ t ht]

/-- **The end lift** off the circles of a side flow. -/
theorem exists_isEndLift (H : Slides.IsSideFlow D.inclusion c a v h Θ)
    (hθ : ∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1) : ∃ f, IsEndLift D θ (circleSet c) f := by
  obtain ⟨b, hb, F, hF, hFθ, hFb⟩ := exists_lift_below H.flow θ hθ
  exact ⟨_, isEndLift_of_below H hb hF hFθ hFb⟩

/-- **Every map to the circle that is trivial on the boundary has a dual domain.** -/
theorem exists_isDualDomain (D : BalancedDiagram γ) (hθ : ∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1) :
    ∃ P, IsDualDomain D θ P := by
  obtain ⟨v, Θ, s, -, -, -, -, H, H'⟩ := D.exists_isSideFlow
  obtain ⟨f, hf⟩ := exists_isEndLift H hθ
  obtain ⟨g, hg⟩ := exists_isEndLift H' hθ
  have h : ∀ z, ∃ n : ℤ, z ∉ circleSet D.lower ∪ circleSet D.upper → (n : ℝ) = f z - g z := by
    intro z
    by_cases hz : z ∈ circleSet D.lower ∪ circleSet D.upper
    · exact ⟨0, fun h => (h hz).elim⟩
    · obtain ⟨n, hn⟩ := exists_int_sub ((hf.2.1 z fun h => hz (Or.inl h)).trans
        (hg.2.1 z fun h => hz (Or.inr h)).symm)
      exact ⟨n, fun _ => hn.symm⟩
  choose P hP using h
  exact ⟨P, f, g, hf, hg, hP⟩

/-- The dual domain is unique off the circles. -/
theorem IsDualDomain.eq (hP : IsDualDomain D θ P) (hQ : IsDualDomain D θ Q) {z : D.Surface}
    (hz : z ∉ circleSet D.lower ∪ circleSet D.upper) : P z = Q z := by
  obtain ⟨f, g, hf, hg, hfg⟩ := hP
  obtain ⟨f', g', hf', hg', hfg'⟩ := hQ
  have h : (P z : ℝ) = Q z := by
    rw [hfg z hz, hfg' z hz, hf.eq hf' D.lower_reaches fun h => hz (Or.inl h),
      hg.eq hg' D.upper_reaches fun h => hz (Or.inr h)]
  exact_mod_cast h

/-- The lift of a product. -/
theorem IsEndLift.mul (hf : IsEndLift D θ C f) (hg : IsEndLift D η C g) :
    IsEndLift D (θ * η) C (f + g) := by
  refine ⟨hf.1.add hg.1, fun z hz => ?_, (add_zero (0 : ℝ)) ▸ hf.2.2.add hg.2.2⟩
  rw [Pi.add_apply, mul_add, Circle.exp_add, hf.2.1 z hz, hg.2.1 z hz]
  rfl

/-- The dual domain of a product is the sum. -/
theorem IsDualDomain.mul (hP : IsDualDomain D θ P) (hQ : IsDualDomain D η Q) :
    IsDualDomain D (θ * η) (P + Q) := by
  obtain ⟨f, g, hf, hg, hfg⟩ := hP
  obtain ⟨f', g', hf', hg', hfg'⟩ := hQ
  refine ⟨f + f', g + g', hf.mul hf', hg.mul hg', fun z hz => ?_⟩
  simp only [Pi.add_apply, Int.cast_add, hfg z hz, hfg' z hz]
  ring

/-- The trivial map has the dual domain zero. -/
theorem isDualDomain_one : IsDualDomain D 1 0 := by
  have h : ∀ C, IsEndLift D 1 C 0 := fun C => ⟨continuousOn_const, fun z _ => by simp,
    tendsto_const_nhds⟩
  exact ⟨0, 0, h _, h _, fun z _ => by simp⟩

/-- The lift of the inverse. -/
theorem IsEndLift.inv (hf : IsEndLift D θ C f) : IsEndLift D θ⁻¹ C (-f) := by
  refine ⟨hf.1.neg, fun z hz => ?_, (neg_zero (G := ℝ)) ▸ hf.2.2.neg⟩
  rw [Pi.neg_apply, mul_neg, Circle.exp_neg, hf.2.1 z hz]
  rfl

/-- The dual domain of the inverse is the opposite one. -/
theorem IsDualDomain.inv (hP : IsDualDomain D θ P) : IsDualDomain D θ⁻¹ (-P) := by
  obtain ⟨f, g, hf, hg, hfg⟩ := hP
  refine ⟨-f, -g, hf.inv, hg.inv, fun z hz => ?_⟩
  simp only [Pi.neg_apply, Int.cast_neg, hfg z hz]
  ring

/-- At a crossing two lifts, off the real and off the imaginary axis of a chart, have a difference
whose alternating sum vanishes. -/
theorem alternating_sum_eq_zero {X : Type*} [TopologicalSpace X] {A B : Set X} {p : X}
    {c : OpenPartialHomeomorph (univ : Set X) ℂ} (hc : IsCrossingChart univ A B p c)
    {u : X → Circle} (hu : Continuous u) {f g : X → ℝ} (hf : ContinuousOn f Aᶜ)
    (hfu : ∀ z ∉ A, Circle.exp (2 * π * f z) = u z) (hg : ContinuousOn g Bᶜ)
    (hgu : ∀ z ∉ B, Circle.exp (2 * π * g z) = u z) {q : ZMod 4 → X}
    (hq : ∀ j, q j ∈ HeegaardFloer.cornerSet c j) :
    (f (q 0) - g (q 0)) - (f (q 1) - g (q 1)) + (f (q 2) - g (q 2)) - (f (q 3) - g (q 3)) = 0 := by
  set k : ℂ → X := fun z => (c.symm z : univ) with hk
  have hkc : ContinuousOn k (Metric.ball 0 1) := by
    have := c.continuousOn_symm
    rw [hc.1] at this
    exact continuous_subtype_val.comp_continuousOn this
  obtain ⟨l, hl, hlu⟩ := exists_lift_ball (u := u ∘ k) (hu.comp_continuousOn hkc)
  have hl' : ContinuousOn (fun z => l z / (2 * π)) (Metric.ball 0 1) := hl.div_const _
  have hlu' : ∀ z ∈ Metric.ball (0 : ℂ) 1, Circle.exp (2 * π * (l z / (2 * π))) = u (k z) :=
    fun z hz => by rw [mul_div_cancel₀ _ (by positivity)]; exact hlu z hz
  have key : ∀ (s : Set ℂ), Convex ℝ s → ∀ (C : Set X) (h : X → ℝ), ContinuousOn h Cᶜ →
      (∀ z ∉ C, Circle.exp (2 * π * h z) = u z) → (∀ z ∈ Metric.ball (0 : ℂ) 1 ∩ s, k z ∉ C) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1 ∩ s, ∀ w ∈ Metric.ball (0 : ℂ) 1 ∩ s,
        h (k z) - l z / (2 * π) = h (k w) - l w / (2 * π) :=
    fun s hs C h hh hhu hsC z hz w hw =>
      sub_eq_of_lifts ((convex_ball 0 1).inter hs).isPreconnected
        (hh.comp (hkc.mono inter_subset_left) hsC) (hl'.mono inter_subset_left)
        (fun x hx => (hhu _ (hsC x hx)).trans (hlu' x hx.1).symm) hz hw
  choose z hz hzq using hq
  have hz' : ∀ j, z j ∈ Metric.ball (0 : ℂ) 1 := fun j => mem_ball_zero_iff.2 (hz j).1
  have hq' : ∀ j, q j = k (z j) := fun j => (hzq j).symm
  have s0 := hz 0
  have s1 := hz 1
  have s2 := hz 2
  have s3 := hz 3
  simp only [HeegaardFloer.sector, show (0 : ZMod 4).val = 0 from rfl,
    show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl, pow_succ, pow_zero, mem_ofPred_eq] at s0 s1 s2 s3
  simp at s0 s1 s2 s3
  have h01 := key {z | 0 < z.im} (convex_halfSpace_im_gt 0) A f hf hfu
    (fun z hz h => hz.2.ne' ((hc.2.2 z hz.1).1.1 h)) (z 0) ⟨hz' 0, s0.2.2⟩ (z 1) ⟨hz' 1, s1.2.1⟩
  have h23 := key {z | z.im < 0} (convex_halfSpace_im_lt 0) A f hf hfu
    (fun z hz h => hz.2.ne ((hc.2.2 z hz.1).1.1 h)) (z 2) ⟨hz' 2, s2.2.2⟩ (z 3) ⟨hz' 3, s3.2.1⟩
  have h03 := key {z | 0 < z.re} (convex_halfSpace_re_gt 0) B g hg hgu
    (fun z hz h => hz.2.ne' ((hc.2.2 z hz.1).2.1 h)) (z 0) ⟨hz' 0, s0.2.1⟩ (z 3) ⟨hz' 3, s3.2.2⟩
  have h12 := key {z | z.re < 0} (convex_halfSpace_re_lt 0) B g hg hgu
    (fun z hz h => hz.2.ne ((hc.2.2 z hz.1).2.1 h)) (z 1) ⟨hz' 1, s1.2.2⟩ (z 2) ⟨hz' 2, s2.2.1⟩
  simp only [hq']
  linarith

/-- The points of the corners of a crossing chart are off both sets of curves. -/
theorem notMem_of_mem_cornerSet {X : Type*} [TopologicalSpace X] {A B : Set X} {p : X}
    {c : OpenPartialHomeomorph (univ : Set X) ℂ} (hc : IsCrossingChart univ A B p c) {q : X}
    {j : ZMod 4} (hq : q ∈ HeegaardFloer.cornerSet c j) : q ∉ A ∪ B := by
  obtain ⟨z, ⟨hz1, hzr, hzi⟩, rfl⟩ := hq
  obtain ⟨hA, hB⟩ := hc.2.2 z (mem_ball_zero_iff.2 hz1)
  rintro (h | h)
  · have h0 := hA.1 h
    fin_cases j <;> simp [h0, pow_succ, ZMod.val] at hzr hzi
  · have h0 := hB.1 h
    fin_cases j <;> simp [h0, pow_succ, ZMod.val] at hzr hzi

/-- **The dual domain is a periodic domain.** -/
theorem IsDualDomain.isPeriodicDomain (hP : IsDualDomain D θ P) :
    IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) D.outerRegions P := by
  obtain ⟨f, g, hf, hg, hfg⟩ := hP
  have hconst : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper,
      ∀ y ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x, P y = P x :=
    fun x hx y hy => by
      have hsub := connectedComponentIn_subset (circleSet D.lower ∪ circleSet D.upper)ᶜ x
      have := sub_eq_of_lifts isPreconnected_connectedComponentIn
        (hf.1.mono fun z hz h => hsub hz (Or.inl h)) (hg.1.mono fun z hz h => hsub hz (Or.inr h))
        (fun z hz => (hf.2.1 z fun h => hsub hz (Or.inl h)).trans
          (hg.2.1 z fun h => hsub hz (Or.inr h)).symm) hy (mem_connectedComponentIn hx)
      rw [← hfg y (hsub hy), ← hfg x hx] at this
      exact_mod_cast this
  refine ⟨fun x hx y hy => hconst x hx.2 y (by rwa [compl_eq_univ_sdiff]), fun y hy => ?_,
    fun p _ c hc q hq => ?_⟩
  · have hlim : Tendsto (fun z => f z - g z) (cocompact D.Surface) (𝓝 0) :=
      sub_zero (0 : ℝ) ▸ hf.2.2.sub hg.2.2
    have := eq_zero_of_reaches hy.2 hlim (r := P y) fun z hz => by
      rw [← hfg z (connectedComponentIn_subset _ _ hz), hconst y hy.1 z hz]
    exact_mod_cast this
  · have h := alternating_sum_eq_zero hc (θ.continuous.comp D.isEmbedding.continuous) hf.1 hf.2.1
      hg.1 hg.2.1 hq
    simp only [← hfg _ (notMem_of_mem_cornerSet hc (hq _))] at h
    have e : ∑ j : ZMod 4, (-1) ^ j.val * P (q j) = P (q 0) - P (q 1) + P (q 2) - P (q 3) := by
      refine (Fin.sum_univ_four fun j : Fin 4 => (-1) ^ (j : ℕ) * P (q j)).trans ?_
      show (-1) ^ 0 * P (q 0) + (-1) ^ 1 * P (q 1) + (-1) ^ 2 * P (q 2) + (-1) ^ 3 * P (q 3) = _
      ring
    rw [e]
    exact_mod_cast h

end FurtherNotions.SuturedTransfer
