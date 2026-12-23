/-
The strings of a picture as smooth curves.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.LevelOrbits
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Regions

/-!
# The strings of a picture as smooth curves

Outside the discs about the vertices a drawing consists of finitely many disjoint smooth curves,
which cross the boundary circles at their end points.

## Main results

* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.exists_curveSystem`: the strings are disjoint smooth
  curves.
* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.transversal_disc`,
  `FurtherNotions.PlanarIsotopy.IsRoundDrawing.transversal_unit`: they cross the boundary circles at
  their end points.
-/

open Set Metric Filter Topology Complex ShadedPlanar
open PlanarAlgebra (CurveSystem)
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### The strings of a picture

The part of a drawing of a picture outside the discs about its vertices is the union of a system of
smooth curves, whose end points are the marked points. The curves run along the boundary of the
shaded regions. -/

section Curves

variable {ι : Type} {X : ι → Colour} {Y : Colour} {T : Picture X Y} {v : ι → ℂ} {ρ : ι → ℝ}
  {S : Set ℂ} {F : ℂ → ℝ} {p d : ℂ}

/-- Two vectors on which a linear function on the plane vanishes are proportional. -/
theorem exists_eq_smul {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) (hd : d ≠ 0) (hLd : L d = 0) {w : ℂ}
    (hw : w ≠ 0) (hLw : L w = 0) : ∃ a : ℝ, a ≠ 0 ∧ w = a • d := by
  have h₁ : w = (w / d).re • d + (w / d).im • (I * d) := by
    rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ hd]
  have h₂ : L (I * d) ≠ 0 := fun h => hL (eq_zero_of_apply_I_mul hd hLd h)
  rw [h₁, map_add, map_smul, map_smul, hLd, smul_zero, zero_add, smul_eq_mul] at hLw
  rw [(mul_eq_zero.1 hLw).resolve_right h₂, zero_smul, add_zero] at h₁
  refine ⟨_, fun h₃ => hw ?_, h₁⟩
  rw [h₁, h₃, zero_smul]

/-- The derivative of a function along a line on which the function is constant. -/
theorem fderiv_eq_zero_of_line (hF : DifferentiableAt ℝ F p)
    (h : ∀ᶠ s : ℝ in 𝓝 0, F (p + s • d) = F p) : fderiv ℝ F p d = 0 := by
  have h₂ : HasDerivAt (fun s : ℝ => p + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  have h₃ : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • d) := by
    rw [zero_smul, add_zero]
    exact hF.hasFDerivAt
  exact (h₃.comp_hasDerivAt 0 h₂).unique ((hasDerivAt_const 0 (F p)).congr_of_eventuallyEq h)

/-- The values of a function near a point of its zero set, along a line in the zero set. -/
theorem eventually_eq_of_line (hF : ∀ᶠ q in 𝓝 p, q ∈ S ↔ F q = 0) (hp : p ∈ S)
    (h : ∀ᶠ s : ℝ in 𝓝 0, p + s • d ∈ S) : ∀ᶠ s : ℝ in 𝓝 0, F (p + s • d) = F p := by
  have h₂ : Tendsto (fun s : ℝ => p + s • d) (𝓝 0) (𝓝 p) := by
    have h₃ : Continuous fun s : ℝ => p + s • d := by fun_prop
    simpa using h₃.tendsto 0
  filter_upwards [h, h₂.eventually hF] with s h₃ h₄
  rw [h₄.1 h₃, hF.self_of_nhds.1 hp]

/-- A smooth curve in the regular zero set of a function has the direction of any line that is
contained in this set. -/
theorem exists_deriv_eq_smul {γ : ℝ → ℂ} {t₀ : ℝ} (hγ : ContDiff ℝ ∞ γ) (hγ₀ : deriv γ t₀ ≠ 0)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hγS : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S)
    (hF : DifferentiableAt ℝ F (γ t₀)) (hF₀ : fderiv ℝ F (γ t₀) ≠ 0)
    (hFS : ∀ᶠ q in 𝓝 (γ t₀), q ∈ S ↔ F q = 0) (hd : d ≠ 0)
    (hdS : ∀ᶠ s : ℝ in 𝓝 0, γ t₀ + s • d ∈ S) : ∃ a : ℝ, a ≠ 0 ∧ deriv γ t₀ = a • d := by
  refine exists_eq_smul hF₀ hd (fderiv_eq_zero_of_line hF
    (eventually_eq_of_line hFS (hγS t₀ ht₀) hdS)) hγ₀ ?_
  have h₁ : HasDerivAt γ (deriv γ t₀) t₀ := (hγ.differentiable (by simp) t₀).hasDerivAt
  refine (uniqueDiffOn_Icc_zero_one t₀ ht₀).eq_deriv _
    (hF.hasFDerivAt.comp_hasDerivAt t₀ h₁).hasDerivWithinAt
    ((hasDerivWithinAt_const t₀ (Icc 0 1) (0 : ℝ)).congr_of_eventuallyEq ?_
      (hFS.self_of_nhds.1 (hγS t₀ ht₀)))
  filter_upwards [self_mem_nhdsWithin,
    (h₁.continuousAt.eventually hFS).filter_mono nhdsWithin_le_nhds] with t ht h₃
  exact h₃.1 (hγS t ht)

/-- The values of a function along a line on which it changes, near a zero. -/
theorem eventually_mul_pos (hF : DifferentiableAt ℝ F p) (hp : F p = 0) (hd : fderiv ℝ F p d ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < fderiv ℝ F p d * F (p + s • d) := by
  have h₁ : HasDerivAt (fun s : ℝ => p + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
  have h₂ : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • d) := by
    rw [zero_smul, add_zero]
    exact hF.hasFDerivAt
  have h₃ := ((h₂.comp_hasDerivAt 0 h₁).tendsto_slope.const_mul (fderiv ℝ F p d)).eventually
    (lt_mem_nhds (mul_self_pos.2 hd))
  filter_upwards [h₃.filter_mono (nhdsWithin_mono _ fun s hs => ne_of_gt hs), self_mem_nhdsWithin]
    with s hs (hs₀ : 0 < s)
  simp only [slope_def_field, Function.comp_apply, zero_smul, add_zero, hp, sub_zero] at hs
  rw [← mul_div_assoc] at hs
  exact (div_pos_iff_of_pos_right hs₀).1 hs

/-- **Curves along the boundary of a set.** A compact piece `K` of a set `S`, which is near the
points of `K` the boundary of `P`, is the union of a system of smooth curves that have `P` on their
right. It ends at the points of `E`, where `S` is a line and another function cuts `K` off. -/
theorem exists_curveSystem_of_hasSide {K E P : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ S) (hEK : E ⊆ K)
    (h : ∀ p ∈ K, ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ fderiv ℝ f p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, HasSide S P f q)
    (hint : ∀ p ∈ K \ E, ∀ᶠ q in 𝓝 p, q ∈ S → q ∈ K)
    (hedge : ∀ p ∈ E, ∃ (g : ℂ → ℝ) (d : ℂ), DifferentiableAt ℝ g p ∧ g p = 0 ∧
      fderiv ℝ g p d ≠ 0 ∧ (∀ᶠ s : ℝ in 𝓝 0, p + s • d ∈ S) ∧
        ∀ᶠ q in 𝓝 p, q ∈ S → (q ∈ K ↔ 0 ≤ g q)) :
    ∃ C : CurveSystem, C.support = K ∧ BijOn C.endpoint univ E ∧
      ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ r : ℝ in 𝓝[>] 0,
        C.curve s t + r * I * deriv (C.curve s) t ∉ S ∪ P ∧
          C.curve s t - r * I * deriv (C.curve s) t ∈ P \ S := by
  obtain ⟨F, hF, hFK⟩ := exists_levelFunction hK hKS h
  have hFd : ∀ p, DifferentiableAt ℝ F p := hF.differentiable (by simp)
  have hFS : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, q ∈ S ↔ F q = 0 := fun p hp => (hFK p hp).2.mono fun q h => h.1
  have hFp : ∀ p ∈ K, F p = 0 := fun p hp => (hFS p hp).self_of_nhds.1 (hKS hp)
  obtain ⟨ϕ, W, h₁, h₂, h₃, h₄, h₅⟩ := exists_isLocallyOrbit hF hK hEK (fun p hp => (hFK p hp).1)
    (fun p hp => by
      filter_upwards [hFS p hp.1, hint p hp] with q h₁ h₂
      rw [hFp p hp.1, ← h₁]
      exact ⟨fun h => hKS h, h₂⟩)
    (fun p hp => by
      obtain ⟨g, d, hg, hg₀, hgd, hd, hgK⟩ := hedge p hp
      have hd₀ : d ≠ 0 := fun h => hgd (by rw [h, map_zero])
      have hp' := hEK hp
      obtain ⟨a, ha, h₁⟩ := exists_eq_smul (hFK p hp').1 hd₀ (fderiv_eq_zero_of_line (hFd p)
        (eventually_eq_of_line (hFS p hp') (hKS hp') hd)) (turnedGradient_ne_zero (hFK p hp').1)
        (fderiv_turnedGradient F p)
      refine ⟨g, hg, hg₀, ?_, ?_⟩
      · rw [h₁, map_smul]
        exact smul_ne_zero ha hgd
      · filter_upwards [hFS p hp', hgK] with q h₂ h₃
        rw [hFp p hp', ← h₂]
        exact ⟨fun h => ⟨hKS h, (h₃ (hKS h)).1 h⟩, fun h => (h₃ h.1).2 h.2⟩)
  obtain ⟨C, hC, hCE, hCd⟩ := exists_curveSystem_of_isLocallyOrbit h₁ h₂ h₃ h₄
  refine ⟨C, hC, hCE, fun s t ht => ?_⟩
  set p := C.curve s t
  have hp : p ∈ K := hC ▸ mem_iUnion.2 ⟨s, t, ht, rfl⟩
  obtain ⟨a, ha, had⟩ := hCd s t
  -- the function decreases on the left of the curve
  have h₆ : ∀ b : ℝ, fderiv ℝ F p (b • (I * deriv (C.curve s) t)) =
      -(b * a * (fderiv ℝ F p 1 ^ 2 + fderiv ℝ F p I ^ 2)) := fun b => by
    rw [had, h₅ p hp, show b • (I * a • turnedGradient F p) =
      (-(b * a * fderiv ℝ F p 1)) • (1 : ℂ) + (-(b * a * fderiv ℝ F p I)) • I by
        apply Complex.ext <;> simp [turnedGradient] <;> ring, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  have h₇ : 0 < fderiv ℝ F p 1 ^ 2 + fderiv ℝ F p I ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h₈ => (hFK p hp).1 ?_
    have h₉ : fderiv ℝ F p 1 = 0 := by nlinarith [sq_nonneg (fderiv ℝ F p I)]
    have h₁₀ : fderiv ℝ F p I = 0 := by nlinarith [sq_nonneg (fderiv ℝ F p 1)]
    exact eq_zero_of_apply_I_mul one_ne_zero h₉ (by rw [mul_one, h₁₀])
  have h₈ : ∀ b : ℝ, b ≠ 0 → ∀ᶠ r : ℝ in 𝓝[>] 0,
      HasSide S P F (p + r • b • (I * deriv (C.curve s) t)) ∧
        b * F (p + r • b • (I * deriv (C.curve s) t)) < 0 := fun b hb => by
    have h₉ := eventually_mul_pos (d := b • (I * deriv (C.curve s) t)) (hFd p) (hFp p hp) (by
      rw [h₆]
      exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hb ha.ne') h₇.ne'))
    have h₁₀ : Tendsto (fun r : ℝ => p + r • b • (I * deriv (C.curve s) t)) (𝓝[>] 0) (𝓝 p) := by
      have h₁₁ : Continuous fun r : ℝ => p + r • b • (I * deriv (C.curve s) t) := by fun_prop
      exact (h₁₁.tendsto' 0 p (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [h₉, h₁₀.eventually (hFK p hp).2] with r h₁₁ h₁₂
    refine ⟨h₁₂, ?_⟩
    rw [h₆] at h₁₁
    by_contra h₁₃
    have := mul_pos ha h₇
    nlinarith
  filter_upwards [h₈ 1 one_ne_zero, h₈ (-1) (by norm_num)] with r h₉ h₁₀
  rw [show p + r • (1 : ℝ) • (I * deriv (C.curve s) t) = p + r * I * deriv (C.curve s) t by
    rw [one_smul, real_smul, mul_assoc], one_mul] at h₉
  rw [show p + r • (-1 : ℝ) • (I * deriv (C.curve s) t) = p - r * I * deriv (C.curve s) t by
    rw [neg_one_smul, smul_neg, real_smul, mul_assoc, sub_eq_add_neg], neg_one_mul,
    neg_lt_zero] at h₁₀
  have h₁₁ : p + r * I * deriv (C.curve s) t ∉ S := fun h => h₉.2.ne (h₉.1.1.1 h)
  have h₁₂ : p - r * I * deriv (C.curve s) t ∉ S := fun h => h₁₀.2.ne' (h₁₀.1.1.1 h)
  exact ⟨fun h => h.elim h₁₁ fun h => h₉.2.not_gt ((h₉.1.2 h₁₁).1 h), (h₁₀.1.2 h₁₂).2 h₁₀.2, h₁₂⟩

/-- The string at a marked point of a disc runs along a ray. -/
theorem IsRoundDrawing.eventually_ray (h : IsRoundDrawing T v ρ S) {i : ι}
    (hp : p ∈ S) (hpi : p ∈ sphere (v i) (ρ i)) : ∀ᶠ s : ℝ in 𝓝 0, p + s • (p - v i) ∈ S := by
  have hρ := h.pos i
  have hpi : ‖p - v i‖ = ρ i := mem_sphere_iff_norm.1 hpi
  have h₁ : p - v i ∈ cone (2 * (X i).2) := (h.mem_iff i p (by
    rw [mem_closedBall_iff_norm, hpi]
    linarith)).1 hp
  filter_upwards [Ioo_mem_nhds neg_one_lt_zero zero_lt_one] with s hs
  have h₂ : p + s • (p - v i) - v i = (1 + s) • (p - v i) := by module
  have h₃ : 0 < 1 + s := by linarith [hs.1]
  refine (h.mem_iff i _ ?_).2 ?_
  · rw [mem_closedBall_iff_norm, h₂, norm_smul, hpi, Real.norm_of_nonneg h₃.le]
    nlinarith [hs.2]
  · rw [h₂]
    exact (mul_mem_cone_iff h₃).2 h₁

/-- The strings leave the unit disc upwards. -/
theorem IsRoundDrawing.half_lt_im (h : IsRoundDrawing T v ρ S) (hp : p ∈ S) (hp₁ : 1 ≤ ‖p‖) :
    1 / 2 < p.im := by
  have h₁ := abs_lt.1 (h.isDrawing.abs_re_lt p hp)
  have h₂ : 1 ≤ p.re ^ 2 + p.im ^ 2 := by
    have h₃ := Complex.sq_norm p
    rw [normSq_apply] at h₃
    nlinarith
  by_contra h₃
  rcases le_or_gt p.im (-1 / 2) with h₄ | h₄
  · exact (h.isDrawing.below p h₄).1 hp
  · nlinarith

/-- The string at a marked point of the unit circle runs along a vertical line. -/
theorem IsRoundDrawing.eventually_vertical (h : IsRoundDrawing T v ρ S) (hp : p ∈ S)
    (hp₁ : 1 ≤ ‖p‖) : ∀ᶠ s : ℝ in 𝓝 0, p + s • I ∈ S := by
  have h₁ := h.half_lt_im hp hp₁
  have h₂ : Tendsto (fun s : ℝ => p.im + s) (𝓝 0) (𝓝 p.im) :=
    (continuous_const.add continuous_id).tendsto' 0 p.im (add_zero _)
  filter_upwards [h₂.eventually (lt_mem_nhds h₁)] with s hs
  refine (h.isDrawing.above _ (by simpa using hs.le)).2 ?_
  simpa using (h.isDrawing.above p h₁.le).1 hp

/-- **The strings of a picture.** Outside the discs about its vertices the drawing of a picture is
the union of a system of curves, whose end points are the marked points. -/
theorem IsRoundDrawing.exists_curveSystem (h : IsRoundDrawing T v ρ S) :
    ∃ C : CurveSystem, C.support = S ∩ holed v ρ ∧
      BijOn C.endpoint univ (S ∩ (sphere 0 1 ∪ ⋃ i, sphere (v i) (ρ i))) := by
  have hι : Finite ι := finite_univ_iff.1 ((List.finite_toSet (discs T.word)).subset fun i _ =>
    T.mem i)
  set K := S ∩ holed v ρ
  set E := S ∩ (sphere 0 1 ∪ ⋃ i, sphere (v i) (ρ i))
  have hK : IsCompact K := ((isCompact_closedBall (0 : ℂ) 1).diff
    (isOpen_iUnion fun i => isOpen_ball)).inter_left h.isDrawing.isClosed
  -- the discs about the vertices
  have hbig : ∀ j, ball (v j) (ρ j) ⊆ closedBall (v j) (2 * ρ j) := fun j =>
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [h.pos j]))
  have hone : ∀ p ∈ sphere (0 : ℂ) 1, ∀ᶠ q in 𝓝 p, ∀ j, q ∉ ball (v j) (ρ j) := fun p hp =>
    eventually_all.2 fun j => by
      have h₁ : p ∉ closedBall (v j) (2 * ρ j) := fun h₁ =>
        (mem_sphere.1 hp).not_lt (mem_ball.1 (h.subset_ball j h₁))
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h₁] with q hq
      exact fun h₂ => hq (hbig j h₂)
  have htwo : ∀ i, ∀ p ∈ sphere (v i) (ρ i), ∀ᶠ q in 𝓝 p, q ∈ ball (0 : ℂ) 1 ∧
      ∀ j, j ≠ i → q ∉ ball (v j) (ρ j) := fun i p hp => by
    have h₁ : p ∈ closedBall (v i) (2 * ρ i) := by
      rw [mem_closedBall, mem_sphere.1 hp]
      linarith [h.pos i]
    refine Eventually.and (isOpen_ball.mem_nhds (h.subset_ball i h₁)) (eventually_all.2 fun j => ?_)
    by_cases hj : j = i
    · exact .of_forall fun _ h => absurd hj h
    · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
        (disjoint_left.1 (h.disjoint (Ne.symm hj)) h₁)] with q hq
      exact fun _ h₂ => hq (hbig j h₂)
  have hEK : E ⊆ K := by
    rintro p ⟨hp, hp₁ | hp₁⟩
    · refine ⟨hp, sphere_subset_closedBall hp₁, fun h₁ => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h₁
      exact (hone p hp₁).self_of_nhds j hj
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp₁
      have h₁ := (htwo i p hi).self_of_nhds
      refine ⟨hp, ball_subset_closedBall h₁.1, fun h₂ => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h₂
      by_cases hji : j = i
      · subst hji
        exact (mem_sphere.1 hi).not_lt (mem_ball.1 hj)
      · exact h₁.2 j hji hj
  have hint : ∀ p ∈ K \ E, ∀ᶠ q in 𝓝 p, q ∈ S → q ∈ K := fun p hp => by
    have h₁ : p ∉ sphere 0 1 ∪ ⋃ i, sphere (v i) (ρ i) := fun h₁ => hp.2 ⟨hp.1.1, h₁⟩
    have h₂ : p ∈ ball 0 1 :=
      mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hp.1.2.1) fun h => h₁ (Or.inl h))
    have h₃ : ∀ᶠ q in 𝓝 p, ∀ j, q ∉ ball (v j) (ρ j) := eventually_all.2 fun j => by
      have h₄ : p ∉ closedBall (v j) (ρ j) := fun h₄ => by
        rcases (mem_closedBall.1 h₄).eq_or_lt with h₅ | h₅
        · exact h₁ (Or.inr (mem_iUnion.2 ⟨j, h₅⟩))
        · exact hp.1.2.2 (mem_iUnion.2 ⟨j, h₅⟩)
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h₄] with q hq
      exact fun h => hq (ball_subset_closedBall h)
    filter_upwards [h₃, isOpen_ball.mem_nhds h₂] with q h₅ h₆ h₄
    exact ⟨h₄, ball_subset_closedBall h₆, fun h₇ => (mem_iUnion.1 h₇).elim h₅⟩
  have hedge : ∀ p ∈ E, ∃ (g : ℂ → ℝ) (d : ℂ), DifferentiableAt ℝ g p ∧ g p = 0 ∧
      fderiv ℝ g p d ≠ 0 ∧ (∀ᶠ s : ℝ in 𝓝 0, p + s • d ∈ S) ∧
        ∀ᶠ q in 𝓝 p, q ∈ S → (q ∈ K ↔ 0 ≤ g q) := by
    have hd : ∀ c p : ℂ, HasFDerivAt (fun q => ‖q - c‖ ^ 2) (2 • innerSL ℝ (p - c)) p := fun c p =>
      ((hasFDerivAt_id p).sub_const c).norm_sq
    rintro p ⟨hpS, hp₁ | hp₁⟩
    · have h₁ := mem_sphere_zero_iff_norm.1 hp₁
      have h₂ := h.half_lt_im hpS h₁.ge
      have h₃ := (hd 0 p).const_sub 1
      refine ⟨_, I, h₃.differentiableAt, by simp [h₁], ?_, h.eventually_vertical hpS h₁.ge, ?_⟩
      · rw [h₃.fderiv]
        simp [Complex.inner, (one_half_pos.trans h₂).ne']
      · filter_upwards [hone p hp₁] with q h₅ h₄
        rw [sub_zero, sub_nonneg, sq_le_one_iff₀ (norm_nonneg q), ← mem_closedBall_zero_iff]
        exact ⟨fun h₆ => h₆.2.1, fun h₆ => ⟨h₄, h₆, fun h₇ => (mem_iUnion.1 h₇).elim h₅⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp₁
      have hρ := h.pos i
      have hpi : ‖p - v i‖ = ρ i := mem_sphere_iff_norm.1 hi
      have h₃ := (hd (v i) p).sub_const (ρ i ^ 2)
      refine ⟨_, p - v i, h₃.differentiableAt, by simp [hpi], ?_, h.eventually_ray hpS hi, ?_⟩
      · rw [h₃.fderiv, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hpi]
        positivity
      · filter_upwards [htwo i p hi] with q h₅ h₄
        rw [sub_nonneg, sq_le_sq₀ hρ.le (norm_nonneg _), ← not_lt, ← mem_ball_iff_norm]
        refine ⟨fun h₆ h₇ => h₆.2.2 (mem_iUnion.2 ⟨i, h₇⟩), fun h₆ => ⟨h₄,
          ball_subset_closedBall h₅.1, fun h₇ => ?_⟩⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 h₇
        by_cases hji : j = i
        · exact h₆ (hji ▸ hj)
        · exact h₅.2 j hji hj
  obtain ⟨C, hC, hCE, -⟩ := exists_curveSystem_of_hasSide (P := {a | IsShadedAt Y.1 S a}) hK
    inter_subset_left hEK (fun p hp => by
      obtain ⟨f, hf, hfp, hfS⟩ := h.isDrawing.exists_contDiff (valid_iff.1 T.valid).2 (q := p)
        fun i _ hi => hp.2.2 (mem_iUnion.2 ⟨i, by
          rw [← hi]
          exact mem_ball_self (h.pos i)⟩)
      exact ⟨f, hf, hfp hp.1, hfS⟩) hint hedge
  exact ⟨C, hC, hCE⟩

end Curves

/-! ### The strings cross the circles

Curves that parametrise the strings of a picture cross the circles about its vertices and the unit
circle at their end points. -/

section Transversal

variable {ι : Type} {X : ι → Colour} {Y : Colour} {T : Picture X Y} {v : ι → ℂ} {ρ : ι → ℝ}
  {S : Set ℂ} {C : CurveSystem} {x : Fin C.m × Bool} {d : ℂ} {i : ι}

/-- At its end points a string has the direction of any line that is contained in the drawing. -/
theorem IsRoundDrawing.exists_deriv_eq (h : IsRoundDrawing T v ρ S)
    (hC : C.support = S ∩ holed v ρ) (hd : d ≠ 0)
    (hdS : ∀ᶠ s : ℝ in 𝓝 0, C.endpoint x + s • d ∈ S) : ∃ a : ℝ, a ≠ 0 ∧
      deriv (C.curve (.inl x.1)) (bif x.2 then 1 else 0) = a • d := by
  have ht₀ : (bif x.2 then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    rcases x.2
    exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩]
  have hγS : ∀ t ∈ Icc (0 : ℝ) 1, C.curve (.inl x.1) t ∈ S ∩ holed v ρ := fun t ht =>
    hC.subset (mem_iUnion.2 ⟨.inl x.1, t, ht, rfl⟩)
  obtain ⟨f, hf, hfp, hfS⟩ := h.isDrawing.exists_contDiff (valid_iff.1 T.valid).2
    (q := C.endpoint x) fun i _ hi => (hγS _ ht₀).2.2 (mem_iUnion.2 ⟨i, show C.endpoint x ∈ _ from
      hi ▸ mem_ball_self (h.pos i)⟩)
  exact exists_deriv_eq_smul (C.smooth _) (C.regular _ _) ht₀ (fun t ht => (hγS t ht).1)
    (hf.differentiable (by simp) _) (hfp (hγS _ ht₀).1) (hfS.mono fun q hq => hq.1) hd hdS

/-- The end points of the strings lie on the drawing. -/
theorem endpoint_mem (hC : C.support = S ∩ holed v ρ) : C.endpoint x ∈ S := by
  refine (hC.subset (mem_iUnion.2 ⟨.inl x.1, bif x.2 then 1 else 0, ?_, rfl⟩)).1
  rcases x.2
  exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩]

/-- **The strings cross the circles about the vertices.** -/
theorem IsRoundDrawing.transversal_disc (h : IsRoundDrawing T v ρ S)
    (hC : C.support = S ∩ holed v ρ) (hx : C.endpoint x ∈ sphere (v i) (ρ i)) :
    (conj (C.endpoint x - v i) *
      deriv (C.curve (.inl x.1)) (bif x.2 then 1 else 0)).re ≠ 0 := by
  have h₁ : C.endpoint x - v i ≠ 0 := fun h₁ => by
    rw [mem_sphere_iff_norm, h₁, norm_zero] at hx
    exact (h.pos i).ne hx
  obtain ⟨a, ha, h₂⟩ := h.exists_deriv_eq hC h₁ (h.eventually_ray (endpoint_mem hC) hx)
  rw [h₂, real_smul, mul_left_comm, mul_comm (conj _), mul_conj, ← ofReal_mul, ofReal_re]
  exact mul_ne_zero ha (normSq_pos.2 h₁).ne'

/-- **The strings cross the unit circle.** -/
theorem IsRoundDrawing.transversal_unit (h : IsRoundDrawing T v ρ S)
    (hC : C.support = S ∩ holed v ρ) (hx : C.endpoint x ∈ sphere (0 : ℂ) 1) :
    (conj (C.endpoint x) * deriv (C.curve (.inl x.1)) (bif x.2 then 1 else 0)).re ≠ 0 := by
  have h₁ : 1 ≤ ‖C.endpoint x‖ := (mem_sphere_zero_iff_norm.1 hx).ge
  obtain ⟨a, ha, h₂⟩ := h.exists_deriv_eq hC I_ne_zero (h.eventually_vertical (endpoint_mem hC) h₁)
  rw [h₂]
  simpa using ⟨(one_half_pos.trans (h.half_lt_im (endpoint_mem hC) h₁)).ne', ha⟩

end Transversal

end FurtherNotions.PlanarIsotopy
