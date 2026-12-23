/-
The jump of a potential changes where a loop of the weighted family crosses the circle.
-/
import Canon.Lemmas.GordonLitherland.AngleSum
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Knot.LinkingJump
import Canon.Knot.TripleProduct

/-!
# The change of a jump at a crossing

Let the loops of a weighted family lie in `F ∪ S` and let exactly one of them pass, once and
transversally, through a point `x` of a crossing circle.  A small ellipse in the diagonal plane
of a chart at `x`, centred at `x`, runs from one quadrant of the colour to the other through the
circle on either side of `x` and back.  So the difference of the jumps on the two sides is the
weighted linking integral with the ellipse, and this is found by moving the ellipse along the
circle off `x`: only one loop is crossed, once.

## Main results

* `Knot.GordonLitherland.IsCrossingChart.exists_sub_eq_crossing`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Knot.GordonLitherland

variable {F S X B C : Set E3} {φ : OpenPartialHomeomorph E3 E3}

/-- A linear map multiplies triple products by the triple product of the images of the standard
basis. -/
theorem tripleProduct_apply_linearMap (A : E3 →L[ℝ] E3) (u v z : E3) :
    tripleProduct (A u) (A v) (A z) = tripleProduct (A (EuclideanSpace.single 0 1))
      (A (EuclideanSpace.single 1 1)) (A (EuclideanSpace.single 2 1)) * tripleProduct u v z := by
  have hdec : ∀ u : E3, A u = u 0 • A (EuclideanSpace.single 0 1) +
      u 1 • A (EuclideanSpace.single 1 1) + u 2 • A (EuclideanSpace.single 2 1) := fun u => by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hdec u, hdec v, hdec z]
  simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A crossing chart restricted to a convex open part of its range. -/
theorem IsCrossingChart.exists_restrict (h : IsCrossingChart F S X B C φ) {V : Set E3}
    (hV : IsOpen V) (hconv : Convex ℝ V) (hsub : V ⊆ φ.target) :
    ∃ ψ : OpenPartialHomeomorph E3 E3, IsCrossingChart F S X B C ψ ∧
      ψ.source = φ.source ∩ φ ⁻¹' V ∧ (∀ q, ψ q = φ q) ∧ ψ.target = V := by
  have hU : IsOpen (φ.source ∩ φ ⁻¹' V) := φ.isOpen_inter_preimage hV
  set ψ := φ.restr (φ.source ∩ φ ⁻¹' V) with hψdef
  have hsrc : ψ.source = φ.source ∩ φ ⁻¹' V := by
    rw [hψdef, OpenPartialHomeomorph.restr_source' _ _ hU]
    ext q
    simp
  have htgt : ψ.target = V := by
    rw [← ψ.image_source_eq_target, hsrc]
    ext y
    exact ⟨fun ⟨q, hq, e⟩ => e ▸ hq.2, fun hy => ⟨φ.symm y,
      ⟨φ.map_target (hsub hy), by rwa [mem_preimage, φ.right_inv (hsub hy)]⟩,
      φ.right_inv (hsub hy)⟩⟩
  refine ⟨ψ, ⟨?_, htgt ▸ hconv, fun q hq => h.mem_left_iff q (hsrc ▸ hq).1,
    fun q hq => h.mem_right_iff q (hsrc ▸ hq).1, fun q hq => h.mem_circles_iff q (hsrc ▸ hq).1,
    fun q hq => h.mem_colour_iff q (hsrc ▸ hq).1,
    fun q hq => h.mem_other_colour_iff q (hsrc ▸ hq).1⟩, hsrc, fun q => rfl, htgt⟩
  exact restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) h.mem_maximalAtlas hU

/-- The inverse of a chart is smooth on curves in its range. -/
theorem contDiff_chart_symm_comp (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {γ : G → E3} (hγ : ContDiff ℝ ∞ γ)
    (hmem : ∀ s, γ s ∈ φ.target) : ContDiff ℝ ∞ fun s => φ.symm (γ s) :=
  contDiff_iff_contDiffAt.2 fun s =>
    (((contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)).contDiffAt
      (φ.open_target.mem_nhds (hmem s))).comp s hγ.contDiffAt)

/-- The velocity of a curve seen through the inverse of a chart. -/
theorem deriv_chart_symm_comp (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) {γ : ℝ → E3} {γ' : E3}
    {s : ℝ} (hγ : HasDerivAt γ γ' s) (hmem : γ s ∈ φ.target) :
    deriv (fun r => φ.symm (γ r)) s = fderiv ℝ φ.symm (γ s) γ' :=
  (((((contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)).contDiffAt
    (φ.open_target.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt s
      hγ).deriv

variable {J : Type*} [Fintype J] {w : J → ℤ} {a : J → ℝ → E3} {x : E3} {j₀ : J} {t₀ : ℝ}

/-- Near a transversal passage the loops stay out of a cone about the circle. -/
theorem IsCrossingChart.exists_cone (h : IsCrossingChart F S X B C φ)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi))
    (hx : x ∈ φ.source) (ht₀ : a j₀ t₀ = x)
    (honly : ∀ j t, a j t = x → j = j₀ ∧ ∃ k : ℤ, t - t₀ = k * (2 * Real.pi))
    (hv : fderiv ℝ φ x (deriv (a j₀) t₀) 0 ≠ 0 ∨ fderiv ℝ φ x (deriv (a j₀) t₀) 1 ≠ 0) :
    ∃ R > 0, ∃ η > 0, Metric.ball (φ x) R ⊆ φ.target ∧
      ∀ z ∈ curveSupport a, z ∈ φ.source → φ z ∈ Metric.ball (φ x) R →
        η * |φ z 2 - φ x 2| ≤ |φ z 0 - φ x 0| + |φ z 1 - φ x 1| := by
  set v := fderiv ℝ φ x (deriv (a j₀) t₀) with hvdef
  have hd : HasDerivAt (fun t => φ (a j₀ t)) v t₀ := by
    have hsm : ContDiffAt ℝ ∞ φ (a j₀ t₀) := contMDiffAt_iff_contDiffAt.1
      (contMDiffAt_of_mem_maximalAtlas h.mem_maximalAtlas (ht₀ ▸ hx))
    have h1 := (hsm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀
      ((ha j₀).differentiable (by simp) t₀).hasDerivAt
    rw [ht₀] at h1
    exact h1
  set m := |v 0| + |v 1| with hm
  have hm0 : 0 < m := by
    rcases hv with hv | hv <;> have := abs_pos.2 hv <;> positivity
  set η := m / (2 * (|v 2| + m)) with hη
  have hη0 : 0 < η := div_pos hm0 (by positivity)
  -- near the time of the passage
  have hnear : ∀ᶠ t in 𝓝 t₀, η * |φ (a j₀ t) 2 - φ x 2| ≤
      |φ (a j₀ t) 0 - φ x 0| + |φ (a j₀ t) 1 - φ x 1| := by
    have ho := (hasDerivAt_iff_isLittleO.1 hd).def (show (0 : ℝ) < m / 8 by positivity)
    filter_upwards [ho] with t ht
    rw [ht₀] at ht
    have hi : ∀ i, |φ (a j₀ t) i - φ x i - (t - t₀) * v i| ≤ m / 8 * |t - t₀| := fun i => by
      have := (PiLp.norm_apply_le (φ (a j₀ t) - φ x - (t - t₀) • v) i).trans ht
      simpa [Real.norm_eq_abs] using this
    have l : ∀ i, |t - t₀| * |v i| ≤ |φ (a j₀ t) i - φ x i| + m / 8 * |t - t₀| := fun i => by
      have := abs_sub (φ (a j₀ t) i - φ x i) (φ (a j₀ t) i - φ x i - (t - t₀) * v i)
      rw [sub_sub_cancel, abs_mul] at this
      linarith [hi i]
    have l0 := l 0
    have l1 := l 1
    have habs : |φ (a j₀ t) 2 - φ x 2| ≤ (|v 2| + m) * |t - t₀| := by
      have := abs_add_le (φ (a j₀ t) 2 - φ x 2 - (t - t₀) * v 2) ((t - t₀) * v 2)
      rw [sub_add_cancel, abs_mul] at this
      nlinarith [hi 2, abs_nonneg (t - t₀)]
    calc η * |φ (a j₀ t) 2 - φ x 2| ≤ η * ((|v 2| + m) * |t - t₀|) :=
          mul_le_mul_of_nonneg_left habs hη0.le
      _ = m / 2 * |t - t₀| := by
          rw [hη]
          field_simp
      _ ≤ _ := by nlinarith [abs_nonneg (t - t₀)]
  obtain ⟨δ₀, hδ₀, hclose₀⟩ := Metric.eventually_nhds_iff.1 hnear
  set δ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδπ : δ ≤ 1 := min_le_right _ _
  have hclose : ∀ y, dist y t₀ < δ → η * |φ (a j₀ y) 2 - φ x 2| ≤
      |φ (a j₀ y) 0 - φ x 0| + |φ (a j₀ y) 1 - φ x 1| :=
    fun y hy => hclose₀ (lt_of_lt_of_le hy (min_le_left _ _))
  -- away from it the loops stay away from the point
  set K : Set E3 := a j₀ '' Icc (t₀ + δ) (t₀ + 2 * Real.pi - δ) ∪
    ⋃ j ∈ {j | j ≠ j₀}, a j '' Icc 0 (2 * Real.pi) with hK
  have hKc : IsCompact K := (isCompact_Icc.image (ha j₀).continuous).union
    ((toFinite _).isCompact_biUnion fun j _ => isCompact_Icc.image (ha j).continuous)
  have hxK : x ∉ K := by
    rintro (⟨t, ht, e⟩ | hx')
    · obtain ⟨-, k, hk⟩ := honly j₀ t e
      have h1 : 0 < (k : ℝ) * (2 * Real.pi) := by linarith [ht.1]
      have h2 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [ht.2]
      have h3 : (0 : ℝ) < k := pos_of_mul_pos_left h1 Real.two_pi_pos.le
      have h4 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
      norm_cast at h3 h4
      omega
    · obtain ⟨j, hj, t, -, e⟩ := mem_iUnion₂.1 hx'
      exact hj (honly j t e).1
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (φ.open_target.mem_nhds (φ.map_source hx))
    ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds
      (hKc.isClosed.isOpen_compl.mem_nhds (by rwa [φ.left_inv hx]))))
  refine ⟨R, hR, η, hη0, hball.trans inter_subset_left, fun z hz hzs hzR => ?_⟩
  have hzK : z ∉ K := by
    have := (hball hzR).2
    rwa [mem_preimage, φ.left_inv hzs] at this
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hz
  by_cases hj : j = j₀
  · subst hj
    -- a representative of the time within `[t₀ - δ, t₀ - δ + 2π)`
    obtain ⟨t', ht', hat⟩ : ∃ t' ∈ Ico (t₀ - δ) (t₀ - δ + 2 * Real.pi), a j t = a j t' :=
      (hp j).exists_mem_Ico Real.two_pi_pos t (t₀ - δ)
    rw [hat] at hzK ⊢
    by_cases hlt : t' < t₀ + δ
    · rcases eq_or_lt_of_le ht'.1 with e | e
      · exact absurd (Or.inl ⟨t' + 2 * Real.pi, ⟨by linarith [Real.pi_gt_three], by linarith⟩,
          (hp j t')⟩) hzK
      · exact hclose t' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    · exact absurd (Or.inl ⟨t', ⟨by linarith, by linarith [ht'.2]⟩, rfl⟩) hzK
  · obtain ⟨t', ht', hat⟩ := (hp j).exists_mem_Ico₀ Real.two_pi_pos t
    rw [hat] at hzK
    exact absurd (Or.inr (mem_iUnion₂.2
      ⟨j, hj, mem_image_of_mem (a j) (Ico_subset_Icc_self ht')⟩)) hzK

set_option maxHeartbeats 800000 in
-- one long computation with ellipses
/-- **The jump changes at a crossing.**  If exactly one loop of the weighted family passes, once
and transversally, through the point `x` of the circle, then there are charts of the two sides
of `x` on the circle in which the jumps differ by `4π` times the weight times a sign. -/
theorem IsCrossingChart.exists_sub_eq_crossing (h : IsCrossingChart F S X B C φ)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi))
    (hFS : curveSupport a ⊆ F ∪ S) {f : E3 → ℝ} (hf : IsPotentialOn C (angleSum w a) f)
    (hx : x ∈ φ.source) (hxX : x ∈ X) (ht₀ : a j₀ t₀ = x)
    (honly : ∀ j t, a j t = x → j = j₀ ∧ ∃ k : ℤ, t - t₀ = k * (2 * Real.pi))
    (hv : fderiv ℝ φ x (deriv (a j₀) t₀) 0 ≠ fderiv ℝ φ x (deriv (a j₀) t₀) 1) :
    ∃ (φp φm : OpenPartialHomeomorph E3 E3) (gp gm r₀ : ℝ), 0 < r₀ ∧
      IsCrossingChart F S X B C φp ∧ IsCrossingChart F S X B C φm ∧
      Disjoint φp.source (curveSupport a) ∧ Disjoint φm.source (curveSupport a) ∧
      (∀ q ∈ φ.source, q ∈ X → φ x 2 < φ q 2 → φ q 2 < φ x 2 + r₀ → q ∈ φp.source) ∧
      (∀ q ∈ φ.source, q ∈ X → φ x 2 - r₀ < φ q 2 → φ q 2 < φ x 2 → q ∈ φm.source) ∧
      (∀ q ∈ φp.source, q ∈ φ.source ∧ φp q = φ q) ∧
      (∀ q ∈ φm.source, q ∈ φ.source ∧ φm q = φ q) ∧
      IsQuadrantJump (angleSum w a) f φp gp ∧ IsQuadrantJump (angleSum w a) f φm gm ∧
      gp - gm = -(4 * Real.pi) * w j₀ * Real.sign ((tripleProduct
          (fderiv ℝ φ.symm (φ x) (EuclideanSpace.single 0 1))
          (fderiv ℝ φ.symm (φ x) (EuclideanSpace.single 1 1))
          (fderiv ℝ φ.symm (φ x) (EuclideanSpace.single 2 1))) *
        (fderiv ℝ φ x (deriv (a j₀) t₀) 1 - fderiv ℝ φ x (deriv (a j₀) t₀) 0)) := by
  classical
  have : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩
  obtain ⟨hx0, hx1⟩ := (h.mem_circles_iff x hx).1 hxX
  set v := fderiv ℝ φ x (deriv (a j₀) t₀) with hvdef
  obtain ⟨R, hR, η, hη, hRt, hcone⟩ := h.exists_cone ha hp hx ht₀ honly
    (by by_contra hc; push Not at hc; exact hv (hc.1.trans hc.2.symm))
  set c₀ := φ x with hc₀
  -- the two cones about the circle
  set V : ℝ → Set E3 := fun σ =>
    Metric.ball c₀ R ∩ {y | |y 0 - c₀ 0| + |y 1 - c₀ 1| < η * (σ * (y 2 - c₀ 2))} with hV
  have hVo : ∀ σ, IsOpen (V σ) := fun σ => Metric.isOpen_ball.inter
    (isOpen_lt (by fun_prop) (by fun_prop))
  have hVc : ∀ σ, Convex ℝ (V σ) := fun σ => (convex_ball c₀ R).inter <| by
    refine convex_iff_forall_pos.2 fun y hy z hz p q hp hq hpq => ?_
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy hz ⊢
    have e : ∀ i, p * y i + q * z i - c₀ i = p * (y i - c₀ i) + q * (z i - c₀ i) := fun i => by
      linear_combination c₀ i * hpq
    rw [e, e, e]
    have hle : ∀ u u' : ℝ, |p * u + q * u'| ≤ p * |u| + q * |u'| := fun u u' =>
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hq])
    linarith [hle (y 0 - c₀ 0) (z 0 - c₀ 0), hle (y 1 - c₀ 1) (z 1 - c₀ 1),
      mul_lt_mul_of_pos_left hy hp, mul_lt_mul_of_pos_left hz hq]
  have hVsub : ∀ σ, V σ ⊆ φ.target := fun σ y hy => hRt hy.1
  obtain ⟨φp, hφp, hsp, happp, htp⟩ := h.exists_restrict (hVo 1) (hVc 1) (hVsub 1)
  obtain ⟨φm, hφm, hsm, happm, htm⟩ := h.exists_restrict (hVo (-1)) (hVc (-1)) (hVsub (-1))
  have hdisj : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ q ∈ φ.source, φ q ∈ V σ → q ∉ curveSupport a := by
    rintro σ hσ q hq ⟨hqR, hqV⟩ hqa
    have h1 := hcone q hqa hq hqR
    simp only [mem_ofPred_eq] at hqV
    have h2 : σ * (φ q 2 - c₀ 2) ≤ |φ q 2 - c₀ 2| := by
      rcases hσ with rfl | rfl
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    nlinarith [mul_le_mul_of_nonneg_left h2 hη.le]
  have hdp : Disjoint φp.source (curveSupport a) := by
    rw [hsp]
    exact disjoint_left.2 fun q hq => hdisj 1 (Or.inl rfl) q hq.1 hq.2
  have hdm : Disjoint φm.source (curveSupport a) := by
    rw [hsm]
    exact disjoint_left.2 fun q hq => hdisj (-1) (Or.inr rfl) q hq.1 hq.2
  have haC : ∀ j, ContDiff ℝ 1 (a j) := fun j => (ha j).of_le ENat.LEInfty.out
  have hΦc := continuousOn_angleSum (w := w) haC hp
  have hΦp : ContinuousOn (angleSum w a) φp.source :=
    hΦc.mono fun q hq => disjoint_left.1 hdp hq
  have hΦm : ContinuousOn (angleSum w a) φm.source :=
    hΦc.mono fun q hq => disjoint_left.1 hdm hq
  obtain ⟨gp, hgp⟩ := hφp.exists_isQuadrantJump hΦp hf
  obtain ⟨gm, hgm⟩ := hφm.exists_isQuadrantJump hΦm hf
  have hnorm : ∀ y : E3, ‖y‖ ≤ |y 0| + |y 1| + |y 2| := fun y => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2),
      mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 1)),
      mul_nonneg (abs_nonneg (y 0)) (abs_nonneg (y 2)),
      mul_nonneg (abs_nonneg (y 1)) (abs_nonneg (y 2))]
  have haxis : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ q ∈ φ.source, q ∈ X →
      0 < σ * (φ q 2 - c₀ 2) → σ * (φ q 2 - c₀ 2) < R → φ q ∈ V σ := by
    intro σ hσ q hq hqX h1 h2
    obtain ⟨e0, e1⟩ := (h.mem_circles_iff q hq).1 hqX
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt (hnorm _) ?_
      have hab : |φ q 2 - c₀ 2| = σ * (φ q 2 - c₀ 2) := by
        rcases hσ with rfl | rfl
        · rw [one_mul] at h1 ⊢; exact abs_of_pos h1
        · rw [neg_one_mul] at h1 ⊢; exact abs_of_neg (by linarith)
      simpa [e0, e1, hx0, hx1, hab] using h2
    · simp only [mem_ofPred_eq, e0, e1, hx0, hx1, sub_self, abs_zero, add_zero]
      exact mul_pos hη h1
  refine ⟨φp, φm, gp, gm, R, hR, hφp, hφm, hdp, hdm, ?_, ?_, ?_, ?_, hgp, hgm, ?_⟩
  · exact fun q hq hqX h1 h2 => hsp ▸ ⟨hq, haxis 1 (Or.inl rfl) q hq hqX (by linarith)
      (by linarith)⟩
  · exact fun q hq hqX h1 h2 => hsm ▸ ⟨hq, haxis (-1) (Or.inr rfl) q hq hqX (by linarith)
      (by linarith)⟩
  · exact fun q hq => ⟨(hsp ▸ hq).1, happp q⟩
  · exact fun q hq => ⟨(hsm ▸ hq).1, happm q⟩
  -- the ellipses
  set e₂ : E3 := EuclideanSpace.single 2 1 with he₂
  set d : E3 := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 with hdd
  set P : ℝ → ℝ → ℝ → E3 := fun ρ A t => c₀ + (ρ * Real.cos t) • d + (A + ρ * Real.sin t) • e₂
    with hP
  have hP0 : ∀ ρ A t, P ρ A t 0 = ρ * Real.cos t := fun ρ A t => by
    simp [hP, hdd, he₂, hx0]
  have hP1 : ∀ ρ A t, P ρ A t 1 = ρ * Real.cos t := fun ρ A t => by
    simp [hP, hdd, he₂, hx1]
  have hP2 : ∀ ρ A t, P ρ A t 2 = c₀ 2 + (A + ρ * Real.sin t) := fun ρ A t => by
    simp [hP, hdd, he₂]
  set r := R / 8 with hr
  have hr0 : 0 < r := by positivity
  have hPball : ∀ ρ A t, |ρ| ≤ r → |A| ≤ 2 * r → P ρ A t ∈ Metric.ball c₀ R := by
    intro ρ A t hρ hA
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt (hnorm _) ?_
    simp only [PiLp.sub_apply, hP0, hP1, hP2, hx0, hx1, sub_zero, add_sub_cancel_left]
    have h1 : |ρ * Real.cos t| ≤ r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)).trans hρ
    have h2 : |ρ * Real.sin t| ≤ r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one t)).trans hρ
    have := abs_add_le A (ρ * Real.sin t)
    linarith
  set Γ : ℝ → ℝ → ℝ → E3 := fun ρ A t => φ.symm (P ρ A t) with hΓ
  -- a loop meets such an ellipse on the circle only, at the point `x`
  have hmeet : ∀ ρ A t j s, |ρ| ≤ r → |A| ≤ 2 * r → a j s = Γ ρ A t →
      ρ * Real.cos t = 0 ∧ A + ρ * Real.sin t = 0 := by
    intro ρ A t j s hρ hA hs
    have hPt := hRt (hPball ρ A t hρ hA)
    have hqs : Γ ρ A t ∈ φ.source := φ.map_target hPt
    have hφq : φ (Γ ρ A t) = P ρ A t := φ.right_inv hPt
    have hq : Γ ρ A t ∈ curveSupport a := mem_iUnion.2 ⟨j, s, hs⟩
    have h0 : ρ * Real.cos t = 0 := by
      rcases hFS hq with hqF | hqS
      · have := (h.mem_left_iff _ hqs).1 hqF
        rwa [hφq, hP0] at this
      · have := (h.mem_right_iff _ hqs).1 hqS
        rwa [hφq, hP1] at this
    have h2 := hcone _ hq hqs (by rw [hφq]; exact hPball ρ A t hρ hA)
    rw [hφq, hP0, hP1, hP2, hx0, hx1, h0, sub_self, abs_zero, add_zero, add_sub_cancel_left] at h2
    exact ⟨h0, abs_nonpos_iff.1 (nonpos_of_mul_nonpos_right h2 hη)⟩
  have hΓsm : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (ρ A t : G → ℝ),
      ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ A → ContDiff ℝ ∞ t → (∀ z, |ρ z| ≤ r) →
      (∀ z, |A z| ≤ 2 * r) → ContDiff ℝ ∞ fun z => Γ (ρ z) (A z) (t z) :=
    fun ρ A t hρ hA ht hρr hAr => contDiff_chart_symm_comp h.mem_maximalAtlas
      ((contDiff_const.add ((hρ.mul (Real.contDiff_cos.comp ht)).smul contDiff_const)).add
        ((hA.add (hρ.mul (Real.contDiff_sin.comp ht))).smul contDiff_const))
      fun z => hRt (hPball _ _ _ (hρr z) (hAr z))
  have hΓper : ∀ ρ A, Function.Periodic (Γ ρ A) (2 * Real.pi) := fun ρ A t => by
    simp [hΓ, hP, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hr1 : |r| ≤ r := (abs_of_pos hr0).le
  have hz0 : |(0 : ℝ)| ≤ 2 * r := by rw [abs_zero]; positivity
  -- the linking integrals with the ellipse centred at the point
  have hlink : ∀ j, linkingIntegral (a j) (Γ r 0) = if j = j₀ then
      -(4 * Real.pi * Real.sign ((tripleProduct (fderiv ℝ φ.symm c₀ (EuclideanSpace.single 0 1))
        (fderiv ℝ φ.symm c₀ (EuclideanSpace.single 1 1))
        (fderiv ℝ φ.symm c₀ (EuclideanSpace.single 2 1))) * (v 1 - v 0))) else 0 := by
    intro j
    set A : ℝ → ℝ := fun u => r * (1 + Real.sin u) with hA
    have hAr : ∀ u, |A u| ≤ 2 * r := fun u => by
      rw [abs_le]
      constructor <;> nlinarith [Real.sin_le_one u, Real.neg_one_le_sin u]
    have hA2 : |2 * r| ≤ 2 * r := (abs_of_pos (by positivity)).le
    have hsh : ∀ u, |r * Real.sin u| ≤ r := fun u => by
      rw [abs_mul, abs_of_pos hr0]
      exact mul_le_of_le_one_right hr0.le (Real.abs_sin_le_one u)
    -- the ellipse centred off the point shrinks to a point
    have hoff : linkingIntegral (a j) (Γ r (2 * r)) = 0 := by
      have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ => a j)
        (g₂ := fun u => Γ (r * Real.sin u) (2 * r))
        (((ha j).comp contDiff_snd).of_le ENat.LEInfty.out)
        ((hΓsm (fun q : ℝ × ℝ => r * Real.sin q.1) (fun _ => 2 * r) (fun q => q.2)
          (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)) contDiff_const contDiff_snd
          (fun q => hsh _) fun _ => hA2).of_le ENat.LEInfty.out)
        (fun _ => hp j) (fun u => hΓper _ _) (u := Real.pi / 2) (u' := 0) fun u _ s t e => by
          obtain ⟨-, h2⟩ := hmeet _ _ t j s (hsh u) hA2 e
          have := abs_le.1 ((abs_mul _ _).trans_le ((mul_le_mul (hsh u) (Real.abs_sin_le_one t)
            (abs_nonneg _) hr0.le).trans_eq (mul_one r)))
          linarith
      simp only [Real.sin_pi_div_two, mul_one, Real.sin_zero, mul_zero] at key
      rw [key, show Γ 0 (2 * r) = fun _ => φ.symm (c₀ + (2 * r) • e₂) from funext fun t => by
        simp [hΓ, hP]]
      exact linkingIntegral_const_right _ _
    -- moving the ellipse along the circle
    set g : ℝ → ℝ → E3 := fun u => Γ r (A u) with hg
    have hgsm : ContDiff ℝ 2 fun q : ℝ × ℝ => g q.1 q.2 :=
      (hΓsm (fun _ => r) (fun q : ℝ × ℝ => A q.1) (fun q => q.2) contDiff_const
        (contDiff_const.mul (contDiff_const.add (Real.contDiff_sin.comp contDiff_fst)))
        contDiff_snd (fun _ => hr1) fun q => hAr _).of_le ENat.LEInfty.out
    have hends : A (Real.pi / 2) = 2 * r ∧ A (-(Real.pi / 2)) = 0 := by
      constructor
      · simp [hA]; ring
      · simp [hA]
    have honly' : ∀ u ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∀ s t, a j s = g u t →
        u = 0 ∧ a j s = x ∧ Real.cos t = 0 ∧ Real.sin t = -1 := by
      intro u hu s t e
      obtain ⟨h1, h2⟩ := hmeet r (A u) t j s hr1 (hAr u) e
      have hcos : Real.cos t = 0 := (mul_eq_zero.1 h1).resolve_left hr0.ne'
      have hst := Real.sin_sq_add_cos_sq t
      rw [hcos] at hst
      have h2' : 1 + Real.sin u + Real.sin t = 0 := by
        have : r * (1 + Real.sin u + Real.sin t) = 0 := by rw [hA] at h2; linarith
        exact (mul_eq_zero.1 this).resolve_left hr0.ne'
      rcases mul_self_eq_one_iff.1 (by linarith : Real.sin t * Real.sin t = 1) with hs1 | hs1
      · linarith [Real.neg_one_le_sin u]
      · have hsu : Real.sin u = 0 := by linarith
        have hu0 : u = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt
          (by linarith [hu.1, Real.pi_pos]) (by linarith [hu.2, Real.pi_pos])).1 hsu
        refine ⟨hu0, ?_, hcos, hs1⟩
        rw [e, hg, hΓ]
        simp [hP, hA, hsu, hcos, hs1]
        rw [hc₀, φ.left_inv hx]
    by_cases hj : j = j₀
    · subst hj
      have hhit : P r (A 0) (3 * Real.pi / 2) = c₀ := by
        have hc : Real.cos (3 * Real.pi / 2) = 0 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi]; simp
        have hs : Real.sin (3 * Real.pi / 2) = -1 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi]; simp
        simp [hP, hA, hc, hs]
      have h0 : a j t₀ = g 0 (3 * Real.pi / 2) := by
        rw [ht₀, hg, hΓ]
        simp only [hhit]
        rw [hc₀, φ.left_inv hx]
      have hD1 : deriv (fun t => g 0 t) (3 * Real.pi / 2) = fderiv ℝ φ.symm c₀ (r • d) := by
        have hd1 : HasDerivAt (fun t => P r (A 0) t)
            ((r * -Real.sin (3 * Real.pi / 2)) • d + (r * Real.cos (3 * Real.pi / 2)) • e₂)
            (3 * Real.pi / 2) :=
          ((((Real.hasDerivAt_cos _).const_mul r).smul_const d).const_add c₀).add
            ((((Real.hasDerivAt_sin _).const_mul r).const_add (A 0)).smul_const e₂)
        have e1 := deriv_chart_symm_comp h.mem_maximalAtlas hd1
          (hRt (hPball r (A 0) _ hr1 (hAr 0)))
        rw [hhit] at e1
        rw [show (fun t => g 0 t) = fun t => φ.symm (P r (A 0) t) from rfl, e1]
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.sin_add_pi]
        simp
      have hD2 : deriv (fun u => g u (3 * Real.pi / 2)) 0 = fderiv ℝ φ.symm c₀ (r • e₂) := by
        have hd2 : HasDerivAt (fun u => P r (A u) (3 * Real.pi / 2))
            ((r * Real.cos 0) • e₂) 0 :=
          ((((Real.hasDerivAt_sin 0).const_add 1).const_mul r).add_const _ |>.smul_const e₂
            ).const_add _
        have e1 := deriv_chart_symm_comp h.mem_maximalAtlas hd2
          (hRt (hPball r (A 0) _ hr1 (hAr 0)))
        rw [hhit] at e1
        rw [show (fun u => g u (3 * Real.pi / 2)) = fun u => φ.symm (P r (A u) (3 * Real.pi / 2))
          from rfl, e1, Real.cos_zero, mul_one]
      have hD0 : deriv (a j) t₀ = fderiv ℝ φ.symm c₀ v := by
        have hsm : ContDiffAt ℝ ∞ φ x := contMDiffAt_iff_contDiffAt.1
          (contMDiffAt_of_mem_maximalAtlas h.mem_maximalAtlas hx)
        have hsm' : ContDiffAt ℝ ∞ φ.symm c₀ :=
          (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas
            h.mem_maximalAtlas)).contDiffAt (φ.open_target.mem_nhds (φ.map_source hx))
        have hcomp : fderiv ℝ (fun q => φ.symm (φ q)) x =
            (fderiv ℝ φ.symm c₀).comp (fderiv ℝ φ x) :=
          fderiv_comp x (hsm'.differentiableAt (by simp)) (hsm.differentiableAt (by simp))
        have hid : fderiv ℝ (fun q => φ.symm (φ q)) x = ContinuousLinearMap.id ℝ E3 := by
          rw [(show (fun q => φ.symm (φ q)) =ᶠ[𝓝 x] id from
            (φ.open_source.mem_nhds hx |> Filter.mem_of_superset <| fun q hq =>
              φ.left_inv hq)).fderiv_eq, fderiv_id]
        have := DFunLike.congr_fun (hid.symm.trans hcomp) (deriv (a j) t₀)
        simpa using this
      set D := tripleProduct (fderiv ℝ φ.symm c₀ (EuclideanSpace.single 0 1))
        (fderiv ℝ φ.symm c₀ (EuclideanSpace.single 1 1))
        (fderiv ℝ φ.symm c₀ (EuclideanSpace.single 2 1)) with hD
      have hDne : D ≠ 0 := by
        intro hD0'
        have hA' : ∀ u w z : E3, tripleProduct (fderiv ℝ φ.symm c₀ u) (fderiv ℝ φ.symm c₀ w)
            (fderiv ℝ φ.symm c₀ z) = 0 := fun u w z => by
          rw [tripleProduct_apply_linearMap, ← hD, hD0', zero_mul]
        have hinv : ∀ u : E3, fderiv ℝ φ.symm c₀ (fderiv ℝ φ x u) = u := by
          intro u
          have hsm : ContDiffAt ℝ ∞ φ x := contMDiffAt_iff_contDiffAt.1
            (contMDiffAt_of_mem_maximalAtlas h.mem_maximalAtlas hx)
          have hsm' : ContDiffAt ℝ ∞ φ.symm c₀ :=
            (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas
              h.mem_maximalAtlas)).contDiffAt (φ.open_target.mem_nhds (φ.map_source hx))
          have hcomp : fderiv ℝ (fun q => φ.symm (φ q)) x =
              (fderiv ℝ φ.symm c₀).comp (fderiv ℝ φ x) :=
            fderiv_comp x (hsm'.differentiableAt (by simp)) (hsm.differentiableAt (by simp))
          have hid : fderiv ℝ (fun q => φ.symm (φ q)) x = ContinuousLinearMap.id ℝ E3 := by
            rw [(show (fun q => φ.symm (φ q)) =ᶠ[𝓝 x] id from
              (φ.open_source.mem_nhds hx |> Filter.mem_of_superset <| fun q hq =>
                φ.left_inv hq)).fderiv_eq, fderiv_id]
          have := DFunLike.congr_fun (hid.symm.trans hcomp) u
          simpa using this.symm
        have := hA' (fderiv ℝ φ x (EuclideanSpace.single 0 1))
          (fderiv ℝ φ x (EuclideanSpace.single 1 1)) (fderiv ℝ φ x (EuclideanSpace.single 2 1))
        rw [hinv, hinv, hinv] at this
        simp [tripleProduct, Matrix.det_fin_three] at this
      have htriple : tripleProduct (deriv (a j) t₀) (deriv (g 0) (3 * Real.pi / 2))
          (deriv (fun _ : ℝ => a j t₀) 0 - deriv (fun u => g u (3 * Real.pi / 2)) 0) =
          (r * r) * (D * (v 1 - v 0)) := by
        rw [deriv_const, zero_sub, hD0, hD1, hD2, ← map_neg, tripleProduct_apply_linearMap, ← hD]
        simp [tripleProduct, Matrix.det_fin_three, hdd, he₂]
        ring
      have hne : D * (v 1 - v 0) ≠ 0 := mul_ne_zero hDne (sub_ne_zero.2 (Ne.symm hv))
      have key := linkingIntegral_sub_eq_of_crossing (g₁ := fun _ => a j) (g₂ := g)
        (a := -(Real.pi / 2)) (b := Real.pi / 2) (s₀ := t₀) (t₀ := 3 * Real.pi / 2)
        (by linarith [Real.pi_pos]) (by positivity) (((ha j).comp contDiff_snd).of_le
          ENat.LEInfty.out) hgsm (fun _ => hp j) (fun u => hΓper _ _) h0
        (fun u hu s t e => by
          obtain ⟨hu0, hsx, hc, hs⟩ := honly' u hu s t e
          obtain ⟨-, k, hk⟩ := honly j s hsx
          refine ⟨hu0, ⟨k, by linarith⟩, ?_⟩
          obtain ⟨n, hn⟩ := Real.sin_eq_neg_one_iff.1 hs
          exact ⟨n - 1, by push_cast; linarith⟩)
        (by rw [htriple]; exact mul_ne_zero (by positivity) hne)
      have hsign : Real.sign ((r * r) * (D * (v 1 - v 0))) = Real.sign (D * (v 1 - v 0)) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Real.sign_of_neg hlt, Real.sign_of_neg (mul_neg_of_pos_of_neg (by positivity) hlt)]
        · rw [Real.sign_of_pos hgt, Real.sign_of_pos (mul_pos (by positivity) hgt)]
      rw [htriple, hsign] at key
      simp only [hg, hends.1, hends.2, hoff] at key
      rw [if_pos rfl]
      linarith
    · rw [if_neg hj]
      have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ => a j) (g₂ := g)
        (((ha j).comp contDiff_snd).of_le ENat.LEInfty.out) hgsm
        (fun _ => hp j) (fun u => hΓper _ _) (u := -(Real.pi / 2)) (u' := Real.pi / 2)
        fun u hu s t e => by
          rw [uIcc_of_le (by linarith [Real.pi_pos])] at hu
          exact hj (honly j s (honly' u hu s t e).2.1).1
      simp only [hg, hends.1, hends.2, hoff] at key
      exact key
  -- the increase along the ellipse centred at the point
  have hΓ0sm : ContDiff ℝ ∞ (Γ r 0) :=
    hΓsm (fun _ => r) (fun _ => 0) (fun t => t) contDiff_const contDiff_const contDiff_id
      (fun _ => hr1) fun _ => hz0
  have hΓ0off : ∀ t, Γ r 0 t ∉ curveSupport a := by
    intro t ht
    obtain ⟨j, s, e⟩ := mem_iUnion.1 ht
    obtain ⟨h1, h2⟩ := hmeet r 0 t j s hr1 hz0 e
    rw [zero_add] at h2
    nlinarith [Real.sin_sq_add_cos_sq t, mul_pos hr0 hr0]
  have hsum : AddCircle.liftIncrease (fun t => angleSum w a (Γ r 0 t)) 0 (2 * Real.pi) =
      w j₀ * linkingIntegral (a j₀) (Γ r 0) := by
    rw [liftIncrease_angleSum haC hp (hΓ0sm.of_le ENat.LEInfty.out) hΓ0off]
    exact Finset.sum_eq_single j₀ (fun j _ hj => by rw [hlink j, if_neg hj, mul_zero])
      fun hj => absurd (Finset.mem_univ j₀) hj
  set Φ : ℝ → AddCircle (4 * Real.pi) := fun t => angleSum w a (Γ r 0 t) with hΦ
  have hφΓ : ∀ t, Γ r 0 t ∈ φ.source ∧ φ (Γ r 0 t) = P r 0 t := fun t =>
    have hPt := hRt (hPball r 0 t hr1 hz0)
    ⟨φ.map_target hPt, φ.right_inv hPt⟩
  have hjumps := AddCircle.liftIncrease_eq_sum_jumps (Φ := Φ) (f := fun t => f (Γ r 0 t))
    (j := fun t => if t = Real.pi / 2 then gp else -gm)
    ({Real.pi / 2, 3 * Real.pi / 2} : Finset ℝ) (a := 0) (P := 2 * Real.pi) Real.two_pi_pos.le
    (hΦc.comp hΓ0sm.continuous.continuousOn fun t _ => hΓ0off t) (by simp [hΓper r 0 |>.eq])
    (fun τ hτ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl <;> constructor <;> linarith [Real.pi_pos])
    (fun t ht htT => ?_) fun τ hτ => ?_
  · rw [zero_add] at hjumps
    rw [hsum, hlink j₀, if_pos rfl, Finset.sum_pair (by linarith [Real.pi_pos]), if_pos rfl,
      if_neg (by linarith [Real.pi_pos])] at hjumps
    rw [hvdef] at hjumps
    linarith
  · -- off the two times the ellipse runs in the colour
    have hcos : Real.cos t ≠ 0 := by
      intro hc
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at htT
      rw [zero_add] at ht
      have h1 : (-1 : ℝ) < k := by nlinarith [ht.1, Real.pi_pos]
      have h2 : (k : ℝ) < 2 := by nlinarith [ht.2, Real.pi_pos]
      norm_cast at h1 h2
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> push_cast at hk
      · exact htT (Or.inl (by linarith))
      · exact htT (Or.inr (by linarith))
    have hC : ∀ᶠ s in 𝓝[Icc 0 (0 + 2 * Real.pi)] t, Γ r 0 s ∈ C := by
      refine nhdsWithin_le_nhds ((Real.continuous_cos.continuousAt.eventually_ne hcos).mono
        fun s hs => ?_)
      refine (h.mem_colour_iff _ (hφΓ s).1).2 ?_
      rw [(hφΓ s).2, hP0, hP1]
      exact mul_self_pos.2 (mul_ne_zero hr0.ne' hs)
    refine ⟨(hf.1 _ (hC.self_of_nhdsWithin ht)).comp_of_preimage_mem_nhdsWithin
      hΓ0sm.continuous.continuousWithinAt hC, hC.mono fun s hs => hf.2 _ hs⟩
  · -- the two passages
    have hside : ∀ τ σ : ℝ, Real.cos τ = 0 → Real.sin τ = σ → (σ = 1 ∨ σ = -1) →
        ∀ ψ : OpenPartialHomeomorph E3 E3, ∀ g, IsCrossingChart F S X B C ψ →
        ψ.source = φ.source ∩ φ ⁻¹' V σ → (∀ q, ψ q = φ q) →
        ContinuousOn (angleSum w a) ψ.source → IsQuadrantJump (angleSum w a) f ψ g →
        ∀ᶠ s in 𝓝[>] (0 : ℝ), AddCircle.liftIncrease Φ (τ - s) (τ + s) -
          (f (Γ r 0 (τ + s)) - f (Γ r 0 (τ - s))) = σ * g := by
      intro τ σ hc hs hσ ψ g hψ hsrc hψφ hcont hg
      have hPτ : φ (Γ r 0 τ) ∈ V σ := by
        rw [(hφΓ τ).2]
        refine ⟨hPball r 0 τ hr1 hz0, ?_⟩
        simp only [mem_ofPred_eq, hP0, hP1, hP2, hx0, hx1, hc, hs, mul_zero, sub_self, abs_zero,
          add_zero, zero_add, add_sub_cancel_left]
        rcases hσ with rfl | rfl <;> nlinarith [mul_pos hη hr0]
      have hnear : ∀ᶠ u in 𝓝 τ, Γ r 0 u ∈ ψ.source := by
        refine (hΓ0sm.continuous.continuousAt.preimage_mem_nhds ?_)
        rw [hsrc]
        exact (φ.isOpen_inter_preimage (hVo σ)).mem_nhds ⟨(hφΓ τ).1, hPτ⟩
      obtain ⟨δ, hδ, hδψ⟩ := Metric.eventually_nhds_iff.1 hnear
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (by positivity : 0 < Real.pi / 2))] with s hs'
      obtain ⟨hs0, hs1⟩ := hs'
      rw [lt_min_iff] at hs1
      have hmaps : MapsTo (Γ r 0) (uIcc (τ - s) (τ + s)) ψ.source := fun u hu => by
        rw [uIcc_of_le (by linarith), mem_Icc] at hu
        exact hδψ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      have hsp' : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith)
      have e1 : Real.cos (τ - s) = σ * Real.sin s := by rw [Real.cos_sub, hc, hs]; ring
      have e2 : Real.cos (τ + s) = -(σ * Real.sin s) := by rw [Real.cos_add, hc, hs]; ring
      have hss : 0 < r * Real.sin s := mul_pos hr0 hsp'
      rw [hg.liftIncrease_eq hψ hcont hΓ0sm.continuous.continuousOn hmaps (σ := -σ)
        (by rcases hσ with rfl | rfl <;> simp)]
      · ring
      all_goals rw [hψφ, (hφΓ _).2]
      all_goals first | rw [hP0] | rw [hP1]
      all_goals first | rw [e1] | rw [e2]
      all_goals rcases hσ with rfl | rfl <;> nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl
    · simpa using hside (Real.pi / 2) 1 Real.cos_pi_div_two Real.sin_pi_div_two (Or.inl rfl)
        φp gp hφp hsp happp hΦp hgp
    · have hc : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi]; simp
      have hs : Real.sin (3 * Real.pi / 2) = -1 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi]; simp
      have := hside _ (-1) hc hs (Or.inr rfl) φm gm hφm hsm happm hΦm hgm
      rw [if_neg (by linarith [Real.pi_pos])]
      simpa using this

end Knot.GordonLitherland
