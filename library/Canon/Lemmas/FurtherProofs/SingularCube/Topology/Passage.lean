/-
The passages of a link through the balls at the crossings of its diagram.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.ChartCurve

/-!
# The passages of a link through a ball

In a chart at a crossing a link is the picture of the crossing.  So whenever it enters the ball of
the chart it runs through the ball from one end of one of the two arcs to the other.

## Main definitions and results

* `FurtherProofs.SingularCube.IsPassage`: a passage through the ball along an arc.
* `FurtherProofs.SingularCube.IsCrossingChart.exists_isPassage`: each point of the link in the
  ball lies on a passage.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- From a point of an open set of times there is a first time outside, if there is any. -/
private theorem exists_first {U : Set ℝ} (hU : IsOpen U) {s t : ℝ} (hs : s ∈ U) (hst : s ≤ t)
    (ht : t ∉ U) : ∃ b, s < b ∧ b ∉ U ∧ ∀ u ∈ Ico s b, u ∈ U := by
  have hb : BddBelow (Ici s ∩ Uᶜ) := ⟨s, fun u hu => hu.1⟩
  obtain ⟨h1, h2⟩ := (isClosed_Ici.inter hU.isClosed_compl).csInf_mem ⟨t, hst, ht⟩ hb
  refine ⟨_, h1.lt_of_ne fun h => h2 (h ▸ hs), h2, fun u hu => ?_⟩
  by_contra h
  exact (csInf_le hb ⟨hu.1, h⟩).not_gt hu.2

/-- A continuous function without zeros on an interval has a sign there. -/
private theorem exists_sign {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ t ∈ Icc a b, f t ≠ 0) : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ t ∈ Icc a b, 0 < ε * f t := by
  by_cases h : ∀ t ∈ Icc a b, 0 < f t
  · exact ⟨1, one_pow 2, by simpa using h⟩
  · push Not at h
    obtain ⟨u, hu, hu0⟩ := h
    refine ⟨-1, by norm_num, fun t ht => ?_⟩
    by_contra! h
    obtain ⟨z, hz, hz0⟩ := isPreconnected_Icc.intermediate_value hu ht hf
      (show (0 : ℝ) ∈ _ from ⟨hu0, by linarith⟩)
    exact h0 z hz hz0

/-- A point of the arcs lies on the unit sphere only over a corner of the inscribed square. -/
theorem abs_eq_of_norm_eq_one {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ longArcs) (h : ‖p‖ = 1) :
    |p 2| = (√3)⁻¹ := by
  obtain ⟨h1, h2, -⟩ := (ballEquation_eq_zero_iff_ray (by rw [h]; norm_num)).1 hp
  have h3 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_inv]
  congr 1
  rw [h] at h3
  linarith

/-- A curve whose third coordinate in the chart has a positive derivative, up to a factor. -/
private theorem strictMonoOn_mul_chartCurve
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {a b ε : ℝ} (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartCurve φ γ) t)
    (h : ∀ t ∈ Icc a b, 0 < ε * deriv (chartCurve φ γ) t 2) :
    StrictMonoOn (fun t => ε * chartCurve φ γ t 2) (Icc a b) := by
  have hd' : ∀ t ∈ Icc a b, HasDerivAt (fun t => ε * chartCurve φ γ t 2)
      (ε * deriv (chartCurve φ γ) t 2) t := fun t ht =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      (hd t ht).hasDerivAt).const_mul ε
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun t ht => (hd' t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [(hd' t (interior_subset ht)).deriv]
  exact h t (interior_subset ht)

/-- The curve `γ` passes from the time `a` to the time `b` through the ball of the chart `φ`, along
the arc `e` of the picture and in the direction `ε`. -/
structure IsPassage (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (a b e ε : ℝ) : Prop where
  sq_arc : e ^ 2 = 1
  sq_direction : ε ^ 2 = 1
  apply_eq : ∀ t ∈ Icc a b, γ t = φ (pictureArc e (chartCurve φ γ t 2))
  differentiableAt : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartCurve φ γ) t
  deriv_pos : ∀ t ∈ Icc a b, 0 < ε * deriv (chartCurve φ γ) t 2
  left : ε * chartCurve φ γ a 2 = -(√3)⁻¹
  right : ε * chartCurve φ γ b 2 = (√3)⁻¹

namespace IsPassage

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b e ε : ℝ} (h : IsPassage φ γ a b e ε)
include h

/-- The third coordinate is monotone along a passage. -/
theorem strictMonoOn : StrictMonoOn (fun t => ε * chartCurve φ γ t 2) (Icc a b) :=
  strictMonoOn_mul_chartCurve h.differentiableAt h.deriv_pos

/-- The square of a sign times a number. -/
private theorem mul_mul_self (x : ℝ) : ε * (ε * x) = x := by
  rw [← mul_assoc, ← sq, h.sq_direction, one_mul]

/-- A passage begins at one end of the arc. -/
theorem apply_left (hab : a ≤ b) : γ a = φ (pictureArc e (-(ε * (√3)⁻¹))) := by
  rw [h.apply_eq a (left_mem_Icc.2 hab), ← mul_neg, ← h.left, h.mul_mul_self]

/-- A passage ends at the other end of the arc. -/
theorem apply_right (hab : a ≤ b) : γ b = φ (pictureArc e (ε * (√3)⁻¹)) := by
  rw [h.apply_eq b (right_mem_Icc.2 hab), ← h.right, h.mul_mul_self]

/-- A passage runs inside the ball. -/
theorem mem_ball {t : ℝ} (ht : t ∈ Ioo a b) : γ t ∈ φ '' ball 0 1 := by
  have hab := (ht.1.trans ht.2).le
  have ht' := Ioo_subset_Icc_self ht
  have h1 := h.strictMonoOn (left_mem_Icc.2 hab) ht' ht.1
  have h2 := h.strictMonoOn ht' (right_mem_Icc.2 hab) ht.2
  simp only [h.left, h.right] at h1 h2
  rw [h.apply_eq t ht']
  refine mem_image_of_mem _ (mem_ball_zero_iff.2 ?_)
  have h3 : |chartCurve φ γ t 2| < (√3)⁻¹ := by
    rw [abs_lt]
    rcases sq_eq_one_iff.1 h.sq_direction with e1 | e1 <;> rw [e1] at h1 h2 <;>
      constructor <;> linarith
  have h4 := (pictureArc_mem h.sq_arc (chartCurve φ γ t 2)).1
  refine ((norm_le_one_iff_of_mem_longArcs h4).2 h3.le).lt_of_ne fun h5 => ?_
  exact h3.ne (abs_eq_of_norm_eq_one h4 h5 :)

/-- On a passage there is a time at which the curve is over the centre. -/
theorem exists_eq_zero (hab : a ≤ b) : ∃ t ∈ Ioo a b, γ t = φ (pictureArc e 0) := by
  have h0 : (0 : ℝ) < (√3)⁻¹ := by positivity
  have hc : ContinuousOn (fun t => ε * chartCurve φ γ t 2) (Icc a b) := fun t ht =>
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp
      (h.differentiableAt t ht).continuousAt).const_mul ε).continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo hab hc (show (0 : ℝ) ∈ _ by
    simp only [h.left, h.right]
    exact ⟨neg_neg_of_pos h0, h0⟩)
  refine ⟨t, ht, ?_⟩
  rw [h.apply_eq t (Ioo_subset_Icc_self ht), ← h.mul_mul_self (chartCurve φ γ t 2)]
  simp only at he
  rw [he, mul_zero]

end IsPassage

variable {n : ℕ} {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

namespace IsCrossingChart

variable (hφ : IsCrossingChart K φ) {i : Fin n} {s : ℝ}
include hφ

/-- In the chart the link runs in the picture. -/
theorem chartCurve_mem_longArcs (h : K i s ∈ range φ) : chartCurve φ (K i) s ∈ longArcs := by
  rw [← hφ.mem_iff, apply_chartCurve h]
  exact mem_iUnion.2 ⟨i, mem_range_self s⟩

/-- The third coordinate is monotone along the link. -/
theorem deriv_chartCurve_two_ne_zero (h : K i s ∈ range φ) :
    deriv (chartCurve φ (K i)) s 2 ≠ 0 := fun h0 => by
  obtain ⟨e, -, he⟩ := exists_eq_smul_deriv_pictureArc
    ((hφ.contDiffAt_chartCurve (K.contDiff i) h).differentiableAt (by simp)).hasDerivAt
    ((hφ.eventually_mem_range (K.contDiff i) h).mono fun u hu => hφ.chartCurve_mem_longArcs hu)
  have h1 := hφ.fderiv_deriv_chartCurve (K.contDiff i) h
  rw [he, h0, zero_smul, map_zero] at h1
  exact K.deriv_ne_zero i s h1.symm

/-- The link does not stay in the ball. -/
theorem exists_notMem_ball (i : Fin n) : ∃ t, K i t ∉ φ '' ball 0 1 := by
  by_contra! h
  have hr : ∀ t, K i t ∈ range φ := fun t => image_subset_range _ _ (h t)
  have hd : ∀ t, HasDerivAt (fun t => chartCurve φ (K i) t 2) (deriv (chartCurve φ (K i)) t 2) t :=
    fun t => (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      ((hφ.contDiffAt_chartCurve (K.contDiff i) (hr t)).differentiableAt (by simp)).hasDerivAt
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero Real.two_pi_pos
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (by
      simp only [chartCurve]
      rw [← zero_add (2 * Real.pi), K.periodic i]) fun t _ => hd t
  exact hφ.deriv_chartCurve_two_ne_zero (hr t) ht

/-- **The passages through the ball.**  Each point of the link in the ball lies on a passage from
one end of one of the two arcs to the other end. -/
theorem exists_isPassage (h : K i s ∈ φ '' ball 0 1) :
    ∃ a b e ε, s ∈ Ioo a b ∧ IsPassage φ (K i) a b e ε := by
  set γ := K i with hγ
  have hγc : Continuous γ := (K.contDiff i).continuous
  have hB : IsOpen (φ '' ball 0 1) := hφ.isOpenMap _ isOpen_ball
  have hC : IsClosed (φ '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image
      (contMDiff_iff_contDiff.1 hφ.isOrientedBall.1).continuous).isClosed
  have hcl : ∀ {t}, t ∈ closure (γ ⁻¹' (φ '' ball 0 1)) → γ t ∈ φ '' closedBall 0 1 := fun ht =>
    closure_minimal (preimage_mono (image_mono ball_subset_closedBall)) (hC.preimage hγc) ht
  obtain ⟨t₀, ht₀⟩ := hφ.exists_notMem_ball i
  have hper : ∀ m : ℤ, γ (t₀ + m * (2 * Real.pi)) ∉ φ '' ball 0 1 := fun m => by
    rwa [hγ, (K.periodic i).int_mul m]
  obtain ⟨m, hm⟩ := exists_int_ge ((s - t₀) / (2 * Real.pi))
  obtain ⟨m', hm'⟩ := exists_int_le ((s - t₀) / (2 * Real.pi))
  rw [div_le_iff₀ Real.two_pi_pos] at hm
  rw [le_div_iff₀ Real.two_pi_pos] at hm'
  obtain ⟨b, hsb, hb, hbin⟩ := exists_first (hB.preimage hγc) h
    (t := t₀ + m * (2 * Real.pi)) (by linarith) (hper m)
  obtain ⟨a', has, ha, hain⟩ := exists_first (U := {t | γ (-t) ∈ φ '' ball 0 1})
    (hB.preimage (hγc.comp continuous_neg)) (s := -s) (t := -(t₀ + m' * (2 * Real.pi)))
    (by simpa using h) (by linarith) (by simpa using hper m')
  obtain ⟨a, rfl⟩ : ∃ a, a' = -a := ⟨-a', (neg_neg _).symm⟩
  have hin : ∀ t ∈ Ioo a b, γ t ∈ φ '' ball 0 1 := fun t ht => by
    rcases le_total t s with h1 | h1
    · simpa using hain (-t) ⟨neg_le_neg h1, neg_lt_neg ht.1⟩
    · exact hbin t ⟨h1, ht.2⟩
  have hab : a < b := (neg_lt_neg_iff.1 has).trans hsb
  have hr : ∀ t ∈ Icc a b, γ t ∈ φ '' closedBall 0 1 := fun t ht =>
    hcl (closure_mono hin (by rwa [closure_Ioo hab.ne]))
  have hq : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ (chartCurve φ γ) t := fun t ht =>
    hφ.contDiffAt_chartCurve (K.contDiff i) (image_subset_range _ _ (hr t ht))
  have hl : ∀ t ∈ Icc a b, chartCurve φ γ t ∈ longArcs := fun t ht =>
    hφ.chartCurve_mem_longArcs (image_subset_range _ _ (hr t ht))
  have hc : ∀ k, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hl0 : ∀ t ∈ Icc a b, chartCurve φ γ t 0 ≠ 0 := fun t ht h0 => by
    obtain ⟨e, he, hp⟩ := exists_eq_pictureArc (hl t ht)
    have h1 := (pictureArc_mem he (chartCurve φ γ t 2)).2
    rw [← hp, h0, mul_zero] at h1
    exact h1.false
  obtain ⟨e, he, he0⟩ := exists_sign (fun t ht =>
    ((hc 0).continuousAt.comp (hq t ht).continuousAt).continuousWithinAt) hl0
  have hd : ∀ t ∈ Icc a b, ContinuousAt (deriv (chartCurve φ γ)) t := fun t ht =>
    ((hq t ht).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  obtain ⟨ε, hε, hε0⟩ := exists_sign (fun t ht =>
    ((hc 2).continuousAt.comp (hd t ht)).continuousWithinAt)
    fun t ht => hφ.deriv_chartCurve_two_ne_zero (image_subset_range _ _ (hr t ht))
  have hend : ∀ t ∈ Icc a b, γ t ∉ φ '' ball 0 1 → |ε * chartCurve φ γ t 2| = (√3)⁻¹ := by
    intro t ht hn
    obtain ⟨q, hq1, hqt⟩ := hr t ht
    have h1 : chartCurve φ γ t = q := by
      rw [chartCurve, ← hqt, Function.leftInverse_invFun hφ.injective q]
    have h2 : ‖q‖ = 1 := (mem_closedBall_zero_iff.1 hq1).antisymm (not_lt.1 fun h2 =>
      hn ⟨q, mem_ball_zero_iff.2 h2, hqt⟩)
    have h3 : |ε| = 1 := by rcases sq_eq_one_iff.1 hε with h3 | h3 <;> simp [h3]
    rw [abs_mul, h3, one_mul, abs_eq_of_norm_eq_one (hl t ht) (h1 ▸ h2)]
  have hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartCurve φ γ) t := fun t ht =>
    (hq t ht).differentiableAt (by simp)
  have hlt := strictMonoOn_mul_chartCurve hdiff hε0 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
    hab
  have h0 : (0 : ℝ) < (√3)⁻¹ := by positivity
  have h1 := eq_or_eq_neg_of_abs_eq (hend a (left_mem_Icc.2 hab.le) (by simpa using ha))
  have h2 := eq_or_eq_neg_of_abs_eq (hend b (right_mem_Icc.2 hab.le) hb)
  simp only at hlt
  refine ⟨a, b, e, ε, ⟨neg_lt_neg_iff.1 has, hsb⟩, he, hε, fun t ht => ?_, hdiff, hε0, ?_, ?_⟩
  · rw [← eq_pictureArc (hl t ht) he (he0 t ht),
      apply_chartCurve (image_subset_range _ _ (hr t ht))]
  · rcases h1 with h1 | h1
    · rcases h2 with h2 | h2 <;> rw [h1, h2] at hlt <;> linarith
    · exact h1
  · rcases h2 with h2 | h2
    · exact h2
    · rcases h1 with h1 | h1 <;> rw [h1, h2] at hlt <;> linarith

end IsCrossingChart

end FurtherProofs.SingularCube
