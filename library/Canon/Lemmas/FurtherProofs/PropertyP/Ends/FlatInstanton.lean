/-
Anti-self-dual connection forms on open subsets of flat four-space: local estimates with constants
which do not depend on the form or the place.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.EpsilonRegularity
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic

/-!
# Instantons on flat four-space

## Main definitions

* `FurtherProofs.PropertyP.quaternionBracket`: the commutator of quaternions.
* `FurtherProofs.PropertyP.IsFlatInstanton`: smooth forms with imaginary values on an open set
  whose curvature is anti-self-dual.

## Main results

* `FurtherProofs.PropertyP.IsFlatInstanton.le_sum_pd_pd_covNormSq`: the differential inequality
  for the square of the norm of the curvature.
* `FurtherProofs.PropertyP.exists_energy_threshold`: small energy makes the curvature small.
* `FurtherProofs.PropertyP.exists_sqrt_covNormSq_one_le`: a bounded curvature has a bounded
  covariant derivative.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Metric MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

/-- The commutator of quaternions, as a bracket which preserves the inner product. -/
def quaternionBracket : InvariantBracket ℍ[ℝ] where
  toCLM := ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
  skew u v := by simp
  invariant u v w := by
    simp [Quaternion.inner_def, inner_sub_left, inner_sub_right]
    ring
  leibniz u v w := by
    simp
    noncomm_ring

/-- The bracket is the commutator. -/
theorem quaternionBracket_apply (u v : ℍ[ℝ]) : quaternionBracket.toCLM u v = u * v - v * u :=
  rfl

/-- A smooth connection form with imaginary values on a subset of flat four-space whose curvature is
anti-self-dual. -/
structure IsFlatInstanton (U : Set (Space 4)) (a : Fin 4 → Space 4 → ℍ[ℝ]) : Prop where
  contDiffOn (i : Fin 4) : ContDiffOn ℝ ∞ (a i) U
  re_eq_zero (i : Fin 4) : ∀ x ∈ U, (a i x).re = 0
  selfDual_eq_zero (i : Fin 3) : ∀ x ∈ U,
    selfDual (fun j k => curv quaternionBracket a j k x) i = 0

variable {U V : Set (Space 4)} {a : Fin 4 → Space 4 → ℍ[ℝ]}

namespace IsFlatInstanton

/-- Restriction to a subset. -/
theorem mono (h : IsFlatInstanton U a) (hV : V ⊆ U) : IsFlatInstanton V a :=
  ⟨fun i => (h.contDiffOn i).mono hV, fun i x hx => h.re_eq_zero i x (hV hx),
    fun i x hx => h.selfDual_eq_zero i x (hV hx)⟩

/-- The three equations of anti-self-duality. -/
theorem curv_eq (h : IsFlatInstanton U a) {x : Space 4} (hx : x ∈ U) :
    curv quaternionBracket a 2 3 x = curv quaternionBracket a 1 0 x ∧
    curv quaternionBracket a 3 1 x = curv quaternionBracket a 2 0 x ∧
    curv quaternionBracket a 1 2 x = curv quaternionBracket a 3 0 x := by
  have h0 := h.selfDual_eq_zero 0 x hx
  have h1 := h.selfDual_eq_zero 1 x hx
  have h2 := h.selfDual_eq_zero 2 x hx
  simp only [selfDual] at h0 h1 h2
  rw [curv_swap 1 0, curv_swap 2 0, curv_swap 3 0]
  exact ⟨eq_neg_of_add_eq_zero_right h0, eq_neg_of_add_eq_zero_right h1,
    eq_neg_of_add_eq_zero_right h2⟩

/-- **The curvature is divergence free.** -/
theorem sum_covD_curv (h : IsFlatInstanton U a) (hU : IsOpen U) (k : Fin 4) {x : Space 4}
    (hx : x ∈ U) :
    ∑ i, covD quaternionBracket a i (curv quaternionBracket a i k) x = 0 := by
  set β := quaternionBracket
  have hn : ∀ i p q, covD β a i (curv β a p q) x = -covD β a i (curv β a q p) x := fun i p q => by
    rw [← covD_neg]
    exact congrArg (fun f => covD β a i f x) (funext (curv_swap p q))
  have h0 : ∀ i, covD β a i (curv β a i i) x = 0 := fun i => by
    have h : curv β a i i = fun _ => 0 := funext fun y => by
      simp [curv, β, quaternionBracket_apply]
    rw [h, covD_zero]
  have e1 : ∀ i, covD β a i (curv β a 2 3) x = covD β a i (curv β a 1 0) x := fun i =>
    covD_congr hU (fun y hy => (h.curv_eq hy).1) hx i
  have e2 : ∀ i, covD β a i (curv β a 3 1) x = covD β a i (curv β a 2 0) x := fun i =>
    covD_congr hU (fun y hy => (h.curv_eq hy).2.1) hx i
  have e3 : ∀ i, covD β a i (curv β a 1 2) x = covD β a i (curv β a 3 0) x := fun i =>
    covD_congr hU (fun y hy => (h.curv_eq hy).2.2) hx i
  have b := covD_curv_cyclic (β := β) hU h.contDiffOn hx
  rw [Fin.sum_univ_four]
  fin_cases k
  · show covD β a 0 (curv β a 0 0) x + covD β a 1 (curv β a 1 0) x +
      covD β a 2 (curv β a 2 0) x + covD β a 3 (curv β a 3 0) x = 0
    linear_combination (norm := module) h0 0 - e1 1 - e2 2 - e3 3 + b 1 2 3
  · show covD β a 0 (curv β a 0 1) x + covD β a 1 (curv β a 1 1) x +
      covD β a 2 (curv β a 2 1) x + covD β a 3 (curv β a 3 1) x = 0
    linear_combination (norm := module)
      h0 1 + hn 0 0 1 + e1 0 + hn 2 2 1 - e3 2 + e2 3 + hn 3 2 0 - b 0 2 3
  · show covD β a 0 (curv β a 0 2) x + covD β a 1 (curv β a 1 2) x +
      covD β a 2 (curv β a 2 2) x + covD β a 3 (curv β a 3 2) x = 0
    linear_combination (norm := module)
      h0 2 + hn 0 0 2 + e2 0 - hn 0 3 1 + e3 1 + hn 3 3 2 - e1 3 - hn 3 1 0 + b 0 1 3
  · show covD β a 0 (curv β a 0 3) x + covD β a 1 (curv β a 1 3) x +
      covD β a 2 (curv β a 2 3) x + covD β a 3 (curv β a 3 3) x = 0
    linear_combination (norm := module)
      h0 3 + hn 0 0 3 + e3 0 - hn 0 1 2 + hn 1 1 3 - e2 1 - hn 1 2 0 + e1 2 + b 0 2 1

/-- **A family of instantons is a system** in the sense of the curvature estimates. -/
theorem isSystem {ι : Type*} {A : ι → Fin 4 → Space 4 → ℍ[ℝ]} (hU : IsOpen U)
    (h : ∀ c, IsFlatInstanton U (A c)) :
    IsSystem quaternionBracket U (fun _ i l _ => if i = l then 1 else 0) (fun _ _ _ _ _ => 0)
      A 1 where
  isOpen := hU
  smooth c := (h c).contDiffOn
  unifG i l := unifSmooth_const U _
  unifb k p q := unifSmooth_const U 0
  symm _ i l _ _ := by simp only [eq_comm]
  pos := one_pos
  elliptic _ _ _ ξ := by simp [pow_two]
  divEq c k x hx := by simpa using (h c).sum_covD_curv hU k hx

/-- **The Laplacian of the curvature** is quadratic in the curvature. -/
theorem sum_covD_covD_curv (h : IsFlatInstanton U a) (hU : IsOpen U) (j k : Fin 4) {x : Space 4}
    (hx : x ∈ U) :
    ∑ i, covD quaternionBracket a i (covD quaternionBracket a i (curv quaternionBracket a j k)) x =
      (2 : ℝ) • ∑ i, quaternionBracket.toCLM (curv quaternionBracket a i j x)
        (curv quaternionBracket a i k x) := by
  set β := quaternionBracket
  have hF : ∀ p q, ContDiffOn ℝ ∞ (curv β a p q) U := fun p q => contDiffOn_curv hU h.contDiffOn p q
  have hD : ∀ l p q, ContDiffOn ℝ ∞ (covD β a l (curv β a p q)) U := fun l p q =>
    contDiffOn_covD hU h.contDiffOn (hF p q) l
  have hd : ∀ {φ : Space 4 → ℍ[ℝ]}, ContDiffOn ℝ ∞ φ U → DifferentiableAt ℝ φ x :=
    fun hφ => differentiableAt_of_contDiffOn hU hφ hx
  have hdiv : ∀ m n, ∑ i, covD β a m (covD β a i (curv β a i n)) x = 0 := fun m n => by
    rw [← covD_sum _ fun i _ => hd (hD i i n)]
    have e : EqOn (fun y => ∑ i, covD β a i (curv β a i n) y) (fun _ => 0) U := fun y hy =>
      h.sum_covD_curv hU n hy
    rw [covD_congr hU e hx, covD_zero]
  have hn : ∀ i p q, covD β a i (curv β a p q) = fun y => -covD β a i (curv β a q p) y :=
    fun i p q => funext fun y => by
      rw [← covD_neg]
      exact congrArg (fun f => covD β a i f y) (funext (curv_swap p q))
  have hb : ∀ i, covD β a i (covD β a i (curv β a j k)) x =
      covD β a i (covD β a j (curv β a i k)) x - covD β a i (covD β a k (curv β a i j)) x :=
    fun i => by
    have e : EqOn (covD β a i (curv β a j k))
        (fun y => covD β a j (curv β a i k) y + -covD β a k (curv β a i j) y) U := fun y hy => by
      have := covD_curv_cyclic (β := β) hU h.contDiffOn hy i j k
      rw [hn j k i] at this
      linear_combination (norm := module) this
    rw [covD_congr hU e hx, covD_add (hd (hD j i k)) (hd (hD k i j).neg), covD_neg, sub_eq_add_neg]
  have hc : ∀ i, covD β a i (covD β a i (curv β a j k)) x =
      (2 : ℝ) • β.toCLM (curv β a i j x) (curv β a i k x) +
        (covD β a j (covD β a i (curv β a i k)) x - covD β a k (covD β a i (curv β a i j)) x) :=
    fun i => by
    rw [hb, covD_comm hU h.contDiffOn (hF i k) hx i j, covD_comm hU h.contDiffOn (hF i j) hx i k,
      β.skew (curv β a i k x)]
    module
  simp only [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, hdiv, Finset.smul_sum]
  simp

/-- **The differential inequality** for the square of the norm of the curvature. -/
theorem le_sum_pd_pd_covNormSq (h : IsFlatInstanton U a) (hU : IsOpen U) {x : Space 4}
    (hx : x ∈ U) :
    2 * covNormSq quaternionBracket a 1 x -
        512 * √(covNormSq quaternionBracket a 0 x) * covNormSq quaternionBracket a 0 x ≤
      ∑ i, pd i (pd i (covNormSq quaternionBracket a 0)) x := by
  set β := quaternionBracket
  set N := covNormSq β a 0 x
  have hN : 0 ≤ N := covNormSq_nonneg 0 x
  have hF : ∀ i j, ‖curv β a i j x‖ ≤ √N := fun i j => by
    simpa [covTensor_pair] using norm_covTensor_le (β := β) (a := a) 0 ![i, j] x
  have hlap : ∑ i, pd i (pd i (covNormSq β a 0)) x =
      lap (fun i l _ => if i = l then 1 else 0) (covNormSq β a 0) x := by simp [lap]
  have hcov : ∀ I : Fin (0 + 2) → Fin 4,
      covLap β (fun i l _ => if i = l then 1 else 0) a (covTensor β a 0 I) x =
        (2 : ℝ) • ∑ i, β.toCLM (curv β a i (I 0) x) (curv β a i (I 1) x) := fun I => by
    rw [← h.sum_covD_covD_curv hU _ _ hx]
    simp [covLap, covTensor]
    rfl
  have hbr : ∀ u v : ℍ[ℝ], ‖u‖ ≤ √N → ‖v‖ ≤ √N → ‖β.toCLM u v‖ ≤ 2 * N := fun u v hu hv => by
    rw [← Real.mul_self_sqrt hN]
    calc ‖u * v - v * u‖ ≤ ‖u‖ * ‖v‖ + ‖v‖ * ‖u‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ √N * √N + √N * √N := by gcongr
      _ = 2 * (√N * √N) := by ring
  have hI : ∀ I : Fin (0 + 2) → Fin 4, -(32 * √N * N) ≤
      2 * ⟪covLap β (fun i l _ => if i = l then 1 else 0) a (covTensor β a 0 I) x,
        covTensor β a 0 I x⟫ := fun I => by
    have h1 : ‖covLap β (fun i l _ => if i = l then 1 else 0) a (covTensor β a 0 I) x‖ ≤
        2 * ∑ _i : Fin 4, 2 * N := by
      rw [hcov, norm_smul, Real.norm_ofNat]
      gcongr
      exact norm_sum_le_of_le _ fun i _ => hbr _ _ (hF _ _) (hF _ _)
    have h2 := abs_real_inner_le_norm
      (covLap β (fun i l _ => if i = l then 1 else 0) a (covTensor β a 0 I) x)
      (covTensor β a 0 I x)
    have h3 : ‖covLap β (fun i l _ => if i = l then 1 else 0) a (covTensor β a 0 I) x‖ *
        ‖covTensor β a 0 I x‖ ≤ (2 * ∑ _i : Fin 4, 2 * N) * √N :=
      mul_le_mul h1 (norm_covTensor_le 0 I x) (norm_nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    have h4 := neg_abs_le ⟪covLap β (fun i l _ => if i = l then 1 else 0) a (covTensor β a 0 I) x,
      covTensor β a 0 I x⟫
    push_cast at h3
    linarith
  rw [hlap, lap_covNormSq hU h.contDiffOn 0 hx, Finset.sum_add_distrib, sub_eq_add_neg]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [← sum_norm_covD_sq, Finset.mul_sum]
    simp
  · refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun I _ => hI I)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring

/-- Translates of instantons. -/
theorem translate {p : Space 4} {r : ℝ} (h : IsFlatInstanton (ball p r) a) :
    IsFlatInstanton (ball 0 r) (rescaledForm a p 1) := by
  have hm : ∀ x ∈ ball (0 : Space 4) r, zoom p 1 x ∈ ball p r := fun x hx => by
    simpa [zoom, mem_ball, dist_eq_norm] using hx
  refine ⟨fun i => ?_, fun i x hx => ?_, fun i x hx => ?_⟩
  · exact ((h.contDiffOn i).comp (contDiff_zoom p 1).contDiffOn hm).const_smul (1 : ℝ)
  · simpa [rescaledForm] using h.re_eq_zero i _ (hm x hx)
  · have := h.selfDual_eq_zero i _ (hm x hx)
    simpa [selfDual, curv_rescaledForm isOpen_ball h.contDiffOn (hm x hx)] using this

end IsFlatInstanton

/-- **Small energy in a ball makes the curvature small at the centre.** -/
theorem exists_energy_threshold {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (a : Fin 4 → Space 4 → ℍ[ℝ]) (p : Space 4), IsFlatInstanton (ball p 2) a →
      ∫ x in ball p 1, covNormSq quaternionBracket a 0 x ≤ ε →
      √(covNormSq quaternionBracket a 0 p) ≤ δ := by
  have hs := IsFlatInstanton.isSystem (isOpen_ball (x := (0 : Space 4)) (ε := 2))
    (A := fun c : {a // IsFlatInstanton (ball 0 2) a} => c.1) fun c => c.2
  obtain ⟨ε, hε, h⟩ := hs.exists_energy_threshold hδ
  refine ⟨ε, hε, fun a p ha he => ?_⟩
  have h2 : ball p 1 ⊆ ball p 2 := ball_subset_ball one_le_two
  have h1 := h ⟨_, ha.translate⟩ 0 1 one_pos le_rfl (closedBall_subset_ball one_lt_two)
    ((setIntegral_covNormSq_rescaledForm isOpen_ball ha.contDiffOn one_pos h2).trans_le he) 0
    (mem_closedBall_self zero_le_one)
  have h3 : zoom p 1 0 = p := by simp [zoom]
  rw [covNormSq_rescaledForm isOpen_ball ha.contDiffOn
    (by rw [h3]; exact mem_ball_self two_pos), h3] at h1
  simpa using h1

/-- **The first covariant derivative of a bounded curvature is bounded.** -/
theorem exists_sqrt_covNormSq_one_le :
    ∃ C, 0 ≤ C ∧ ∀ (a : Fin 4 → Space 4 → ℍ[ℝ]) (p : Space 4), IsFlatInstanton (ball p 2) a →
      (∀ x ∈ closedBall p 1, covNormSq quaternionBracket a 0 x ≤ 1) →
      √(covNormSq quaternionBracket a 1 p) ≤ C := by
  have hs := IsFlatInstanton.isSystem (isOpen_ball (x := (0 : Space 4)) (ε := 2))
    (A := fun c : {a // IsFlatInstanton (ball 0 2) a} => c.1) fun c => c.2
  obtain ⟨C, h⟩ := hs.exists_covNormSq_le 1 one_pos 1
  refine ⟨√C, Real.sqrt_nonneg C, fun a p ha he => Real.sqrt_le_sqrt ?_⟩
  have hm : ∀ y ∈ closedBall (0 : Space 4) 1, zoom p 1 y ∈ closedBall p 1 := fun y hy => by
    simpa [zoom, mem_closedBall, dist_eq_norm] using hy
  have h12 : closedBall p 1 ⊆ ball p 2 := closedBall_subset_ball one_lt_two
  have h1 := h ⟨_, ha.translate⟩ 0 (closedBall_subset_ball one_lt_two) (fun x hx => by
    rw [covNormSq_rescaledForm isOpen_ball ha.contDiffOn (h12 (hm x hx))]
    simpa using he _ (hm x hx)) 1 le_rfl
  have h4 : zoom p 1 0 = p := by simp [zoom]
  refine le_trans (le_of_eq ?_) h1
  rw [← sum_norm_covD_sq, ← sum_norm_covD_sq]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun i _ => ?_
  have h5 := covD_curv_rescaledForm (β := quaternionBracket) isOpen_ball ha.contDiffOn
    (fun y hy => h12 (hm y (ball_subset_closedBall hy))) (mem_ball_self one_pos) i (I 0) (I 1)
  rw [h4, one_pow, one_smul] at h5
  exact (congrArg (fun v => ‖v‖ ^ 2) h5).symm

end FurtherProofs.PropertyP
