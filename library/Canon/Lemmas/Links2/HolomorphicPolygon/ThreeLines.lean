/-
Holomorphic triangles with their sides on three lines through the origin.
-/
import Canon.Lemmas.Links2.HolomorphicPolygon.Lines
import Canon.Lemmas.Links2.WhitneyPolygon.SmallPolygons

/-!
# Triangles on three lines

The holomorphic triangles with their sides on three lines through the origin of the plane are
constant.  When each line is turned by `π / 3` from the one before they are regular.  In the other
order they are not: a vector field along the constant triangle that solves the inhomogeneous
Cauchy-Riemann equation is given by a cubic polynomial whose coefficients satisfy one condition more
than there are parameters.

## Main results

* `Published2.HolomorphicPolygon.diskExtension_eq_zero_of_threeLines`: the triangles are constant.
* `Published2.HolomorphicPolygon.isSmoothlyTransverse_threeLines`: in this order they are regular.
* `Published2.HolomorphicPolygon.not_isSmoothlyTransverse_threeLines`: in the other order not.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real

open FloerAnalysis HeegaardFloer Metric Complex Set Published2.WhitneyPolygon

noncomputable section

namespace Published2.HolomorphicPolygon

theorem zero_mem_line (θ : ℝ) : (0 : Fin 1 → ℂ) ∈ line θ := by simp [line]

section Solutions

variable {m : ℕ} {P : PolygonVertices m}

/-- A solution of the inhomogeneous Cauchy-Riemann equation that decays at the vertices differs from
a solution that is smooth everywhere by a function that is holomorphic in the disk and continuous up
to the circle. -/
theorem exists_diffContOnCl_sub {S g : ℂ → ℂ} (hS : ContDiff ℝ ∞ S)
    (hc : ContDiffOn ℝ ∞ g (closedBall 0 1 \ range fun j => cexp (P.angle j * I)))
    (hv : ∀ j : Fin (m + 1), DecaysAt g (cexp (P.angle j.castSucc * I)))
    (heq : ∀ z ∈ ball (0 : ℂ) 1,
      fderiv ℝ g z I - I * fderiv ℝ g z 1 = fderiv ℝ S z I - I * fderiv ℝ S z 1) :
    ∃ k : ℂ → ℂ, DiffContOnCl ℂ k (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      (∀ j : Fin (m + 1), z ≠ cexp (P.angle j.castSucc * I)) → k z = S z - g z := by
  have hSd : Differentiable ℝ S := hS.differentiable (by simp)
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hqd : DifferentiableOn ℂ (fun z => S z - g z) (ball 0 1) := fun z hz => by
    have hgz : DifferentiableAt ℝ g z :=
      ((hc.mono (ball_subset_sdiff_vertices _)).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨(hSd z).sub hgz, ?_⟩).differentiableWithinAt
    rw [fderiv_sub (hSd z) hgz]
    simp only [sub_apply, smul_eq_mul]
    linear_combination -heq z hz
  have hlim : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ j : Fin (m + 1), z ≠ cexp (P.angle j.castSucc * I)) →
      Filter.Tendsto (fun z => S z - g z) (𝓝[ball 0 1] z) (𝓝 (S z - g z)) := fun z hz hz' =>
    (hS.continuous.continuousAt.mono_left nhdsWithin_le_nhds).sub
      ((hc.continuousOn z ⟨hz, by
        rintro ⟨j, hj⟩
        induction j using Fin.lastCases with
        | last =>
          refine hz' 0 (hj.symm.trans ?_)
          change cexp (P.angle (Fin.last (m + 1)) * I) = _
          rw [P.angle_last]
          push_cast
          rw [sub_mul, exp_sub, exp_two_pi_mul_I, div_one]
          rfl
        | cast j => exact hz' j hj.symm⟩).mono_left
          (nhdsWithin_mono z (ball_subset_sdiff_vertices _)))
  refine ⟨extendFrom (ball 0 1) fun z => S z - g z, ⟨hqd.congr fun z hz =>
    extendFrom_eq (subset_closure hz) (hlim z (ball_subset_closedBall hz) fun j =>
      ne_vertex P hz j), continuousOn_extendFrom subset_rfl fun z hz => ?_⟩, fun z hz hz' =>
    extendFrom_eq (hcl ▸ hz) (hlim z hz hz')⟩
  rw [hcl] at hz
  by_cases h : ∃ j : Fin (m + 1), z = cexp (P.angle j.castSucc * I)
  · obtain ⟨j, rfl⟩ := h
    obtain ⟨δ, hδ, C, hC⟩ := hv j
    refine ⟨S _ - 0, (hS.continuous.continuousAt.mono_left nhdsWithin_le_nhds).sub
      (squeeze_zero_norm' (hC.mono fun _ h => h.1) ?_)⟩
    set v := cexp (P.angle j.castSucc * I)
    have h1 : Filter.Tendsto (fun z => C * ‖z - v‖ ^ δ) (𝓝 v) (𝓝 (C * ‖v - v‖ ^ δ)) :=
      ((continuous_id.sub continuous_const).norm.rpow_const fun _ => Or.inr hδ.le).continuousAt
        |>.const_mul C
    rw [sub_self, norm_zero, Real.zero_rpow hδ.ne', mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · push Not at h
    exact ⟨_, hlim z hz h⟩

/-- A smooth function that is `i / z` away from the centre. -/
def pole (z : ℂ) : ℂ := Real.smoothTransition (16 / 3 * (normSq z - 1 / 16)) * (I * z⁻¹)

theorem pole_of_le {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) : pole z = I * z⁻¹ := by
  have h : 1 ≤ 16 / 3 * (normSq z - 1 / 16) := by
    rw [normSq_eq_norm_sq]
    nlinarith
  rw [pole, Real.smoothTransition.one_of_one_le h, ofReal_one, one_mul]

theorem contDiff_pole : ContDiff ℝ ∞ pole := by
  have hχ : ContDiff ℝ ∞ fun z : ℂ => 16 / 3 * (normSq z - 1 / 16) := by
    simp only [normSq_apply]
    exact contDiff_const.mul (((reCLM.contDiff.mul reCLM.contDiff).add
      (imCLM.contDiff.mul imCLM.contDiff)).sub contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hχ.continuous.continuousAt.eventually_lt (continuousAt_const (y := (0 : ℝ)))
      (by simp [hz])] with w hw
    rw [pole, Real.smoothTransition.zero_of_nonpos hw.le, ofReal_zero, zero_mul]
  · exact (ofRealCLM.contDiff.contDiffAt.comp z
      (Real.smoothTransition.contDiff.contDiffAt.comp z hχ.contDiffAt)).mul
        (contDiffAt_const.mul (contDiffAt_id.inv hz))

/-- The weight is continuous up to the circle. -/
theorem diffContOnCl_weight : DiffContOnCl ℂ (weight P) (ball 0 1) := by
  refine ⟨differentiableOn_weight P, continuousOn_finsetProd _ fun j _ => ?_⟩
  rw [closure_ball (0 : ℂ) one_ne_zero]
  refine fun z hz => ContinuousAt.continuousWithinAt ?_
  have h1 : 0 ≤ (1 - z * conj (cexp (P.angle j.castSucc * I))).re := by
    rw [sub_re, one_re, sub_nonneg]
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_conj, norm_vertex, mul_one]
    exact mem_closedBall_zero_iff.1 hz
  exact ContinuousAt.comp (f := fun z => 1 - z * conj (cexp (P.angle j.castSucc * I)))
    (continuousAt_cpow_const_of_re_pos (Or.inl h1) (by rw [ofReal_re]; positivity)) (by fun_prop)

/-- The weight vanishes at the vertices. -/
theorem weight_vertex (j : Fin (m + 1)) : weight P (cexp (P.angle j.castSucc * I)) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have h1 : cexp (P.angle j.castSucc * I) * conj (cexp (P.angle j.castSucc * I)) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_vertex]
    simp
  rw [h1, sub_self, zero_cpow (ofReal_ne_zero.2 (by positivity))]

/-- A function `M` that is holomorphic in the disk and continuous up to the circle, where the values
`M (s²) / s³` are real, is a cubic polynomial. -/
theorem eq_cubic_of_real {M : ℂ → ℂ} (hM : DiffContOnCl ℂ M (ball 0 1))
    (hre : ∀ s : ℂ, ‖s‖ = 1 → (M (s ^ 2) * conj s ^ 3).im = 0) :
    ∃ b : ℂ, ∀ z ∈ closedBall (0 : ℂ) 1,
      M z = M 0 + b * z + conj b * z ^ 2 + conj (M 0) * z ^ 3 := by
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
  have hds : ∀ {f : ℂ → ℂ}, DiffContOnCl ℂ f (ball 0 1) → DiffContOnCl ℂ (dslope f 0) (ball 0 1) :=
    fun hf => ⟨(Complex.differentiableOn_dslope h0).2 hf.differentiableOn,
      (continuousOn_dslope (Filter.mem_of_superset h0 subset_closure)).2
        ⟨hf.continuousOn, hf.differentiableOn.differentiableAt h0⟩⟩
  set b := dslope M 0 0 with hb
  set M₂ := dslope (dslope M 0) 0 with hM₂
  have hM2 : DiffContOnCl ℂ M₂ (ball 0 1) := hds (hds hM)
  have e : ∀ z, M z = M 0 + b * z + z ^ 2 * M₂ z := fun z => by
    by_cases hz : z = 0
    · simp [hz]
    · rw [hM₂, dslope_of_ne _ hz, slope_def_field, dslope_of_ne _ hz, slope_def_field]
      field_simp
      ring
  have hsq : DiffContOnCl ℂ (fun s => M₂ (s ^ 2)) (ball 0 1) :=
    hM2.comp (differentiable_id.pow 2).diffContOnCl fun s hs => by
      rw [mem_ball_zero_iff] at hs ⊢
      simpa using pow_lt_one₀ (norm_nonneg s) hs two_ne_zero
  have hk : DiffContOnCl ℂ
      (fun s => I * (s * M₂ (s ^ 2) - (conj b * s + conj (M 0) * s ^ 3))) (ball 0 1) :=
    ((differentiable_id.diffContOnCl.smul hsq).sub (Differentiable.diffContOnCl
      (f := fun s => conj b * s + conj (M 0) * s ^ 3) (by fun_prop))).const_smul I
  obtain ⟨r, hr⟩ := eq_const_of_re_eq_zero hk fun s hs => by
    have hs' : s * conj s = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, hs]
      simp
    have h1 : s * M₂ (s ^ 2) - (conj b * s + conj (M 0) * s ^ 3) =
        M (s ^ 2) * conj s ^ 3 - (M 0 * conj s ^ 3 + conj (M 0 * conj s ^ 3)) -
          (b * conj s + conj (b * conj s)) := by
      rw [e (s ^ 2)]
      simp only [map_mul, map_pow, conj_conj]
      linear_combination (-b * conj s * (s * conj s + 1) -
        s * M₂ (s ^ 2) * ((s * conj s) ^ 2 + s * conj s + 1)) * hs'
    rw [h1, I_mul_re, sub_im, sub_im, hre s hs, add_conj, add_conj, ofReal_im, ofReal_im]
    simp
  have hr0 : (r : ℂ) * I = 0 := by
    rw [← hr 0 (mem_closedBall_self zero_le_one)]
    simp
  refine ⟨b, fun z hz => ?_⟩
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  by_cases hs0 : s = 0
  · simp [hs0]
  have h1 := hr s (by
    rw [mem_closedBall_zero_iff, norm_pow] at hz
    exact mem_closedBall_zero_iff.2 ((pow_le_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).1 hz))
  rw [hr0, mul_eq_zero, or_iff_right I_ne_zero] at h1
  have h2 : M₂ (s ^ 2) = conj b + conj (M 0) * s ^ 2 :=
    mul_left_cancel₀ hs0 (by linear_combination h1)
  rw [e, h2]
  ring

end Solutions

section Triangles

/-- The line of the plane through the origin with the angle `π k / 3`. -/
abbrev threeLine (k : ℕ) : Set (Fin 1 → ℂ) := line (π * k / 3)

/-- Different lines meet at the origin. -/
theorem threeLine_inter_threeLine {l : ℕ} (hl : 0 < l) (hl' : l < 3) (k : ℕ) :
    threeLine k ∩ threeLine (k + l) ⊆ {0} := by
  rintro p ⟨h1, h2⟩
  have h3 : p 0 * cexp (-((π * k / 3 : ℝ) * I)) =
      ((p 0 * cexp (-((π * k / 3 : ℝ) * I))).re : ℝ) :=
    Complex.ext (ofReal_re _).symm (h1.trans (ofReal_im _).symm)
  have h4 : cexp (-((π * (k + l : ℕ) / 3 : ℝ) * I)) =
      cexp (-((π * k / 3 : ℝ) * I)) * cexp ((-(π * l / 3) : ℝ) * I) := by
    rw [← exp_add]
    push_cast
    ring_nf
  have h5 : 0 < Real.sin (π * l / 3) := by
    have h6 : (0 : ℝ) < l := Nat.cast_pos.2 hl
    have h7 : (l : ℝ) < 3 := by exact_mod_cast hl'
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  change (p 0 * cexp (-((π * (k + l : ℕ) / 3 : ℝ) * I))).im = 0 at h2
  rw [h4, ← mul_assoc, h3, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg, mul_neg, neg_eq_zero,
    mul_eq_zero, or_iff_left h5.ne'] at h2
  rw [h2, ofReal_zero, mul_eq_zero, or_iff_left (exp_ne_zero _)] at h3
  exact funext fun i => by rw [Subsingleton.elim i 0]; exact h3

/-- **The triangles on three lines are constant**, if the first and the last line are different. -/
theorem diskExtension_eq_zero_of_threeLines {a b c : ℕ} (hac : threeLine a ∩ threeLine c ⊆ {0})
    {x : Fin 2 → Fin 1 → ℂ} {y : Fin 1 → ℂ} {u : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (h : IsHolomorphicPolygon (X := Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (standardStructure 1)
      triangleVertices ![threeLine a, threeLine b, threeLine c] x y u) :
    ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension u z = 0 := by
  have hside : ∀ j : Fin 3, ∀ t ∈ Icc (triangleVertices.angle j.succ)
      (triangleVertices.angle j.castSucc), diskExtension u (cexp (t * I)) ∈
        (![threeLine a, threeLine b, threeLine c] : Fin 3 → _) j := fun j t ht => by
    have h1 : cexp (t * I) ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
    rw [diskExtension_of_mem u h1]
    exact h.1.2.2 j t ht ⟨_, h1⟩ rfl
  have hcube : ∀ (j : Fin 3) (p : Fin 1 → ℂ),
      p ∈ (![threeLine a, threeLine b, threeLine c] : Fin 3 → _) j → (p 0 ^ 3).im = 0 :=
    fun j p hp => by fin_cases j <;> exact im_pow_eq_zero three_ne_zero hp
  obtain ⟨r, hr⟩ := eq_const_of_re_eq_zero (k := fun z => I * diskExtension u z 0 ^ 3) (by
      have h1 := h.diffContOnCl
      exact ⟨(h1.differentiableOn.pow _).const_mul I,
        continuousOn_const.mul (h1.continuousOn.pow _)⟩) fun z hz => by
    rw [I_mul_re, neg_eq_zero]
    by_cases hv : ∃ j : Fin 3, z = cexp (triangleVertices.angle j.castSucc * I)
    · obtain ⟨j, rfl⟩ := hv
      exact hcube j _ (hside j _
        ⟨(triangleVertices.strictAnti_angle (Fin.castSucc_lt_succ)).le, le_rfl⟩)
    · push Not at hv
      obtain ⟨j, t, ht, rfl⟩ := exists_mem_side triangleVertices hz hv
      exact hcube j _ (hside j t (Ioo_subset_Icc_self ht))
  -- the first vertex lies on two lines
  have h0 : diskExtension u (cexp (triangleVertices.angle 0 * I)) = 0 := by
    refine hac ⟨hside 0 _ ⟨(triangleVertices.strictAnti_angle (Fin.castSucc_lt_succ (i := 0))).le,
      le_rfl⟩, ?_⟩
    have h2 := hside 2 (triangleVertices.angle (Fin.last 3))
      ⟨le_rfl, (triangleVertices.strictAnti_angle (Fin.castSucc_lt_succ (i := Fin.last 2))).le⟩
    have h3 : cexp (triangleVertices.angle (Fin.last 3) * I) =
        cexp (triangleVertices.angle 0 * I) := by
      rw [triangleVertices.angle_last]
      push_cast
      rw [sub_mul, exp_sub, exp_two_pi_mul_I, div_one]
    rwa [h3] at h2
  have hr0 : (r : ℂ) * I = 0 := by
    rw [← hr (cexp (triangleVertices.angle 0 * I))
      (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I _).le), h0]
    simp
  intro z hz
  have h1 := hr z hz
  rw [hr0, mul_eq_zero, pow_eq_zero_iff three_ne_zero] at h1
  exact funext fun i => by rw [Subsingleton.elim i 0]; exact h1.resolve_left I_ne_zero

/-- **Regular triangles on three lines**: each is turned by `π / 3` from the one before. -/
theorem isSmoothlyTransverse_threeLines (k : ℕ) :
    IsSmoothlyTransverse (X := Fin 1 → ℂ) (standardStructure 1) triangleVertices
      ![threeLine k, threeLine (k + 1), threeLine (k + 2)] := by
  intro x y u hu
  refine isSmoothlyRegular_plane_iff.2 ⟨hu, fun φ hφ ⟨r, hr, hs⟩ => ?_⟩
  set c := cexp ((π * k / 3 : ℝ) * I) with hc
  set c' := cexp (-((π * k / 3 : ℝ) * I)) with hc'
  have hcc : c * c' = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  obtain ⟨g, hg, ht, hv, heq⟩ := exists_line_solution triangleVertices (contDiff_const.mul hφ)
    ⟨r, hr, fun z hz => by rw [hs z hz, mul_zero c']⟩
  have hgd : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ g z := fun z hz =>
    ((hg.mono (ball_subset_sdiff_vertices _)).contDiffAt
      (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  refine ⟨fun z => g z * c, hg.mul contDiffOn_const, fun j t htj => ?_, fun j => (hv j).mul
    (norm_vertex _ _) (fun z hz => (hgd z hz).differentiableWithinAt) contDiffAt_const,
    fun z hz => ?_⟩
  · rw [diskExtension_eq_zero_of_threeLines (threeLine_inter_threeLine two_pos (by norm_num) k) hu _
      (mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le)]
    have h1 : ∀ l : ℕ, (g (cexp (t * I)) * cexp (-((π * l / 3 : ℝ) * I))).im = 0 →
        (fun _ : Fin 1 => g (cexp (t * I)) * c) ∈ tangentVectors (d := 1) (threeLine (k + l)) 0 :=
      fun l hl => (mem_tangentVectors_line_iff (zero_mem_line _)).2 <| by
        change (g (cexp (t * I)) * c * cexp (-((π * (k + l : ℕ) / 3 : ℝ) * I))).im = 0
        have h2 : c * cexp (-((π * (k + l : ℕ) / 3 : ℝ) * I)) = cexp (-((π * l / 3 : ℝ) * I)) := by
          rw [hc, ← exp_add]
          push_cast
          ring_nf
        rwa [mul_assoc, h2]
    have h3 : (g (cexp (t * I)) * cexp (-((π * j / 3 : ℝ) * I))).im = 0 := by
      have h4 := ht j t htj
      rwa [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h4
    fin_cases j
    exacts [h1 0 h3, h1 1 h3, h1 2 h3]
  · rw [fderiv_mul_const (hgd z hz)]
    simp only [smul_apply, smul_eq_mul]
    linear_combination c * heq z hz + φ z * hcc

/-- The constant map at the origin is a holomorphic triangle when its three sides pass there. -/
theorem isHolomorphicPolygon_const_zero {T : Fin 3 → Set (Fin 1 → ℂ)} (h : ∀ j, 0 ∈ T j) :
    IsHolomorphicPolygon (X := Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (standardStructure 1) triangleVertices T 0
      0 (ContinuousMap.const _ 0) := by
  refine ⟨⟨fun z _ => rfl, fun i z _ => rfl, fun j t _ z _ => h j⟩,
    fun z _ => standardStructure_apply_apply z, fun _ => 0, fun z => rfl, contMDiffOn_const,
    fun z _ => ?_⟩
  have h : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (fun _ : ℂ => (0 : Fin 1 → ℂ)) z :
      ℂ →L[ℝ] Fin 1 → ℂ) = 0 := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_const_apply _
  rw [h]
  exact (map_zero (standardStructure 1 z (0 : Fin 1 → ℂ))).symm

/-- The argument of the weight of the triangle along its sides. -/
theorem exists_weight_triangle {k : Fin 3} {t : ℝ}
    (ht : t ∈ Ioo (triangleVertices.angle k.succ) (triangleVertices.angle k.castSucc)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      weight triangleVertices (cexp (t * I)) = ρ * cexp ((t / 2 + π * k / 3 : ℝ) * I) := by
  obtain ⟨ρ, hρ, h⟩ := exists_weight_eq triangleVertices ht
  refine ⟨ρ, hρ, h.trans ?_⟩
  have h1 : ∑ j : Fin 3, triangleVertices.angle j.castSucc = -π := by
    rw [Fin.sum_univ_three]
    change π / 2 + -(π / 2) + -π = -π
    ring
  congr 3
  rw [h1]
  push_cast
  ring

/-- The tangent vectors of the lines in the other order. -/
theorem im_mul_exp_eq_zero {v : Fin 1 → ℂ} {j : Fin 3} (h : v ∈ tangentVectors (d := 1)
      ((![threeLine 0, threeLine 2, threeLine 1] : Fin 3 → _) j) 0) :
    (v 0 * cexp ((π * j / 3 : ℝ) * I)).im = 0 := by
  have key {k l : ℕ} (hkl : k + l = 3) (hk : v ∈ tangentVectors (d := 1) (threeLine k) 0) :
      (v 0 * cexp ((π * l / 3 : ℝ) * I)).im = 0 := by
    have h1 : (v 0 * cexp (-((π * k / 3 : ℝ) * I))).im = 0 :=
      (mem_tangentVectors_line_iff (zero_mem_line _)).1 hk
    have h2 : cexp ((π * l / 3 : ℝ) * I) = -cexp (-((π * k / 3 : ℝ) * I)) := by
      have h3 : (l : ℝ) = 3 - k := by
        rw [eq_sub_iff_add_eq']
        exact_mod_cast hkl
      rw [h3, ← neg_one_mul, ← exp_pi_mul_I, ← exp_add]
      push_cast
      ring_nf
    rw [h2, mul_neg, neg_im, h1, neg_zero]
  fin_cases j
  · have h1 : (v 0 * cexp (-((π * (0 : ℕ) / 3 : ℝ) * I))).im = 0 :=
      (mem_tangentVectors_line_iff (zero_mem_line _)).1 h
    simpa using h1
  · exact key (k := 2) (l := 1) rfl h
  · exact key (k := 1) (l := 2) rfl h

/-- **In the other order the constant triangle is not regular.** -/
theorem not_isSmoothlyTransverse_threeLines :
    ¬ IsSmoothlyTransverse (X := Fin 1 → ℂ) (standardStructure 1) triangleVertices
      ![threeLine 0, threeLine 2, threeLine 1] := by
  intro H
  have hS := contDiff_pole
  obtain ⟨g, hc, ht, hv, heq⟩ := (isSmoothlyRegular_plane_iff.1 (H _ _ _
    (isHolomorphicPolygon_const_zero
    fun j => by fin_cases j <;> exact zero_mem_line _))).2
    (fun z => fderiv ℝ pole z I - I * fderiv ℝ pole z 1)
    (((hS.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
      (contDiff_const.mul ((hS.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)))
    ⟨1 / 2, by norm_num, fun z hz => by
      have h1 : pole =ᶠ[𝓝 z] fun z => I * z⁻¹ := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
        exact pole_of_le hw.le
      have h2 : DifferentiableAt ℂ (fun z : ℂ => I * z⁻¹) z :=
        (differentiableAt_id.inv (norm_pos_iff.1 (by linarith))).const_mul _
      rw [h1.fderiv_eq, (differentiableAt_complex_iff_differentiableAt_real.1 h2).2, smul_eq_mul,
        sub_self]⟩
  obtain ⟨k, hkd, hkz⟩ := exists_diffContOnCl_sub hS hc hv heq
  set w := weight triangleVertices with hw
  set M : ℂ → ℂ := fun z => (I - z * k z) * w z with hM
  have hMd : DiffContOnCl ℂ M (ball 0 1) :=
    ((Differentiable.diffContOnCl (differentiable_const I)).sub
      (differentiable_id.diffContOnCl.smul hkd)).smul diffContOnCl_weight
  have hM0 : M 0 = I := by simp [hM, hw, weight]
  have hMv : ∀ j : Fin 3, M (cexp (triangleVertices.angle j.castSucc * I)) = 0 := fun j => by
    rw [hM, hw]
    simp only [weight_vertex, mul_zero]
  obtain ⟨b, hb⟩ := eq_cubic_of_real hMd fun s hs => by
    have hs2 : ‖s ^ 2‖ = 1 := by rw [norm_pow, hs, one_pow]
    by_cases hv' : ∃ j : Fin 3, s ^ 2 = cexp (triangleVertices.angle j.castSucc * I)
    · obtain ⟨j, hj⟩ := hv'
      rw [hj, hMv, zero_mul, zero_im]
    push Not at hv'
    have hss : s * conj s = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, hs]
      simp
    have h1 : M (s ^ 2) = s ^ 2 * g (s ^ 2) * w (s ^ 2) := by
      have h0 : s ≠ 0 := norm_pos_iff.1 (by rw [hs]; exact one_pos)
      simp only [hM]
      rw [hkz _ (mem_closedBall_zero_iff.2 hs2.le) hv', pole_of_le (by rw [hs2]; norm_num)]
      field_simp
      ring
    obtain ⟨j, t, htj, hz⟩ := exists_mem_side triangleVertices hs2 hv'
    obtain ⟨ρ, -, hρ⟩ := exists_weight_triangle htj
    have hg : (g (s ^ 2) * cexp ((π * j / 3 : ℝ) * I)).im = 0 := by
      have h2 := ht j t htj
      rw [diskExtension_of_mem _ (hz ▸ mem_closedBall_zero_iff.2 hs2.le)] at h2
      rw [hz]
      exact im_mul_exp_eq_zero h2
    have hE : cexp ((t / 2 : ℝ) * I) = s ∨ cexp ((t / 2 : ℝ) * I) = -s := by
      refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
      rw [hz, ← exp_nat_mul]
      congr 1
      push_cast
      ring
    have h3 : M (s ^ 2) * conj s ^ 3 =
        ρ * (conj s * cexp ((t / 2 : ℝ) * I) * (g (s ^ 2) * cexp ((π * j / 3 : ℝ) * I))) := by
      have h4 : cexp ((t / 2 + π * j / 3 : ℝ) * I) =
          cexp ((t / 2 : ℝ) * I) * cexp ((π * j / 3 : ℝ) * I) := by
        rw [← exp_add]
        push_cast
        ring_nf
      rw [h1, hw, hz, hρ, ← hz, h4]
      linear_combination g (s ^ 2) * ρ * cexp ((t / 2 : ℝ) * I) * cexp ((π * j / 3 : ℝ) * I) *
        conj s * (s * conj s + 1) * hss
    rw [h3, im_ofReal_mul]
    rcases hE with hE | hE
    · rw [hE, mul_comm (conj s), hss, one_mul, hg, mul_zero]
    · rw [hE, mul_neg, mul_comm (conj s), hss, neg_mul, one_mul, neg_im, hg, neg_zero, mul_zero]
  have e (j : Fin 3) {v : ℂ} (h : cexp (triangleVertices.angle j.castSucc * I) = v) :
      0 = I + b * v + conj b * v ^ 2 - I * v ^ 3 := by
    have h1 := hb _ (mem_closedBall_zero_iff.2 (norm_vertex triangleVertices j).le)
    rwa [hMv, h, hM0, conj_I, neg_mul, ← sub_eq_add_neg] at h1
  have e0 := e 0 (v := I) (by
    change cexp ((π / 2 : ℝ) * I) = I
    rw [exp_ofReal_mul_I]
    simp)
  have e1 := e 1 (v := -I) (by
    change cexp ((-(π / 2) : ℝ) * I) = -I
    rw [exp_ofReal_mul_I]
    simp)
  have e2 := e 2 (v := -1) (by
    change cexp ((-π : ℝ) * I) = -1
    rw [exp_ofReal_mul_I]
    simp)
  have h1 : conj b = I := by linear_combination (e0 + e1) / 2 + conj b * I_sq
  have h2 : b = -I := by rw [← conj_conj b, h1, conj_I]
  rw [h1, h2] at e2
  exact I_ne_zero (by linear_combination -e2 / 4)

end Triangles

end Published2.HolomorphicPolygon

end
