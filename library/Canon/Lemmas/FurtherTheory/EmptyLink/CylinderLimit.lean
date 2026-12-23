/-
Cylinder functions of singular connections are continuous for uniform convergence.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Perturbation
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.InstantonFloer.Closed.HolonomyLoop
import Canon.Lemmas.InstantonFloer.FlatFamily

/-!
# Limits of cylinder functions

The holonomy in `U(2)` of a continuous imaginary form is a phase times the matrix of its parallel
transport in the unit quaternions, which differs from that of another form by at most the distance
of the two forms along the curve.  So the cylinder functions of singular connections are continuous
for uniform convergence.

* `FurtherTheory.EmptyLink.exists_holonomy_eq`: the holonomy by the transport.
* `FurtherTheory.EmptyLink.tendsto_cylinderFunction`: the limit.
-/

open Set MeasureTheory Manifold InstantonFloer Filter
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FurtherTheory.EmptyLink

/-- Two parallel transports of imaginary coefficients differ by at most the difference of the
coefficients. -/
theorem norm_imaginaryTransport_sub_le {γ γ' w w' : ℝ → ℍ[ℝ]} (hγ : ∀ t, (γ t).re = 0)
    (hγ' : ∀ t, (γ' t).re = 0) (hw0 : w 0 = 1) (hw : ∀ t, HasDerivAt w (-(γ t) * w t) t)
    (hw0' : w' 0 = 1) (hw' : ∀ t, HasDerivAt w' (-(γ' t) * w' t) t) {δ : ℝ}
    (hδ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - γ' t‖ ≤ δ) : ‖w' 1 - w 1‖ ≤ δ := by
  have h1 := SingularInstanton.norm_eq_one_of_transport hγ hw0 hw
  have h1' := SingularInstanton.norm_eq_one_of_transport hγ' hw0' hw'
  have hd : ∀ t, HasDerivAt (fun t => star (w t) * w' t) (star (w t) * (γ t - γ' t) * w' t) t :=
    fun t => by
      refine ((SingularInstanton.hasDerivAt_star (hw t)).mul (hw' t)).congr_deriv ?_
      rw [star_mul, star_neg, Quaternion.star_eq_neg.2 (hγ t), neg_neg]
      noncomm_ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := 1) (C := δ)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => by
      rw [norm_mul, norm_mul, norm_star, h1, h1', one_mul, mul_one]
      exact hδ t (Ico_subset_Icc_self ht)) 1 (right_mem_Icc.2 zero_le_one)
  have hs : w 1 * star (w 1) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h1, mul_one,
      Quaternion.coe_one]
  calc ‖w' 1 - w 1‖ = ‖w 1 * (star (w 1) * w' 1 - star (w 0) * w' 0)‖ := by
        rw [hw0, hw0', star_one, mul_sub, ← mul_assoc, hs, one_mul, mul_one, mul_one]
    _ ≤ δ := by rw [norm_mul, h1, one_mul]; simpa using h

/-- Parallel transports of a skew-Hermitian form are determined by their initial values. -/
theorem eq_of_skewHermitian {A u w : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ t, star (A t) = -A t) (h0 : u 0 = w 0)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      HasDerivWithinAt (fun s => u s a b) ((-A t * u t) a b) (Icc 0 1) t)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b,
      HasDerivWithinAt (fun s => w s a b) ((-A t * w t) a b) (Icc 0 1) t) : u 1 = w 1 := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s => ∑ a, ∑ b, ‖u s a b - w s a b‖ ^ 2) 0 (Icc 0 1) t := fun t ht => by
    refine (HasDerivWithinAt.fun_sum fun a _ => HasDerivWithinAt.fun_sum fun b _ =>
      ((hu t ht a b).fun_sub (hw t ht a b)).norm_sq).congr_deriv ?_
    have h : ∀ a b, star (A t b a) = -A t a b := fun a b => congrFun (congrFun (hA t) a) b
    have h00 : (A t 0 0).re = 0 := by simpa [self_eq_neg] using congrArg Complex.re (h 0 0)
    have h11 : (A t 1 1).re = 0 := by simpa [self_eq_neg] using congrArg Complex.re (h 1 1)
    have hre : (A t 1 0).re = -(A t 0 1).re := by simpa using congrArg Complex.re (h 0 1)
    have him : (A t 1 0).im = (A t 0 1).im := by simpa using congrArg Complex.im (h 0 1)
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.neg_apply, Complex.inner, map_sub,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, h00, h11, hre,
      him]
    ring
  have h := constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) 1 (right_mem_Icc.2 zero_le_one)
  simp only [h0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h
  ext a b
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    sq_nonneg _).1 h a (Finset.mem_univ a)
  simpa [sub_eq_zero] using (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).1 h1 b
    (Finset.mem_univ b)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {θ : Fin 3 → M → ℝ} {B : Fin 3 → M → ℍ[ℝ]}

/-- The holonomy of a continuous imaginary form is a phase, which does not depend on the form, times
the matrix of its quaternionic transport. -/
theorem exists_holonomy_eq (hθ : ∀ i, Continuous (θ i)) (hB : ∀ i, Continuous (B i))
    (hre : ∀ i x, (B i x).re = 0) {c : ℝ → M} (hc : Continuous c) {v : Fin 3 → ℝ → ℝ}
    (hv : ∀ i, Continuous (v i))
    (hcv : ∀ i t, he.coeff i (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) = v i t) :
    ∃ w : ℝ → ℍ[ℝ], w 0 = 1 ∧ (∀ t, HasDerivAt w (-(∑ i, v i t • B i (c t)) * w t) t) ∧
      (holonomy he θ B c : Matrix (Fin 2) (Fin 2) ℂ) =
        Complex.exp (-(((∫ t in (0 : ℝ)..1, ∑ i, v i t * θ i (c t) : ℝ) : ℂ) * Complex.I / 2)) •
          Quaternion.toMatrix (w 1) := by
  set φ : ℝ → ℝ := fun t => ∑ i, v i t * θ i (c t)
  have hφ : Continuous φ := continuous_finsetSum _ fun i _ => (hv i).mul ((hθ i).comp hc)
  set Φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, φ s
  have hΦ : ∀ t, HasDerivAt Φ (φ t) t := fun t => (hφ.integral_hasStrictDerivAt 0 t).hasDerivAt
  set P : ℝ → ℂ := fun t => Complex.exp (-((Φ t : ℂ) * Complex.I / 2))
  have hP : ∀ t, HasDerivAt P (-((φ t : ℂ) * Complex.I / 2) * P t) t := fun t => by
    refine (((((hΦ t).ofReal_comp).mul_const Complex.I).div_const 2).fun_neg.cexp).congr_deriv ?_
    simp only [P]
    ring
  set γ : ℝ → ℍ[ℝ] := fun t => ∑ i, v i t • B i (c t)
  have hγ : Continuous γ := continuous_finsetSum _ fun i _ => (hv i).smul ((hB i).comp hc)
  have hγre : ∀ t, (γ t).re = 0 := fun t => by
    simp [γ, Fin.sum_univ_three, hre]
  obtain ⟨w, hw0, hw⟩ := @LinearEquationLine.exists_solution ℍ[ℝ] _ _ _ (fun t => -(γ t)) hγ.neg
  have hw1 := SingularInstanton.norm_eq_one_of_transport hγre hw0 hw
  refine ⟨w, hw0, hw, ?_⟩
  have hlift : ∀ t, liftAlongCurve he θ B c t =
      Quaternion.toMatrix (γ t) + ((φ t : ℂ) * Complex.I / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro t
    simp only [liftAlongCurve, hcv, γ, φ, map_sum, map_smul, smul_add, Finset.sum_add_distrib]
    congr 1
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hu : IsParallelTransport he θ B c fun t => P t • Quaternion.toMatrix (w t) := by
    refine ⟨by simp [P, Φ, hw0], fun t _ a b => ?_⟩
    have h1 := (hP t).mul (((Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap.comp
      Quaternion.toMatrixCLM).hasFDerivAt.comp_hasDerivAt t (hw t))
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    rw [hlift]
    show -((φ t : ℂ) * Complex.I / 2) * P t * Quaternion.toMatrix (w t) a b +
      P t * Quaternion.toMatrix (-(γ t) * w t) a b = _
    simp only [neg_mul, map_neg, map_mul, neg_add_rev, add_mul, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_neg]
    ring
  have hU : P 1 • Quaternion.toMatrix (w 1) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    have hn : P 1 * star (P 1) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp]
      simp
    rw [Matrix.mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, hn, one_smul]
    exact Matrix.mem_unitaryGroup_iff.1
      (Quaternion.toMatrix_mem_specialUnitaryGroup (hw1 1)).1
  have key : ∀ v, IsParallelTransport he θ B c v → v 1 = P 1 • Quaternion.toMatrix (w 1) :=
    fun v hv => eq_of_skewHermitian (fun t => by
      rw [hlift, star_add, ← Quaternion.toMatrix_star, Quaternion.star_eq_neg.2 (hγre t), map_neg,
        neg_add, star_smul, star_one, ← neg_smul]
      simp [neg_div]) (hv.1.trans hu.1.symm) hv.2 hu.2
  have hex : ∃! v : U2, ∃ u, IsParallelTransport he θ B c u ∧
      u 1 = (v : Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨⟨_, hU⟩, ⟨_, hu, rfl⟩, fun v ⟨u, hu, huv⟩ => Subtype.ext (huv.symm.trans (key u hu))⟩
  rw [holonomy, dif_pos hex]
  obtain ⟨u, hu, huv⟩ := hex.choose_spec.1
  exact huv.symm.trans (key u hu)

variable (q : CylinderData (𝓡 3) M) (j : Fin q.len)

/-- The coefficient along the frame of the velocity of the circles of a solid torus. -/
def circleSpeed (i : Fin 3) (p : ℝ × ℂ) : ℝ :=
  he.coeff i (q.loop j p.1 p.2)
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p : ℝ × ℂ => q.loop j p.1 p.2) p (1, 0))

theorem continuous_circleSpeed (i : Fin 3) : Continuous (circleSpeed he q j i) :=
  (Manifold.contDiff_coeff_mfderiv he (q.contMDiff_loop j) i (1, 0)).continuous

theorem coeff_velocity_loop (z : ℂ) (i : Fin 3) (t : ℝ) :
    he.coeff i (q.loop j t z) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => q.loop j t z) t (1 : ℝ)) =
      circleSpeed he q j i (t, z) := by
  have hl : HasDerivAt (fun r : ℝ => (r, z)) ((1 : ℝ), (0 : ℂ)) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t z)
  have h1 := mfderiv_comp t (g := fun p : ℝ × ℂ => q.loop j p.1 p.2) (f := fun r : ℝ => (r, z))
    ((q.contMDiff_loop j (t, z)).mdifferentiableAt (by simp)) hl.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hl.hasFDerivAt.fderiv] at h1
  refine congrArg (he.coeff i (q.loop j t z)) ?_
  refine (congrFun (congrArg DFunLike.coe h1) (1 : ℝ)).trans ?_
  exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p : ℝ × ℂ => q.loop j p.1 p.2) (t, z))
    (one_smul ℝ _)

/-- **The holonomies around the circles of a solid torus depend continuously** on the circle and,
for uniform convergence, on the form. -/
theorem tendsto_holonomy_loop {X : Type*} {l : Filter X} {A : X → Fin 3 → M → ℍ[ℝ]} {z : X → ℂ}
    {z₀ : ℂ} (hθ : ∀ i, Continuous (θ i)) (hA : ∀ x i, Continuous (A x i))
    (hAre : ∀ x i y, (A x i y).re = 0) (hB : ∀ i, Continuous (B i)) (hre : ∀ i x, (B i x).re = 0)
    (hz : Tendsto z l (𝓝 z₀)) (hAB : ∀ i, TendstoUniformly (fun x => A x i) (B i) l) :
    Tendsto (fun x => (holonomy he θ (A x) fun t => q.loop j t (z x) : Matrix (Fin 2) (Fin 2) ℂ)) l
      (𝓝 (holonomy he θ B fun t => q.loop j t z₀)) := by
  have hloop : Continuous fun p : ℝ × ℂ => q.loop j p.1 p.2 := (q.contMDiff_loop j).continuous
  have hv := continuous_circleSpeed he q j
  have hcirc : ∀ z : ℂ, Continuous fun t : ℝ => (t, z) := fun z => by fun_prop
  choose w hw0 hw hhol using fun x => exists_holonomy_eq he hθ (hA x) (hAre x)
    (hloop.comp (hcirc (z x))) (fun i => (hv i).comp (hcirc (z x)))
    fun i t => coeff_velocity_loop he q j (z x) i t
  obtain ⟨w', hw0', hw', hhol'⟩ := exists_holonomy_eq he hθ hB hre
    (hloop.comp (hcirc z₀)) (fun i => (hv i).comp (hcirc z₀))
    fun i t => coeff_velocity_loop he q j z₀ i t
  have hphase : Continuous fun z : ℂ => ∫ t in (0 : ℝ)..1,
      ∑ i, circleSpeed he q j i (t, z) * θ i (q.loop j t z) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z t => ∑ i, circleSpeed he q j i (t, z) * θ i (q.loop j t z)) ?_ 0 1
    exact continuous_finsetSum _ fun i _ => ((hv i).comp continuous_swap).mul
      ((hθ i).comp (hloop.comp continuous_swap))
  set G : ℂ × ℝ → ℍ[ℝ] := fun p => ∑ i, circleSpeed he q j i (p.2, p.1) • B i (q.loop j p.2 p.1)
  have hG : Continuous G := continuous_finsetSum _ fun i _ => ((hv i).comp continuous_swap).smul
    ((hB i).comp (hloop.comp continuous_swap))
  have hw1 : Tendsto (fun x => w x 1) l (𝓝 (w' 1)) := by
    obtain ⟨L, hL⟩ := ((isCompact_closedBall z₀ 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      |>.exists_bound_of_continuousOn (f := fun p : ℂ × ℝ => ∑ i, |circleSpeed he q j i (p.2, p.1)|)
        (continuous_finsetSum _ fun i _ => ((hv i).comp continuous_swap).abs).continuousOn
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL (z₀, 0) ⟨by simp, by simp⟩)
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1 : ∀ᶠ x in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖G (z x, t) - G (z₀, t)‖ < ε / 4 :=
      hz.eventually (isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun z t => ‖G (z, t) - G (z₀, t)‖ < ε / 4) fun t _ =>
          (show Continuous fun p : ℂ × ℝ => ‖G (p.1, p.2) - G (z₀, p.2)‖ by fun_prop).continuousAt
            |>.eventually_lt continuousAt_const (by simp [hε]))
    have hpos : 0 < ε / (4 * (L + 1)) := by positivity
    have h2 : ∀ᶠ x in l, ∀ i y, ‖B i y - A x i y‖ < ε / (4 * (L + 1)) := eventually_all.2 fun i =>
      (Metric.tendstoUniformly_iff.1 (hAB i) _ hpos).mono fun x hx y => by
        rw [← dist_eq_norm]; exact hx y
    filter_upwards [h1, h2, hz.eventually (Metric.closedBall_mem_nhds z₀ one_pos)] with x h1 h2 h3
    rw [dist_eq_norm]
    refine (norm_imaginaryTransport_sub_le (γ := fun t => G (z₀, t))
      (γ' := fun t => ∑ i, circleSpeed he q j i (t, z x) • A x i (q.loop j t (z x)))
      (fun t => by simp [G, Fin.sum_univ_three, hre]) (fun t => by simp [Fin.sum_univ_three, hAre])
      hw0' hw' (hw0 x) (hw x) (δ := ε / 2) fun t ht => ?_).trans_lt (half_lt_self hε)
    have h4 : ‖G (z x, t) - ∑ i, circleSpeed he q j i (t, z x) • A x i (q.loop j t (z x))‖ ≤
        L * (ε / (4 * (L + 1))) := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le_of_le _ fun i _ => (?_ : _ ≤
        |circleSpeed he q j i (t, z x)| * (ε / (4 * (L + 1))))).trans ?_
      · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (h2 i _).le (abs_nonneg _)
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hL (z x, t) ⟨h3, ht⟩)) hpos.le
    have h5 : L * (ε / (4 * (L + 1))) ≤ ε / 4 := by
      rw [← div_div, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc ‖G (z₀, t) - ∑ i, circleSpeed he q j i (t, z x) • A x i (q.loop j t (z x))‖
        ≤ ‖G (z₀, t) - G (z x, t)‖ +
          ‖G (z x, t) - ∑ i, circleSpeed he q j i (t, z x) • A x i (q.loop j t (z x))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add ((norm_sub_rev _ _).trans_le (h1 t ht).le) (h4.trans h5)
      _ = ε / 2 := by ring
  have hp : Continuous fun p : ℝ × ℍ[ℝ] => Complex.exp (-((p.1 : ℂ) * Complex.I / 2)) •
      Quaternion.toMatrixCLM p.2 := by fun_prop
  rw [show (holonomy he θ B fun t => q.loop j t z₀ : Matrix (Fin 2) (Fin 2) ℂ) = _ from hhol']
  exact ((hp.tendsto _).comp (((hphase.tendsto z₀).comp hz).prodMk_nhds hw1)).congr
    fun x => (hhol x).symm

/-- A smooth class function is continuous in the entries of the matrices. -/
theorem tendsto_classFunction {n : ℕ} {h : (Fin n → U2) → ℝ} (hh : IsSmoothClassFunction h)
    {X : Type*} {l : Filter X} {u : X → Fin n → U2} {u₀ : Fin n → U2}
    (hu : ∀ i, Tendsto (fun x => (u x i : Matrix (Fin 2) (Fin 2) ℂ)) l (𝓝 (u₀ i))) :
    Tendsto (fun x => h (u x)) l (𝓝 (h u₀)) := by
  obtain ⟨-, H, hH, hhH⟩ := hh
  simp only [hhH]
  exact (hH.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hu i) a) b))

/-- A smooth class function is bounded. -/
theorem exists_abs_classFunction_le {n : ℕ} {h : (Fin n → U2) → ℝ} (hh : IsSmoothClassFunction h) :
    ∃ C, ∀ u, |h u| ≤ C := by
  obtain ⟨-, H, hH, hhH⟩ := hh
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin n → Fin 2 → Fin 2 → ℂ) 1)
    |>.exists_bound_of_continuousOn hH.continuous.continuousOn
  refine ⟨C, fun u => (congrArg abs (hhH u)).trans_le (hC _ ?_)⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  refine fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => entry_norm_bound_of_unitary (u i).2 a b

variable [MeasurableSpace M] [BorelSpace M]

include he in
/-- The continuous representative of a form which is almost everywhere equal to a continuous one. -/
theorem continuousRep_eq {b : Fin 3 → M → ℍ[ℝ]} {i : Fin 3} (hb : Continuous (b i))
    (h : B i =ᵐ[frameVolume e] b i) : continuousRep e B i = b i := by
  have := isOpenPosMeasure_frameVolume he
  have hex : ∃ g, Continuous g ∧ B i =ᵐ[frameVolume e] g := ⟨b i, hb, h⟩
  rw [continuousRep, dif_pos hex]
  exact (hex.choose_spec.1.ae_eq_iff_eq (frameVolume e) hb).1 (hex.choose_spec.2.symm.trans h)

/-- **Cylinder functions are continuous for uniform convergence** of continuous forms. -/
theorem tendsto_cylinderFunction {B' A : ℕ → Fin 3 → M → ℍ[ℝ]} {b : Fin 3 → M → ℍ[ℝ]}
    (hθ : ∀ i, Continuous (θ i)) (hA : ∀ n i, Continuous (A n i)) (hAre : ∀ n i x, (A n i x).re = 0)
    (hb : ∀ i, Continuous (b i)) (hbre : ∀ i x, (b i x).re = 0)
    (hBA : ∀ n i, B' n i =ᵐ[frameVolume e] A n i) (hBb : ∀ i, B i =ᵐ[frameVolume e] b i)
    (hAb : ∀ i, TendstoUniformly (fun n => A n i) (b i) atTop) (μ : DiscDensity) :
    Tendsto (fun n => cylinderFunction he θ μ q (B' n)) atTop
      (𝓝 (cylinderFunction he θ μ q B)) := by
  obtain ⟨C, hC⟩ := exists_abs_classFunction_le q.isSmoothClassFunction
  have hrep : continuousRep e B = b := funext fun i => continuousRep_eq he (hb i) (hBb i)
  have hrepA : ∀ n, continuousRep e (B' n) = A n := fun n =>
    funext fun i => continuousRep_eq he (hA n i) (hBA n i)
  simp only [cylinderFunction, hrep, hrepA]
  have hμ : Integrable μ.toFun := μ.contDiff.continuous.integrable_of_hasCompactSupport
    (Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
      (Metric.isBounded_ball.subset μ.tsupport_subset))
  refine tendsto_integral_of_dominated_convergence (fun z => C * |μ.toFun z|) (fun n => ?_)
    (hμ.abs.const_mul C) (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul ?_ μ.contDiff.continuous)
    exact continuous_iff_continuousAt.2 fun z₀ => tendsto_classFunction q.isSmoothClassFunction
      fun j => tendsto_holonomy_loop he q j hθ (fun _ => hA n) (fun _ => hAre n) (hA n) (hAre n)
        tendsto_id fun i => Metric.tendstoUniformly_iff.2 fun ε hε => by simp [hε]
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
  · exact (tendsto_classFunction q.isSmoothClassFunction fun j => tendsto_holonomy_loop he q j hθ hA
      hAre hb hbre tendsto_const_nhds hAb).mul_const _

end FurtherTheory.EmptyLink
