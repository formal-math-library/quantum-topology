/-
The formal gradients of cylinder functions at connections of Sobolev class.
-/
import Canon.Lemmas.FurtherTheory.EmptyLink.CylinderLimit
import Canon.Lemmas.FurtherTheory.EmptyLink.PerturbedClasses
import Canon.Lemmas.FurtherTheory.EmptyLink.PerturbedRegularity
import Canon.Lemmas.InstantonFloer.KillingForm
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# The gradients of cylinder functions at connections of Sobolev class

The formal gradient of a cylinder function of singular connections is given by the derivatives along
smooth forms.  Here the link is empty and the manifold closed.  Since the cylinder functions are
continuous for uniform convergence and have uniform tangents, the derivatives along continuous forms
are given by the gradient too, the gradient is continuous in the connection, and it is equivariant
under the gauge transformations of Sobolev class.

* `FurtherTheory.EmptyLink.tendsto_formPairing_gradient`: continuity.
* `FurtherTheory.EmptyLink.hasDerivAt_cylinder`: the derivatives along continuous forms.
* `FurtherTheory.EmptyLink.gradient_gauge`: equivariance.
-/

open Set MeasureTheory Manifold InstantonFloer Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

namespace FurtherTheory.EmptyLink

/-- The error of the tangent of a function with bounded second derivative. -/
theorem abs_sub_tangent_le {f : ℝ → ℝ} {C : ℝ} (hf : ContDiff ℝ 2 f)
    (hC : ∀ s, |iteratedDeriv 2 f s| ≤ C) (s : ℝ) :
    |f s - f 0 - s * deriv f 0| ≤ C * s ^ 2 := by
  have h1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) f from
    by simpa [one_add_one_eq_two] using hf)).2.2
  have hd : Differentiable ℝ (deriv f) := h1.differentiable (by simp)
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have h2 : ∀ t, |deriv f t - deriv f 0| ≤ C * |t| := fun t => by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (x := 0) (y := t)
      (f := deriv f) (C := C) (fun r _ => hd r) (fun r _ => by
        have := hC r
        rwa [iteratedDeriv_succ, iteratedDeriv_one] at this) convex_univ (mem_univ _) (mem_univ _)
    simpa using h
  have hd' : ∀ t, HasDerivAt (fun t => f t - t * deriv f 0) (deriv f t - deriv f 0) t := fun t => by
    simpa using (hf1 t).hasDerivAt.fun_sub ((hasDerivAt_id t).mul_const (deriv f 0))
  have h3 := Convex.norm_image_sub_le_of_norm_deriv_le (s := Metric.closedBall (0 : ℝ) |s|)
    (x := 0) (y := s) (f := fun t => f t - t * deriv f 0) (C := C * |s|)
    (fun t _ => (hd' t).differentiableAt) (fun t ht => by
      rw [(hd' t).deriv]
      refine (h2 t).trans (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hC 0)))
      simpa using ht) (convex_closedBall _ _) (by simp) (by simp)
  rw [zero_mul, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_right_comm, mul_assoc,
    abs_mul_abs_self, ← sq] at h3
  exact h3

/-- If functions with uniform tangents converge, then so do the slopes. -/
theorem tendsto_slope {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ} {p : ℕ → ℝ} {q C : ℝ}
    (hφ : ∀ n s, |φ n s - φ n 0 - s * p n| ≤ C * s ^ 2) (hψ : ∀ s, |ψ s - ψ 0 - s * q| ≤ C * s ^ 2)
    (hlim : ∀ s, Tendsto (fun n => φ n s) atTop (𝓝 (ψ s))) : Tendsto p atTop (𝓝 q) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hψ 1)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set s := ε / (4 * (C + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hCs : C * s * 4 ≤ ε := by
    rw [hs, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [Metric.tendsto_nhds.1 (hlim s) (ε * s / 8) (by positivity),
    Metric.tendsto_nhds.1 (hlim 0) (ε * s / 8) (by positivity)] with n h1 h2
  rw [Real.dist_eq] at h1 h2 ⊢
  have h3 := hφ n s
  have h4 := hψ s
  rw [abs_lt] at h1 h2 ⊢
  rw [abs_le] at h3 h4
  constructor <;> nlinarith

/-- The imaginary part of a quaternion is a linear map. -/
theorem exists_clm_im : ∃ L : ℍ[ℝ] →L[ℝ] ℍ[ℝ], (∀ q, (L q).re = 0) ∧ (∀ q, q.re = 0 → L q = q) ∧
    ∀ q, ‖L q‖ ≤ ‖q‖ := by
  obtain ⟨S, hS⟩ := Closed.exists_clm_eq_star
  refine ⟨(2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ ℍ[ℝ] - S), fun q => ?_, fun q hq => ?_, fun q => ?_⟩
  · simp [hS]
  · show (2 : ℝ)⁻¹ • (q - S q) = q
    rw [hS, Quaternion.star_eq_neg.2 hq, sub_neg_eq_add, ← two_smul ℝ q, smul_smul]
    norm_num
  · show ‖(2 : ℝ)⁻¹ • (q - S q)‖ ≤ ‖q‖
    rw [hS, norm_smul]
    have := norm_sub_le q (star q)
    rw [norm_star] at this
    norm_num
    linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {B₀ B A V V' : Form M} {k : ℕ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Continuous imaginary forms are uniform limits of smooth ones. -/
theorem exists_isConnection_dist_le {c : Form M} (hc : ∀ a, Continuous (c a))
    (hcre : ∀ a x, (c a x).re = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Form M, IsConnection A ∧ ∀ a x, ‖A a x - c a x‖ ≤ ε := by
  obtain ⟨L, hL0, hL1, hL⟩ := exists_clm_im
  choose g hg using fun a => (hc a).exists_contMDiff_approx (𝓡 3) ⊤
    (continuous_const (y := ε)) fun _ => hε
  refine ⟨fun a x => L (g a x), fun a => ⟨L.contMDiff.comp (g a).contMDiff, fun x => hL0 _⟩,
    fun a x => ?_⟩
  rw [← hL1 _ (hcre a x), ← map_sub]
  exact (hL _).trans ((dist_eq_norm _ _).symm.trans_le ((hg a).1 x).le)

omit [T2Space M] [CompactSpace M] in
/-- The pairing of forms is eight times their inner product in square mean. -/
theorem formPairing_eq (hA : ∀ a x, (A a x).re = 0) :
    formPairing e.toFun V A = 8 * ∫ x, ∑ a, ⟪V a x, A a x⟫ ∂frameVolume e.toFun := by
  rw [formPairing, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [SingularInstanton.killingForm_quaternion, Quaternion.inner_def]
  simp [hA]

omit [T2Space M] in
/-- The pairing is continuous for uniform convergence. -/
theorem tendsto_formPairing (hV : ∀ a, MemLp (V a) 2 (frameVolume e.toFun)) {c : ℕ → Form M}
    (hc : ∀ n a, Continuous (c n a)) (hcre : ∀ n a x, (c n a x).re = 0) (hA : ∀ a, Continuous (A a))
    (hAre : ∀ a x, (A a x).re = 0) (h : ∀ a, TendstoUniformly (fun n => c n a) (A a) atTop) :
    Tendsto (fun n => formPairing e.toFun V (c n)) atTop (𝓝 (formPairing e.toFun V A)) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  choose R hR using fun a => isCompact_univ.exists_bound_of_continuousOn (hA a).continuousOn
  simp only [formPairing_eq hAre, formPairing_eq (hcre _)]
  refine Tendsto.const_mul 8 (tendsto_integral_filter_of_dominated_convergence
    (fun x => ∑ a, ‖V a x‖ * (R a + 1)) (.of_forall fun n => ?_) ?_ ?_ (ae_of_all _ fun x => ?_))
  · exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
      (hV a).1.inner (hc n a).aestronglyMeasurable
  · filter_upwards [eventually_all.2 fun a => Metric.tendstoUniformly_iff.1 (h a) 1 one_pos]
      with n hn
    refine ae_of_all _ fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h1 := hn a x
    rw [dist_comm, dist_eq_norm] at h1
    linarith [norm_le_norm_add_norm_sub' (c n a x) (A a x), hR a x (mem_univ x)]
  · exact integrable_finsetSum _ fun a _ => ((hV a).integrable one_le_two).norm.mul_const _
  · exact tendsto_finsetSum _ fun a _ => tendsto_const_nhds.inner ((h a).tendsto_at x)

/-- A form is determined by its pairings with smooth forms. -/
theorem ae_eq_of_formPairing_eq (hV : ∀ a, MemLp (V a) 2 (frameVolume e.toFun))
    (hV' : ∀ a, MemLp (V' a) 2 (frameVolume e.toFun))
    (hre : ∀ a, ∀ᵐ x ∂frameVolume e.toFun, (V a x).re = 0)
    (hre' : ∀ a, ∀ᵐ x ∂frameVolume e.toFun, (V' a x).re = 0)
    (h : ∀ c, IsConnection c → formPairing e.toFun V c = formPairing e.toFun V' c) (a : Fin 3) :
    V a =ᵐ[frameVolume e.toFun] V' a := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have key : ∀ u : ℍ[ℝ], u.re = 0 → ∀ᵐ x ∂frameVolume e.toFun,
      ((V a x).imI - (V' a x).imI) * u.imI + ((V a x).imJ - (V' a x).imJ) * u.imJ +
        ((V a x).imK - (V' a x).imK) * u.imK = 0 := by
    intro u hu
    suffices h : ∀ᵐ x ∂frameVolume e.toFun, ⟪V a x - V' a x, u⟫ = 0 from h.mono fun x hx => by
      rw [Quaternion.inner_def] at hx
      simpa [hu] using hx
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 3)
      ((((hV a).sub (hV' a)).inner_const u).locallyIntegrable one_le_two) fun g hg hgc => ?_
    set c : Form M := Function.update 0 a fun x => g x • u
    have hc : IsConnection c := fun b => by
      by_cases hb : b = a
      · subst hb
        simp only [c, Function.update_self]
        exact ⟨hg.smul contMDiff_const, fun x => by simp [hu]⟩
      · simp only [c, Function.update_of_ne hb]
        exact ⟨contMDiff_const, fun x => rfl⟩
    have hp := h c hc
    have hi : ∀ {V : Form M}, (∀ a, MemLp (V a) 2 (frameVolume e.toFun)) →
        Integrable (fun x => g x * ⟪V a x, u⟫) (frameVolume e.toFun) := fun hV =>
      (((hV a).inner_const u).locallyIntegrable
        one_le_two).integrable_smul_left_of_hasCompactSupport hg.continuous hgc
    have hs : ∀ (V : Form M) x, ∑ b, ⟪V b x, c b x⟫ = g x * ⟪V a x, u⟫ := fun V x => by
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [c, Function.update_of_ne hb]) (by simp)]
      simp [c, inner_smul_right]
    rw [formPairing_eq fun b => (hc b).2, formPairing_eq fun b => (hc b).2] at hp
    simp only [hs] at hp
    have := mul_left_cancel₀ (by norm_num) hp
    simp only [inner_sub_left, smul_eq_mul, mul_sub]
    rw [integral_sub (hi hV) (hi hV'), this, sub_self]
  filter_upwards [key ⟨0, 1, 0, 0⟩ rfl, key ⟨0, 0, 1, 0⟩ rfl, key ⟨0, 0, 0, 1⟩ rfl, hre a, hre' a]
    with x h1 h2 h3 h4 h5
  exact Quaternion.ext _ _ (h4.trans h5.symm)
    (sub_eq_zero.1 (by simpa only [mul_one, mul_zero, add_zero] using h1))
    (sub_eq_zero.1 (by simpa only [mul_one, mul_zero, add_zero, zero_add] using h2))
    (sub_eq_zero.1 (by simpa only [mul_one, mul_zero, zero_add] using h3))

/-- Imaginary forms of class `L²_k` are singular connections. -/
theorem mem_singularConnections_of_memFrameL2Sobolev (hB₀ : IsConnection B₀)
    (hre : ∀ a, ∀ᵐ x ∂frameVolume e.toFun, (B a x).re = 0)
    (hB : ∀ a, MemFrameL2Sobolev e.isFrame k (B a)) : B ∈ singularConnections e.isFrame B₀ k :=
  ⟨hre, (memCovariantL2Sobolev_iff (fun a => (hB₀ a).1) k).2 fun J =>
    ((hB (J 0)).add (memFrameL2Sobolev_of_contMDiff e.isFrame k (hB₀ (J 0)).1.neg)).congr_ae
      (ae_of_all _ fun x => by simp [sub_eq_add_neg])⟩

/-- Smooth connections are singular connections. -/
theorem mem_singularConnections (hB₀ : IsConnection B₀) (hA : IsConnection A) :
    A ∈ singularConnections e.isFrame B₀ k :=
  mem_singularConnections_of_memFrameL2Sobolev hB₀ (fun a => ae_of_all _ (hA a).2) fun a =>
    memFrameL2Sobolev_of_contMDiff e.isFrame k (hA a).1

/-- The singular connections are preserved by variations of class `L²_k`. -/
theorem add_smul_mem_singularConnections (hB₀ : IsConnection B₀)
    (hB : B ∈ singularConnections e.isFrame B₀ k) (hA : ∀ a, MemFrameL2Sobolev e.isFrame k (A a))
    (hAre : ∀ a x, (A a x).re = 0) (s : ℝ) : B + s • A ∈ singularConnections e.isFrame B₀ k := by
  refine ⟨fun i => (hB.1 i).mono fun x hx => by simp [hx, hAre i x],
    (memCovariantL2Sobolev_iff (fun a => (hB₀ a).1) k).2 fun J => ?_⟩
  refine (((memCovariantL2Sobolev_iff (fun a => (hB₀ a).1) k).1 hB.2 J).add
    ((hA (J 0)).const_smul s)).congr_ae (ae_of_all _ fun x => ?_)
  simp
  abel

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A smooth imaginary form on a closed manifold is a test variation. -/
theorem isTestVariation (hA : IsConnection A) : IsTestVariation (𝓡 3) A := fun i =>
  ⟨(hA i).1, HasCompactSupport.of_compactSpace _, (hA i).2⟩

variable (d : HolonomyPerturbationData e.isFrame B₀ k)

/-- The `i`-th cylinder function. -/
abbrev cylinder (i : ℕ) : Form M → ℝ :=
  cylinderFunction e.isFrame d.det d.density (d.cylinder i)

/-- The cylinder functions have uniform tangents. -/
theorem exists_abs_cylinder_sub_le (hB₀ : IsConnection B₀) (i : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C, ∀ B ∈ singularConnections e.isFrame B₀ k, ∀ c : Form M, IsConnection c →
      (∀ a x, ‖c a x‖ ≤ r) → ∀ s : ℝ, |cylinder d i (B + s • c) - cylinder d i B -
        s * formPairing e.toFun (d.gradient i B) c| ≤ C * s ^ 2 := by
  obtain ⟨K, hK⟩ := d.derivative_bound 2
  refine ⟨K * d.weight i * r ^ 2, fun B hB c hc hcr s => ?_⟩
  set c' : Form M := r⁻¹ • c
  have hc' : IsConnection c' := hc.smul _
  have hc1 : ∀ a x, ‖c' a x‖ ≤ 1 := fun a x => by
    simp only [c', Pi.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    rw [inv_mul_le_iff₀ hr, mul_one]
    exact hcr a x
  have hcc : c = r • c' := by simp [c', smul_smul, hr.ne']
  have htest := isTestVariation hc'
  have hmem := add_smul_mem_singularConnections hB₀ hB
    (fun a => memFrameL2Sobolev_of_contMDiff e.isFrame k (hc' a).1) fun a => (hc' a).2
  have h := abs_sub_tangent_le (f := fun s : ℝ => cylinder d i (B + s • c'))
    ((d.smooth i B hB c' htest).1.of_le (WithTop.coe_le_coe.2 le_top)) (fun s => by
      have := congrFun (iteratedDeriv_comp_const_add 2 (fun s : ℝ => cylinder d i (B + s • c')) s) 0
      rw [add_zero] at this
      rw [← this]
      simpa only [add_smul, add_assoc] using (hK i _ (hmem s) c' htest hc1).1) (s * r)
  have hp : formPairing e.toFun (d.gradient i B) c =
      r * formPairing e.toFun (d.gradient i B) c' := by
    rw [hcc, formPairing_eq fun a => ((hc'.smul r) a).2, formPairing_eq fun a => (hc' a).2]
    simp only [Pi.smul_apply, inner_smul_right, ← Finset.mul_sum, integral_const_mul]
    ring
  rw [(d.isFormalL2Gradient i B hB c' htest).deriv, zero_smul, add_zero] at h
  rw [hp]
  convert h using 1
  · rw [hcc, smul_smul]
    ring_nf
  · ring

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace M] in
/-- Uniform convergence of forms on a line. -/
theorem tendstoUniformly_add_smul {c : ℕ → Form M}
    (h : ∀ a, TendstoUniformly (fun n => c n a) (A a) atTop) (B : Form M) (s : ℝ) (a : Fin 3) :
    TendstoUniformly (fun n => (B + s • c n) a) ((B + s • A) a) atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.1 (h a) (ε / (|s| + 1)) (by positivity)] with n hn x
  have h1 := hn x
  rw [lt_div_iff₀ (by positivity), dist_eq_norm] at h1
  rw [dist_eq_norm, show (B + s • A) a x - (B + s • c n) a x = s • (A a x - c n a x) by
    simp [smul_sub], norm_smul, Real.norm_eq_abs]
  nlinarith [norm_nonneg (A a x - c n a x), abs_nonneg s]

variable {b c : Form M}

/-- **The gradients of cylinder functions are continuous** for uniform convergence of the
connections and weak convergence of the gradients. -/
theorem tendsto_formPairing_gradient (hB₀ : IsConnection B₀)
    (hB : B ∈ singularConnections e.isFrame B₀ k) (hb : ∀ a, Continuous (b a))
    (hbre : ∀ a x, (b a x).re = 0) (hBb : ∀ a, B a =ᵐ[frameVolume e.toFun] b a) {A : ℕ → Form M}
    (hA : ∀ n, IsConnection (A n)) (hAb : ∀ a, TendstoUniformly (fun n => A n a) (b a) atTop)
    (i : ℕ) (hc : IsConnection c) :
    Tendsto (fun n => formPairing e.toFun (d.gradient i (A n)) c) atTop
      (𝓝 (formPairing e.toFun (d.gradient i B) c)) := by
  choose R hR using fun a => isCompact_univ.exists_bound_of_continuousOn
    (hc a).1.continuous.continuousOn
  obtain ⟨C, hC⟩ := exists_abs_cylinder_sub_le d hB₀ i
    (r := ∑ a, |R a| + 1) (by positivity)
  have hcr : ∀ a x, ‖c a x‖ ≤ ∑ a, |R a| + 1 := fun a x => by
    have := Finset.single_le_sum (f := fun a => |R a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
    linarith [hR a x (mem_univ x), le_abs_self (R a)]
  refine tendsto_slope (C := C) (φ := fun n s => cylinder d i (A n + s • c))
    (ψ := fun s => cylinder d i (B + s • c)) (fun n s => ?_) (fun s => ?_) fun s => ?_
  · simpa using hC _ (mem_singularConnections hB₀ (hA n)) c hc hcr s
  · simpa using hC _ hB c hc hcr s
  · refine tendsto_cylinderFunction e.isFrame _ (fun j => (d.contMDiff_det j).continuous)
      (A := fun n => A n + s • c) (b := b + s • c)
      (fun n a => ((hA n a).1.add ((hc.smul s) a).1).continuous)
      (fun n a x => by simp [(hA n a).2, (hc a).2])
      (fun a => (hb a).add ((hc.smul s) a).1.continuous) (fun a x => by simp [hbre, (hc a).2])
      (fun n a => ae_eq_refl _)
      (fun a => (hBb a).mono fun x hx => by simp [hx]) (fun a => ?_) _
    simpa only [add_comm, one_smul] using tendstoUniformly_add_smul hAb (s • c) 1 a

/-- **Cylinder functions are differentiable along continuous forms**, with the derivative given by
the gradient. -/
theorem hasDerivAt_cylinder (hB₀ : IsConnection B₀)
    (hB : B ∈ singularConnections e.isFrame B₀ k) (hb : ∀ a, Continuous (b a))
    (hbre : ∀ a x, (b a x).re = 0) (hBb : ∀ a, B a =ᵐ[frameVolume e.toFun] b a)
    (hc : ∀ a, Continuous (c a)) (hcre : ∀ a x, (c a x).re = 0) (i : ℕ) :
    HasDerivAt (fun s : ℝ => cylinder d i (B + s • c))
      (formPairing e.toFun (d.gradient i B) c) 0 := by
  choose R hR using fun a => isCompact_univ.exists_bound_of_continuousOn (hc a).continuousOn
  choose A hA hAc using fun n : ℕ => exists_isConnection_dist_le hc hcre
    (ε := 1 / (n + 1)) (by positivity)
  obtain ⟨C, hC⟩ := exists_abs_cylinder_sub_le d hB₀ i (r := ∑ a, |R a| + 1) (by positivity)
  have hAr : ∀ n a x, ‖A n a x‖ ≤ ∑ a, |R a| + 1 := fun n a x => by
    have h1 := Finset.single_le_sum (f := fun a => |R a|) (fun a _ => abs_nonneg _)
      (Finset.mem_univ a)
    have h2 : (1 : ℝ) / (n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    linarith [hR a x (mem_univ x), le_abs_self (R a), hAc n a x,
      norm_le_norm_add_norm_sub' (A n a x) (c a x)]
  have hu : ∀ a, TendstoUniformly (fun n => A n a) (c a) atTop := fun a =>
    Metric.tendstoUniformly_iff.2 fun ε hε => by
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn x
      rw [dist_comm, dist_eq_norm]
      exact (hAc n a x).trans_lt hn
  have hV : ∀ a, MemLp (d.gradient i B a) 2 (frameVolume e.toFun) := fun a =>
    ((memCovariantL2Sobolev_iff (fun a => (hB₀ a).1) k).1 (d.gradient_mem i B hB) fun _ => a).memLp
  have hbound : ∀ s : ℝ, |cylinder d i (B + s • c) - cylinder d i B -
      s * formPairing e.toFun (d.gradient i B) c| ≤ C * s ^ 2 := fun s => by
    refine le_of_tendsto (((tendsto_cylinderFunction e.isFrame _
      (fun j => (d.contMDiff_det j).continuous) (A := fun n => b + s • A n) (b := b + s • c)
      (B' := fun n => B + s • A n) (B := B + s • c)
      (fun n a => (hb a).add (((hA n).smul s) a).1.continuous)
      (fun n a x => by simp [hbre, (hA n a).2]) (fun a => (hb a).add ((hc a).const_smul s))
      (fun a x => by simp [hbre, hcre]) (fun n a => (hBb a).mono fun x hx => by simp [hx])
      (fun a => (hBb a).mono fun x hx => by simp [hx]) (tendstoUniformly_add_smul hu b s)
      d.density).sub_const _).sub ((tendsto_formPairing hV (fun n a => (hA n a).1.continuous)
        (fun n a => (hA n a).2) hc hcre hu).const_mul s)).abs (.of_forall fun n => ?_)
    exact hC B hB (A n) (hA n) (hAr n) s
  refine hasDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.IsBigO.trans_isLittleO
    (.of_bound C (.of_forall fun s => ?_)) (Asymptotics.isLittleO_pow_id one_lt_two))
  simpa using hbound s

/-- Products of quaternion valued functions of class `L²_k`. -/
theorem memFrameL2Sobolev_quaternion_mul (hk : 3 ≤ k) {u v : M → ℍ[ℝ]}
    (hu : MemFrameL2Sobolev e.isFrame k u) (hv : MemFrameL2Sobolev e.isFrame k v) :
    MemFrameL2Sobolev e.isFrame k fun x => u x * v x :=
  memFrameL2Sobolev_mul (by simp) hk le_rfl (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hu hv

theorem inner_conj (p q u : ℍ[ℝ]) : ⟪p, u * q * star u⟫ = ⟪star u * p * u, q⟫ := by
  simp only [Quaternion.inner_def, star_mul, star_star, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- **The gradients of cylinder functions are equivariant** under gauge transformations of class
`L²_{k+1}`. -/
theorem gradient_gauge (hk : 3 ≤ k) (hB₀ : IsConnection B₀) (i : ℕ) {B' D : Form M} {g : M → ℍ[ℝ]}
    (hre : ∀ a, ∀ᵐ x ∂frameVolume e.toFun, (B a x).re = 0)
    (hB : ∀ a, MemFrameL2Sobolev e.isFrame k (B a)) (hg1 : ∀ᵐ x ∂frameVolume e.toFun, ‖g x‖ = 1)
    (hgD : ∀ a, IsWeakFrameDeriv e.isFrame a g (D a))
    (hD : ∀ a, MemFrameL2Sobolev e.isFrame k (D a))
    (hB' : ∀ a, B' a =ᵐ[frameVolume e.toFun] fun x => (g x)⁻¹ * B a x * g x + (g x)⁻¹ * D a x)
    (a : Fin 3) : d.gradient i B' a =ᵐ[frameVolume e.toFun]
      fun x => (g x)⁻¹ * d.gradient i B a x * g x := by
  have := isOpenPosMeasure_frameVolume e.isFrame
  obtain ⟨S, hS⟩ := Closed.exists_clm_eq_star
  -- continuous representatives
  have hgk : MemFrameL2Sobolev e.isFrame (k + 1) g :=
    ⟨memLp_two_of_norm_eq_one hg1 (hgD 0), D, fun a => ⟨hgD a, hD a⟩⟩
  obtain ⟨u, hu, hgu⟩ := exists_contMDiff_ae_eq_of_memFrameL2Sobolev e.isFrame 1
    (memFrameL2Sobolev_mono (by simpa using hk) hgk)
  have huk : MemFrameL2Sobolev e.isFrame k u :=
    (memFrameL2Sobolev_mono (Nat.le_succ k) hgk).congr_ae hgu
  have husk : MemFrameL2Sobolev e.isFrame k fun x => star (u x) := by
    simpa only [hS] using huk.clm_comp S
  have hu1 : ∀ x, ‖u x‖ = 1 := congrFun ((hu.continuous.norm.ae_eq_iff_eq (frameVolume e.toFun)
    continuous_const).1 (by filter_upwards [hg1, hgu] with x hx hux; rwa [← hux]))
  have huu : ∀ x, u x * star (u x) = 1 := fun x => by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu1, mul_one,
      Quaternion.coe_one]
  have huu' : ∀ x, star (u x) * u x = 1 := fun x => by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu1, mul_one,
      Quaternion.coe_one]
  have hinv : ∀ x, (u x)⁻¹ = star (u x) := fun x => inv_eq_of_mul_eq_one_right (huu x)
  choose b hb hBb using fun a => exists_contMDiff_ae_eq_of_memFrameL2Sobolev e.isFrame 0
    (memFrameL2Sobolev_mono (by simpa using hk) (hB a))
  have hbre : ∀ a x, (b a x).re = 0 := fun a => congrFun
    (((Quaternion.continuous_re.comp (hb a).continuous).ae_eq_iff_eq (frameVolume e.toFun)
      continuous_const).1 (by filter_upwards [hre a, hBb a] with x hx hbx; simpa [← hbx] using hx))
  have hDu : ∀ a, D a =ᵐ[frameVolume e.toFun] e.deriv a u := fun a =>
    ((hgD a).congr hgu (ae_eq_refl _)).ae_eq
      (isWeakFrameDeriv_frameDeriv e.isFrame a (by exact_mod_cast hu))
  have hB'u : ∀ a, B' a =ᵐ[frameVolume e.toFun] gaugeTransform e u b a := fun a => by
    filter_upwards [hB' a, hgu, hBb a, hDu a] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    rfl
  -- both forms are singular connections
  have hBm := mem_singularConnections_of_memFrameL2Sobolev hB₀ hre hB
  have hB'm : B' ∈ singularConnections e.isFrame B₀ k := by
    refine mem_singularConnections_of_memFrameL2Sobolev hB₀
      (fun a => (hB'u a).mono fun x hx => ?_) fun a => ?_
    · rw [hx]
      exact re_gaugeTransform (by exact_mod_cast hu) hu1 hbre a x
    · refine ((memFrameL2Sobolev_quaternion_mul hk (memFrameL2Sobolev_quaternion_mul hk husk (hB a))
        huk).add (memFrameL2Sobolev_quaternion_mul hk husk (hD a))).congr_ae ?_
      filter_upwards [hB' a, hgu] with x h1 h2
      rw [h1, h2, hinv]
  have hVk : ∀ {A : Form M}, A ∈ singularConnections e.isFrame B₀ k → ∀ a,
      MemFrameL2Sobolev e.isFrame k (d.gradient i A a) := fun hA a =>
    (memCovariantL2Sobolev_iff (fun a => (hB₀ a).1) k).1 (d.gradient_mem i _ hA) fun _ => a
  have key : ∀ c, IsConnection c → formPairing e.toFun (d.gradient i B') c =
      formPairing e.toFun (fun a x => star (u x) * d.gradient i B a x * u x) c := by
    intro c hc
    set c' : Form M := fun a x => u x * c a x * star (u x)
    have hc're : ∀ a x, (c' a x).re = 0 := fun a x => by
      rw [← Quaternion.star_eq_neg]
      simp only [c', star_mul, star_star, Quaternion.star_eq_neg.2 ((hc a).2 x), neg_mul, mul_neg,
        mul_assoc]
    have hc'k : ∀ a, MemFrameL2Sobolev e.isFrame k (c' a) := fun a =>
      memFrameL2Sobolev_quaternion_mul hk (memFrameL2Sobolev_quaternion_mul hk huk
        (memFrameL2Sobolev_of_contMDiff e.isFrame k (hc a).1)) husk
    have h1 : HasDerivAt (fun s : ℝ => cylinder d i (B + s • c'))
        (formPairing e.toFun (d.gradient i B) c') 0 :=
      hasDerivAt_cylinder d hB₀ hBm (fun a => (hb a).continuous) hbre hBb
        (fun a => (hu.continuous.mul (hc a).1.continuous).mul hu.continuous.star) hc're i
    have h2 := d.isFormalL2Gradient i B' hB'm c (isTestVariation hc)
    have h3 : (fun s : ℝ => cylinder d i (B + s • c')) =
        fun s : ℝ => cylinder d i (B' + s • c) := by
      funext s
      refine d.gauge_invariant i _ (add_smul_mem_singularConnections hB₀ hBm hc'k hc're s) _
        (add_smul_mem_singularConnections hB₀ hB'm
          (fun a => memFrameL2Sobolev_of_contMDiff e.isFrame k (hc a).1) (fun a => (hc a).2) s)
        ((isSingularGaugeTransform_iff fun a => (hB₀ a).1).2 ⟨g, D, hg1, hgD, hD, fun a => ?_⟩)
      filter_upwards [hB' a, hgu] with x h1 h2
      have h3 : star (u x) * (u x * c a x * star (u x)) * u x = c a x := by
        rw [mul_assoc, mul_assoc (u x * c a x), huu', mul_one, ← mul_assoc, huu', one_mul]
      simp only [Pi.add_apply, Pi.smul_apply, h1, h2, hinv, mul_add, add_mul, mul_smul_comm,
        smul_mul_assoc, c', h3]
      abel
    rw [h3] at h1
    rw [h2.unique h1, formPairing_eq hc're, formPairing_eq fun a => (hc a).2]
    simp only [c', inner_conj]
  filter_upwards [ae_eq_of_formPairing_eq (fun a => (hVk hB'm a).memLp) (fun a =>
    (memFrameL2Sobolev_quaternion_mul hk (memFrameL2Sobolev_quaternion_mul hk husk (hVk hBm a))
      huk).memLp) (fun a => ae_of_all _ fun x => d.gradient_re i B' a x)
        (fun a => ae_of_all _ fun x => by
          rw [← Quaternion.star_eq_neg]
          simp only [star_mul, star_star, Quaternion.star_eq_neg.2 (d.gradient_re i B a x), neg_mul,
            mul_neg, mul_assoc]) key a, hgu] with x h1 h2
  rw [h1, h2, hinv]

end FurtherTheory.EmptyLink
