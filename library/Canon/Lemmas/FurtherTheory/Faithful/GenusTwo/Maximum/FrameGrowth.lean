/-
Hitchin's connection where the norm of a section has a maximum.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameContact
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameField
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameSymbol
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Derivative
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SecondOrder

/-!
# Growth at a maximum

Along a path in Teichmüller space the flat sections of the Verlinde bundle of level `k` satisfy a
differential equation of order two.  Where the norm of the section, with a weight `exp (k ψ)`, has a
maximum, the equation gives the logarithmic derivative of the section in time up to terms that are
bounded in `k`: but for a number that does not depend on the section it is the value of Hitchin's
tensor at the differential of `ψ`.

## Main result

* `FurtherTheory.Faithful.IsHitchinFrame.exists_growth`
-/

open FlatConnection Filter Matrix Module QuantumRep.SUn Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- **Taylor's formula** of order two, uniformly near a point. -/
theorem exists_abs_sub_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ}
    {x₀ : E} (h : ContDiffAt ℝ 2 φ x₀) {p : E → Prop} (hp : ∀ᶠ x in 𝓝 x₀, p x) :
    ∃ M r, 0 ≤ M ∧ 0 < r ∧ ∀ᶠ x in 𝓝 x₀, ∀ v, ‖v‖ ≤ r →
      p (x + v) ∧ |φ (x + v) - φ x - fderiv ℝ φ x v| ≤ M * ‖v‖ ^ 2 := by
  obtain ⟨K, t, ht, hK⟩ := (h.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ φ x :=
    (h.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (hd.and hp))
  refine ⟨K, r / 3, K.2, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x₀ (half_pos hr)] with x hx v hv
  have hs : Metric.closedBall x ‖v‖ ⊆ t ∩ {x | DifferentiableAt ℝ φ x ∧ p x} := fun z hz => hrt (by
    rw [Metric.mem_ball] at hx ⊢
    rw [Metric.mem_closedBall] at hz
    linarith [dist_triangle z x x₀])
  have h0 : x ∈ Metric.closedBall x ‖v‖ := Metric.mem_closedBall_self (norm_nonneg v)
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (φ := fderiv ℝ φ x)
    (C := K * ‖v‖) (fun z hz => (hs hz).2.1) (fun z hz => ?_) (convex_closedBall x ‖v‖) h0
    (y := x + v) (by simp)
  · rw [add_sub_cancel_left, Real.norm_eq_abs] at h1
    exact ⟨(hs (by simp)).2.2, h1.trans_eq (by ring)⟩
  · refine (hK.norm_sub_le (hs hz).1 (hs h0).1).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    rwa [← dist_eq_norm]

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

/-- The logarithm of the norm on the prequantum line bundle with a weight, as a function of the
coordinates, is smooth in all parameters. -/
theorem IsMovingFrame.exists_weight (hF : IsMovingFrame Q C W Z) (hm : moduliDim g n + 2 = 2 * m)
    {ψ : irreducibleModuli g n d → ℝ} (hψ : Q.IsSmoothFunction ψ) {y₀ : EuclideanSpace ℝ (Fin N)}
    (hy₀ : y₀ ∈ W) (p₀ : IrrTotal Q) :
    ∃ φ : EuclideanSpace ℝ (Fin N) × (Fin m → ℂ) → ℝ, ContDiffAt ℝ ∞ φ (y₀, Z y₀ p₀.1) ∧
      ∀ᶠ x in 𝓝 (y₀, Z y₀ p₀.1), x.1 ∈ W ∧
        (∃ (a : ℂ) (p : IrrTotal Q), a ≠ 0 ∧ x.2 = a • Z x.1 p.1) ∧
        ∀ (a : ℂ) (p : IrrTotal Q), a ≠ 0 → x.2 = a • Z x.1 p.1 →
          φ x = Real.log ‖a‖ - ψ (Q.projIrr p) := by
  let := Q.charted
  obtain ⟨ρ, σ, hρ, hσ, hρ1, hσp, h⟩ := exists_polar (Z := fun y (p : IrrTotal Q) => Z y p.1)
    (hF.contMDiffAt_frame hy₀ p₀) (hF.eq_zero_of_smul_add hy₀ p₀) (by
      rw [← finrank_mul_finrank ℝ ℂ (Fin m → ℂ), Complex.finrank_real_complex, finrank_fin_fun]
      omega)
  have hρ0 : ∀ᶠ x in 𝓝 (y₀, Z y₀ p₀.1), ρ x ≠ 0 := hρ.continuousAt.eventually_ne (by simp [hρ1])
  refine ⟨fun x => Real.log (ρ x) - ψ (Q.projIrr (σ x)), ?_, ?_⟩
  · refine (hρ.log (by simp [hρ1])).sub (ContMDiffAt.contDiffAt ?_)
    exact ContMDiffAt.comp (g := fun p => ψ (Q.projIrr p)) _
      (hψ.comp Q.contMDiff_proj).contMDiffAt hσ
  · filter_upwards [h, hρ0, continuousAt_fst.eventually (hF.isOpen.mem_nhds hy₀)] with x hx hx0 hxW
    refine ⟨hxW, ⟨ρ x, σ x, Complex.ofReal_ne_zero.2 hx0, by rw [Complex.coe_smul]; exact hx⟩,
      fun a p ha hp => ?_⟩
    have h1 : Z x.1 p.1 = (a⁻¹ * ρ x) • Z x.1 (σ x).1 := by
      rw [mul_smul, Complex.coe_smul, ← hx, hp, smul_smul, inv_mul_cancel₀ ha, one_smul]
    have h2 := hF.proj_eq x.1 hxW _ _ _ h1
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff _ _).1 h2.symm
    have h3 := hF.frame_smul hxW (p := σ x) (p' := p) hc
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hF.ne_zero x.1 hxW p.1)
    have h4 : a⁻¹ * ρ x * c = 1 := by
      rw [h3, smul_smul] at h1
      refine mul_right_cancel₀ hi ?_
      rw [one_mul]
      exact (congrFun h1 i).symm
    have h5 : |ρ x| = ‖a‖ := by
      have h6 := congrArg norm h4
      rw [norm_mul, norm_mul, Circle.norm_coe, norm_inv, norm_one, mul_one, Complex.norm_real,
        Real.norm_eq_abs, inv_mul_eq_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 ha)] at h6
      exact h6
    rw [← h5, Real.log_abs, show Q.projIrr p = Q.projIrr (σ x) from Subtype.ext h2]

/-- The complex linear form with the real part `D`. -/
theorem dotProduct_eq_sub_I_mul (D : (Fin m → ℂ) →L[ℝ] ℝ) (v : Fin m → ℂ) :
    (fun a => (D (Pi.single a 1) : ℂ) - Complex.I * D (Pi.single a Complex.I)) ⬝ᵥ v =
      D v - Complex.I * D (Complex.I • v) := by
  have h1 : ∀ v : Fin m → ℂ, D v =
      ∑ a, ((v a).re * D (Pi.single a 1) + (v a).im * D (Pi.single a Complex.I)) := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, ← Pi.single_smul,
      ← Pi.single_smul, ← Pi.single_add]
    congr 2
    simp [Complex.re_add_im]
  rw [h1 v, h1 (Complex.I • v), dotProduct]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im]
  push_cast
  conv_lhs => rw [← Complex.re_add_im (v a)]
  linear_combination (-(D (Pi.single a Complex.I) : ℂ) * (v a).im) * Complex.I_sq

section Covector

variable (hF : IsHitchinFrame Q C W Z q) {ψ : irreducibleModuli g n d → ℝ}
  {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W) {p : IrrTotal Q} {φ : (Fin m → ℂ) → ℝ}
  (hφ : DifferentiableAt ℝ φ (Z y p.1))
  (h : ∀ᶠ z in 𝓝 (Z y p.1), ∀ (a : ℂ) (p : IrrTotal Q), a ≠ 0 → z = a • Z y p.1 →
    φ z = Real.log ‖a‖ - ψ (Q.projIrr p))

include hφ h

/-- The differential of the weight along the multiples of the coordinates. -/
theorem fderiv_weight_smul (c : ℂ) :
    fderiv ℝ φ (Z y p.1) (c • Z y p.1) = c.re := by
  have h1 : HasDerivAt (fun s : ℝ => (1 : ℂ) + s * c) c 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c).const_add 1
  have h2 : HasDerivAt (fun s : ℝ => ((1 : ℂ) + s * c) • Z y p.1) (c • Z y p.1) 0 :=
    h1.smul_const _
  have h0 : ((1 : ℂ) + (0 : ℝ) * c) • Z y p.1 = Z y p.1 := by simp
  have h3 := hφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 h0.symm
  have h4 : HasDerivAt (fun s : ℝ => (Complex.log ((1 : ℂ) + s * c)).re) c.re 0 := by
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h1.clog_real (by simp))).congr_deriv (by simp)
  have h5 : Tendsto (fun s : ℝ => ((1 : ℂ) + s * c) • Z y p.1) (𝓝 0) (𝓝 (Z y p.1)) := by
    simpa only [h0] using h2.continuousAt.tendsto
  have h6 : ∀ᶠ s : ℝ in 𝓝 0, (1 : ℂ) + s * c ≠ 0 := h1.continuousAt.eventually_ne (by simp)
  refine h3.unique ((h4.sub_const (ψ (Q.projIrr p))).congr_of_eventuallyEq ?_)
  filter_upwards [h5.eventually h, h6] with s hs hs'
  rw [Function.comp_apply, hs _ _ hs' rfl, Complex.log_re]

include hF hy in
/-- The differential of the weight along the moduli space. -/
theorem fderiv_weight_mfderiv (hψ : Q.IsSmoothFunction ψ)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    fderiv ℝ φ (Z y p.1) (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
      (fun p : IrrTotal Q => Z y p.1) p v) : Fin m → ℂ) =
        -Q.dFunction ψ (Q.projIrr p) (Q.dproj p v) := by
  let := Q.charted
  have h1 := hφ.hasFDerivAt.hasMFDerivAt.comp p
    ((hF.contMDiff_frame hy).mdifferentiable (by simp) p).hasMFDerivAt
  have h2 := (hψ.mdifferentiable (by simp) (Q.projIrr p)).hasMFDerivAt.comp p
    (Q.contMDiff_proj.mdifferentiable (by simp) p).hasMFDerivAt
  have h3 : (φ ∘ fun p : IrrTotal Q => Z y p.1) =ᶠ[𝓝 p] -(ψ ∘ Q.projIrr) := by
    filter_upwards [(hF.contMDiff_frame hy).continuous.continuousAt.eventually h] with p' hp'
    have := hp' 1 p' one_ne_zero (by rw [one_smul])
    rwa [norm_one, Real.log_one, zero_sub] at this
  have h4 := h1.mfderiv.symm.trans (h3.mfderiv_eq.trans h2.neg.mfderiv)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℝ => L v) h4

include hF hy in
/-- The complex differential of the weight is that of the norm, up to the one of `ψ`. -/
theorem isFrameCovector_weight (hm : moduliDim g n + 2 = 2 * m) (hψ : Q.IsSmoothFunction ψ)
    {X : EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hX : ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction ψ (Q.projIrr p) Y) {l : Fin m → ℂ}
    (hl : ∀ v, l ⬝ᵥ v =
      fderiv ℝ φ (Z y p.1) v - Complex.I * fderiv ℝ φ (Z y p.1) (Complex.I • v)) :
    IsFrameCovector Q (Z y) p
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p)) X
        ((2 : ℂ)⁻¹ • (frameCovector Z y p - l)) := by
  have h1 := fderiv_weight_smul hφ h
  refine ⟨?_, fun v => ?_⟩
  · have h2 := h1 1
    rw [one_smul] at h2
    rw [smul_dotProduct, sub_dotProduct, hF.frameCovector_dotProduct_self hy hm, hl, h2, h1]
    simp
  · obtain ⟨v', hv', hIv⟩ := hF.exists_I_smul_mfderiv hy p v
    have h2 := fderiv_weight_mfderiv hF hy hφ h hψ
    have h3 : frameCovector Z y p ⬝ᵥ (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v) : Fin m → ℂ) = -((Q.θ p v : ℝ) * Complex.I) :=
      hF.frameCovector_dotProduct_rawDeriv hy hm p v
    rw [smul_dotProduct, sub_dotProduct, h3, hl, hIv, map_add, h1, h2, h2, hX, hX, hv',
      Complex.ofReal_re, smul_eq_mul]
    push_cast
    ring

end Covector

/-- The main term of the equation at a maximum. -/
theorem dotProduct_sub_half_eq {A : Matrix (Fin m) (Fin m) ℂ} (hA : Aᵀ = A) {l z : Fin m → ℂ}
    (hl : l ⬝ᵥ z = 1) (b : Fin m → ℂ) (μ : ℂ) :
    l ⬝ᵥ (A *ᵥ b + μ • z) - (∑ a, ∑ e, A a e * l a * l e) / 2 = μ + b ⬝ᵥ A *ᵥ b / 2 -
      2 * ∑ a, ∑ e, A a e * ((2 : ℂ)⁻¹ • (b - l)) a * ((2 : ℂ)⁻¹ • (b - l)) e := by
  have h1 : ∀ u : Fin m → ℂ, ∑ a, ∑ e, A a e * u a * u e = u ⬝ᵥ A *ᵥ u := fun u => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by ring
  have h2 : b ⬝ᵥ A *ᵥ l = l ⬝ᵥ A *ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  rw [h1, h1, mulVec_smul, mulVec_sub, dotProduct_add, dotProduct_smul, hl]
  simp only [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, h2, smul_eq_mul]
  ring

open MvPolynomial in
/-- The weighted modulus of a homogeneous polynomial at multiples of a vector. -/
theorem norm_eval_smul_le {P : MvPolynomial (Fin m) ℂ} {k : ℕ} (hP : P.IsHomogeneous k)
    {z z' : Fin m → ℂ} {s s' : ℝ}
    (h : ‖eval z' P‖ * Real.exp (k * s') ≤ ‖eval z P‖ * Real.exp (k * s)) {a : ℂ} (ha : a ≠ 0) :
    ‖eval (a • z') P‖ ≤ ‖eval z P‖ * Real.exp (k * (Real.log ‖a‖ - s' + s)) := by
  have h1 := mul_le_mul_of_nonneg_right h (Real.exp_pos (k * (Real.log ‖a‖ - s'))).le
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add] at h1
  rw [eval_smul_of_isHomogeneous hP, norm_mul, norm_pow, mul_comm]
  refine (le_of_eq ?_).trans (h1.trans_eq ?_)
  · rw [← mul_add, add_sub_cancel, Real.exp_nat_mul, Real.exp_log (norm_pos_iff.2 ha)]
  · rw [← mul_add, add_comm s]

/-- **Growth at a maximum.**  Locally uniformly in the point and in the complex structure, the
logarithmic derivative of a flat section at a maximum of its norm with the weight `exp (k ψ)` is the
value of Hitchin's tensor at the differential of `ψ`, multiplied by `-k`, up to a number that does
not depend on the section and a bounded error. -/
theorem IsHitchinFrame.exists_growth (hF : IsHitchinFrame Q C W Z q)
    (hm : moduliDim g n + 2 = 2 * m) {ψ : irreducibleModuli g n d → ℝ} (hψ : Q.IsSmoothFunction ψ)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ W) (p₀ : IrrTotal Q) :
    ∃ A, ∀ᶠ x : EuclideanSpace ℝ (Fin N) × IrrTotal Q in 𝓝 (y₀, p₀), ∀ i, ∀ k : ℕ+,
      ∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous k → MvPolynomial.eval (Z x.1 x.2.1) P ≠ 0 →
      (∀ p : IrrTotal Q,
        ‖MvPolynomial.eval (Z x.1 p.1) P‖ * Real.exp (k * ψ (Q.projIrr p)) ≤
          ‖MvPolynomial.eval (Z x.1 x.2.1) P‖ * Real.exp (k * ψ (Q.projIrr x.2))) →
      ∀ μ : ℂ, frameVelocity Z x.1 i x.2 =
          evalMatrix (q x.1 i) (Z x.1 x.2.1) *ᵥ frameCovector Z x.1 x.2 + μ • Z x.1 x.2.1 →
      ∀ X, (∀ Y, Q.curvatureForm (Q.projIrr x.2) X Y = Q.dFunction ψ (Q.projIrr x.2) Y) →
        ‖(deriv (fun t : ℝ =>
              MvPolynomial.eval (Z (x.1 + t • EuclideanSpace.single i 1) x.2.1) P) 0 -
            MvPolynomial.eval (Z x.1 x.2.1) (SecondOrder.operator (q x.1 i) P) /
              (2 * (k : ℕ) + m)) / MvPolynomial.eval (Z x.1 x.2.1) P -
          (k : ℕ) * (μ + frameCovector Z x.1 x.2 ⬝ᵥ
            evalMatrix (q x.1 i) (Z x.1 x.2.1) *ᵥ frameCovector Z x.1 x.2 / 2) +
          (k : ℕ) * hitchinTensorValue (Q.curvatureForm (Q.projIrr x.2))
            (Q.complexStructure (C.lift x.1) (C.isTeichmullerPoint_lift x.1) (Q.projIrr x.2))
            (coordVariation Q C x.1 i (Q.projIrr x.2)) X‖ ≤ A := by
  obtain ⟨φ, hφ, hφW⟩ := hF.exists_weight hm hψ hy₀ p₀
  obtain ⟨M, r, hM, hr, hT⟩ := exists_abs_sub_fderiv_le (hφ.of_le (m := 2) (by norm_cast)) hφW
  have hZ : Tendsto (fun x : EuclideanSpace ℝ (Fin N) × IrrTotal Q => (x.1, Z x.1 x.2.1))
      (𝓝 (y₀, p₀)) (𝓝 (y₀, Z y₀ p₀.1)) :=
    continuousAt_fst.prodMk (hF.contMDiffAt_frame hy₀ p₀).continuousAt
  -- bounds for the tensor and for the differential of the weight
  have hq : ContinuousAt (fun x : EuclideanSpace ℝ (Fin N) × (Fin m → ℂ) =>
      ∑ i, ∑ a, ∑ b, ‖MvPolynomial.eval x.2 (q x.1 i a b)‖) (y₀, Z y₀ p₀.1) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      (hF.contDiffAt_tensor hy₀ i a b _).continuousAt.norm
  have hD : ContinuousAt (fun x => ‖fderiv ℝ φ x‖) (y₀, Z y₀ p₀.1) :=
    (hφ.fderiv_right (m := 0) (by simp)).continuousAt.norm
  have hφd : ∀ᶠ x in 𝓝 (y₀, Z y₀ p₀.1), DifferentiableAt ℝ φ x :=
    ((hφ.of_le (m := 1) (by norm_cast)).eventually (by simp)).mono fun x hx =>
      hx.differentiableAt (by simp)
  refine ⟨(∑ i, ∑ a, ∑ b, ‖MvPolynomial.eval (Z y₀ p₀.1) (q y₀ i a b)‖ + 1) *
    (6 * Real.exp (M * r ^ 2) / r ^ 2 + m * (2 * (‖fderiv ℝ φ (y₀, Z y₀ p₀.1)‖ + 1)) ^ 2), ?_⟩
  filter_upwards [hZ.eventually (hT.and (hφW.eventually_nhds.and (hφd.and
    ((hq.eventually_le_const (lt_add_one _)).and (hD.eventually_le_const (lt_add_one _))))))] with
    x ⟨hxT, hxW, hxd, hxq, hxD⟩ i k P hP hP0 hmax μ hμ X hX
  set y := x.1
  set p := x.2
  set z := Z y p.1
  have hy : y ∈ W := hxW.self_of_nhds.1
  let D : (Fin m → ℂ) →L[ℝ] ℝ := (fderiv ℝ φ (y, z)).comp (ContinuousLinearMap.inr ℝ _ _)
  have hDφ : HasFDerivAt (fun z => φ (y, z)) D z :=
    hxd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right y z)
  have hW' : ∀ᶠ z in 𝓝 z, ∀ (a : ℂ) (p : IrrTotal Q), a ≠ 0 → z = a • Z y p.1 →
      φ (y, z) = Real.log ‖a‖ - ψ (Q.projIrr p) :=
    ((Continuous.prodMk_right y).continuousAt.eventually hxW).mono fun z hz => hz.2.2
  have hl := dotProduct_eq_sub_I_mul D
  set l : Fin m → ℂ := fun a => (D (Pi.single a 1) : ℂ) - Complex.I * D (Pi.single a Complex.I)
  have hlre : ∀ v, (l ⬝ᵥ v).re = D v := fun v => by
    rw [hl, Complex.sub_re, Complex.ofReal_re, Complex.re_mul_ofReal, Complex.I_re, zero_mul,
      sub_zero]
  have h0v : ∀ v : Fin m → ℂ, ‖((0 : EuclideanSpace ℝ (Fin N)), v)‖ = ‖v‖ := fun v => by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg v)]
  have hln : ‖l‖ ≤ 2 * (‖fderiv ℝ φ (y₀, Z y₀ p₀.1)‖ + 1) := by
    have h1 : ∀ v : Fin m → ℂ, ‖v‖ = 1 → ‖(D v : ℂ)‖ ≤ ‖fderiv ℝ φ (y₀, Z y₀ p₀.1)‖ + 1 :=
      fun v hv => by
        rw [Complex.norm_real]
        refine ((fderiv ℝ φ (y, z)).le_opNorm (0, v)).trans ?_
        rwa [h0v, hv, mul_one]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, two_mul]
    exact add_le_add (h1 _ (by rw [Pi.norm_single, norm_one]))
      (h1 _ (by rw [Pi.norm_single, Complex.norm_I]))
  have hφz : φ (y, z) = -ψ (Q.projIrr p) := by
    have := hW'.self_of_nhds 1 p one_ne_zero (by rw [one_smul])
    rwa [norm_one, Real.log_one, zero_sub] at this
  have h1 := norm_heat_sub_le (l := l) (k := k) hr hM k.pos hP0 (fun v hv => by
    obtain ⟨⟨-, ⟨a, p', ha, hp'⟩, hφv⟩, hv'⟩ := hxT (0, v) (by rwa [h0v])
    rw [Prod.mk_add_mk, add_zero] at hφv hp' hv'
    rw [hφv a p' ha hp', hφz, h0v] at hv'
    rw [hlre, show z + v = a • Z y p'.1 from hp']
    refine (norm_eval_smul_le hP (hmax p') ha).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) (norm_nonneg _))
    linarith [(abs_le.1 hv').2, show D v = fderiv ℝ φ (y, z) (0, v) from rfl])
      (frameVelocity Z y i p) (fun a b => MvPolynomial.eval z (q y i a b)) m
  -- the main term
  have h2 := hF.sum_tensor y hy i p X _ (isFrameCovector_weight hF hy hDφ.differentiableAt hW' hm hψ
    hX fun v => by rw [hDφ.fderiv]; exact hl v)
  have h3 : l ⬝ᵥ z = 1 := by
    have h4 := fderiv_weight_smul hDφ.differentiableAt hW'
    have h5 := h4 1
    rw [hDφ.fderiv] at h4 h5
    rw [one_smul] at h5
    rw [hl, h4, h5]
    simp
  have h4 := dotProduct_sub_half_eq (A := evalMatrix (q y i) z) (Matrix.ext fun a b => by
    simp only [transpose_apply, evalMatrix, of_apply, hF.tensor_symm y hy i a b]) h3
      (frameCovector Z y p) μ
  have h5 : deriv (fun t : ℝ => MvPolynomial.eval (Z (y + t • EuclideanSpace.single i 1) p.1) P) 0 =
      ∑ a, MvPolynomial.eval z (MvPolynomial.pderiv a P) * frameVelocity Z y i p a := by
    refine (((hasFDerivAt_eval P z).restrictScalars ℝ).comp_hasDerivAt_of_eq 0
      (hasDerivAt_pi.2 (hF.hasDerivAt_frame hy i p)) (by simp [z])).deriv.trans ?_
    simp
  have h6 : MvPolynomial.eval z (SecondOrder.operator (q y i) P) = ∑ a, ∑ b,
      MvPolynomial.eval z (q y i a b) *
        MvPolynomial.eval z (MvPolynomial.pderiv a (MvPolynomial.pderiv b P)) := by
    simp only [SecondOrder.operator_apply, map_sum, map_mul]
  rw [← hμ] at h4
  simp only [evalMatrix, of_apply] at h4
  simp only [Pi.smul_apply, Pi.sub_apply] at h2 h4
  rw [h2] at h4
  refine (le_of_eq (congrArg norm ?_)).trans (h1.trans ?_)
  · rw [h5, h6, h4]
    simp only [evalMatrix]
    ring
  · have h7 : ∑ a, ∑ b, ‖MvPolynomial.eval z (q y i a b)‖ ≤
        ∑ i, ∑ a, ∑ b, ‖MvPolynomial.eval z (q y i a b)‖ :=
      Finset.single_le_sum (f := fun i => ∑ a, ∑ b, ‖MvPolynomial.eval z (q y i a b)‖)
        (fun i _ => by positivity) (Finset.mem_univ i)
    exact mul_le_mul (h7.trans hxq) (by gcongr) (by positivity) (by positivity)

end FurtherTheory.Faithful

end
