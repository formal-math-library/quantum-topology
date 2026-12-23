/-
Differential operators of order two of type (2, 0) at a point.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameOperator

/-!
# Operators of order two at a point

A differential operator of order two at a point `z` of a complex vector space, without term of order
zero, in which only the derivatives of type `(1, 0)` occur, is a sum of second derivatives
`∂ₑ ∂ₑ'` and a first derivative `∂_b`.  It is zero when it kills functions whose differentials
separate the vectors, and their products.

## Main definitions and results

* `LaszloHitchin.secondOrder`, `LaszloHitchin.IsOrderTwo`: the operators.
* `LaszloHitchin.dHol_dHol_comp`: the chain rule for the second derivatives.
* `LaszloHitchin.fderiv_ray`, `LaszloHitchin.dHol_self_dHol`: Euler's formula.
* `LaszloHitchin.IsOrderTwo.eq_zero`: operators that kill coordinates and their products.
-/

noncomputable section

open Filter Topology FurtherTheory.Faithful
open scoped ContDiff

namespace LaszloHitchin

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- A complex multiple in terms of real ones. -/
theorem smul_eq_re_add_im (a : ℂ) (x : E) : a • x = a.re • x + a.im • Complex.I • x := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]

/-- A real differentiable map whose differential commutes with `√-1` is holomorphic. -/
theorem differentiableAt_of_fderiv_I {f : E → F} {z : E} (hf : DifferentiableAt ℝ f z)
    (h : ∀ e, fderiv ℝ f z (Complex.I • e) = Complex.I • fderiv ℝ f z e) :
    DifferentiableAt ℂ f z := by
  exact (differentiableAt_iff_restrictScalars ℝ hf).2 ⟨
    { toFun := fderiv ℝ f z
      map_add' := map_add _
      map_smul' := fun a e => by
        rw [smul_eq_re_add_im a e, map_add, map_smul, map_smul, h, RingHom.id_apply,
          smul_eq_re_add_im a (fderiv ℝ f z e)]
      cont := (fderiv ℝ f z).cont }, rfl⟩

/-- The differential of a holomorphic map commutes with `√-1`. -/
theorem fderiv_I_smul {f : E → F} {z : E} (hf : DifferentiableAt ℂ f z) (e : E) :
    fderiv ℝ f z (Complex.I • e) = Complex.I • fderiv ℝ f z e := by
  rw [hf.fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ f z) _ _

/-- **The differentials of a holomorphic map** are holomorphic in the point and the vector
together. -/
theorem differentiableAt_fderiv_apply {f : E → F} {z : E} (hf : ContDiffAt ℝ 2 f z)
    (h : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) (v : E) :
    DifferentiableAt ℂ (fun x : E × E => fderiv ℝ f x.1 x.2) (z, v) := by
  have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : E × E => fderiv ℝ f x.1 x.2) _ (z, v) :=
    (HasFDerivAt.comp (z, v) h1 hasFDerivAt_fst).clm_apply hasFDerivAt_snd
  have h3 : ∀ u u' : E, fderiv ℝ (fderiv ℝ f) z u (Complex.I • u') =
      Complex.I • fderiv ℝ (fderiv ℝ f) z u u' := fun u u' => by
    have h4 : HasFDerivAt (fun w => fderiv ℝ f w (Complex.I • u')) _ z :=
      h1.clm_apply (hasFDerivAt_const (Complex.I • u') z)
    have h5 : HasFDerivAt (fun w => fderiv ℝ f w u') _ z :=
      h1.clm_apply (hasFDerivAt_const u' z)
    have h6 := h4.unique ((h5.const_smul Complex.I).congr_of_eventuallyEq
      (h.mono fun w hw => fderiv_I_smul hw u'))
    simpa using congrArg (fun L : E →L[ℝ] F => L u) h6
  have h7 := (hf.isSymmSndFDerivAt (by simp)).eq
  refine differentiableAt_of_fderiv_I h2.differentiableAt fun e => ?_
  rw [h2.fderiv]
  have h8 := fderiv_I_smul h.self_of_nhds e.2
  have h9 : fderiv ℝ (fderiv ℝ f) z (Complex.I • e.1) v =
      Complex.I • fderiv ℝ (fderiv ℝ f) z e.1 v := by rw [h7, h3, h7]
  exact (congrArg₂ (· + ·) h8 h9).trans (smul_add _ _ _).symm

/-- The derivative of type `(1, 0)` along a sum of vectors. -/
theorem dHol_add (e e' : E) (f : E → F) (z : E) : dHol (e + e') f z = dHol e f z + dHol e' f z := by
  simp only [dHol, wirtinger, smul_add, map_add]
  module

/-- The derivative of a derivative of type `(1, 0)` whose vector and point depend on a parameter. -/
theorem fderiv_dHol_comp {φ : F → ℂ} {τ u : E → F} {z : E} (hφ : ContDiffAt ℝ ∞ φ (τ z))
    (hτ : DifferentiableAt ℝ τ z) (hu : DifferentiableAt ℝ u z) (e : E) :
    fderiv ℝ (fun w => dHol (u w) φ (τ w)) z e =
      fderiv ℝ (dHol (u z) φ) (τ z) (fderiv ℝ τ z e) + dHol (fderiv ℝ u z e) φ (τ z) := by
  have h1 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (τ z)) (τ z) :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h2 : ∀ v : F, HasFDerivAt (fun x => fderiv ℝ φ x v)
      ((fderiv ℝ (fderiv ℝ φ) (τ z)).flip v) (τ z) := fun v => by
    refine (h1.clm_apply (hasFDerivAt_const v (τ z))).congr_fderiv ?_
    ext w
    simp
  have h3 : ∀ {u' : E → F}, DifferentiableAt ℝ u' z →
      HasFDerivAt (fun w => fderiv ℝ φ (τ w) (u' w))
        (((fderiv ℝ (fderiv ℝ φ) (τ z)).flip (u' z)).comp (fderiv ℝ τ z) +
          (fderiv ℝ φ (τ z)).comp (fderiv ℝ u' z)) z := fun hu' => by
    refine ((h1.comp z hτ.hasFDerivAt).clm_apply hu'.hasFDerivAt).congr_fderiv ?_
    ext w
    simp [add_comm]
  have hu2 : DifferentiableAt ℝ (fun w => Complex.I • u w) z := hu.const_smul Complex.I
  have hu3 : fderiv ℝ (fun w => Complex.I • u w) z = Complex.I • fderiv ℝ u z :=
    fderiv_fun_const_smul hu Complex.I
  have h4 := ((h3 hu).add ((h3 hu2).const_smul (-Complex.I))).const_smul (2 : ℂ)⁻¹
  have h5 := ((h2 (u z)).add ((h2 (Complex.I • u z)).const_smul (-Complex.I))).const_smul (2 : ℂ)⁻¹
  have e4 : fderiv ℝ (fun w => dHol (u w) φ (τ w)) z = _ := h4.fderiv
  have e5 : fderiv ℝ (dHol (u z) φ) (τ z) = _ := h5.fderiv
  rw [e4, e5, hu3]
  simp only [dHol, wirtinger, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  module

/-- **The chain rule** for the second derivatives of type `(2, 0)`. -/
theorem dHol_dHol_comp {φ : F → ℂ} {τ : E → F} {z : E} (hφ : ContDiffAt ℝ ∞ φ (τ z))
    (hτ : ContDiffAt ℝ ∞ τ z) (hτ' : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ τ w) (e e' : E) :
    dHol e (dHol e' fun w => φ (τ w)) z =
      dHol (fderiv ℂ τ z e) (dHol (fderiv ℂ τ z e') φ) (τ z) +
        dHol (dHol e (dHol e' τ) z) φ (τ z) := by
  have h1 : (dHol e' fun w => φ (τ w)) =ᶠ[𝓝 z] fun w => dHol (dHol e' τ w) φ (τ w) := by
    filter_upwards [hτ', hτ.continuousAt.eventually (eventually_differentiableAt hφ)] with w hw hw'
    rw [dHol_eq_fderiv hw]
    exact wirtinger_comp hw' hw _ _
  have hd : DifferentiableAt ℝ τ z := hτ.differentiableAt (by simp)
  have hu : DifferentiableAt ℝ (dHol e' τ) z :=
    (contDiffAt_wirtinger hτ _ _).differentiableAt (by simp)
  have hz := hτ'.self_of_nhds
  have hI : ∀ v, fderiv ℝ τ z (Complex.I • v) = Complex.I • fderiv ℝ τ z v := fun v => by
    rw [hz.fderiv_restrictScalars ℝ]
    exact (fderiv ℂ τ z).map_smul _ _
  have hbar : dBar e (dHol e' τ) z = 0 := by
    refine (wirtinger_comm hτ _ _ _ _).trans ?_
    rw [wirtinger_congr (f' := fun _ => 0) (hτ'.mono fun w hw => dBar_eq_zero hw e)]
    simp [wirtinger]
  have hI' : fderiv ℝ (dHol e' τ) z (Complex.I • e) = Complex.I • fderiv ℝ (dHol e' τ) z e := by
    have h2 := congrArg (fun v => (-2 * Complex.I : ℂ) • v) hbar
    simp only [dBar, wirtinger, smul_smul, smul_add, smul_zero] at h2
    have h3 : -2 * Complex.I * (2⁻¹ * Complex.I) = 1 := by
      linear_combination (-1 : ℂ) * Complex.I_sq
    have h4 : -2 * Complex.I * 2⁻¹ = -Complex.I := by ring
    rw [h3, h4, one_smul, neg_smul] at h2
    exact (neg_add_eq_zero.1 h2).symm
  have h5 : ∀ v, fderiv ℂ τ z v = fderiv ℝ τ z v := fun v => by
    rw [hz.fderiv_restrictScalars ℝ]
    rfl
  have h6 : dHol e (dHol e' τ) z = fderiv ℝ (dHol e' τ) z e := by
    rw [dHol, wirtinger, hI', smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    module
  have h7 : dHol (fderiv ℝ τ z e) (dHol (dHol e' τ z) φ) (τ z) =
      (2 : ℂ)⁻¹ • (fderiv ℝ (dHol (dHol e' τ z) φ) (τ z) (fderiv ℝ τ z e) +
        -Complex.I • fderiv ℝ (dHol (dHol e' τ z) φ) (τ z) (Complex.I • fderiv ℝ τ z e)) := rfl
  have h8 : dHol e (fun w => dHol (dHol e' τ w) φ (τ w)) z =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fun w => dHol (dHol e' τ w) φ (τ w)) z e +
        -Complex.I • fderiv ℝ (fun w => dHol (dHol e' τ w) φ (τ w)) z (Complex.I • e)) := rfl
  refine (wirtinger_congr h1).trans (h8.trans ?_)
  rw [h6, ← dHol_eq_fderiv hz e', h5, h7, fderiv_dHol_comp hφ hd hu, fderiv_dHol_comp hφ hd hu, hI,
    hI', dHol_smul]
  simp only [smul_eq_mul]
  linear_combination (-(2 : ℂ)⁻¹ * dHol (fderiv ℝ (dHol e' τ) z e) φ (τ z)) * Complex.I_sq

/-- The second derivatives are additive in the inner vector. -/
theorem dHol_dHol_sum {κ : Type*} [Fintype κ] {φ : E → ℂ} {z : E} (hφ : ContDiffAt ℝ ∞ φ z)
    (a : κ → ℂ) (v : κ → E) (e : E) : dHol e (dHol (∑ i, a i • v i) φ) z =
      ∑ i, a i * dHol e (dHol (v i) φ) z := by
  have h1 : dHol (∑ i, a i • v i) φ = fun w => ∑ i, a i • dHol (v i) φ w := funext fun w => by
    rw [dHol, wirtinger_vector_sum]
    exact Finset.sum_congr rfl fun i _ => dHol_smul _ _ _ _
  have hd : ∀ i, DifferentiableAt ℝ (dHol (v i) φ) z := fun i =>
    (contDiffAt_wirtinger hφ _ _).differentiableAt (by simp)
  have hd' : ∀ i, DifferentiableAt ℝ (fun w => a i • dHol (v i) φ w) z := fun i =>
    (hd i).const_smul (a i)
  rw [h1, dHol, wirtinger_sum fun i _ => hd' i]
  exact Finset.sum_congr rfl fun i _ => wirtinger_const_smul _ (hd i)

/-- The second derivatives are additive in the outer vector. -/
theorem dHol_sum {κ : Type*} [Fintype κ] (a : κ → ℂ) (v : κ → E) (f : E → ℂ) (z : E) :
    dHol (∑ i, a i • v i) f z = ∑ i, a i * dHol (v i) f z := by
  rw [dHol, wirtinger_vector_sum]
  exact Finset.sum_congr rfl fun i _ => dHol_smul _ _ _ _

/-- **Euler's formula** for functions that are homogeneous near a point of a ray. -/
theorem fderiv_ray {φ : E → F} {z : E} {k : ℕ} (hφ : DifferentiableAt ℝ φ z)
    (h : ∀ᶠ a in 𝓝 (1 : ℂ), φ (a • z) = a ^ k • φ z) (a : ℂ) :
    fderiv ℝ φ z (a • z) = (k * a : ℂ) • φ z := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t * a) a 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const a).const_add 1
  have h0 : (1 : ℂ) + (0 : ℝ) * a = 1 := by simp
  have h2 : HasDerivAt (fun t : ℝ => φ ((1 + t * a) • z)) (fderiv ℝ φ z (a • z)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [h0, one_smul]; exact hφ.hasFDerivAt)
      (h1.smul_const z)
  have h3 : HasDerivAt (fun t : ℝ => (1 + t * a) ^ k • φ z) ((k * a : ℂ) • φ z) 0 := by
    simpa using (h1.pow k).smul_const (φ z)
  have h4 : Tendsto (fun t : ℝ => 1 + t * a) (𝓝 0) (𝓝 1) := by
    simpa using h1.continuousAt.tendsto
  exact h2.unique (h3.congr_of_eventuallyEq (h4.eventually h))

/-- Euler's formula for the complex differential. -/
theorem fderiv_ray_self {φ : E → F} {z : E} {k : ℕ} (hφ : DifferentiableAt ℂ φ z)
    (h : ∀ᶠ a in 𝓝 (1 : ℂ), φ (a • z) = a ^ k • φ z) : fderiv ℂ φ z z = (k : ℂ) • φ z := by
  have h1 := fderiv_ray (hφ.restrictScalars ℝ) h 1
  rw [one_smul, mul_one, hφ.fderiv_restrictScalars ℝ] at h1
  exact h1

/-- Euler's formula for the derivatives of type `(1, 0)`. -/
theorem dHol_self {φ : E → ℂ} {z : E} {k : ℕ} (hφ : DifferentiableAt ℝ φ z)
    (h : ∀ᶠ a in 𝓝 (1 : ℂ), φ (a • z) = a ^ k • φ z) : dHol z φ z = k * φ z := by
  have h1 := fderiv_ray hφ h
  have h2 := h1 1
  rw [one_smul] at h2
  rw [dHol, wirtinger, h2, h1]
  simp only [smul_eq_mul]
  linear_combination (-(2 : ℂ)⁻¹ * k * φ z) * Complex.I_sq

/-- The derivatives of a homogeneous function are homogeneous, of a degree less by one. -/
theorem dHol_self_dHol {φ : E → ℂ} {z : E} {k : ℕ} (hφ : ContDiffAt ℝ ∞ φ z)
    (h : ∀ (a : ℂ) (w : E), a ≠ 0 → φ (a • w) = a ^ (k + 1) • φ w) (e : E) :
    dHol z (dHol e φ) z = k * dHol e φ z := by
  refine dHol_self ((contDiffAt_wirtinger hφ _ _).differentiableAt (by simp)) ?_
  have h1 : Tendsto (fun a : ℂ => a • z) (𝓝 1) (𝓝 z) :=
    Continuous.tendsto' (by fun_prop) _ _ (one_smul ℂ z)
  filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ)),
    h1.eventually (eventually_differentiableAt hφ)] with a ha haz
  have h2 : dHol e (fun w => φ (a • w)) z = dHol (a • e) φ (a • z) := by
    have h3 := wirtinger_comp (h := φ) (τ := fun w : E => a • w) (z := z) haz
      (differentiableAt_id.const_smul a) (-Complex.I) e
    rw [dHol, h3, fderiv_fun_const_smul (f := fun w => w) differentiableAt_fun_id, fderiv_fun_id]
    rfl
  have h4 : dHol e (fun w => φ (a • w)) z = a ^ (k + 1) * dHol e φ z := by
    rw [show (fun w => φ (a • w)) = fun w => a ^ (k + 1) • φ w from funext fun w => h a w ha]
    exact wirtinger_const_smul _ (hφ.differentiableAt (by simp))
  rw [h2, dHol_smul] at h4
  exact mul_left_cancel₀ ha (h4.trans (by rw [pow_succ', smul_eq_mul, mul_assoc]))

/-- The derivatives of a smooth family of functions are smooth in the parameter, the point and the
vector together. -/
theorem contDiffAt_dHol_family {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {φ : S → E → ℂ}
    {x : S} {z : E} (h : ContDiffAt ℝ ∞ (fun x : S × E => φ x.1 x.2) (x, z)) (v : E) :
    ContDiffAt ℝ ∞ (fun x : (S × E) × E => dHol x.2 (φ x.1.1) x.1.2) ((x, z), v) := by
  have h1 : ContDiffAt ℝ ∞ (fun x : (S × E) × E => fderiv ℝ (φ x.1.1) x.1.2) ((x, z), v) :=
    ContDiffAt.comp ((x, z), v) (g := fun x : S × E => fderiv ℝ (φ x.1) x.2)
      (contDiffAt_fderiv_family h) contDiffAt_fst
  exact ((h1.clm_apply contDiffAt_snd).add ((h1.clm_apply
    (contDiffAt_snd.const_smul Complex.I)).const_smul (-Complex.I))).const_smul (2 : ℂ)⁻¹

/-- The second derivatives of a smooth family of functions are smooth in the parameter, the point
and the vectors together. -/
theorem contDiffAt_dHol_dHol_family {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {φ : S → E → ℂ} {x : S} {z : E} (h : ContDiffAt ℝ ∞ (fun x : S × E => φ x.1 x.2) (x, z))
    (u v : E) : ContDiffAt ℝ ∞ (fun x : (S × E) × E × E => dHol x.2.1 (dHol x.2.2 (φ x.1.1)) x.1.2)
      ((x, z), u, v) := by
  have h1 : ContDiffAt ℝ ∞ (fun x : (S × E) × E => dHol x.1.2 (φ x.1.1) x.2) ((x, v), z) :=
    ContDiffAt.comp ((x, v), z) (g := fun x : (S × E) × E => dHol x.2 (φ x.1.1) x.1.2)
      (f := fun x : (S × E) × E => ((x.1.1, x.2), x.1.2)) (contDiffAt_dHol_family h v) (by fun_prop)
  exact ContDiffAt.comp ((x, z), u, v) (g := fun x : ((S × E) × E) × E =>
    dHol x.2 (dHol x.1.1.2 (φ x.1.1.1)) x.1.2) (f := fun x : (S × E) × E × E =>
      (((x.1.1, x.2.2), x.1.2), x.2.1)) (contDiffAt_dHol_family
        (φ := fun x : S × E => dHol x.2 (φ x.1)) h1 u) (by fun_prop)

/-- The second derivatives of a holomorphic function are holomorphic in the point and the vectors
together. -/
theorem differentiableAt_dHol_dHol {φ : E → ℂ} {z : E} (hφ : ContDiffAt ℝ ∞ φ z)
    (h : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ φ w) (u v : E) :
    DifferentiableAt ℂ (fun x : E × E × E => dHol x.2.1 (dHol x.2.2 φ) x.1) (z, u, v) := by
  let Φ : E × E → ℂ := fun x => fderiv ℝ φ x.1 x.2
  have h1 : ContDiffAt ℝ 2 Φ (z, v) :=
    (ContDiffAt.comp (z, v) (hφ.fderiv_right (m := 2) (by norm_cast)) contDiffAt_fst).clm_apply
      contDiffAt_snd
  have h2 : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 φ w :=
    (hφ.of_le (m := 2) (by norm_cast)).eventually (by simp)
  have h3 : ∀ᶠ x in 𝓝 (z, v), DifferentiableAt ℂ Φ x :=
    (continuousAt_fst.eventually (h2.and h.eventually_nhds)).mono fun x hx =>
      differentiableAt_fderiv_apply hx.1 hx.2 x.2
  have h4 := DifferentiableAt.comp (𝕜 := ℂ) (z, u, v) (g := fun x : (E × E) × E × E =>
    fderiv ℝ Φ x.1 x.2) (f := fun x : E × E × E => ((x.1, x.2.2), (x.2.1, (0 : E))))
      (differentiableAt_fderiv_apply h1 h3 (u, 0)) (by fun_prop)
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (h2.and h.eventually_nhds)] with x hx
  have h5 : dHol x.2.2 φ =ᶠ[𝓝 x.1] fun w => fderiv ℝ φ w x.2.2 := hx.2.mono fun w hw => by
    beta_reduce
    rw [dHol_eq_fderiv hw, hw.fderiv_restrictScalars ℝ]
    rfl
  have h6 := differentiableAt_fderiv_apply hx.1 hx.2 x.2.2
  have h7 : HasFDerivAt (fun w => fderiv ℝ φ w x.2.2) _ x.1 :=
    HasFDerivAt.comp (g := fun x : E × E => fderiv ℝ φ x.1 x.2) x.1 h6.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) x.1 x.2.2)
  rw [show dHol x.2.1 (dHol x.2.2 φ) x.1 = dHol x.2.1 (fun w => fderiv ℝ φ w x.2.2) x.1 from
    wirtinger_congr h5, dHol_eq_fderiv h7.differentiableAt, h7.fderiv, Function.comp_apply,
    h6.fderiv_restrictScalars ℝ]
  rfl

section Operators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The operator of order two with the second derivatives along the pairs `c.1 j` of vectors and the
first derivative along `c.2`, at the point `z`. -/
def secondOrder (c : (ι → E × E) × E) (φ : E → ℂ) (z : E) : ℂ :=
  ∑ j, dHol (c.1 j).1 (dHol (c.1 j).2 φ) z + dHol c.2 φ z

variable {c : (ι → E × E) × E} {z : E} {φ ψ : E → ℂ}

theorem secondOrder_congr (h : φ =ᶠ[𝓝 z] ψ) : secondOrder c φ z = secondOrder c ψ z := by
  simp only [secondOrder, dHol, wirtinger_wirtinger_congr h, wirtinger_congr h]

theorem secondOrder_add (hφ : ContDiffAt ℝ ∞ φ z) (hψ : ContDiffAt ℝ ∞ ψ z) :
    secondOrder c (fun w => φ w + ψ w) z = secondOrder c φ z + secondOrder c ψ z := by
  have h := fun j => wirtinger_wirtinger_add hφ hψ (-Complex.I) (-Complex.I) (c.1 j).1 (c.1 j).2
  have h' := wirtinger_add (c := -Complex.I) (e := c.2) (hφ.differentiableAt (by simp))
    (hψ.differentiableAt (by simp))
  change ∑ j, dHol (c.1 j).1 (dHol (c.1 j).2 (φ + ψ)) z + dHol c.2 (fun w => φ w + ψ w) z = _
  simp only [dHol, h, h', Finset.sum_add_distrib, secondOrder]
  ring

theorem secondOrder_smul (hφ : ContDiffAt ℝ ∞ φ z) (a : ℂ) :
    secondOrder c (fun w => a * φ w) z = a * secondOrder c φ z := by
  have h : ∀ j, dHol (c.1 j).1 (dHol (c.1 j).2 (a • φ)) z =
      a * dHol (c.1 j).1 (dHol (c.1 j).2 φ) z := fun j =>
    wirtinger_wirtinger_smul hφ a (-Complex.I) (-Complex.I) _ _
  have h' : dHol c.2 (fun w => a • φ w) z = a * dHol c.2 φ z :=
    wirtinger_const_smul (c := -Complex.I) (e := c.2) a (hφ.differentiableAt (by simp))
  change ∑ j, dHol (c.1 j).1 (dHol (c.1 j).2 (a • φ)) z + dHol c.2 (fun w => a • φ w) z = _
  simp only [h, h', ← Finset.mul_sum, secondOrder]
  ring

/-- Operators of order two on homogeneous functions, with the vectors scaled like the point. -/
theorem secondOrder_smul_smul {k : ℕ} {a : ℂ} (h : ∀ w, φ (a • w) = a ^ k • φ w)
    (hφ : ContDiffAt ℝ ∞ φ (a • z)) (hφ' : ContDiffAt ℝ ∞ φ z) :
    secondOrder (a • c) φ (a • z) = a ^ k • secondOrder c φ z := by
  let L : E →L[ℂ] E := a • ContinuousLinearMap.id ℂ E
  have h1 : secondOrder c (fun w => φ (L w)) z = secondOrder (a • c) φ (a • z) := by
    have h2 : dHol c.2 (fun w => φ (L w)) z = dHol (L c.2) φ (L z) := by
      have h3 := wirtinger_comp (h := φ) (τ := L) (z := z) (hφ.differentiableAt (by simp))
        L.differentiableAt (-Complex.I) c.2
      rwa [L.fderiv] at h3
    rw [secondOrder, secondOrder, h2]
    exact congrArg (· + dHol (L c.2) φ (L z)) (Finset.sum_congr rfl fun j _ =>
      wirtinger_wirtinger_comp L hφ _ _ _ _)
  rw [← h1, show (fun w => φ (L w)) = fun w => a ^ k * φ w from funext h, secondOrder_smul hφ',
    smul_eq_mul]

/-- Operators of order two on holomorphic functions are holomorphic in the point and the vectors
together. -/
theorem differentiableAt_secondOrder (hφ : ContDiffAt ℝ ∞ φ z)
    (h : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ φ w) :
    DifferentiableAt ℂ (fun x : E × ((ι → E × E) × E) => secondOrder x.2 φ x.1) (z, c) := by
  refine DifferentiableAt.add (DifferentiableAt.fun_sum fun j _ => ?_) ?_
  · exact DifferentiableAt.comp (z, c) (g := fun x : E × E × E => dHol x.2.1 (dHol x.2.2 φ) x.1)
      (f := fun x : E × ((ι → E × E) × E) => (x.1, (x.2.1 j).1, (x.2.1 j).2))
        (differentiableAt_dHol_dHol hφ h _ _) (by fun_prop)
  · have h1 := DifferentiableAt.comp (𝕜 := ℂ) (z, c) (g := fun x : E × E => fderiv ℝ φ x.1 x.2)
      (f := fun x : E × ((ι → E × E) × E) => (x.1, x.2.2))
        (differentiableAt_fderiv_apply (hφ.of_le (by norm_cast)) h c.2) (by fun_prop)
    refine h1.congr_of_eventuallyEq ((continuousAt_fst.eventually h).mono fun x hx => ?_)
    beta_reduce
    rw [dHol_eq_fderiv hx, Function.comp_apply, hx.fderiv_restrictScalars ℝ]
    rfl

/-- Operators of order two on smooth families of functions are smooth in the parameter, the point
and the vectors together. -/
theorem contDiffAt_secondOrder_family {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {φ : S → E → ℂ} {x : S} (h : ContDiffAt ℝ ∞ (fun x : S × E => φ x.1 x.2) (x, z)) :
    ContDiffAt ℝ ∞ (fun x : (S × E) × ((ι → E × E) × E) => secondOrder x.2 (φ x.1.1) x.1.2)
      ((x, z), c) := by
  refine ContDiffAt.add (ContDiffAt.sum fun j _ => ?_) ?_
  · exact ContDiffAt.comp ((x, z), c) (g := fun x : (S × E) × E × E =>
      dHol x.2.1 (dHol x.2.2 (φ x.1.1)) x.1.2) (f := fun x : (S × E) × ((ι → E × E) × E) =>
        (x.1, (x.2.1 j).1, (x.2.1 j).2)) (contDiffAt_dHol_dHol_family h _ _) (by fun_prop)
  · exact ContDiffAt.comp ((x, z), c) (g := fun x : (S × E) × E => dHol x.2 (φ x.1.1) x.1.2)
      (f := fun x : (S × E) × ((ι → E × E) × E) => (x.1, x.2.2)) (contDiffAt_dHol_family h _)
        (by fun_prop)

/-- The product rule for operators of order two. -/
theorem secondOrder_mul (hφ : ContDiffAt ℝ ∞ φ z) (hψ : ContDiffAt ℝ ∞ ψ z) :
    secondOrder c (fun w => φ w * ψ w) z =
      φ z * secondOrder c ψ z + secondOrder c φ z * ψ z +
        ∑ j, (dHol (c.1 j).1 φ z * dHol (c.1 j).2 ψ z +
          dHol (c.1 j).2 φ z * dHol (c.1 j).1 ψ z) := by
  have h := fun j => wirtinger_wirtinger_mul hφ hψ (-Complex.I) (-Complex.I) (c.1 j).1 (c.1 j).2
  have h' := wirtinger_mul (c := -Complex.I) (e := c.2) (hφ.differentiableAt (by simp))
    (hψ.differentiableAt (by simp))
  simp only [secondOrder, dHol, h, h', Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
    mul_add, add_mul]
  ring

/-- The functional `L` on the smooth functions near `z` is an operator of order two without term of
order zero, in which only derivatives of type `(1, 0)` occur. -/
def IsOrderTwo (z : E) (L : (E → ℂ) → ℂ) : Prop :=
  ∃ (n : ℕ) (c : (Fin n → E × E) × E), ∀ φ, ContDiffAt ℝ ∞ φ z → L φ = secondOrder c φ z

theorem isOrderTwo_secondOrder (c : (ι → E × E) × E) (z : E) :
    IsOrderTwo z fun φ => secondOrder c φ z := by
  refine ⟨Fintype.card ι, (fun j => c.1 ((Fintype.equivFin ι).symm j), c.2), fun φ _ => ?_⟩
  exact congrArg (· + dHol c.2 φ z) ((Fintype.equivFin ι).symm.sum_comp
    fun j => dHol (c.1 j).1 (dHol (c.1 j).2 φ) z).symm

theorem IsOrderTwo.add {L L' : (E → ℂ) → ℂ} (hL : IsOrderTwo z L) (hL' : IsOrderTwo z L') :
    IsOrderTwo z fun φ => L φ + L' φ := by
  obtain ⟨n, c, hc⟩ := hL
  obtain ⟨n', c', hc'⟩ := hL'
  obtain ⟨m, b, hb⟩ := isOrderTwo_secondOrder (Sum.elim c.1 c'.1, c.2 + c'.2) z
  refine ⟨m, b, fun φ hφ => ?_⟩
  beta_reduce at hb ⊢
  rw [hc φ hφ, hc' φ hφ, ← hb φ hφ, secondOrder, secondOrder, secondOrder, Fintype.sum_sum_type,
    dHol_add]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

theorem IsOrderTwo.const_mul {L : (E → ℂ) → ℂ} (hL : IsOrderTwo z L) (a : ℂ) :
    IsOrderTwo z fun φ => a * L φ := by
  obtain ⟨n, c, hc⟩ := hL
  refine ⟨n, (fun j => (a • (c.1 j).1, (c.1 j).2), a • c.2), fun φ hφ => ?_⟩
  beta_reduce
  rw [hc φ hφ, secondOrder, secondOrder, mul_add, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => (dHol_smul _ _ _ _).symm)
    (dHol_smul _ _ _ _).symm

/-- Operators of order two after a holomorphic change of the variables. -/
theorem IsOrderTwo.comp {L : (F → ℂ) → ℂ} {x : F} (hL : IsOrderTwo x L) {τ : F → E}
    (hτ : ContDiffAt ℝ ∞ τ x) (hτ' : ∀ᶠ w in 𝓝 x, DifferentiableAt ℂ τ w) (hx : τ x = z) :
    IsOrderTwo z fun φ => L fun w => φ (τ w) := by
  subst hx
  obtain ⟨n, c, hc⟩ := hL
  let D := fderiv ℂ τ x
  refine ⟨n, (fun j => (D (c.1 j).1, D (c.1 j).2),
    ∑ j, dHol (c.1 j).1 (dHol (c.1 j).2 τ) x + D c.2), fun φ hφ => ?_⟩
  have h1 : dHol c.2 (fun w => φ (τ w)) x = dHol (D c.2) φ (τ x) :=
    wirtinger_comp (hφ.differentiableAt (by simp)) hτ'.self_of_nhds _ _
  beta_reduce
  rw [hc (fun w => φ (τ w)) (hφ.comp x hτ), secondOrder, secondOrder, h1, dHol_add,
    Finset.sum_congr rfl fun j _ => dHol_dHol_comp hφ hτ hτ' (c.1 j).1 (c.1 j).2,
    Finset.sum_add_distrib, ← add_assoc]
  congr 2
  have h2 := dHol_sum (fun _ => (1 : ℂ)) (fun j => dHol (c.1 j).1 (dHol (c.1 j).2 τ) x) φ (τ x)
  simpa using h2.symm

/-- **Operators that kill coordinates and their products are zero.** -/
theorem IsOrderTwo.eq_zero {L : (E → ℂ) → ℂ} (hL : IsOrderTwo z L) {g : κ → E → ℂ}
    (hg : ∀ a, ContDiffAt ℝ ∞ (g a) z) (hg' : ∀ a, DifferentiableAt ℂ (g a) z)
    (hinj : ∀ v, (∀ a, fderiv ℂ (g a) z v = 0) → v = 0) (h1 : ∀ a, L (g a) = 0)
    (h2 : ∀ a a', L (fun w => g a w * g a' w) = 0) (hφ : ContDiffAt ℝ ∞ φ z) : L φ = 0 := by
  classical
  obtain ⟨n, c, hc⟩ := hL
  rw [hc φ hφ]
  replace h1 : ∀ a, secondOrder c (g a) z = 0 := fun a => (hc _ (hg a)).symm.trans (h1 a)
  replace h2 : ∀ a a', secondOrder c (fun w => g a w * g a' w) z = 0 := fun a a' =>
    (hc _ ((hg a).mul (hg a'))).symm.trans (h2 a a')
  -- coordinates of the vectors
  let A : E →ₗ[ℂ] κ → ℂ := LinearMap.pi fun a => (fderiv ℂ (g a) z).toLinearMap
  obtain ⟨R, hR⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v hv =>
    hinj v fun a => congrFun hv a)
  let v : κ → E := fun a => R (Pi.single a 1)
  have hv : ∀ u : E, u = ∑ a, fderiv ℂ (g a) z u • v a := fun u => by
    have h3 := LinearMap.congr_fun hR u
    rw [LinearMap.comp_apply, LinearMap.id_apply] at h3
    conv_lhs => rw [← h3, pi_eq_sum_univ' (A u), map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul R _ _
  -- the symbol vanishes
  have h3 : ∀ a a', ∑ j, (fderiv ℂ (g a) z (c.1 j).1 * fderiv ℂ (g a') z (c.1 j).2 +
      fderiv ℂ (g a) z (c.1 j).2 * fderiv ℂ (g a') z (c.1 j).1) = 0 := fun a a' => by
    have h4 := secondOrder_mul (c := c) (hg a) (hg a')
    rw [h2, h1, h1, mul_zero, zero_mul, zero_add, zero_add] at h4
    rw [h4]
    exact Finset.sum_congr rfl fun j _ => by
      rw [dHol_eq_fderiv (hg' a), dHol_eq_fderiv (hg' a'), dHol_eq_fderiv (hg' a),
        dHol_eq_fderiv (hg' a')]
  have h5 : ∀ {ψ : E → ℂ}, ContDiffAt ℝ ∞ ψ z →
      ∑ j, dHol (c.1 j).1 (dHol (c.1 j).2 ψ) z = 0 := fun {ψ} hψ => by
    have h6 : ∀ j, dHol (c.1 j).1 (dHol (c.1 j).2 ψ) z = ∑ a, ∑ a', fderiv ℂ (g a) z (c.1 j).1 *
        fderiv ℂ (g a') z (c.1 j).2 * dHol (v a) (dHol (v a') ψ) z := fun j => by
      conv_lhs => rw [hv (c.1 j).1, hv (c.1 j).2, dHol_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dHol_dHol_sum hψ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => (mul_assoc _ _ _).symm
    have h7 : ∀ j, dHol (c.1 j).1 (dHol (c.1 j).2 ψ) z = ∑ a, ∑ a', fderiv ℂ (g a) z (c.1 j).2 *
        fderiv ℂ (g a') z (c.1 j).1 * dHol (v a) (dHol (v a') ψ) z := fun j => by
      rw [h6, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [show dHol (v a') (dHol (v a) ψ) z = dHol (v a) (dHol (v a') ψ) z from
        wirtinger_comm hψ _ _ _ _]
      ring
    have h8 : 2 * ∑ j, dHol (c.1 j).1 (dHol (c.1 j).2 ψ) z = 0 := by
      have h9 : 2 * ∑ j, dHol (c.1 j).1 (dHol (c.1 j).2 ψ) z = ∑ a, ∑ a', (∑ j,
          (fderiv ℂ (g a) z (c.1 j).1 * fderiv ℂ (g a') z (c.1 j).2 + fderiv ℂ (g a) z (c.1 j).2 *
            fderiv ℂ (g a') z (c.1 j).1)) * dHol (v a) (dHol (v a') ψ) z := by
        rw [two_mul]
        nth_rewrite 1 [Finset.sum_congr rfl fun j _ => h6 j]
        rw [Finset.sum_congr rfl fun j _ => h7 j, ← Finset.sum_add_distrib]
        simp only [← Finset.sum_add_distrib, Finset.sum_mul, add_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [h9]
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun a' _ => by rw [h3, zero_mul]
    exact (mul_eq_zero.1 h8).resolve_left two_ne_zero
  have h9 : c.2 = 0 := hinj _ fun a => by
    have h10 := h1 a
    rwa [secondOrder, h5 (hg a), zero_add, dHol_eq_fderiv (hg' a)] at h10
  rw [secondOrder, h5 hφ, h9, zero_add, dHol, wirtinger]
  simp

end Operators

end LaszloHitchin
