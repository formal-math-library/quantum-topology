import Canon.Lemmas.FurtherTheory.Faithful.Hormander.PositiveLine
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Changes of holomorphic charts

The Levi form and the pairing of `∂̄`-derivatives under holomorphic changes of coordinates, and for
a positive line bundle the coefficients of a section in two charts.

## Main definitions

* `FurtherTheory.Faithful.PositiveLine.IsField`: a smooth field of type `(1, 0)` with values in a
  power of the line bundle, such as the gradient of a section.
* `FurtherTheory.Faithful.PositiveLine.fieldInner`: its pairing with `∂̄g`.
* `FurtherTheory.Faithful.PositiveLine.ofCoeff`: the section with a given coefficient.

## Main results

* `FurtherTheory.Faithful.levi_comp_add`: the Levi form in other coordinates.
* `FurtherTheory.Faithful.PositiveLine.dbarInner_eq`: the pairing of `∂̄f` and `∂̄g` can be read in
  any chart.
* `FurtherTheory.Faithful.PositiveLine.ofCoeff_mem_smoothSections`: a function with compact support
  in a chart is the coefficient of a smooth section.
-/

open MeasureTheory Filter Matrix
open scoped Manifold ContDiff ComplexConjugate ComplexOrder Topology

noncomputable section

namespace FurtherTheory.Faithful

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {z : E}

/-- The determinant is smooth with the entries. -/
theorem contDiffAt_det {A : E → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ a b, ContDiffAt ℝ ∞ (fun y => A y a b) z) : ContDiffAt ℝ ∞ (fun y => (A y).det) z := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hA _ _)

/-- The entries of the inverse are smooth where it exists. -/
theorem contDiffAt_inv_apply {A : E → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ a b, ContDiffAt ℝ ∞ (fun y => A y a b) z) (h : IsUnit (A z)) (a b : Fin m) :
    ContDiffAt ℝ ∞ (fun y => (A y)⁻¹ a b) z := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((contDiffAt_det hA).inv ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero).mul
    (contDiffAt_det fun i k => ?_)
  rcases eq_or_ne i b with rfl | hi
  · simp only [updateRow_self]
    exact contDiffAt_const
  · simp only [updateRow_ne hi]
    exact hA i k

end Smooth

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- The derivatives of a function smooth on an open set are smooth there. -/
theorem contDiffOn_wirtinger {f : E → ℂ} {V : Set E} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (c : ℂ) (e : E) : ContDiffOn ℝ ∞ (wirtinger c e f) V :=
  have h := fun v : E =>
    (hf.fderiv_of_isOpen hV (m := ∞) (by simp)).clm_apply contDiffOn_const (g := fun _ => v)
  ((h e).add ((h _).const_smul c)).const_smul (2 : ℂ)⁻¹

/-- The derivatives of the logarithm of a positive function. -/
theorem wirtinger_log {r : E → ℝ} {z : E} (hr : DifferentiableAt ℝ r z) (h0 : r z ≠ 0) (c : ℂ)
    (e : E) : wirtinger c e (fun y => (Real.log (r y) : ℂ)) z =
      wirtinger c e (fun y => (r y : ℂ)) z / r z := by
  have h1 : ∀ w, fderiv ℝ (fun y => (r y : ℂ)) z w = (fderiv ℝ r z w : ℂ) := fun w => by
    have h : HasFDerivAt (fun y => (r y : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ r z) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z hr.hasFDerivAt
    rw [h.fderiv]
    rfl
  have h2 : ∀ w, fderiv ℝ (fun y => (Real.log (r y) : ℂ)) z w = (fderiv ℝ r z w : ℂ) / r z :=
    fun w => by
      have h : HasFDerivAt (fun y => (Real.log (r y) : ℂ))
          (Complex.ofRealCLM ∘L ((r z)⁻¹ • fderiv ℝ r z)) z :=
        Complex.ofRealCLM.hasFDerivAt.comp z (hr.hasFDerivAt.log h0)
      rw [h.fderiv]
      simp [div_eq_inv_mul]
  rw [wirtinger, wirtinger, h1, h1, h2, h2]
  ring

/-- The square norm of a differentiable function is differentiable. -/
theorem differentiableAt_norm_sq {G : E → ℂ} {z : E} (hG : DifferentiableAt ℝ G z) :
    DifferentiableAt ℝ (fun y => ‖G y‖ ^ 2) z :=
  DifferentiableAt.norm_sq ℝ hG

/-- The derivative of type `(1, 0)` of the logarithm of the square norm of a holomorphic
function. -/
theorem dHol_log_norm_sq {G : E → ℂ} {z : E} (hG : DifferentiableAt ℂ G z) (h0 : G z ≠ 0) (e : E) :
    dHol e (fun y => (Real.log (‖G y‖ ^ 2) : ℂ)) z = fderiv ℂ G z e / G z := by
  have hGr := hG.restrictScalars ℝ
  have hconj : DifferentiableAt ℝ (fun y => conj (G y)) z :=
    Complex.conjCLE.differentiableAt.comp z hGr
  have e1 : ∀ y, ((‖G y‖ ^ 2 : ℝ) : ℂ) = G y * conj (G y) := fun y => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 := wirtinger_conj (-Complex.I) e G z
  rw [show conj (-Complex.I) = Complex.I by simp, show wirtinger Complex.I e G z = 0 from
    dBar_eq_zero hG e, map_zero] at h1
  rw [dHol, wirtinger_log (differentiableAt_norm_sq hGr) (by simp [h0])]
  simp only [e1]
  rw [wirtinger_mul hGr hconj, h1, mul_zero, add_zero,
    show wirtinger (-Complex.I) e G z = fderiv ℂ G z e from dHol_eq_fderiv hG e,
    mul_div_mul_right _ _ ((map_ne_zero _).2 h0)]

end General

variable {m : ℕ}

/-- The gradient of a smooth function is smooth. -/
theorem contDiffAt_dbarGrad {φ : (Fin m → ℂ) → ℝ} {v : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : ContDiffAt ℝ ∞ φ z) (hv : ContDiffAt ℝ ∞ v z) (h : IsUnit (levi φ z)) :
    ContDiffAt ℝ ∞ (dbarGrad φ v) z := by
  refine contDiffAt_pi.2 fun a => ?_
  simp only [dbarGrad, Matrix.mulVec, dotProduct]
  exact ContDiffAt.sum fun c _ => (contDiffAt_inv_apply (A := fun y => (levi φ y).transpose)
    (fun b d => contDiffAt_wirtinger
      (contDiffAt_wirtinger (Complex.ofRealCLM.contDiff.contDiffAt.comp z hφ) _ _) _ _)
    ((Matrix.isUnit_transpose _).2 h) a c).mul (contDiffAt_wirtinger hv _ _)

/-- The Jacobian matrix of a holomorphic map. -/
def jacobian (τ : (Fin m → ℂ) → Fin m → ℂ) (z : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun b a => fderiv ℂ τ z (Pi.single a 1) b

variable {τ : (Fin m → ℂ) → Fin m → ℂ} {U : Set (Fin m → ℂ)} {z : Fin m → ℂ}

/-- The Levi form in other holomorphic coordinates, for a change of the function by the real part
of a holomorphic one. -/
theorem levi_comp_add (hU : IsOpen U) (hz : z ∈ U) (hτ : DifferentiableOn ℂ τ U)
    {φ ψ : (Fin m → ℂ) → ℝ} {V : Set (Fin m → ℂ)} (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V)
    (hτV : Set.MapsTo τ U V) {G : (Fin m → ℂ) → ℂ} (hG : DifferentiableOn ℂ G U)
    (hG0 : ∀ y ∈ U, G y ≠ 0) (hψ : ∀ y ∈ U, ψ y = φ (τ y) + Real.log (‖G y‖ ^ 2)) :
    levi ψ z = (jacobian τ z).transpose * levi φ (τ z) * (jacobian τ z).map conj := by
  have hτa : ∀ y ∈ U, DifferentiableAt ℂ τ y := fun y hy => hτ.differentiableAt (hU.mem_nhds hy)
  have hGa : ∀ y ∈ U, DifferentiableAt ℂ G y := fun y hy => hG.differentiableAt (hU.mem_nhds hy)
  have hφc : ContDiffOn ℝ ∞ (fun y => (φ y : ℂ)) V := Complex.ofRealCLM.contDiff.comp_contDiffOn hφ
  have hφa : ∀ y ∈ U, DifferentiableAt ℝ (fun w => (φ w : ℂ)) (τ y) := fun y hy =>
    (hφc.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hτV hy))
  have hJ : ∀ (b a : Fin m), DifferentiableAt ℂ (fun y => jacobian τ y b a) z := fun b a => by
    have h := (StableMappingClass.Moduli.differentiableOn_fderiv hU hτ).differentiableAt
      (hU.mem_nhds hz)
    exact differentiableAt_pi.1 (h.clm_apply (differentiableAt_const (Pi.single a (1 : ℂ)))) b
  have hG' : ∀ a : Fin m, DifferentiableAt ℂ (fun y => fderiv ℂ G y (Pi.single a 1) / G y) z :=
    fun a => by
      have h := (StableMappingClass.Moduli.differentiableOn_fderiv hU hG).differentiableAt
        (hU.mem_nhds hz)
      simp only [div_eq_mul_inv]
      exact (h.clm_apply (differentiableAt_const (Pi.single a (1 : ℂ)))).fun_mul
        ((hGa z hz).fun_inv (hG0 z hz))
  have h1 : ∀ a, ∀ y ∈ U, dHol (Pi.single a 1) (fun w => (ψ w : ℂ)) y =
      ∑ b, jacobian τ y b a * dHol (Pi.single b 1) (fun w => (φ w : ℂ)) (τ y) +
        fderiv ℂ G y (Pi.single a 1) / G y := fun a y hy => by
    have hlog : DifferentiableAt ℝ (fun w => (Real.log (‖G w‖ ^ 2) : ℂ)) y :=
      Complex.ofRealCLM.differentiableAt.comp y
        ((differentiableAt_norm_sq ((hGa y hy).restrictScalars ℝ)).log (by simp [hG0 y hy]))
    have hφτ : DifferentiableAt ℝ (fun w => (φ (τ w) : ℂ)) y :=
      (hφa y hy).comp y ((hτa y hy).restrictScalars ℝ)
    have hev : (fun w => (ψ w : ℂ)) =ᶠ[𝓝 y]
        fun w => (φ (τ w) : ℂ) + (Real.log (‖G w‖ ^ 2) : ℂ) := by
      filter_upwards [hU.mem_nhds hy] with w hw
      rw [hψ w hw, Complex.ofReal_add]
    rw [dHol, wirtinger_congr hev, wirtinger_add hφτ hlog,
      wirtinger_comp (h := fun w => (φ w : ℂ)) (hφa y hy) (hτa y hy)]
    exact congrArg₂ (· + ·) (dHol_eq_sum _ _ _) (dHol_log_norm_sq (hGa y hy) (hG0 y hy) _)
  ext a c
  have hev : dHol (Pi.single a 1) (fun w => (ψ w : ℂ)) =ᶠ[𝓝 z] fun y =>
      ∑ b, jacobian τ y b a * dHol (Pi.single b 1) (fun w => (φ w : ℂ)) (τ y) +
        fderiv ℂ G y (Pi.single a 1) / G y := by
    filter_upwards [hU.mem_nhds hz] with y hy using h1 a y hy
  have hd : ∀ b : Fin m, DifferentiableAt ℝ (dHol (Pi.single b 1) fun w => (φ w : ℂ)) (τ z) :=
    fun b => ((contDiffOn_wirtinger hV hφc _ _).differentiableOn (by simp)).differentiableAt
      (hV.mem_nhds (hτV hz))
  have hdτ : ∀ b : Fin m, DifferentiableAt ℝ
      (fun y => dHol (Pi.single b 1) (fun w => (φ w : ℂ)) (τ y)) z := fun b =>
    (hd b).comp z ((hτa z hz).restrictScalars ℝ)
  have hm : ∀ b : Fin m, DifferentiableAt ℝ (fun y => jacobian τ y b a *
      dHol (Pi.single b 1) (fun w => (φ w : ℂ)) (τ y)) z := fun b =>
    ((hJ b a).restrictScalars ℝ).fun_mul (hdτ b)
  rw [levi, Matrix.of_apply, dBar, wirtinger_congr hev,
    wirtinger_add (DifferentiableAt.fun_sum fun b _ => hm b) ((hG' a).restrictScalars ℝ),
    show wirtinger Complex.I (Pi.single c 1) (fun y => fderiv ℂ G y (Pi.single a 1) / G y) z = 0
      from dBar_eq_zero (hG' a) _, add_zero, wirtinger_sum fun b _ => hm b]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [wirtinger_mul ((hJ b a).restrictScalars ℝ) (hdτ b),
    show wirtinger Complex.I (Pi.single c 1) (fun y => jacobian τ y b a) z = 0 from
      dBar_eq_zero (hJ b a) _, zero_mul, zero_add, wirtinger_comp (hd b) (hτa z hz)]
  refine (congrArg (_ * ·) (dBar_eq_sum _ _ _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [levi, Matrix.of_apply, jacobian]
  ring

theorem jacobian_mulVec (τ : (Fin m → ℂ) → Fin m → ℂ) (z v : Fin m → ℂ) :
    (jacobian τ z).mulVec v = fderiv ℂ τ z v := by
  have h : jacobian τ z = LinearMap.toMatrix' (fderiv ℂ τ z : (Fin m → ℂ) →ₗ[ℂ] Fin m → ℂ) := by
    ext b a
    simp [jacobian, LinearMap.toMatrix'_apply]
  rw [h, LinearMap.toMatrix'_mulVec]
  rfl

/-- The Jacobian matrices of a map and of its inverse are inverse to each other. -/
theorem jacobian_mul_jacobian {σ : (Fin m → ℂ) → Fin m → ℂ} (hσ : DifferentiableAt ℂ σ (τ z))
    (hτ : DifferentiableAt ℂ τ z) (h : σ ∘ τ =ᶠ[𝓝 z] id) :
    jacobian σ (τ z) * jacobian τ z = 1 := by
  have h1 : (fderiv ℂ σ (τ z)).comp (fderiv ℂ τ z) = ContinuousLinearMap.id ℂ _ := by
    rw [← fderiv_comp z hσ hτ, h.fderiv_eq, fderiv_id]
  refine Matrix.ext_of_mulVec_single fun a => ?_
  rw [← Matrix.mulVec_mulVec, jacobian_mulVec, jacobian_mulVec, Matrix.one_mulVec]
  exact congrArg (fun T : (Fin m → ℂ) →L[ℂ] Fin m → ℂ => T (Pi.single a 1)) h1

/-- The gradient of type `(1, 0)` in other coordinates. -/
theorem inv_mulVec_mulVec_eq {H J : Matrix (Fin m) (Fin m) ℂ} (hJ : IsUnit J.det)
    (D : Fin m → ℂ) :
    ((J.transpose * H * J.map conj).transpose)⁻¹.mulVec ((J.map conj).transpose.mulVec D) =
      J⁻¹.mulVec ((H.transpose)⁻¹.mulVec D) := by
  have h1 : IsUnit (J.map conj).transpose.det := by
    rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hJ.map _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1,
    Matrix.mul_one, Matrix.mulVec_mulVec]

theorem star_conj_transpose_mulVec (J : Matrix (Fin m) (Fin m) ℂ) (E : Fin m → ℂ) :
    star ((J.map conj).transpose.mulVec E) = star E ᵥ* J := by
  rw [Matrix.star_mulVec]
  congr 1
  ext a b
  simp

namespace PositiveLine

variable {n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (L : PositiveLine n m M P) (k : ℕ)

section Change

variable {L} {x y : M} {G : (Fin m → ℂ) → ℂ}
  (hG : ∀ p, L.proj p ∈ (L.chart x).source → L.proj p ∈ (L.chart y).source →
    L.frame y p = G (L.chart x (L.proj p)) * L.frame x p)

include hG

theorem frame_change_ne_zero {z : Fin m → ℂ}
    (hz : z ∈ ((L.chart x).symm.trans (L.chart y)).source) : G z ≠ 0 := fun h0 => by
  have hx := (L.chart x).map_target hz.1
  have h := hG (L.lift ((L.chart x).symm z)) (by rwa [proj_lift]) (by rw [proj_lift]; exact hz.2)
  rw [proj_lift, (L.chart x).right_inv hz.1, h0, zero_mul] at h
  exact L.frame_ne_zero y _ (by rw [proj_lift]; exact hz.2) h

/-- The coefficients of a section in two charts. -/
theorem coeff_eq (f : P → ℂ) {z : Fin m → ℂ}
    (hz : z ∈ ((L.chart x).symm.trans (L.chart y)).source) :
    L.coeff k f x z = G z ^ k * L.coeff k f y (L.chart y ((L.chart x).symm z)) := by
  have hx := (L.chart x).map_target hz.1
  have hy : (L.chart x).symm z ∈ (L.chart y).source := hz.2
  have h := hG (L.lift ((L.chart x).symm z)) (by rwa [proj_lift]) (by rw [proj_lift]; exact hz.2)
  rw [proj_lift, (L.chart x).right_inv hz.1] at h
  rw [coeff, coeff, (L.chart y).left_inv hy, h, mul_pow, mul_div_assoc',
    mul_div_mul_left _ _ (pow_ne_zero k (frame_change_ne_zero hG hz))]

/-- The potentials in two charts. -/
theorem weight_eq {z : Fin m → ℂ} (hz : z ∈ ((L.chart x).symm.trans (L.chart y)).source) :
    L.weight x z = L.weight y (L.chart y ((L.chart x).symm z)) + Real.log (‖G z‖ ^ 2) := by
  have hx := (L.chart x).map_target hz.1
  have h := hG (L.lift ((L.chart x).symm z)) (by rwa [proj_lift]) (by rw [proj_lift]; exact hz.2)
  rw [proj_lift, (L.chart x).right_inv hz.1] at h
  have h1 := L.norm_frame x (L.lift ((L.chart x).symm z)) (by rwa [proj_lift])
  have h2 := L.norm_frame y (L.lift ((L.chart x).symm z)) (by rw [proj_lift]; exact hz.2)
  rw [proj_lift, (L.chart x).right_inv hz.1] at h1
  have h3 := congrArg Real.log (h2.symm.trans (by rw [h, norm_mul, mul_pow, h1]))
  rw [proj_lift, Real.log_exp, Real.log_mul (by simp [frame_change_ne_zero hG hz])
    (Real.exp_ne_zero _), Real.log_exp] at h3
  linarith

/-- The square norms of the frames of the `k`-th power in two charts. -/
theorem exp_weight_eq {z : Fin m → ℂ} (hz : z ∈ ((L.chart x).symm.trans (L.chart y)).source) :
    (Real.exp (-(k * L.weight y (L.chart y ((L.chart x).symm z)))) : ℂ) =
      Real.exp (-(k * L.weight x z)) * (G z ^ k * conj (G z ^ k)) := by
  have h0 : 0 < ‖G z‖ ^ 2 := by positivity [norm_pos_iff.2 (frame_change_ne_zero hG hz)]
  have h1 : G z ^ k * conj (G z ^ k) = Real.exp (k * Real.log (‖G z‖ ^ 2)) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos h0 k), Complex.mul_conj', norm_pow]
    push_cast
    ring
  rw [weight_eq hG hz, h1, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

end Change

theorem mem_source_change {x y p : M} (hx : p ∈ (L.chart x).source) (hy : p ∈ (L.chart y).source) :
    L.chart x p ∈ ((L.chart x).symm.trans (L.chart y)).source := by
  simpa [hx] using hy

variable {L} in
theorem differentiableAt_change {x y : M} {z : Fin m → ℂ}
    (hz : z ∈ ((L.chart x).symm.trans (L.chart y)).source) :
    DifferentiableAt ℂ (L.chart y ∘ (L.chart x).symm) z :=
  (L.differentiableOn_change x y).differentiableAt
    (((L.chart x).symm.trans (L.chart y)).open_source.mem_nhds hz)

variable {L} in
/-- The Jacobian matrix of a change of charts is invertible. -/
theorem isUnit_det_jacobian_change {x y : M} {z : Fin m → ℂ}
    (hz : z ∈ ((L.chart x).symm.trans (L.chart y)).source) :
    IsUnit (jacobian (L.chart y ∘ (L.chart x).symm) z).det := by
  have hz2 : (L.chart x).symm z ∈ (L.chart y).source := hz.2
  have h := jacobian_mul_jacobian (σ := L.chart x ∘ (L.chart y).symm)
    (τ := L.chart y ∘ (L.chart x).symm) (z := z)
    (differentiableAt_change (L.mem_source_change hz2 ((L.chart x).map_target hz.1)))
    (differentiableAt_change hz) (by
      filter_upwards [((L.chart x).symm.trans (L.chart y)).open_source.mem_nhds hz] with w hw
      have hw2 : (L.chart x).symm w ∈ (L.chart y).source := hw.2
      simp [(L.chart y).left_inv hw2, (L.chart x).right_inv hw.1])
  exact (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one_right _ h)

section Change

variable {L} {x y : M} {G : (Fin m → ℂ) → ℂ}
  (hGd : DifferentiableOn ℂ G ((L.chart x).symm.trans (L.chart y)).source)
  (hG : ∀ p, L.proj p ∈ (L.chart x).source → L.proj p ∈ (L.chart y).source →
    L.frame y p = G (L.chart x (L.proj p)) * L.frame x p) {z : Fin m → ℂ}
  (hz : z ∈ ((L.chart x).symm.trans (L.chart y)).source)

include hGd hG hz

/-- The Levi forms of the potentials in two charts. -/
theorem levi_weight_eq : levi (L.weight x) z =
    (jacobian (L.chart y ∘ (L.chart x).symm) z).transpose *
      levi (L.weight y) (L.chart y ((L.chart x).symm z)) *
        (jacobian (L.chart y ∘ (L.chart x).symm) z).map conj :=
  levi_comp_add ((L.chart x).symm.trans (L.chart y)).open_source hz (L.differentiableOn_change x y)
    (L.chart y).open_target (L.contDiffOn_weight y) (fun _ hw => (L.chart y).map_source hw.2) hGd
    (fun _ hw => frame_change_ne_zero hG hw) fun _ hw => weight_eq hG hw

/-- The derivatives of type `(0, 1)` of the coefficients of a section in two charts. -/
theorem dBar_coeff_eq {f : P → ℂ} (hf : f ∈ L.smoothSections k) :
    (fun c => dBar (Pi.single c 1) (L.coeff k f x) z) =
      G z ^ k • ((jacobian (L.chart y ∘ (L.chart x).symm) z).map conj).transpose.mulVec
        fun c => dBar (Pi.single c 1) (L.coeff k f y) (L.chart y ((L.chart x).symm z)) := by
  have hU := ((L.chart x).symm.trans (L.chart y)).open_source.mem_nhds hz
  have hev : L.coeff k f x =ᶠ[𝓝 z] fun w =>
      G w ^ k * L.coeff k f y ((L.chart y ∘ (L.chart x).symm) w) := by
    filter_upwards [hU] with w hw using coeff_eq k hG f hw
  have hGz : DifferentiableAt ℂ (fun w => G w ^ k) z := (hGd.differentiableAt hU).fun_pow k
  have hf' : DifferentiableAt ℝ (L.coeff k f y) ((L.chart y ∘ (L.chart x).symm) z) :=
    ((hf.2 y).differentiableOn (by simp)).differentiableAt
      ((L.chart y).open_target.mem_nhds ((L.chart y).map_source hz.2))
  have hτ := differentiableAt_change hz
  funext c
  rw [dBar, wirtinger_congr hev, wirtinger_mul (hGz.restrictScalars ℝ)
    (show DifferentiableAt ℝ (fun w => L.coeff k f y ((L.chart y ∘ (L.chart x).symm) w)) z from
      hf'.comp z (hτ.restrictScalars ℝ)),
    show wirtinger Complex.I (Pi.single c 1) (fun w => G w ^ k) z = 0 from dBar_eq_zero hGz _,
    zero_mul, zero_add, wirtinger_comp hf' hτ]
  refine (congrArg (_ * ·) (dBar_eq_sum _ _ _)).trans ?_
  simp [Matrix.mulVec, dotProduct, jacobian]

/-- The gradient of type `(1, 0)` of a section in two charts. -/
theorem dbarGrad_coeff_eq {f : P → ℂ} (hf : f ∈ L.smoothSections k) :
    fderiv ℂ (L.chart y ∘ (L.chart x).symm) z (dbarGrad (L.weight x) (L.coeff k f x) z) =
      G z ^ k • dbarGrad (L.weight y) (L.coeff k f y) (L.chart y ((L.chart x).symm z)) := by
  have hJ := isUnit_det_jacobian_change hz
  rw [← jacobian_mulVec, dbarGrad, dBar_coeff_eq k hGd hG hz hf, levi_weight_eq hGd hG hz,
    Matrix.mulVec_smul, Matrix.mulVec_smul, inv_mulVec_mulVec_eq hJ, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hJ, Matrix.one_mulVec, dbarGrad]

end Change

/-- A smooth field of type `(1, 0)` with values in the `k`-th power, by its coordinates in the
charts. -/
structure IsField (W : M → (Fin m → ℂ) → Fin m → ℂ) : Prop where
  contDiffOn : ∀ x, ContDiffOn ℝ ∞ (W x) (L.chart x).target
  change : ∀ {x y : M} {G : (Fin m → ℂ) → ℂ},
    DifferentiableOn ℂ G ((L.chart x).symm.trans (L.chart y)).source →
      (∀ p, L.proj p ∈ (L.chart x).source → L.proj p ∈ (L.chart y).source →
        L.frame y p = G (L.chart x (L.proj p)) * L.frame x p) →
      ∀ {z}, z ∈ ((L.chart x).symm.trans (L.chart y)).source →
        fderiv ℂ (L.chart y ∘ (L.chart x).symm) z (W x z) =
          G z ^ k • W y (L.chart y ((L.chart x).symm z))

/-- The pairing of a field `W` with `∂̄g`; it is read in the chart at the point. -/
def fieldInner (W : M → (Fin m → ℂ) → Fin m → ℂ) (g : P → ℂ) (p : M) : ℂ :=
  Real.exp (-(k * L.weight p (L.chart p p))) *
    ∑ a, W p (L.chart p p) a * conj (dBar (Pi.single a 1) (L.coeff k g p) (L.chart p p))

variable {L k} in
/-- The pairing of a field with `∂̄g` can be read in any chart. -/
theorem IsField.fieldInner_eq {W : M → (Fin m → ℂ) → Fin m → ℂ} (hW : L.IsField k W) {g : P → ℂ}
    (hg : g ∈ L.smoothSections k) {x p : M} (hx : p ∈ (L.chart x).source) :
    L.fieldInner k W g p = Real.exp (-(k * L.weight x (L.chart x p))) *
      ∑ a, W x (L.chart x p) a * conj (dBar (Pi.single a 1) (L.coeff k g x) (L.chart x p)) := by
  obtain ⟨G, hGd, hG⟩ := L.exists_frame_change x p
  have hz := L.mem_source_change hx (L.mem_source p)
  have hp : L.chart p ((L.chart x).symm (L.chart x p)) = L.chart p p := by
    rw [(L.chart x).left_inv hx]
  have hD := dBar_coeff_eq k hGd hG hz hg
  have hW' := hW.change hGd hG hz
  have hexp := exp_weight_eq k hG hz
  set z := L.chart x p
  have hs : ∀ u E : Fin m → ℂ, ∑ a, u a * conj (E a) = u ⬝ᵥ star E := fun _ _ => rfl
  rw [hp] at hexp hD hW'
  rw [fieldInner, hexp, hs _ fun a => dBar (Pi.single a 1) (L.coeff k g x) z, hD, hs _ fun a =>
    dBar (Pi.single a 1) (L.coeff k g p) (L.chart p p), star_smul, dotProduct_smul,
    star_conj_transpose_mulVec, dotProduct_comm (W x z), ← Matrix.dotProduct_mulVec,
    jacobian_mulVec, hW', dotProduct_smul, dotProduct_comm]
  simp only [smul_eq_mul, Complex.star_def]
  ring

/-- The gradient of type `(1, 0)` of a section. -/
def grad (f : P → ℂ) (x : M) : (Fin m → ℂ) → Fin m → ℂ :=
  dbarGrad (L.weight x) (L.coeff k f x)

/-- The gradient of a smooth section is a smooth field. -/
theorem isField_grad {f : P → ℂ} (hf : f ∈ L.smoothSections k) : L.IsField k (L.grad k f) where
  contDiffOn x z hz := by
    have hn := (L.chart x).open_target.mem_nhds hz
    exact (contDiffAt_dbarGrad ((L.contDiffOn_weight x).contDiffAt hn) (hf.2 x |>.contDiffAt hn)
      (L.posDef_levi x z hz).isUnit).contDiffWithinAt
  change hGd hG _ hz := dbarGrad_coeff_eq k hGd hG hz hf

/-- The pairing of `∂̄f` and `∂̄g` at a point can be read in any chart. -/
theorem dbarInner_eq {f g : P → ℂ} (hf : f ∈ L.smoothSections k) (hg : g ∈ L.smoothSections k)
    {x p : M} (hx : p ∈ (L.chart x).source) :
    L.dbarInner k f g p = Real.exp (-(k * L.weight x (L.chart x p))) *
      dbarPairing (L.weight x) (L.coeff k f x) (L.coeff k g x) (L.chart x p) :=
  (L.isField_grad k hf).fieldInner_eq hg hx

/-- The pointwise Hermitian product of two sections in a chart. -/
theorem inner_eq {f g : P → ℂ} (hf : f ∈ L.smoothSections k) (hg : g ∈ L.smoothSections k)
    {x p : M} (hx : p ∈ (L.chart x).source) :
    L.inner f g p = Real.exp (-(k * L.weight x (L.chart x p))) *
      (L.coeff k f x (L.chart x p) * conj (L.coeff k g x (L.chart x p))) := by
  have hp : L.proj (L.lift p) ∈ (L.chart x).source := by rwa [proj_lift]
  have h := L.norm_frame x _ hp
  rw [proj_lift] at h
  have h1 : Real.exp (-(k * L.weight x (L.chart x p))) = (‖L.frame x (L.lift p)‖ ^ 2) ^ k := by
    rw [h, ← Real.exp_nat_mul]
    ring_nf
  have h2 : ((‖L.frame x (L.lift p)‖ ^ 2 : ℝ) : ℂ) =
      L.frame x (L.lift p) * conj (L.frame x (L.lift p)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [inner, hf.1 x _ hp, hg.1 x _ hp, proj_lift, h1, Complex.ofReal_pow, h2, map_mul, map_pow]
  ring

open Classical in
/-- The section whose coefficient in the chart at `x` is `v`, and which vanishes outside of the
chart. -/
def ofCoeff (x : M) (v : (Fin m → ℂ) → ℂ) (p : P) : ℂ :=
  if L.proj p ∈ (L.chart x).source then v (L.chart x (L.proj p)) * L.frame x p ^ k else 0

theorem coeff_ofCoeff (x : M) (v : (Fin m → ℂ) → ℂ) {z : Fin m → ℂ} (hz : z ∈ (L.chart x).target) :
    L.coeff k (L.ofCoeff k x v) x z = v z := by
  have h := (L.chart x).map_target hz
  have h' : L.proj (L.lift ((L.chart x).symm z)) ∈ (L.chart x).source := by rwa [proj_lift]
  rw [coeff, ofCoeff, if_pos h', proj_lift, (L.chart x).right_inv hz,
    mul_div_cancel_right₀ _ (pow_ne_zero k (L.frame_ne_zero x _ h'))]

/-- A function with compact support in a chart gives a smooth section. -/
theorem ofCoeff_mem_smoothSections [T2Space M] (x : M) {v : (Fin m → ℂ) → ℂ}
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ (L.chart x).target) :
    L.ofCoeff k x v ∈ L.smoothSections k := by
  refine ⟨fun y p hp => ?_, fun y w hw => ContDiffAt.contDiffWithinAt ?_⟩
  · by_cases hx : L.proj p ∈ (L.chart x).source
    · obtain ⟨G, -, hG⟩ := L.exists_frame_change x y
      have hx' : L.proj (L.lift (L.proj p)) ∈ (L.chart x).source := by rwa [proj_lift]
      have hG0 := frame_change_ne_zero hG (L.mem_source_change hx hp)
      have h1 := hG p hx hp
      have h2 := hG (L.lift (L.proj p)) hx' (by rwa [proj_lift])
      have h3 := L.frame_ne_zero x _ hx'
      rw [proj_lift] at h2
      rw [coeff, (L.chart y).left_inv hp, ofCoeff, ofCoeff, if_pos hx, if_pos hx', proj_lift, h1,
        h2]
      field_simp
      ring
    · have hx' : L.proj (L.lift (L.proj p)) ∉ (L.chart x).source := by rwa [proj_lift]
      rw [coeff, (L.chart y).left_inv hp, ofCoeff, ofCoeff, if_neg hx, if_neg hx', zero_div,
        zero_mul]
  · by_cases hx : (L.chart y).symm w ∈ (L.chart x).source
    · obtain ⟨G, hGd, hG⟩ := L.exists_frame_change y x
      have hU := ((L.chart y).symm.trans (L.chart x)).open_source
      have hwU : w ∈ ((L.chart y).symm.trans (L.chart x)).source := by simpa [hw] using hx
      have h1 := ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn hU hGd).restrict_scalars
        ℝ).contDiffAt (hU.mem_nhds hwU)
      have h2 := ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn hU
        (L.differentiableOn_change y x)).restrict_scalars ℝ).contDiffAt (hU.mem_nhds hwU)
      refine ((h1.pow k).mul (hv.contDiffAt.comp w h2)).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hwU] with u hu
      have hu2 : (L.chart y).symm u ∈ (L.chart x).source := hu.2
      rw [coeff_eq k hG _ hu, L.coeff_ofCoeff k x v ((L.chart x).map_source hu2)]
      rfl
    · have hK : IsClosed ((L.chart x).symm '' tsupport v) :=
        (hc.isCompact.image_of_continuousOn ((L.chart x).continuousOn_symm.mono hs)).isClosed
      have hw' : (L.chart y).symm w ∉ (L.chart x).symm '' tsupport v := by
        rintro ⟨u, hu, h⟩
        exact hx (h ▸ (L.chart x).map_target (hs hu))
      have hn := ((L.chart y).continuousOn_symm.continuousAt ((L.chart y).open_target.mem_nhds hw))
        |>.eventually (hK.isOpen_compl.mem_nhds hw')
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hn] with u hu
      rw [coeff, ofCoeff, proj_lift]
      split_ifs with h
      · rw [show v (L.chart x ((L.chart y).symm u)) = 0 from by_contra fun h0 =>
          hu ⟨_, subset_tsupport v h0, (L.chart x).left_inv h⟩, zero_mul, zero_div]
      · exact zero_div _

end PositiveLine

end FurtherTheory.Faithful
