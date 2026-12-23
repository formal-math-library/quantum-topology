/-
The trace of an element that commutes with a loop on the image of a Toeplitz idempotent.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.LoopOrbit
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RelatorSmooth

/-!
# Winding numbers of loops

Let `X` be an element of a Banach algebra that commutes with the values of a loop of invertible
elements.  The trace of `X` on the image of the Toeplitz idempotent of a partial sum of the Fourier
series of the loop is given by the integral of the trace of `X` times the logarithmic derivative of
the loop.  For the loop of a representation of a surface group with central holonomy only the path
of scalars contributes to this integral.

## Main definitions and results

* `FurtherTheory.Faithful.winding`: the integral.
* `FurtherTheory.Faithful.winding_relatorLoop`: its value for the loop of a representation.
* `FurtherTheory.Faithful.Wiener.sum_trace_mul_toeplitz_trunc`: the trace on the image of the
  idempotent of a loop.
* `FurtherTheory.Faithful.sum_trace_mul_toeplitz_relatorLoop`: the trace for the loop of a
  representation.
-/

open Finset MeasureTheory
open scoped ContDiff Real Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {τ : 𝔸 →L[ℂ] ℂ} {X : 𝔸}

/-- The trace of an element times the logarithmic derivative of a path. -/
def logTrace (τ : 𝔸 →L[ℂ] ℂ) (X : 𝔸) (f : ℝ → 𝔸) (θ : ℝ) : ℂ :=
  τ (X * (deriv f θ * Ring.inverse (f θ)))

/-- The integral over the unit interval of the trace of an element times the logarithmic derivative
of a path. -/
def winding (τ : 𝔸 →L[ℂ] ℂ) (X : 𝔸) (f : ℝ → 𝔸) : ℂ := ∫ θ in (0 : ℝ)..1, logTrace τ X f θ

/-- The logarithmic derivative of a product. -/
theorem logTrace_mul (hτ : ∀ a b, τ (a * b) = τ (b * a)) {f g : ℝ → 𝔸} {θ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) (uf : IsUnit (f θ))
    (ug : IsUnit (g θ)) (hX : Commute X (f θ)) :
    logTrace τ X (fun θ => f θ * g θ) θ = logTrace τ X f θ + logTrace τ X g θ := by
  have h : deriv (fun θ => f θ * g θ) θ = _ := (hf.hasDerivAt.mul hg.hasDerivAt).deriv
  have hi : Ring.inverse (f θ * g θ) = Ring.inverse (g θ) * Ring.inverse (f θ) := by
    obtain ⟨a, ha⟩ := uf
    obtain ⟨b, hb⟩ := ug
    rw [← ha, ← hb, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
      mul_inv_rev, Units.val_mul]
  rw [logTrace, logTrace, logTrace, ← map_add, h, hi, add_mul, mul_add, map_add, map_add]
  congr 1
  · rw [mul_assoc, ← mul_assoc (g θ), Ring.mul_inverse_cancel _ ug, one_mul]
  · have e : X * (f θ * deriv g θ * (Ring.inverse (g θ) * Ring.inverse (f θ))) =
        f θ * (X * (deriv g θ * Ring.inverse (g θ)) * Ring.inverse (f θ)) := by
      simp only [← mul_assoc, hX.eq]
    rw [e, hτ, mul_assoc, Ring.inverse_mul_cancel _ uf, mul_one]

/-- The inverse of the value of the relator of a surface group along a path of homomorphisms that
commute with `X`. -/
theorem logTrace_relator_inv (hτ : ∀ a b, τ (a * b) = τ (b * a)) {g : ℕ}
    {ρ : ℝ → FreeGroup (Fin g × Fin 2) →* 𝔸} {t : ℝ}
    (hρ : ∀ a, DifferentiableAt ℝ (fun t => ρ t a) t) (hX : ∀ a, Commute X (ρ t a)) :
    logTrace τ X (fun t => ρ t (FreeGroup.mk (FlatConnection.surfaceWord g))⁻¹) t = 0 := by
  have hu : ∀ a, IsUnit (ρ t a) := fun a => (Group.isUnit a).map (ρ t)
  let φ : FreeGroup (Fin g × Fin 2) →* Multiplicative ℂ :=
    { toFun := fun a => Multiplicative.ofAdd (logTrace τ X (fun t => ρ t a) t)
      map_one' := by simp [logTrace]
      map_mul' := fun a b => by
        simp only [map_mul, logTrace_mul hτ (hρ a) (hρ b) (hu a) (hu b) (hX a), ofAdd_add] }
  have h : φ (FreeGroup.mk (FlatConnection.surfaceWord g))⁻¹ = 1 := by
    rw [map_inv, map_surfaceWord φ fun i => Commute.all _ _, inv_one]
  exact h

namespace Wiener

variable [CompleteSpace 𝔸] {M : ℕ} {q : ℤ → 𝔸}

/-- The trace of an element on the image of the Toeplitz idempotent of a polynomial. -/
theorem sum_trace_mul_toeplitz (hq : IsPolynomial M q) (hu : ∀ θ, IsUnit (poly M q θ)) :
    ∑ i ∈ range M, τ (X * toeplitz M q i i) =
      (2 * π * Complex.I : ℂ)⁻¹ * winding τ X (poly M q) := by
  have hc : Continuous fun θ => deriv (poly M q) θ * Ring.inverse (poly M q θ) :=
    ((isSmoothLoop_poly M q).deriv.mul ((isSmoothLoop_poly M q).inverse hu)).contDiff.continuous
  rw [← map_sum, ← mul_sum, sum_toeplitz_self hq hu, mul_smul_comm, map_smul, smul_eq_mul]
  exact congrArg _ ((τ.comp (ContinuousLinearMap.mul ℂ 𝔸 X)).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 1)).symm

/-- An element that commutes with the values of a function commutes with its coefficients. -/
theorem commute_coef {f : ℝ → 𝔸} (hf : Continuous f) (hX : ∀ θ, Commute X (f θ)) (k : ℤ) :
    Commute X (coef f k) := by
  have h := ((continuous_char (-k)).smul hf).intervalIntegrable (μ := volume) 0 1
  have h1 := (ContinuousLinearMap.mul ℂ 𝔸 X).intervalIntegral_comp_comm h
  have h2 := ((ContinuousLinearMap.mul ℂ 𝔸).flip X).intervalIntegral_comp_comm h
  refine h1.symm.trans (Eq.trans (intervalIntegral.integral_congr fun θ _ => ?_) h2)
  exact ((hX θ).smul_right (char (-k) θ)).eq

/-- The trace of an element that commutes with a loop on the image of the Toeplitz idempotent of a
partial sum of its Fourier series. -/
theorem sum_trace_mul_toeplitz_trunc (hτ : ∀ a b, τ (a * b) = τ (b * a)) {f : ℝ → 𝔸} {m : ℕ}
    (hf : ContDiff ℝ ∞ f) (h1 : f 1 = f 0) (hX : ∀ θ, Commute X (f θ))
    (hm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      IsUnit ((1 - s) • f θ + s • laurent m f θ)) :
    ∑ i ∈ range (2 * m), τ (X * toeplitz (2 * m) (trunc m f) i i) =
      m * τ X + (2 * π * Complex.I : ℂ)⁻¹ * winding τ X f := by
  have hp : ∀ θ, Commute X (laurent m f θ) := fun θ => by
    refine Commute.smul_right (Commute.sum_right _ _ _ fun s _ => Commute.smul_right ?_ _) _
    rw [trunc]
    split_ifs
    · exact commute_coef hf.continuous hX _
    · exact Commute.zero_right X
  have hl : IsSmoothLoop (laurent m f) :=
    ⟨(contDiff_char _).smul (isSmoothLoop_poly _ _).contDiff, fun θ => by
      simp only [laurent, char_add_one, (isSmoothLoop_poly _ _).periodic θ]⟩
  have hu : ∀ θ ∈ Set.Icc (0 : ℝ) 1, IsUnit (laurent m f θ) := fun θ hθ => by
    simpa using hm 1 (by simp) θ hθ
  have hc0 : ∀ θ, char m θ ≠ 0 := fun θ h => by simpa [h] using norm_char m θ
  have hu1 : ∀ θ, IsUnit (char m θ • (1 : 𝔸)) := fun θ =>
    (isUnit_smul_iff (Units.mk0 _ (hc0 θ)) (1 : 𝔸)).2 isUnit_one
  have e0 : poly (2 * m) (trunc m f) = fun θ => (char m θ • (1 : 𝔸)) * laurent m f θ := by
    funext θ
    rw [laurent, smul_one_mul, smul_smul, ← char_add, add_neg_cancel, char_zero, one_smul]
  let G : (ℝ × ℝ) × ℝ → 𝔸 := fun z => (1 - z.1.2) • f z.2 + z.1.2 • laurent m f z.2
  have hG : ContDiff ℝ ∞ G := by
    have h : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => z.1.2 := contDiff_snd.comp contDiff_fst
    exact ((contDiff_const.sub h).smul (hf.comp contDiff_snd)).add
      (h.smul (hl.contDiff.comp contDiff_snd))
  have h := integral_fderiv_mul_eq (G := G) (p := 0) (μ := τ.restrictScalars ℝ) (T := X)
    (fun s hs t ht => ⟨hG.contDiffAt, hm s hs t ht⟩) (fun s => ?_) hτ fun s t => ?_
  · have e : ∀ s t, fderiv ℝ G ((0, s), t) (0, 1) = deriv (fun t => G ((0, s), t)) t := fun s t =>
      (deriv_snd (hG.differentiable (by simp) _)).symm
    simp only [e] at h
    have h' : winding τ X (fun t => G ((0, 1), t)) = winding τ X fun t => G ((0, 0), t) := h
    simp only [G, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero] at h'
    have e2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, logTrace τ X (fun t => (char m t • (1 : 𝔸)) *
        laurent m f t) t = 2 * π * Complex.I * m * τ X + logTrace τ X (laurent m f) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hd : HasDerivAt (fun t => char m t • (1 : 𝔸))
          ((2 * π * m * Complex.I * char m t) • 1) t := by
        simpa using (hasDerivAt_char m t).smul_const (1 : 𝔸)
      have hi : Ring.inverse (char m t • (1 : 𝔸)) = (char m t)⁻¹ • 1 :=
        left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (hu1 t)) (by
          rw [smul_mul_smul_comm, mul_inv_cancel₀ (hc0 t), one_smul, mul_one])
      rw [logTrace_mul hτ hd.differentiableAt (hl.contDiff.differentiable (by simp) t) (hu1 t)
        (hu t ht) ((Commute.one_right X).smul_right _), logTrace, hd.deriv, hi, smul_mul_smul_comm,
        one_mul, mul_smul_comm, mul_one, map_smul, smul_eq_mul, mul_inv_cancel_right₀ (hc0 t)]
      ring
    have hc : ContinuousOn (logTrace τ X (laurent m f)) (Set.Icc 0 1) := fun t ht =>
      (τ.continuous.continuousAt.comp (continuousAt_const.mul
        ((hl.contDiff.continuous_deriv (by simp)).continuousAt.mul (ContDiffAt.ringInverse'
          hl.contDiff.contDiffAt (hu t ht)).continuousAt))).continuousWithinAt
    rw [sum_trace_mul_toeplitz (isPolynomial_trunc m f) (isUnit_poly fun θ hθ => by
        rw [e0]
        exact (hu1 θ).mul (hu θ hθ)), e0, winding, intervalIntegral.integral_congr e2,
      intervalIntegral.integral_add (by simp) (hc.intervalIntegrable_of_Icc zero_le_one),
      intervalIntegral.integral_const, mul_add, ← winding, h', sub_zero, one_smul,
      mul_assoc _ (m : ℂ), inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
  · have e1 : laurent m f 1 = laurent m f 0 := by simpa using hl.periodic 0
    simp only [G, h1, e1]
  · exact ((hX _).smul_right _).add_right ((hp _).smul_right _)

end Wiener

section Relator

open FlatConnection QuantumRep.SUn Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {g n : ℕ} {d : ZMod n}

/-- What commutes with a matrix commutes with its block matrix. -/
theorem commute_blockEmbed {X x : Matrix (Fin n) (Fin n) ℂ} (h : Commute X x)
    (p : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (blockEmbed p x) := by
  refine Commute.add_right ?_ ?_ <;>
  · rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp [h.eq]

/-- The angle of the path of scalars. -/
theorem contDiff_phaseAngle (r : ℝ) :
    ContDiff ℝ ∞ fun t : ℝ => r * (1 - Real.smoothTransition (5 * t - 3)) :=
  contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem phase_ne_zero (d : ZMod n) (t : ℝ) : phase d t ≠ 0 := Complex.exp_ne_zero _

theorem hasDerivAt_phase (d : ZMod n) (t : ℝ) : HasDerivAt (phase d)
    (phase d t * (deriv (fun t => (2 * π * d.val / n : ℝ) *
      (1 - Real.smoothTransition (5 * t - 3))) t * Complex.I)) t := by
  have h := ((((contDiff_phaseAngle (2 * π * d.val / n)).differentiable (by simp) t).hasDerivAt
    |>.ofReal_comp).mul_const Complex.I).cexp
  simp only [Complex.ofReal_mul (2 * π * d.val / n)] at h
  exact h

/-- The scalar block is smooth. -/
theorem hasDerivAt_phaseBlock (d : ZMod n) (t : ℝ) :
    HasDerivAt (fun t => blockEmbed (lineProj 0) (phase d t • (1 : Matrix (Fin n) (Fin n) ℂ)))
      ((phase d t * (deriv (fun t => (2 * π * d.val / n : ℝ) *
        (1 - Real.smoothTransition (5 * t - 3))) t * Complex.I)) • (1 ⊗ₖ lineProj 0)) t := by
  rw [funext fun t => blockEmbed_smul_one (lineProj 0) (phase d t)]
  exact ((hasDerivAt_phase d t).smul_const _).add_const _

theorem isUnit_phaseBlock (d : ZMod n) (t : ℝ) :
    IsUnit (blockEmbed (lineProj 0) (phase d t • (1 : Matrix (Fin n) (Fin n) ℂ))) :=
  ((isUnit_smul_iff (Units.mk0 _ (phase_ne_zero d t)) (1 : Matrix (Fin n) (Fin n) ℂ)).2
    isUnit_one).map (blockHom (lineProj_mul_self 0))

/-- The logarithmic derivative of the scalar block. -/
theorem logTrace_phase (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    logTrace (matrixTraceCLM (Fin n × Fin 2)) (X ⊗ₖ 1)
      (fun t => blockEmbed (lineProj 0) (phase d t • (1 : Matrix (Fin n) (Fin n) ℂ))) t =
      deriv (fun t => (2 * π * d.val / n : ℝ) * (1 - Real.smoothTransition (5 * t - 3))) t *
        Complex.I * X.trace := by
  have hi : Ring.inverse (blockEmbed (lineProj 0) (phase d t • (1 : Matrix (Fin n) (Fin n) ℂ))) =
      blockEmbed (lineProj 0) ((phase d t)⁻¹ • 1) := by
    refine left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (isUnit_phaseBlock d t))
      ((map_mul (blockHom (lineProj_mul_self 0)) _ _).symm.trans ?_)
    rw [smul_mul_smul_comm, mul_inv_cancel₀ (phase_ne_zero d t), one_smul, mul_one, map_one]
  have hP : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ lineProj 0 *
      blockEmbed (lineProj 0) ((phase d t)⁻¹ • 1) = (phase d t)⁻¹ • (1 ⊗ₖ lineProj 0) := by
    rw [blockEmbed_smul_one, mul_add, mul_smul_comm, ← mul_kronecker_mul, ← mul_kronecker_mul,
      mul_sub, lineProj_mul_self, mul_one, mul_one, sub_self, kronecker_zero, add_zero]
  have hX : matrixTraceCLM (Fin n × Fin 2) (X ⊗ₖ 1 * (1 ⊗ₖ lineProj 0)) = X.trace := by
    change (X ⊗ₖ 1 * (1 ⊗ₖ lineProj 0)).trace = X.trace
    rw [← mul_kronecker_mul, mul_one, one_mul, trace_kronecker]
    simp [lineProj, trace_fin_two]
  rw [logTrace, (hasDerivAt_phaseBlock d t).deriv, hi, smul_mul_assoc, hP, smul_smul,
    mul_smul_comm, map_smul, hX, smul_eq_mul, mul_comm (phase d t),
    mul_inv_cancel_right₀ (phase_ne_zero d t)]

/-- The winding number of the loop of a representation against a matrix that commutes with the
representation. -/
theorem winding_relatorLoop (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d))
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : ∀ x, Commute X (ρ.1 (some x)).1) :
    winding (matrixTraceCLM (Fin n × Fin 2)) (X ⊗ₖ 1) (fun t => relatorLoop d (entries ρ, t)) =
      -(2 * π * Complex.I) * (d.val / n) * X.trace := by
  have hT : ∀ t w, Commute (X ⊗ₖ 1) (pathRep (entries ρ, t) w) := fun t w =>
    commute_liftUnits (fun y => commute_blockEmbed (hX y) _) w
  have hp : ∀ t w, DifferentiableAt ℝ (fun t => pathRep (entries ρ, t) w) t := fun t w =>
    ((contDiffAt_pathRep ρ t w).differentiableAt (by simp)).comp (f := fun t => (entries ρ, t)) t
      (by fun_prop)
  have hτ : ∀ a b,
      matrixTraceCLM (Fin n × Fin 2) (a * b) = matrixTraceCLM (Fin n × Fin 2) (b * a) :=
    Matrix.trace_mul_comm
  have e : ∀ t ∈ Set.uIcc (0 : ℝ) 1, logTrace (matrixTraceCLM (Fin n × Fin 2)) (X ⊗ₖ 1)
      (fun t => relatorLoop d (entries ρ, t)) t =
      deriv (fun t => (2 * π * d.val / n : ℝ) * (1 - Real.smoothTransition (5 * t - 3))) t *
        Complex.I * X.trace := fun t _ => by
    have h := logTrace_mul (X := X ⊗ₖ 1) hτ
      (f := fun t => blockEmbed (lineProj 0) (phase d t • (1 : Matrix (Fin n) (Fin n) ℂ)))
      (g := fun t => pathRep (entries ρ, t) (FreeGroup.mk (surfaceWord g))⁻¹) (θ := t)
      (hasDerivAt_phaseBlock d t).differentiableAt (hp t _) (isUnit_phaseBlock d t)
      ((Group.isUnit _).map (pathRep (entries ρ, t)))
      (commute_blockEmbed ((Commute.one_right X).smul_right _) _)
    exact h.trans (by rw [logTrace_phase, logTrace_relator_inv hτ (hp t) (hT t), add_zero])
  have h1 := intervalIntegral.integral_deriv_eq_sub (a := 0) (b := 1)
    (fun t _ => (contDiff_phaseAngle (2 * π * d.val / n)).differentiable (by simp) t)
    (((contDiff_phaseAngle (2 * π * d.val / n)).continuous_deriv (by simp)).intervalIntegrable _ _)
  rw [Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num)] at h1
  rw [winding, intervalIntegral.integral_congr e, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, h1]
  push_cast
  ring

/-- The trace of a matrix that commutes with a representation on the image of the idempotent. -/
theorem sum_trace_mul_toeplitz_relatorLoop
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : ∀ x, Commute X (ρ.1 (some x)).1) {m : ℕ}
    (hm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit ((1 - s) • relatorLoop d (entries ρ, t) +
        s • Wiener.laurent m (fun t => relatorLoop d (entries ρ, t)) t)) :
    ∑ i ∈ range (2 * m), ((X ⊗ₖ 1) * Wiener.toeplitz (2 * m)
      (Wiener.trunc m fun t => relatorLoop d (entries ρ, t)) i i).trace =
        (2 * m - d.val / n) * X.trace := by
  have h := Wiener.sum_trace_mul_toeplitz_trunc (τ := matrixTraceCLM (Fin n × Fin 2)) (X := X ⊗ₖ 1)
    Matrix.trace_mul_comm (f := fun t => relatorLoop d (entries ρ, t))
    (contDiff_iff_contDiffAt.2 fun t => (contDiffAt_relatorLoop ρ t).comp
      (f := fun t => (entries ρ, t)) t (by fun_prop))
    (by rw [relatorLoop_eq_one ρ (by norm_num), relatorLoop_eq_one ρ (by norm_num)]) (fun t =>
      (commute_blockEmbed ((Commute.one_right X).smul_right _) _).mul_right
        (commute_liftUnits (fun y => commute_blockEmbed (hX y) _) _)) hm
  refine h.trans ?_
  have hX' : matrixTraceCLM (Fin n × Fin 2) (X ⊗ₖ 1) = X.trace * 2 := by
    refine (Matrix.trace_kronecker X 1).trans ?_
    rw [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  rw [winding_relatorLoop ρ hX, hX', mul_assoc (-_) (_ / _), neg_mul, mul_neg,
    inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
  ring

/-- The level of the determinant of the images of the idempotents is an integer. -/
theorem exists_int_ampleMultiple_mul (n m : ℕ) (d : ZMod n) :
    ∃ N : ℤ, (ampleMultiple n d : ℂ) * (2 * m - d.val / n) = N := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, by simp [ampleMultiple]⟩
  · obtain ⟨a, ha⟩ := Nat.gcd_dvd_left n d.val
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_right n d.val
    have hg := Nat.gcd_pos_of_pos_left d.val hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have e : (a * d.val : ℂ) = b * n := by
      have : a * d.val = b * n := by
        rw [hb]
        nth_rw 3 [ha]
        ring
      exact_mod_cast this
    refine ⟨2 * m * a - b, ?_⟩
    rw [ampleMultiple, Nat.div_eq_of_eq_mul_right hg ha, mul_sub, ← mul_div_assoc, e,
      mul_div_cancel_right₀ _ hn']
    push_cast
    ring

/-- The rank of the idempotents. -/
theorem exists_nat_mul (n : ℕ) {m : ℕ} (hm : 0 < m) (d : ZMod n) :
    ∃ r : ℕ, (2 * m - d.val / n : ℂ) * n = r := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, by simp⟩
  · have : NeZero n := ⟨hn.ne'⟩
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have h : d.val ≤ 2 * m * n := d.val_lt.le.trans (Nat.le_mul_of_pos_left n
        (mul_pos zero_lt_two hm))
    refine ⟨2 * m * n - d.val, ?_⟩
    rw [Nat.cast_sub h, sub_mul, div_mul_cancel₀ _ hn']
    push_cast
    ring

end Relator

end FurtherTheory.Faithful
