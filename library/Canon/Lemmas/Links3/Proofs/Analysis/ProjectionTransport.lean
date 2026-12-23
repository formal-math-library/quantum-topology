import Canon.Lemmas.Analysis.InnerProductSpace.FramePath
import Canon.Lemmas.Links3.Analysis.LinearEquation
import Canon.Published3.Analysis.AdiabaticTransport
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Two transports along a path of projections

The proofs carry the range of the first projection of a path to the later ones with
`ProjectionPath.partialTransport`, a composite of finitely many projections of the path. The
official adiabatic transport solves Kato's differential equation. Both are isomorphisms between the
ranges. They are different maps, as the composite shortens vectors, but they are homotopic through
isomorphisms, and the proofs use the transport only up to such homotopies.

## Main results

* `exists_homotopy`: the two transports are homotopic.
* `apply_eq_of_eq`: for orthogonal projections they agree only if the first range lies in the last.
* `exists_ne`: an example where they differ.
-/

open Set ProjectionPath

namespace Published3.Links.ProjectionTransport

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {P U : ℝ → A} {τ : ℝ}

/-- The coefficient of Kato's equation. -/
noncomputable def coefficient (P : ℝ → A) (τ t : ℝ) : A :=
  derivWithin P (uIcc 0 τ) t * P t - P t * derivWithin P (uIcc 0 τ) t

/-- The coefficient is continuous. -/
theorem continuousOn_coefficient (h : ContDiffOn ℝ 1 P (uIcc 0 τ)) :
    ContinuousOn (coefficient P τ) (uIcc 0 τ) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · rw [uIcc_self]
    exact continuousOn_singleton _ _
  · have hd := h.continuousOn_derivWithin (uniqueDiffOn_Icc (by simpa using hτ)) le_rfl
    exact (hd.mul h.continuousOn).sub (h.continuousOn.mul hd)

/-- The transport carries the range of the first projection to those of the others. -/
theorem mul_eq_mul (h : IsAdiabaticTransport P U τ) {t : ℝ} (ht : t ∈ uIcc 0 τ) :
    U t * P 0 = P t * U t := by
  refine LinearEquation.eqOn (f := fun t => U t * P 0) (g := fun t => P t * U t)
    ((ContinuousLinearMap.mul ℝ A).continuous.comp_continuousOn
      (continuousOn_coefficient h.contDiffOn)) (fun s hs => ?_) (fun s hs => ?_) ?_ ht
  · exact ((h.hasDerivWithinAt s hs).mul_const (P 0)).congr_deriv (mul_assoc _ _ _)
  · have hd := ((h.contDiffOn.differentiableOn one_ne_zero) s hs).hasDerivWithinAt
    have hp : P s * P s = P s := h.isIdempotentElem s hs
    have e : derivWithin P (uIcc 0 τ) s * P s + P s * derivWithin P (uIcc 0 τ) s =
        derivWithin P (uIcc 0 τ) s := by
      by_cases hu : UniqueDiffWithinAt ℝ (uIcc 0 τ) s
      · exact hu.eq_deriv _ ((hd.mul hd).congr (fun t ht => (h.isIdempotentElem t ht).symm) hp.symm)
          hd
      · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hu]
    refine (hd.mul (h.hasDerivWithinAt s hs)).congr_deriv ?_
    change _ = (derivWithin P (uIcc 0 τ) s * P s - P s * derivWithin P (uIcc 0 τ) s) * (P s * U s)
    generalize derivWithin P (uIcc 0 τ) s = Q at *
    linear_combination (norm := noncomm_ring)
      2 * (P s * e - hp * Q) * U s - e * U s - hp * Q * U s - Q * hp * U s
  · simp [h.map_zero]

/-- The transport is invertible, and the inverse depends continuously on the time. -/
theorem exists_inverse [CompleteSpace A] (h : IsAdiabaticTransport P U τ) :
    ∃ W : ℝ → A, ContinuousOn W (uIcc 0 τ) ∧ W 0 = 1 ∧
      ∀ t ∈ uIcc 0 τ, W t * U t = 1 ∧ U t * W t = 1 := by
  have hω := continuousOn_coefficient h.contDiffOn
  obtain ⟨G, h0, hG⟩ := LinearEquation.exists_solution (A := Aᵐᵒᵖ) (τ := τ)
    (ω := fun t => MulOpposite.op (-coefficient P τ t))
    (MulOpposite.continuous_op.comp_continuousOn hω.neg)
  have hW (t) (ht : t ∈ uIcc 0 τ) : HasDerivWithinAt (fun t => (G t).unop)
      (-((G t).unop * coefficient P τ t)) (uIcc 0 τ) t := by
    refine (((MulOpposite.opContinuousLinearEquiv ℝ (M := A)).symm.toContinuousLinearMap
      ).hasFDerivAt.comp_hasDerivWithinAt t (hG t ht)).congr_deriv ?_
    simp
  refine ⟨fun t => (G t).unop, fun t ht => (hW t ht).continuousWithinAt, by simp [h0],
    fun t ht => ⟨?_, ?_⟩⟩
  · refine LinearEquation.eqOn (L := fun _ => 0) (f := fun t => (G t).unop * U t) (g := fun _ => 1)
      continuousOn_const (fun s hs => ?_) (fun s _ => ?_) (by simp [h0, h.map_zero]) ht
    · refine ((hW s hs).mul (h.hasDerivWithinAt s hs)).congr_deriv ?_
      simp [coefficient, mul_assoc]
    · simpa using hasDerivWithinAt_const s (uIcc 0 τ) (1 : A)
  · refine LinearEquation.eqOn (L := fun t => ContinuousLinearMap.mul ℝ A (coefficient P τ t) -
      (ContinuousLinearMap.mul ℝ A).flip (coefficient P τ t)) (f := fun t => U t * (G t).unop)
      (g := fun _ => 1) (((ContinuousLinearMap.mul ℝ A).continuous.comp_continuousOn hω).sub
        ((ContinuousLinearMap.mul ℝ A).flip.continuous.comp_continuousOn hω))
      (fun s hs => ?_) (fun s _ => ?_) (by simp [h0, h.map_zero]) ht
    · have hU : HasDerivWithinAt U (coefficient P τ s * U s) (uIcc 0 τ) s := h.hasDerivWithinAt s hs
      exact (hU.mul (hW s hs)).congr_deriv (by simp [mul_assoc, sub_eq_add_neg])
    · simpa using hasDerivWithinAt_const s (uIcc 0 τ) (1 : A)

end Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P U : ℝ → V →L[ℝ] V}

/-- **The transports are homotopic.** For every time `τ` a path of maps leads from the official
transport of the range of `P 0` to the transport of the proofs; all of them are injective on the
range of `P 0` and take their values in the range of `P τ`. -/
theorem exists_homotopy [CompleteSpace V] (h : IsAdiabaticTransport P U 1) (τ : unitInterval) :
    ∃ H : C(unitInterval, V →L[ℝ] V), H 0 = U τ * P 0 ∧
      H 1 = partialTransport (fun t => P t) τ ∧
      ∀ s, P τ * H s = H s ∧ ∀ v, P 0 v = v → H s v = 0 → v = 0 := by
  obtain ⟨W, hWc, hW0, hW⟩ := exists_inverse h
  have hI (t : unitInterval) : (t : ℝ) ∈ uIcc 0 1 := by
    rw [uIcc_of_le zero_le_one]
    exact t.2
  have hc : Continuous fun t : unitInterval => P t :=
    h.contDiffOn.continuousOn.comp_continuous continuous_subtype_val hI
  have hP (t : unitInterval) : IsIdempotentElem (P t) := h.isIdempotentElem t (hI t)
  have hT : Continuous fun t => partialTransport (fun t : unitInterval => P t) t :=
    (continuous_partialTransport (Γ := fun (_ : Unit) (t : unitInterval) => P t)
      (hc.comp continuous_snd) fun _ => hP).comp
        ((continuous_const (y := ())).prodMk continuous_id)
  have hPW (t : unitInterval) : P 0 * W t = W t * P t := by
    have h1 := (hW t (hI t)).1
    have h2 := (hW t (hI t)).2
    have h3 := mul_eq_mul h (hI t)
    calc P 0 * W t = W t * (U t * P 0) * W t := by rw [← mul_assoc, h1, one_mul]
      _ = W t * P t := by rw [h3, mul_assoc, mul_assoc, h2, mul_one]
  refine ⟨⟨fun s => U τ * (W (τ * s : unitInterval) *
    partialTransport (fun t => P t) (τ * s)), ?_⟩, ?_, ?_, fun s => ⟨?_, fun v hv h0 => ?_⟩⟩
  · exact continuous_const.mul ((hWc.comp_continuous (f := fun s : unitInterval =>
      ((τ * s : unitInterval) : ℝ)) (by fun_prop) fun s => hI _).mul (hT.comp (by fun_prop)))
  · simp [hW0, partialTransport_zero (γ := fun t : unitInterval => P t) hP]
  · simp [← mul_assoc, (hW τ (hI τ)).2]
  · have hp : P (τ * s : unitInterval) * partialTransport (fun t => P t) (τ * s) =
        partialTransport (fun t => P t) (τ * s) :=
      ContinuousLinearMap.ext (apply_partialTransport hc hP _)
    change P τ * (U τ * (_ * _)) = U τ * (_ * _)
    rw [← mul_assoc, ← mul_eq_mul h (hI τ), mul_assoc, ← mul_assoc (P 0), hPW, mul_assoc, hp]
  · have h1 (t : unitInterval) {w : V} (hw : U t w = 0) : w = 0 := by
      have := DFunLike.congr_fun (hW t (hI t)).1 w
      exact this.symm.trans ((congrArg (W t) hw).trans (map_zero _))
    have h2 (t : unitInterval) {w : V} (hw : W t w = 0) : w = 0 := by
      have := DFunLike.congr_fun (hW t (hI t)).2 w
      exact this.symm.trans ((congrArg (U t) hw).trans (map_zero _))
    exact partialTransport_eq_zero hc hP (τ * s) hv (h2 _ (h1 _ h0))

/-- A composite of orthogonal projections fixes the vectors that it does not shorten. -/
theorem step_eq_of_norm_eq {γ : unitInterval → V →L[ℝ] V} (hP : ∀ t, IsIdempotentElem (γ t))
    (hs : ∀ t, (γ t).IsSymmetric) {v : V} (i : ℕ) :
    ‖step γ i v‖ ≤ ‖v‖ ∧ (‖step γ i v‖ = ‖v‖ → step γ i v = v) := by
  have key (t : unitInterval) (w : V) : ‖w‖ ^ 2 = ‖γ t w‖ ^ 2 + ‖w - γ t w‖ ^ 2 := by
    have h : inner ℝ (γ t w) (w - γ t w) = 0 := by
      have h1 : γ t (γ t w) = γ t w := DFunLike.congr_fun (hP t) w
      have h2 : inner ℝ (γ t w) (w - γ t w) = inner ℝ w (γ t (w - γ t w)) := hs t _ _
      rw [h2, map_sub, h1, sub_self, inner_zero_right]
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
    rwa [add_sub_cancel, ← sq, ← sq, ← sq] at this
  have key' (t : unitInterval) (w : V) : ‖γ t w‖ ≤ ‖w‖ ∧ (‖γ t w‖ = ‖w‖ → γ t w = w) := by
    have h := key t w
    constructor
    · exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖w - γ t w‖]) (norm_nonneg w)
    · intro h'
      rw [h', left_eq_add, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h
      exact h.symm
  induction i with
  | zero => exact key' 0 v
  | succ i ih =>
    have h1 := key' (time (gap γ / 2) (i + 1)) (step γ i v)
    change ‖γ _ (step γ i v)‖ ≤ ‖v‖ ∧ (‖γ _ (step γ i v)‖ = ‖v‖ → γ _ (step γ i v) = v)
    refine ⟨h1.1.trans ih.1, fun h => ?_⟩
    have h2 : ‖step γ i v‖ = ‖v‖ := ih.1.antisymm (h ▸ h1.1)
    rw [h1.2 (h.trans h2.symm), ih.2 h2]

/-- **The transports differ.** For orthogonal projections the transports up to the time `τ` agree
only if the vectors of the range of `P 0` belong to the range of `P τ`. -/
theorem apply_eq_of_eq [CompleteSpace V] (h : IsAdiabaticTransport P U 1)
    (hs : ∀ t ∈ uIcc 0 1, IsSelfAdjoint (P t)) {τ : unitInterval}
    (hτ : partialTransport (fun t => P t) τ = U τ * P 0) {v : V} (hv : P 0 v = v) : P τ v = v := by
  have hI (t : unitInterval) : (t : ℝ) ∈ uIcc 0 1 := by
    rw [uIcc_of_le zero_le_one]
    exact t.2
  have hU : U τ ∈ unitary (V →L[ℝ] V) := by
    refine LinearEquation.mem_unitary (continuousOn_coefficient h.contDiffOn) (fun s hs' => ?_)
      h.map_zero h.hasDerivWithinAt (hI τ)
    have hQ : star (derivWithin P (uIcc 0 1) s) = derivWithin P (uIcc 0 1) s := by
      rw [← derivWithin.star]
      exact derivWithin_congr hs (hs s hs')
    rw [coefficient, star_sub, star_mul, star_mul, hQ, (hs s hs').star_eq, neg_sub]
  have hn : ‖partialTransport (fun t => P t) τ v‖ = ‖v‖ := by
    rw [hτ]
    exact (ContinuousLinearMap.norm_map_of_mem_unitary hU _).trans (congrArg _ hv)
  have h1 : partialTransport (fun t => P t) τ v = v :=
    (step_eq_of_norm_eq (γ := fun t => P (τ * t : unitInterval))
      (fun t => h.isIdempotentElem _ (hI _)) (fun t => (hs _ (hI _)).isSymmetric) _).2 hn
  have hc : Continuous fun t : unitInterval => P t :=
    h.contDiffOn.continuousOn.comp_continuous continuous_subtype_val hI
  have h2 := apply_partialTransport hc (fun t => h.isIdempotentElem t (hI t)) τ v
  rwa [h1] at h2

/-- The transports differ along the path of the projections of the plane onto the lines through
`exp (t i)`. -/
theorem exists_ne : ∃ P U : ℝ → ℂ →L[ℝ] ℂ, IsAdiabaticTransport P U 1 ∧
    partialTransport (fun t => P t) 1 ≠ U 1 * P 0 := by
  let u (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
  let P (t : ℝ) : ℂ →L[ℝ] ℂ := (innerSL ℝ (u t)).smulRight (u t)
  have hu (t : ℝ) : inner ℝ (u t) (u t) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hP (t : ℝ) : IsIdempotentElem (P t) := by
    refine ContinuousLinearMap.ext fun w => ?_
    change inner ℝ (u t) (inner ℝ (u t) w • u t) • u t = inner ℝ (u t) w • u t
    rw [inner_smul_right, hu, mul_one]
  have hs (t : ℝ) : IsSelfAdjoint (P t) := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun v w => ?_
    change inner ℝ (inner ℝ (u t) v • u t) w = inner ℝ v (inner ℝ (u t) w • u t)
    rw [inner_smul_left, inner_smul_right, real_inner_comm v, mul_comm]
    rfl
  have hc : ContDiff ℝ 1 u :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hd : ContDiff ℝ 1 P := ((innerSL ℝ).contDiff.comp hc).smulRight hc
  obtain ⟨U, h0, hU⟩ := LinearEquation.exists_solution
    (continuousOn_coefficient (τ := 1) hd.contDiffOn)
  have h : IsAdiabaticTransport P U 1 := ⟨fun t _ => hP t, hd.contDiffOn, h0, hU⟩
  refine ⟨P, U, h, fun hne => ?_⟩
  have h1 := apply_eq_of_eq (τ := 1) (v := 1) h (fun t _ => hs t) hne (by
    simp [P, u])
  have h2 : inner ℝ (u 1) 1 * (u 1).im = 0 := by
    have h2 := congrArg Complex.im h1
    change (inner ℝ (u 1) 1 • u 1).im = 0 at h2
    rwa [Complex.smul_im] at h2
  have h3 : inner ℝ (u 1) 1 = Real.cos 1 := by
    rw [Complex.inner, one_mul, Complex.conj_re, Complex.exp_ofReal_mul_I_re]
  rw [h3, Complex.exp_ofReal_mul_I_im] at h2
  exact (mul_pos Real.cos_one_pos (Real.sin_pos_of_pos_of_le_one one_pos le_rfl)).ne' h2

end Published3.Links.ProjectionTransport
