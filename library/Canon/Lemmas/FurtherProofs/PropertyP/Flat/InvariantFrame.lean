/-
Parallel frames for actions of the circle.
-/
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleAction
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleBound
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ParallelField
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.NeckFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# Parallel frames for actions of the circle

Let the line act on a framed manifold of dimension four, so that the time one is the action of an
element of the group, and let an angle grow along the orbits.  Then the manifold has an invariant
frame whose first field is a multiple of the velocity of the action, and the angle does not change
along the other fields.

## Main definitions

* `FurtherProofs.PropertyP.motionVelocity I Θ`: the velocity of a motion.
* `FurtherProofs.PropertyP.angleGradient e ζ`: the gradient of an angle.
* `FurtherProofs.PropertyP.circleMatrix ℓ a b`: the matrix of the new frame.

## Main result

* `FurtherProofs.PropertyP.IsCircleAction.exists_parallelFrame`: the new frame.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Matrix

/-- The matrix whose first row is `ℓ⁻¹ a` and whose other rows are orthogonal to `b`. -/
def circleMatrix (ℓ : ℝ) (a b : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ℓ⁻¹ * a 0, ℓ⁻¹ * a 1, ℓ⁻¹ * a 2, ℓ⁻¹ * a 3; -(ℓ * b 1), ℓ * b 0, -(ℓ * b 3), ℓ * b 2;
    -(ℓ * b 2), ℓ * b 3, ℓ * b 0, -(ℓ * b 1); -(ℓ * b 3), -(ℓ * b 2), ℓ * b 1, ℓ * b 0]

variable {ℓ : ℝ} {a b : Fin 4 → ℝ}

theorem circleMatrix_zero (j : Fin 4) : circleMatrix ℓ a b 0 j = ℓ⁻¹ * a j := by
  fin_cases j <;> rfl

theorem sum_circleMatrix_succ (i : Fin 3) : ∑ j, circleMatrix ℓ a b i.succ j * b j = 0 := by
  fin_cases i <;> simp [circleMatrix, Fin.sum_univ_four] <;> ring

theorem det_circleMatrix (hℓ : ℓ ≠ 0) :
    (circleMatrix ℓ a b).det = ℓ ^ 2 * (∑ j, b j ^ 2) * ∑ j, a j * b j := by
  have h : (circleMatrix ℓ a b).det = (ℓ⁻¹ * ℓ) * (ℓ ^ 2 * (∑ j, b j ^ 2) * ∑ j, a j * b j) := by
    simp [circleMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [h, inv_mul_cancel₀ hℓ, one_mul]

/-- The matrix is a rotation. -/
theorem circleMatrix_mem (hℓ : 0 < ℓ) (ha : ∑ j, a j ^ 2 = ℓ ^ 2) (hb : ∀ j, b j = ℓ⁻¹ ^ 2 * a j) :
    circleMatrix ℓ a b ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  obtain ⟨u, h0, h1, h2, h3⟩ : ∃ u : ℍ[ℝ], u.re = ℓ⁻¹ * a 0 ∧ u.imI = ℓ⁻¹ * a 1 ∧
      u.imJ = ℓ⁻¹ * a 2 ∧ u.imK = ℓ⁻¹ * a 3 := ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
  have h4 : ∀ j, ℓ * b j = ℓ⁻¹ * a j := fun j => by
    rw [hb]
    field_simp
  have h5 : circleMatrix ℓ a b = pairTurn 1 u := by
    have h5 : leftMatrix 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [leftMatrix]
    rw [pairTurn, h5, one_mul, circleMatrix, rightMatrix, h0, h1, h2, h3]
    simp only [h4]
  rw [h5]
  refine pairTurn_mem norm_one ?_
  have h6 := Quaternion.normSq_eq_norm_mul_self u
  rw [Quaternion.normSq_def', h0, h1, h2, h3] at h6
  rw [Fin.sum_univ_four] at ha
  refine (mul_self_eq_one_iff.1 (h6.symm.trans ?_)).resolve_right fun h => ?_
  · field_simp
    linarith
  · linarith [norm_nonneg u]

end Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G : Type*} [Group G] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

variable (I) in
/-- The velocity of the motion `Θ`. -/
def motionVelocity (Θ : ℝ → M → M) (x : M) : TangentSpace I x :=
  (mfderiv 𝓘(ℝ, ℝ) I (fun s => Θ s x) 0 (1 : ℝ) : E)

namespace IsCircleAction

variable {g : G} {Θ : ℝ → M → M} {ζ : M → ℂ} (h : IsCircleAction I g Θ ζ)
include h

theorem contMDiff_orbit (x : M) : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s => Θ s x :=
  h.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- The velocity of an orbit. -/
theorem mfderiv_orbit (s : ℝ) (x : M) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => Θ s x) s (1 : ℝ) = motionVelocity I Θ (Θ s x) := by
  have h1 : (fun r => Θ r x) = (fun t => Θ t (Θ s x)) ∘ fun r => r - s := funext fun r => by
    rw [comp_apply, ← h.add, sub_add_cancel]
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r - s) s (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id s).sub_const s).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t => Θ t (Θ s x)) (s - s)
      (mfderiv 𝓘(ℝ, ℝ) I (fun t => Θ t (Θ s x)) 0) := by
    rw [sub_self]
    exact ((h.contMDiff_orbit (Θ s x)).mdifferentiable (by simp) 0).hasMFDerivAt
  have h4 := (HasMFDerivAt.comp (f := fun r => r - s) s h3 h2).mfderiv
  rw [← h1] at h4
  exact DFunLike.congr_fun h4 (1 : ℝ)

/-- The motion preserves its velocity. -/
theorem mfderiv_motionVelocity (s : ℝ) (x : M) :
    mfderiv I I (Θ s) x (motionVelocity I Θ x) = motionVelocity I Θ (Θ s x) := by
  have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (f := fun r => Θ r x) (0 : ℝ)
    ((h.contMDiff_apply s).mdifferentiable (by simp) (Θ 0 x))
    ((h.contMDiff_orbit x).mdifferentiable (by simp) 0) (1 : ℝ)
  rw [show Θ s ∘ (fun r => Θ r x) = fun r => Θ r (Θ s x) from funext fun r => by
    rw [comp_apply, ← h.add, add_comm, h.add], h.mfderiv_orbit, h.mfderiv_orbit] at h1
  rw [h.zero, h.zero] at h1
  exact h1.symm

/-- The velocity is a smooth field. -/
theorem contMDiff_motionVelocity [IsManifold I ∞ M] :
    ContMDiff I I.tangent ∞ fun x => (⟨x, motionVelocity I Θ x⟩ : TangentBundle I M) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have h0 : ContMDiff I 𝓘(ℝ, ℝ).tangent ∞ fun _ : M => (⟨0, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    contMDiff_const
  have h1 : ContMDiff I I.tangent ∞ fun x : M => (⟨x, 0⟩ : TangentBundle I M) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M))
  refine ((h.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp
    (contMDiff_equivTangentBundleProd_symm.comp (h0.prodMk h1))).congr fun x => ?_
  refine tangentBundle_mk_eq I (h.zero x).symm ?_
  have h3 : mfderiv (𝓘(ℝ, ℝ).prod I) I (fun z : ℝ × M => Θ z.1 z.2) (0, x) (1, 0) =
      mfderiv 𝓘(ℝ, ℝ) I (fun s => Θ s x) 0 (1 : ℝ) := by
    refine (mfderiv_prod_eq_add_apply (h.contMDiff.mdifferentiableAt (by simp))).trans ?_
    exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)
  exact h3.symm

/-- The derivative of the angle. -/
theorem mfderiv_angle_motionVelocity (x : M) :
    mfderiv I 𝓘(ℝ, ℂ) ζ x (motionVelocity I Θ x) = ((2 * Real.pi : ℝ) * Complex.I * ζ x : ℂ) := by
  have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (f := fun r => Θ r x) (0 : ℝ)
    (h.contMDiff_angle.mdifferentiable (by simp) (Θ 0 x))
    ((h.contMDiff_orbit x).mdifferentiable (by simp) 0) (1 : ℝ)
  rw [h.mfderiv_orbit, h.zero] at h1
  rw [← h1, show ζ ∘ (fun r => Θ r x) = fun r : ℝ =>
    Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) * ζ x from funext fun r => h.angle_apply r x]
  have h2 : HasDerivAt (fun r : ℝ => Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) * ζ x)
      ((2 * Real.pi : ℝ) * Complex.I * ζ x) 0 := by
    have h2 := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).ofReal_comp.mul_const
      Complex.I).cexp).mul_const (ζ x)
    simpa using h2
  rw [mfderiv_eq_fderiv]
  exact h2.deriv

/-- The group preserves the velocity. -/
theorem mfderiv_smul_motionVelocity (hG : ∀ k : G, ContMDiff I I ∞ fun x : M => k • x) (k : G)
    (x : M) : mfderiv I I (fun x : M => k • x) x (motionVelocity I Θ x) =
      motionVelocity I Θ (k • x) := by
  have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (f := fun r => Θ r x) (0 : ℝ)
    ((hG k).mdifferentiable (by simp) (Θ 0 x))
    ((h.contMDiff_orbit x).mdifferentiable (by simp) 0) (1 : ℝ)
  rw [show (fun x : M => k • x) ∘ (fun r => Θ r x) = fun r => Θ r (k • x) from funext fun r =>
    (h.smul k r x).symm, h.mfderiv_orbit, h.mfderiv_orbit] at h1
  rw [h.zero, h.zero] at h1
  exact h1.symm

end IsCircleAction

/-- The components of the gradient of the angle `ζ`, where a full turn has length one. -/
def angleGradient (e : Fin 4 → (x : M) → TangentSpace I x) (ζ : M → ℂ) (x : M) (i : Fin 4) : ℝ :=
  (star (ζ x) * frameDeriv e i ζ x).im / (2 * Real.pi)

namespace IsCircleAction

variable {g : G} {Θ : ℝ → M → M} {ζ : M → ℂ} (h : IsCircleAction I g Θ ζ)
include h

/-- The derivatives of the angle. -/
theorem frameDeriv_angle (i : Fin 4) (x : M) :
    frameDeriv e i ζ x = ((2 * Real.pi * angleGradient e ζ x i : ℝ) * Complex.I * ζ x : ℂ) := by
  have h0 := h.contMDiff_angle.mdifferentiable (by simp) x
  have h2 : frameDeriv e i (fun x => star (ζ x)) x = star (frameDeriv e i ζ x) :=
    frameDeriv_clm_apply e i (Complex.conjCLE : ℂ →L[ℝ] ℂ) h0
  have h3 := frameDeriv_fun_mul e i (q := fun x => star (ζ x)) h0
    ((Complex.conjCLE.contDiff.contMDiff.comp h.contMDiff_angle).mdifferentiable (by simp) x)
  have h4 : ∀ x, ζ x * star (ζ x) = 1 := fun x => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_angle]
    simp
  simp only [h4, frameDeriv_fun_const, h2] at h3
  set d := frameDeriv e i ζ x
  set u := star (ζ x) * d
  have h5 : u.re = 0 := by
    have h5 := congrArg Complex.re h3
    simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im] at h5
    simp only [u, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linarith
  have h6 : u = (u.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [h5]
  have h7 : 2 * Real.pi * angleGradient e ζ x i = u.im := mul_div_cancel₀ _ (by positivity)
  rw [h7, ← h6, mul_comm, ← mul_assoc, h4, one_mul]

variable [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ) {q : G → ℍ[ℝ]}

/-- The velocity moves the angle. -/
theorem sum_coeff_mul_angleGradient (x : M) :
    ∑ j, he.coeff j x (motionVelocity I Θ x) * angleGradient e ζ x j = 1 := by
  have h1 := h.mfderiv_angle_motionVelocity x
  rw [he.coeff_sum_eq (motionVelocity I Θ) (mem_univ x), map_sum] at h1
  have h2 : ∀ j, mfderiv I 𝓘(ℝ, ℂ) ζ x (he.coeff j x (motionVelocity I Θ x) • e j x) =
      ((2 * Real.pi : ℝ) * Complex.I * ζ x *
        (he.coeff j x (motionVelocity I Θ x) * angleGradient e ζ x j : ℝ) : ℂ) := fun j => by
    refine (map_smul _ _ _).trans ((congrArg _ (h.frameDeriv_angle j x)).trans ?_)
    refine (Complex.real_smul ..).trans ?_
    push_cast
    ring
  have h3 : ((2 * Real.pi : ℝ) * Complex.I * ζ x : ℂ) ≠ 0 := by
    have h3 : ζ x ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_angle])
    simp [h3, Real.pi_ne_zero]
  have h4 : ((2 * Real.pi : ℝ) * Complex.I * ζ x : ℂ) *
      ∑ j, ((he.coeff j x (motionVelocity I Θ x) * angleGradient e ζ x j : ℝ) : ℂ) =
        (2 * Real.pi : ℝ) * Complex.I * ζ x :=
    (Finset.mul_sum _ _ _).trans ((Finset.sum_congr rfl fun j _ => h2 j).symm.trans h1)
  rw [mul_eq_left₀ h3] at h4
  exact_mod_cast h4

theorem contMDiff_angleGradient (he : IsLocalFrameOn I E ∞ e univ) (j : Fin 4) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => angleGradient e ζ x j := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ × ℂ => (star z.1 * z.2).im / (2 * Real.pi) := by
    have h1 : ∀ z : ℂ × ℂ, (star z.1 * z.2).im / (2 * Real.pi) =
        (Complex.reCLM z.1 * Complex.imCLM z.2 - Complex.imCLM z.1 * Complex.reCLM z.2) /
          (2 * Real.pi) := fun z => by simp; ring
    simp only [h1]
    fun_prop
  exact h1.contMDiff.comp (h.contMDiff_angle.prodMk_space
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn j)) h.contMDiff_angle))

theorem coeff_smul (ht : IsTwist e q) (k : G) (x : M) (j : Fin 4) :
    he.coeff j (k • x) (motionVelocity I Θ (k • x)) = he.coeff j x (motionVelocity I Θ x) := by
  rw [← h.mfderiv_smul_motionVelocity ht.contMDiff_smul]
  exact (ht.isFrameIdentification k).coeff_mfderiv (mem_univ x) j _

omit [IsManifold I ∞ M] in
theorem angleGradient_smul (ht : IsTwist e q) (k : G) (x : M) :
    angleGradient e ζ (k • x) = angleGradient e ζ x := funext fun j => by
  have h1 : ζ ∘ (ht.homeomorph k).toOpenPartialHomeomorph = ζ :=
    funext fun x => h.angle_smul k x
  have h2 := (ht.isFrameIdentification k).frameDeriv_comp (x := x) (mem_univ x) j
    (h.contMDiff_angle.mdifferentiable (by simp) _)
  rw [h1] at h2
  rw [angleGradient, angleGradient, h.angle_smul, h2]
  rfl

omit [IsManifold I ∞ M] in
/-- Every point is moved from one where the angle is zero. -/
theorem exists_apply_eq (x : M) : ∃ s y, ζ y = 1 ∧ Θ s y = x := by
  obtain ⟨θ, hθ⟩ := Complex.norm_eq_one_iff (ζ x) |>.1 (h.norm_angle x)
  refine ⟨θ / (2 * Real.pi), Θ (-(θ / (2 * Real.pi))) x, ?_, h.apply_neg _ x⟩
  rw [h.angle_apply, ← hθ, ← Complex.exp_add, mul_neg, mul_div_cancel₀ _ (by positivity)]
  simp

/-- **Parallel frames.**  The line preserves the frame `f`, whose first field is a multiple of the
velocity, and the angle does not change along the other fields.  Where the angle is zero, the
velocity and the gradient of the angle give the frame. -/
theorem exists_parallelFrame (ht : IsTwist e q) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ (f : Fin 4 → (x : M) → TangentSpace I x) (_ : IsLocalFrameOn I E ∞ f univ), IsTwist f q ∧
      (∀ s i x, mfderiv I I (Θ s) x (f i x) = f i (Θ s x)) ∧
      (∀ x, f 0 x = ℓ⁻¹ • motionVelocity I Θ x) ∧ (∀ (i : Fin 3) x, frameDeriv f i.succ ζ x = 0) ∧
      (∀ x, 0 < (frameMatrix he f x).det) ∧
      ∀ x, ζ x = 1 → frameMatrix he f x =
        circleMatrix ℓ (fun j => he.coeff j x (motionVelocity I Θ x)) (angleGradient e ζ x) := by
  let C (x : M) : Matrix (Fin 4) (Fin 4) ℝ :=
    circleMatrix ℓ (fun j => he.coeff j x (motionVelocity I Θ x)) (angleGradient e ζ x)
  have hC : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => C x i j := fun i j => by
    have h1 : ContDiff ℝ ∞ fun z : (Fin 4 → ℝ) × (Fin 4 → ℝ) => circleMatrix ℓ z.1 z.2 i j := by
      fin_cases i <;> fin_cases j <;> simp only [circleMatrix] <;> simp <;> fun_prop
    exact h1.contMDiff.comp ((contMDiff_pi_space.2
      (contMDiff_frame_coeff_apply he h.contMDiff_motionVelocity)).prodMk_space
        (contMDiff_pi_space.2 (h.contMDiff_angleGradient he)))
  have hdet : ∀ x, 0 < (C x).det := fun x => by
    have h1 := h.sum_coeff_mul_angleGradient he x
    rw [det_circleMatrix hℓ.ne', h1, mul_one]
    refine mul_pos (pow_pos hℓ 2) (lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _)
      fun h2 => ?_)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h2.symm
    simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff] at h3
    simp [h3] at h1
  have hCk : ∀ (k : G) x, C (k • x) = C x := fun k x => by
    simp only [C, h.coeff_smul he ht, h.angleGradient_smul ht]
  obtain ⟨hb, -⟩ := isLocalFrameOn_sum_smul he hC hdet
  set b : Fin 4 → (x : M) → TangentSpace I x := fun i x => ∑ j, C x i j • e j x
  have hbk : ∀ (k : G) i x, mfderiv I I (fun x : M => k • x) x (b i x) = b i (k • x) :=
    fun k i x => by
      simp only [b, map_sum, hCk]
      exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
        (congrArg _ (ht.mfderiv_smul k j x))
  obtain ⟨f, hf, hfb, hfΘ⟩ := h.exists_frame hb (hbk g)
  have hd (s : ℝ) (x : M) : MDifferentiableAt I I (Θ s) x :=
    (h.contMDiff_apply s).mdifferentiableAt (by simp)
  have hfs : ∀ i s {y}, ζ y = 1 → f i (Θ s y) = mfderiv I I (Θ s) y (b i y) := fun i s y hy => by
    rw [← hfb y hy, hfΘ]
  refine ⟨f, hf, { ht with mfderiv_smul := fun k i x => ?_ }, hfΘ, fun x => ?_, fun i x => ?_,
    fun x => ?_, fun x hx => frameMatrix_eq he fun i => hfb x hx i⟩
  all_goals obtain ⟨s, y, hy, rfl⟩ := h.exists_apply_eq x
  · have h1 := (ht.contMDiff_smul k).mdifferentiable (by simp)
    have h2 := mfderiv_comp_apply y (h1 (Θ s y)) (hd s y) (b i y)
    rw [show (fun x : M => k • x) ∘ Θ s = Θ s ∘ fun x : M => k • x from
      funext fun y => (h.smul k s y).symm, mfderiv_comp_apply y (hd s _) (h1 y), hbk,
      ← hfs i s ((h.angle_smul k y).trans hy), ← hfs i s hy, h.smul] at h2
    exact h2.symm
  · have h1 : b 0 y = ℓ⁻¹ • motionVelocity I Θ y := by
      have h1 := he.coeff_sum_eq (motionVelocity I Θ) (mem_univ y)
      simp only [b, C, circleMatrix_zero, mul_smul, ← Finset.smul_sum, ← h1]
    rw [hfs 0 s hy, h1]
    exact (map_smul _ _ _).trans (congrArg _ (h.mfderiv_motionVelocity s y))
  · have h1 := mfderiv_comp_apply y (h.contMDiff_angle.mdifferentiable (by simp) (Θ s y)) (hd s y)
      (b i.succ y)
    have h2 : frameDeriv b i.succ ζ y = 0 := by
      have h2 : frameDeriv b i.succ ζ y = ∑ j, C y i.succ j • frameDeriv e j ζ y :=
        (map_sum (mfderiv I 𝓘(ℝ, ℂ) ζ y) _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
      have h3 : ∀ j, C y i.succ j • frameDeriv e j ζ y =
          (2 * Real.pi : ℝ) * Complex.I * ζ y * (C y i.succ j * angleGradient e ζ y j : ℝ) :=
        fun j => by
          rw [h.frameDeriv_angle, Complex.real_smul]
          push_cast
          ring
      simp only [h2, h3, ← Finset.mul_sum, ← Complex.ofReal_sum]
      rw [sum_circleMatrix_succ, Complex.ofReal_zero, mul_zero]
    have h3 := frameDeriv_clm_apply b i.succ (ContinuousLinearMap.mul ℝ ℂ
      (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)))
        (h.contMDiff_angle.mdifferentiable (by simp) y)
    rw [h2, map_zero] at h3
    rw [← hfs i.succ s hy, show ζ ∘ Θ s = _ from funext (h.angle_apply s)] at h1
    exact h1.symm.trans h3
  · have h1 : Continuous fun s => (frameMatrix he f (Θ s y)).det :=
      (contMDiff_det_frameMatrix he hf).continuous.comp (h.contMDiff_orbit y).continuous
    by_contra h2
    have h3 : 0 < (frameMatrix he f (Θ 0 y)).det := by
      rw [h.zero, frameMatrix_eq he fun i => hfb y hy i]
      exact hdet y
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge h1 ⟨s, not_lt.1 h2⟩ ⟨0, h3.le⟩
    exact (isUnit_det_frameMatrix he hf _).ne_zero ht

end IsCircleAction

end FurtherProofs.PropertyP
