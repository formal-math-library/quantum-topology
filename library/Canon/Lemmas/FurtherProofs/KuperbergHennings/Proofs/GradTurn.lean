/-
Turning a framing about the gradient of a function.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Kuperberg.FramedCrossingSign
import Canon.Lemmas.Kuperberg.FramedSaddleCircle

/-!
# Turning a framing about the gradient of a function

The conjugation by the quaternion `1 + w` turns `ℝ³` about the axis `w` and stretches it.  Let `F`
be a framing of a 3-manifold, `h` a function with the derivatives `N` along the vectors of `F`, and
`s` a function.  The framing which is turned by the quaternions `1 + s N` has derivatives of `h` of
the same direction, and its first vector is turned along the level surfaces of `h`.

## Main definitions

* `FurtherProofs.KuperbergHennings.quatTurn w`: the conjugation by `1 + w`.
* `FurtherProofs.KuperbergHennings.gradTurn F h s`: the turned framing.

## Main results

* `FurtherProofs.KuperbergHennings.frameGradient_gradTurn`: the derivatives of `h`.
* `FurtherProofs.KuperbergHennings.isAngle_gradTurn`: the angles of the tangent vectors of the
  level surfaces.
* `FurtherProofs.KuperbergHennings.isFraming_gradTurn`: the turned framing is a framing.
-/

open scoped Manifold ContDiff Topology Real
open Module Set Filter Kuperberg

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- The matrix of the map `a ↦ (1 - ‖w‖²) a + 2 w × a + 2 ⟪w, a⟫ w` of `ℝ³`. -/
def quatTurnMatrix (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2, 2 * (w 0 * w 1 - w 2), 2 * (w 0 * w 2 + w 1);
    2 * (w 0 * w 1 + w 2), 1 - w 0 ^ 2 + w 1 ^ 2 - w 2 ^ 2, 2 * (w 1 * w 2 - w 0);
    2 * (w 0 * w 2 - w 1), 2 * (w 1 * w 2 + w 0), 1 - w 0 ^ 2 - w 1 ^ 2 + w 2 ^ 2]

/-- The square of the length of the quaternion `1 + w`. -/
def quatNormSq (w : Fin 3 → ℝ) : ℝ :=
  1 + w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2

theorem quatNormSq_pos (w : Fin 3 → ℝ) : 0 < quatNormSq w := by
  unfold quatNormSq
  positivity

/-- The conjugation is a multiple of a rotation. -/
theorem quatTurnMatrix_mul_transpose (w : Fin 3 → ℝ) :
    quatTurnMatrix w * (quatTurnMatrix w).transpose = quatNormSq w ^ 2 • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatTurnMatrix, quatNormSq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The conjugation is a multiple of a rotation. -/
theorem quatTurnMatrix_transpose_mul (w : Fin 3 → ℝ) :
    (quatTurnMatrix w).transpose * quatTurnMatrix w = quatNormSq w ^ 2 • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatTurnMatrix, quatNormSq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem det_quatTurnMatrix (w : Fin 3 → ℝ) : (quatTurnMatrix w).det = quatNormSq w ^ 3 := by
  simp [quatTurnMatrix, quatNormSq, Matrix.det_fin_three]
  ring

/-- The conjugation of `ℝ³` by the quaternion `1 + w`. -/
def quatTurn (w : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofLinearMap (Matrix.toLpLin 2 2 (quatTurnMatrix w))
    (Matrix.toLpLin 2 2 ((quatNormSq w ^ 2)⁻¹ • (quatTurnMatrix w).transpose))
    (by
      rw [Matrix.toLpLin_eq_toLin, ← Matrix.toLin_mul, Matrix.mul_smul,
        quatTurnMatrix_mul_transpose, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero 2 (quatNormSq_pos w).ne'), one_smul, Matrix.toLin_one])
    (by
      rw [Matrix.toLpLin_eq_toLin, ← Matrix.toLin_mul, Matrix.smul_mul,
        quatTurnMatrix_transpose_mul, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero 2 (quatNormSq_pos w).ne'), one_smul, Matrix.toLin_one])

theorem quatTurn_apply (w : Fin 3 → ℝ) (a : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    quatTurn w a i = ∑ j, quatTurnMatrix w i j * a j := by
  simp [quatTurn, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

theorem quatTurn_symm_apply (w : Fin 3 → ℝ) (a : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (quatTurn w).symm a i = (quatNormSq w ^ 2)⁻¹ * ∑ j, quatTurnMatrix w j i * a j := by
  simp [quatTurn, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]

theorem det_quatTurn (w : Fin 3 → ℝ) : LinearMap.det
    (quatTurn w : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = quatNormSq w ^ 3 := by
  have h : (quatTurn w : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 (quatTurnMatrix w) := rfl
  rw [h, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, det_quatTurnMatrix]

/-- The conjugation by `1 + s N` preserves the direction of `N`. -/
theorem sum_quatTurn_mul (s : ℝ) (N : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j, quatTurn (fun i => s * N i) (EuclideanSpace.single i 1) j * N j =
      (1 + s ^ 2 * ∑ j, N j ^ 2) * N i := by
  simp only [quatTurn_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [quatTurnMatrix] <;> ring

/-- Conjugation by `1 + s N` turns the vectors `V` orthogonal to `N` about the axis `N`. -/
theorem isAngle_quatTurn {s q : ℝ} {N : Fin 3 → ℝ} {V : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (hq : q = 1 + s ^ 2 * ∑ j, N j ^ 2) (hV : V 0 * N 0 + V 1 * N 1 + V 2 * N 2 = 0)
    (ha : IsAngle (V 0 * √(∑ j, N j ^ 2)) (V 1 * N 2 - V 2 * N 1) a) :
    IsAngle ((q ^ 2)⁻¹ * (∑ j, quatTurnMatrix (fun i => s * N i) j 0 * V j) *
        (q * √(∑ j, N j ^ 2)))
      ((q ^ 2)⁻¹ * (∑ j, quatTurnMatrix (fun i => s * N i) j 1 * V j) * (q * N 2) -
        (q ^ 2)⁻¹ * (∑ j, quatTurnMatrix (fun i => s * N i) j 2 * V j) * (q * N 1))
      (a - Real.arctan (s * √(∑ j, N j ^ 2)) / π) := by
  set m := √(∑ j, N j ^ 2) with hm
  have hm2 : m ^ 2 = N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 := by
    rw [hm, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  have hqm : q = 1 + (s * m) ^ 2 := by
    rw [mul_pow, hm2, hq, Fin.sum_univ_three]
  have hq0 : q ≠ 0 := by
    rw [hqm]
    positivity
  have h1 := ha.rotate (-(2 * Real.arctan (s * m)))
  have hcos : Real.cos (-(2 * Real.arctan (s * m))) = (1 - (s * m) ^ 2) / q := by
    rw [Real.cos_neg, Real.cos_two_mul, Real.cos_sq_arctan, ← hqm, eq_div_iff hq0, sub_mul,
      mul_assoc, div_mul_cancel₀ _ hq0, hqm]
    ring
  have hsin : Real.sin (-(2 * Real.arctan (s * m))) = -(2 * (s * m)) / q := by
    rw [Real.sin_neg, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, ← hqm, mul_assoc,
      div_mul_div_comm, Real.mul_self_sqrt (by rw [hqm]; positivity)]
    ring
  have e : a + -(2 * Real.arctan (s * m)) / (2 * π) = a - Real.arctan (s * m) / π := by
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [hcos, hsin, e] at h1
  have e1 : V 0 * m * ((1 - (s * m) ^ 2) / q) - (V 1 * N 2 - V 2 * N 1) * (-(2 * (s * m)) / q) =
      (q ^ 2)⁻¹ * (∑ j, quatTurnMatrix (fun i => s * N i) j 0 * V j) * (q * m) := by
    simp only [Fin.sum_univ_three]
    simp [quatTurnMatrix]
    field_simp
    linear_combination (-(m * s ^ 2 * V 0)) * hm2 - 2 * m * s ^ 2 * N 0 * hV
  have e2 : V 0 * m * (-(2 * (s * m)) / q) + (V 1 * N 2 - V 2 * N 1) * ((1 - (s * m) ^ 2) / q) =
      (q ^ 2)⁻¹ * (∑ j, quatTurnMatrix (fun i => s * N i) j 1 * V j) * (q * N 2) -
        (q ^ 2)⁻¹ * (∑ j, quatTurnMatrix (fun i => s * N i) j 2 * V j) * (q * N 1) := by
    simp only [Fin.sum_univ_three]
    simp [quatTurnMatrix]
    field_simp
    linear_combination (-(2 * s * V 0) - s ^ 2 * (V 1 * N 2 - V 2 * N 1)) * hm2 - 2 * s * N 0 * hV
  rwa [e1, e2] at h1

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The framing `F` turned about the gradient of `h`: at `p` by the quaternion `1 + s p N`, with `N`
the derivatives of `h` along the vectors of `F`. -/
def gradTurn (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h s : M → ℝ) (p : M) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p :=
  (quatTurn fun i => s p * frameGradient F h p i).trans (F p)

variable (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h s : M → ℝ)

variable {s} in
/-- Where `s` vanishes nothing is turned. -/
theorem gradTurn_of_eq_zero {p : M} (hp : s p = 0) : gradTurn F h s p = F p := by
  refine LinearEquiv.ext fun a => congrArg (F p) (PiLp.ext fun i => ?_)
  refine (quatTurn_apply _ a i).trans ?_
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [quatTurnMatrix, hp]

/-- The factor by which the turned framing stretches the gradient. -/
def turnFactor (p : M) : ℝ :=
  1 + s p ^ 2 * ∑ i, frameGradient F h p i ^ 2

theorem turnFactor_pos (p : M) : 0 < turnFactor F h s p := by
  unfold turnFactor
  positivity

theorem quatNormSq_eq (p : M) :
    quatNormSq (fun i => s p * frameGradient F h p i) = turnFactor F h s p := by
  rw [quatNormSq, turnFactor, Fin.sum_univ_three]
  ring

/-- The turned framing stretches the gradient. -/
theorem frameGradient_gradTurn (p : M) (i : Fin 3) :
    frameGradient (gradTurn F h s) h p i = turnFactor F h s p * frameGradient F h p i := by
  have h1 := mfderiv_eq_sum_frameGradient F h p (gradTurn F h s p (EuclideanSpace.single i 1))
  refine h1.trans ?_
  have h2 : (F p).symm (gradTurn F h s p (EuclideanSpace.single i 1)) =
      quatTurn (fun i => s p * frameGradient F h p i) (EuclideanSpace.single i 1) :=
    (F p).symm_apply_apply _
  rw [h2]
  exact sum_quatTurn_mul (s p) (frameGradient F h p) i

/-- The first vector of the turned framing is normal to a level surface exactly where that of the
framing is. -/
theorem isCombingZero_gradTurn_iff (p : M) :
    IsCombingZero (gradTurn F h s) h p ↔ IsCombingZero F h p := by
  simp [IsCombingZero, frameGradient_gradTurn, (turnFactor_pos F h s p).ne']

/-- The length of the gradient in the turned framing. -/
theorem sqrt_sum_frameGradient_gradTurn (p : M) :
    √(∑ i, frameGradient (gradTurn F h s) h p i ^ 2) =
      turnFactor F h s p * √(∑ i, frameGradient F h p i ^ 2) := by
  simp only [frameGradient_gradTurn, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (turnFactor_pos F h s p).le]

variable {F h s} in
/-- **The angle of a tangent vector of a level surface** in the turned framing. -/
theorem isAngle_gradTurn {p : M} {V : TangentSpace I p} (hV : mfderiv I 𝓘(ℝ, ℝ) h p V = 0) {a : ℝ}
    (ha : IsAngle ((F p).symm V 0 * √(∑ i, frameGradient F h p i ^ 2))
      ((F p).symm V 1 * frameGradient F h p 2 - (F p).symm V 2 * frameGradient F h p 1) a) :
    IsAngle ((gradTurn F h s p).symm V 0 * √(∑ i, frameGradient (gradTurn F h s) h p i ^ 2))
      ((gradTurn F h s p).symm V 1 * frameGradient (gradTurn F h s) h p 2 -
        (gradTurn F h s p).symm V 2 * frameGradient (gradTurn F h s) h p 1)
      (a - Real.arctan (s p * √(∑ i, frameGradient F h p i ^ 2)) / π) := by
  rw [mfderiv_eq_sum_frameGradient F, Fin.sum_univ_three] at hV
  rw [sqrt_sum_frameGradient_gradTurn, frameGradient_gradTurn, frameGradient_gradTurn]
  have hsymm : ∀ i, (gradTurn F h s p).symm V i = (turnFactor F h s p ^ 2)⁻¹ *
      ∑ j, quatTurnMatrix (fun i => s p * frameGradient F h p i) j i * (F p).symm V j := fun i => by
    rw [← quatNormSq_eq]
    exact quatTurn_symm_apply _ _ i
  rw [hsymm, hsymm, hsymm]
  exact isAngle_quatTurn rfl hV ha

variable {F h s} in
/-- The first coordinate of a tangent vector of a level surface in the turned framing. -/
theorem gradTurn_symm_apply_zero {p : M} {V : TangentSpace I p}
    (hV : mfderiv I 𝓘(ℝ, ℝ) h p V = 0) :
    (gradTurn F h s p).symm V 0 = (turnFactor F h s p ^ 2)⁻¹ *
      ((1 - s p ^ 2 * ∑ i, frameGradient F h p i ^ 2) * (F p).symm V 0 +
        2 * s p * ((F p).symm V 1 * frameGradient F h p 2 -
          (F p).symm V 2 * frameGradient F h p 1)) := by
  have hV' : ∑ i, (F p).symm V i * frameGradient F h p i = 0 :=
    (mfderiv_eq_sum_frameGradient F h p V).symm.trans hV
  rw [Fin.sum_univ_three] at hV'
  have h1 := quatTurn_symm_apply (fun i => s p * frameGradient F h p i) ((F p).symm V) 0
  rw [quatNormSq_eq] at h1
  refine h1.trans (congrArg _ ?_)
  simp only [Fin.sum_univ_three]
  simp [quatTurnMatrix]
  linear_combination 2 * s p ^ 2 * frameGradient F h p 0 * hV'

variable {F h s} in
/-- **The turned framing is a framing.** -/
theorem isFraming_gradTurn [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    (hF : Manifold.IsFraming o F) (hs : Continuous s)
    (hN : ∀ i, Continuous fun p => frameGradient F h p i) :
    Manifold.IsFraming o (gradTurn F h s) := by
  have hturn : Continuous fun q : M × EuclideanSpace ℝ (Fin 3) =>
      quatTurn (fun i => s q.1 * frameGradient F h q.1 i) q.2 := by
    refine (PiLp.homeomorph 2 _).comp_continuous_iff.1 (continuous_pi fun i => ?_)
    have hw : ∀ i, Continuous fun q : M × EuclideanSpace ℝ (Fin 3) =>
        s q.1 * frameGradient F h q.1 i := fun i => (hs.mul (hN i)).comp continuous_fst
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    have hv : ∀ j : Fin 3, Continuous fun q : M × EuclideanSpace ℝ (Fin 3) => q.2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
    refine (continuous_finsetSum Finset.univ fun j _ => ?_).congr fun q =>
      (quatTurn_apply (fun i => s q.1 * frameGradient F h q.1 i) q.2 i).symm
    refine Continuous.mul ?_ (hv j)
    fin_cases i <;> fin_cases j <;> simp [quatTurnMatrix] <;> fun_prop
  refine ⟨hF.1.comp (continuous_fst.prodMk hturn), fun p => ?_⟩
  refine (Manifold.Orientation.map_trans_apply _ (F p) _).trans ?_
  have key : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      _root_.Orientation.map _ (quatTurn fun i => s p * frameGradient F h p i) x = x := fun x =>
    (_root_.Orientation.map_eq_iff_det_pos x _ (Fintype.card_fin _)).2
      (by rw [det_quatTurn]; exact pow_pos (quatNormSq_pos _) 3)
  exact (congrArg _ (key _)).trans (hF.2 p)

end FurtherProofs.KuperbergHennings

end
