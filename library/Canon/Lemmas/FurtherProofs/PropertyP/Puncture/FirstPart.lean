/-
The curvature of an anti-self-dual form solves a linear equation of Dirac type.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Growth
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Energy

/-!
# The linear equation for the curvature

The curvature of an anti-self-dual connection form on Euclidean four-space is determined by its
contraction with the first coordinate vector.  By the identity of Bianchi this one-form is in the
kernel of the operator `(d_A^*, d_A^+)`.

## Main definitions

* `FurtherProofs.PropertyP.firstPart a`: the contraction of the curvature of the form `a` with
  the first coordinate vector.

## Main results

* `FurtherProofs.PropertyP.Local.bianchi`: the identity of Bianchi for forms.
* `FurtherProofs.PropertyP.sum_deformationSymbol_firstPart`: the linear equation.
-/

open scoped ContDiff Quaternion Topology

noncomputable section

namespace FurtherProofs.PropertyP

section Bianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedDivisionRing 𝔸] [NormedAlgebra ℝ 𝔸] {a : E → E →L[ℝ] 𝔸} {x : E}

/-- The curvature of a smooth form is smooth. -/
theorem Local.contDiffAt_formCurvature {n : WithTop ℕ∞} (ha : ContDiffAt ℝ (n + 1) a x) (v w : E) :
    ContDiffAt ℝ n (fun y => formCurvature a y v w) x := by
  have h0 : ContDiffAt ℝ n a x := ha.of_le le_self_add
  have h1 (v) : ContDiffAt ℝ n (fun y => a y v) x := h0.clm_apply contDiffAt_const
  have h2 (v w) : ContDiffAt ℝ n (fun y => fderiv ℝ a y v w) x :=
    ((ha.fderiv_right le_rfl).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact ((h2 v w).sub (h2 w v)).add (((h1 v).mul (h1 w)).sub ((h1 w).mul (h1 v)))

/-- The derivative of the curvature of a form. -/
theorem Local.fderiv_formCurvature (ha : ContDiffAt ℝ 2 a x) (u v w : E) :
    fderiv ℝ (fun y => formCurvature a y v w) x u =
      fderiv ℝ (fderiv ℝ a) x u v w - fderiv ℝ (fderiv ℝ a) x u w v +
        (⁅fderiv ℝ a x u v, a x w⁆ + ⁅a x v, fderiv ℝ a x u w⁆) := by
  have h1 (v) := (ha.differentiableAt two_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have h2 (v w) := (((ha.fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have h3 : HasFDerivAt (fun y => formCurvature a y v w) _ x :=
    ((h2 v w).sub (h2 w v)).add (((h1 v).mul' (h1 w)).sub ((h1 w).mul' (h1 v)))
  rw [h3.fderiv]
  simp [Ring.lie_def]
  abel

/-- **The identity of Bianchi** for a form. -/
theorem Local.bianchi (ha : ContDiffAt ℝ 2 a x) (u v w : E) :
    fderiv ℝ (fun y => formCurvature a y v w) x u + ⁅a x u, formCurvature a x v w⁆ +
        (fderiv ℝ (fun y => formCurvature a y w u) x v + ⁅a x v, formCurvature a x w u⁆) +
      (fderiv ℝ (fun y => formCurvature a y u v) x w + ⁅a x w, formCurvature a x u v⁆) = 0 := by
  have hs : IsSymmSndFDerivAt ℝ a x := ha.isSymmSndFDerivAt (by simp)
  have h (u v w) : fderiv ℝ (fderiv ℝ a) x u v w = fderiv ℝ (fderiv ℝ a) x v u w :=
    DFunLike.congr_fun (hs.eq u v) w
  rw [fderiv_formCurvature ha, fderiv_formCurvature ha, fderiv_formCurvature ha]
  simp only [formCurvature, h v u, h w u, h w v, Ring.lie_def]
  noncomm_ring

end Bianchi

section Symbol

variable {a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
  {x : EuclideanSpace ℝ (Fin 4)}

/-- The contraction of the curvature of a form with the first coordinate vector. -/
def firstPart (a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
    (x : EuclideanSpace ℝ (Fin 4)) : FormSpace :=
  WithLp.toLp 2 fun j => Local.formCurvature a x (EuclideanSpace.single 0 1)
    (EuclideanSpace.single j 1)

theorem contDiffAt_firstPart {n : WithTop ℕ∞} (ha : ContDiffAt ℝ (n + 1) a x) :
    ContDiffAt ℝ n (firstPart a) x :=
  (contDiffAt_piLp 2).2 fun _ => Local.contDiffAt_formCurvature ha _ _

theorem fderiv_firstPart (ha : ContDiffAt ℝ 2 a x) (u : EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
    fderiv ℝ (firstPart a) x u j = fderiv ℝ (fun y => Local.formCurvature a y
      (EuclideanSpace.single 0 1) (EuclideanSpace.single j 1)) x u := by
  have h := ((contDiffAt_firstPart (n := 1) ha).differentiableAt one_ne_zero).hasFDerivAt
  exact (DFunLike.congr_fun ((PiLp.hasFDerivAt_apply 2 (firstPart a x) j).comp x h).fderiv u).symm

/-- The components of the curvature of an anti-self-dual form. -/
theorem formCurvature_eq_neg (hs : selfDualSq a x = 0) (i : Fin 3) :
    Local.formCurvature a x (EuclideanSpace.single (i + 1).succ 1)
        (EuclideanSpace.single (i + 2).succ 1) =
      -Local.formCurvature a x (EuclideanSpace.single 0 1) (EuclideanSpace.single i.succ 1) := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hs i (Finset.mem_univ i)
  exact (neg_eq_of_add_eq_zero_right (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))).symm

/-- **The curvature of an anti-self-dual form solves a linear equation of Dirac type.** -/
theorem sum_deformationSymbol_firstPart (ha : ContDiffAt ℝ 2 a x)
    (hs : ∀ᶠ y in 𝓝 x, selfDualSq a y = 0) :
    ∑ k, deformationSymbol k (fderiv ℝ (firstPart a) x (EuclideanSpace.single k 1)) =
      -∑ k, deformationSymbol k
        (WithLp.toLp 2 fun j => ⁅a x (EuclideanSpace.single k 1), firstPart a x j⁆) := by
  let G (j k : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) : ℍ[ℝ] := Local.formCurvature a y
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  have hG (j k) : G k j = -G j k := by
    funext y
    simp only [G, Local.formCurvature, Ring.lie_def, Pi.neg_apply]
    abel
  have hsd (i : Fin 3) : G (i + 1).succ (i + 2).succ =ᶠ[𝓝 x] -G 0 i.succ := by
    filter_upwards [hs] with y hy using formCurvature_eq_neg hy i
  let D (i j k : Fin 4) : ℍ[ℝ] := fderiv ℝ (G j k) x (EuclideanSpace.single i 1) +
    ⁅a x (EuclideanSpace.single i 1), G j k x⁆
  have hb (i j k : Fin 4) : D i j k + D j k i + D k i j = 0 :=
    Local.bianchi ha (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1)
  have hD (i j k : Fin 4) : D i k j = -D i j k := by
    simp only [D, hG j k, fderiv_neg, _root_.neg_apply, Pi.neg_apply, Ring.lie_def]
    noncomm_ring
  have hDs (l : Fin 4) (i : Fin 3) : D l (i + 1).succ (i + 2).succ = -D l 0 i.succ := by
    simp only [D, (hsd i).fderiv_eq, (hsd i).self_of_nhds, fderiv_neg, _root_.neg_apply,
      Pi.neg_apply, Ring.lie_def]
    noncomm_ring
  have h0 (i j : Fin 4) : D i j j = 0 := by
    have h1 : G j j = 0 := funext fun y => by simp [G, Local.formCurvature, Ring.lie_def]
    simp [D, h1, Ring.lie_def]
  rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
  have key (k : Fin 4) : deformationSymbol k (fderiv ℝ (firstPart a) x
      (EuclideanSpace.single k 1)) + deformationSymbol k (WithLp.toLp 2 fun j =>
        ⁅a x (EuclideanSpace.single k 1), firstPart a x j⁆) =
      deformationSymbol k (WithLp.toLp 2 fun j => D k 0 j) := by
    rw [← map_add]
    congr 1
    ext j : 1
    rw [PiLp.add_apply, fderiv_firstPart ha]
    rfl
  rw [Finset.sum_congr rfl fun k _ => key k]
  have e1 (l : Fin 4) : D l 2 3 = -D l 0 1 := hDs l 0
  have e2 (l : Fin 4) : D l 3 1 = -D l 0 2 := hDs l 1
  have e3 (l : Fin 4) : D l 1 2 = -D l 0 3 := hDs l 2
  ext i : 1
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [deformationSymbol_apply_zero, Fin.sum_univ_four, h0, WithLp.ofLp_zero, Pi.zero_apply]
    have := hb 1 2 3
    rw [e1, e2, e3] at this
    linear_combination (norm := abel) -this
  · have h1 := hb 0 2 3
    have h2 := hb 0 3 1
    have h3 := hb 0 1 2
    rw [e1, hD 2 0 3] at h1
    rw [e2, hD 3 0 1] at h2
    rw [e3, hD 1 0 2] at h3
    simp only [deformationSymbol_apply_succ, selfDual]
    fin_cases i
    · simp [Fin.sum_univ_four, h0]
      linear_combination (norm := abel) -h1
    · simp [Fin.sum_univ_four, h0]
      linear_combination (norm := abel) -h2
    · simp [Fin.sum_univ_four, h0]
      linear_combination (norm := abel) -h3

/-- The brackets of the components with a quaternion. -/
theorem norm_lie_toLp_le (q : ℍ[ℝ]) (p : FormSpace) :
    ‖(WithLp.toLp 2 fun j => ⁅q, p j⁆ : FormSpace)‖ ≤ 2 * ‖q‖ * ‖p‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((Local.norm_lie_le _ _).trans_eq (mul_assoc _ _ _).symm) 2

/-- The curvature of an anti-self-dual form has four times the square of its first part. -/
theorem curvatureSq_eq_norm_firstPart (hs : selfDualSq a x = 0) :
    curvatureSq a x = 4 * ‖firstPart a x‖ ^ 2 := by
  let F (j k : Fin 4) : ℍ[ℝ] :=
    Local.formCurvature a x (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  have h1 (j k) : ‖F j k‖ = ‖F k j‖ := by
    rw [← norm_neg]
    simp only [F, Local.formCurvature, Ring.lie_def]
    congr 1
    abel
  have h2 (j) : F j j = 0 := by simp [F, Local.formCurvature, Ring.lie_def]
  have e1 : ‖F 2 3‖ = ‖F 0 1‖ := (congrArg norm (formCurvature_eq_neg hs 0)).trans (norm_neg _)
  have e2 : ‖F 3 1‖ = ‖F 0 2‖ := (congrArg norm (formCurvature_eq_neg hs 1)).trans (norm_neg _)
  have e3 : ‖F 1 2‖ = ‖F 0 3‖ := (congrArg norm (formCurvature_eq_neg hs 2)).trans (norm_neg _)
  rw [PiLp.norm_sq_eq_of_L2]
  show ∑ j, ∑ k, ‖F j k‖ ^ 2 = 4 * ∑ k, ‖F 0 k‖ ^ 2
  simp only [Fin.sum_univ_four, h2, h1 1 0, h1 2 0, h1 3 0, h1 2 1, h1 1 3, h1 3 2, e1, e2, e3]
  simp
  ring

theorem norm_firstPart_sq_le : ‖firstPart a x‖ ^ 2 ≤ curvatureSq a x := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.single_le_sum (f := fun i => ∑ j, ‖Local.formCurvature a x
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ 0)

end Symbol

end FurtherProofs.PropertyP
