/-
Frames of Lagrangian subspaces and the structures between theirs and `i`.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.NormalForm
import Canon.Lemmas.FloerAnalysis.CR.Space
import Canon.Lemmas.FloerAnalysis.Stab.CayleyTransform

/-!
# Scaled frames

A tame frame `F` of `ℂ^d` is complex linear for the structure `F i F⁻¹`.  The Cayley transform joins
this structure to `i` through tamed ones, and for each of them the values of the frame at real
vectors extend to a frame, if they form a Lagrangian subspace.

## Main definitions

* `ScaledHalfPlane.reVector`, `ScaledHalfPlane.imVector`: real and imaginary parts.
* `ScaledHalfPlane.symmForm`: the symmetric form of the standard symplectic one.
* `ScaledHalfPlane.frameStructure F`: the structure of the frame `F`.
* `ScaledHalfPlane.scaledFrame s F`: the frames between the complex linear one and `F`.

## Main results

* `ScaledHalfPlane.scaledFrame_pos`: the scaled frames are tame.
-/

open Set
open FloerAnalysis (CR.realSubspace Continuation.standardForm)
open FloerAnalysis.Scaling (mulI scaleToI deviation)

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ}

/-- The vector with the real parts of the entries. -/
def reVector (d : ℕ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  .pi fun k => Complex.ofRealCLM.comp (Complex.reCLM.comp (.proj k))

/-- The vector with the imaginary parts of the entries. -/
def imVector (d : ℕ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  .pi fun k => Complex.ofRealCLM.comp (Complex.imCLM.comp (.proj k))

/-- The vector of the real parts is real. -/
theorem reVector_mem (v : Fin d → ℂ) : reVector d v ∈ CR.realSubspace d := fun _ =>
  Complex.ofReal_im _

/-- The vector of the imaginary parts is real. -/
theorem imVector_mem (v : Fin d → ℂ) : imVector d v ∈ CR.realSubspace d := fun _ =>
  Complex.ofReal_im _

/-- A vector is given by its real and imaginary parts. -/
theorem reVector_add_imVector (v : Fin d → ℂ) : reVector d v + Complex.I • imVector d v = v :=
  funext fun k => (congrArg _ (mul_comm _ _)).trans (Complex.re_add_im (v k))

/-- The real part of `i v`. -/
theorem reVector_I_smul (v : Fin d → ℂ) : reVector d (Complex.I • v) = -imVector d v :=
  funext fun k => by simp [reVector, imVector]

/-- The imaginary part of `i v`. -/
theorem imVector_I_smul (v : Fin d → ℂ) : imVector d (Complex.I • v) = reVector d v :=
  funext fun k => by simp [reVector, imVector]

/-- The real part of a real vector. -/
theorem reVector_of_mem {a : Fin d → ℂ} (ha : a ∈ CR.realSubspace d) : reVector d a = a :=
  funext fun k => Complex.ext rfl (ha k).symm

/-- The imaginary part of a real vector. -/
theorem imVector_of_mem {a : Fin d → ℂ} (ha : a ∈ CR.realSubspace d) : imVector d a = 0 :=
  funext fun k => congrArg Complex.ofReal (ha k)

/-- The symmetric form `ω (v, i w)`. -/
def symmForm (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  (Continuation.standardForm d).bilinearComp (.id ℝ _) (mulI _)

/-- The complex structure for which a frame is complex linear. -/
def frameStructure (F : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  F * mulI _ * Ring.inverse F

/-- The values at real vectors of the frame `F`, extended by a structure between `i` and that
of `F`. -/
def scaledFrame (s : ℝ) (F : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  F * reVector d + scaleToI s (frameStructure F) * F * imVector d

section Frame

variable {F : (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
  (hF : ∀ v, v ≠ 0 → 0 < Continuation.standardForm d (F v) (F (Complex.I • v)))

include hF

/-- A tame frame is invertible. -/
theorem isUnit_of_tame : IsUnit F := by
  refine FloerAnalysis.Scaling.isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  by_contra h
  have h1 := hF v h
  rw [hv, map_zero, zero_apply] at h1
  exact lt_irrefl _ h1

/-- The structure of a tame frame. -/
theorem frameStructure_apply (v : Fin d → ℂ) :
    frameStructure F (F v) = F (Complex.I • v) :=
  congrArg (fun w => F (Complex.I • w))
    (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (isUnit_of_tame hF)) v)

/-- A tame frame is surjective. -/
theorem exists_apply_eq (v : Fin d → ℂ) : ∃ w, F w = v :=
  ⟨Ring.inverse F v, DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_of_tame hF)) v⟩

/-- The square of the structure of a tame frame. -/
theorem frameStructure_mul_self : frameStructure F * frameStructure F = -1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := exists_apply_eq hF v
  change frameStructure F (frameStructure F (F w)) = -F w
  rw [frameStructure_apply hF, frameStructure_apply hF, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg]

/-- The structure of a tame frame is tamed. -/
theorem frameStructure_pos {v : Fin d → ℂ} (hv : v ≠ 0) :
    0 < symmForm d (Complex.I • v) (frameStructure F v) := by
  obtain ⟨w, rfl⟩ := exists_apply_eq hF v
  rw [frameStructure_apply hF]
  refine (hF w fun h => hv (by rw [h, map_zero])).trans_eq ?_
  exact (FloerAnalysis.Continuation.standardForm_smul_I _ _).symm

end Frame

/-- The form `ω (v, i w)` is symmetric. -/
theorem symmForm_comm (v w : Fin d → ℂ) : symmForm d v w = symmForm d w v := by
  change Continuation.standardForm d v (Complex.I • w) =
    Continuation.standardForm d w (Complex.I • v)
  rw [← FloerAnalysis.Continuation.standardForm_smul_I, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg, FloerAnalysis.Continuation.standardForm_skew, neg_neg]

/-- The form `ω (v, i w)` is invariant under `i`. -/
theorem symmForm_I_smul (v w : Fin d → ℂ) :
    symmForm d (Complex.I • v) (Complex.I • w) = symmForm d v w :=
  FloerAnalysis.Continuation.standardForm_smul_I _ _

/-- The form `ω (v, i w)` is positive. -/
theorem symmForm_pos (v : Fin d → ℂ) (hv : v ≠ 0) : 0 < symmForm d v v :=
  FloerAnalysis.Continuation.standardForm_pos hv

/-- The scaled structure of a tame frame is tamed. -/
theorem scaleToI_frameStructure_pos {F : (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hF : ∀ v, v ≠ 0 → 0 < Continuation.standardForm d (F v) (F (Complex.I • v))) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {v : Fin d → ℂ} (hv : v ≠ 0) :
    0 < Continuation.standardForm d v (scaleToI s (frameStructure F) v) := by
  have h := FloerAnalysis.Scaling.scaleToI_pos _ symmForm_comm symmForm_I_smul symmForm_pos
    (frameStructure_mul_self hF) (fun v hv => frameStructure_pos hF hv) hs hv
  rwa [← FloerAnalysis.Continuation.standardForm_smul_I]

/-- The values of a scaled frame. -/
theorem scaledFrame_apply (s : ℝ) (F : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (v : Fin d → ℂ) :
    scaledFrame s F v =
      F (reVector d v) + scaleToI s (frameStructure F) (F (imVector d v)) :=
  rfl

/-- Scaled frames agree at the real vectors. -/
theorem scaledFrame_of_mem (s : ℝ) (F : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) {a : Fin d → ℂ}
    (ha : a ∈ CR.realSubspace d) : scaledFrame s F a = F a := by
  rw [scaledFrame_apply, reVector_of_mem ha, imVector_of_mem ha, map_zero, map_zero, add_zero]

section Scaled

variable {F : (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
  (hF : ∀ v, v ≠ 0 → 0 < Continuation.standardForm d (F v) (F (Complex.I • v)))

include hF

/-- The structure of a tame frame is in the domain of the Cayley transform. -/
theorem isUnit_frameStructure_add : IsUnit (frameStructure F + mulI _) :=
  FloerAnalysis.Scaling.isUnit_add_mulI_of_pos _ symmForm_pos fun _ hv => frameStructure_pos hF hv

/-- The scaled deviation is in the domain of the inverse Cayley transform. -/
theorem isUnit_one_add_deviation {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsUnit (1 + s • deviation (frameStructure F)) :=
  FloerAnalysis.Scaling.isUnit_one_add_smul_deviation _ symmForm_comm symmForm_I_smul symmForm_pos
    (frameStructure_mul_self hF) (fun _ hv => frameStructure_pos hF hv) hs

/-- The frame itself is the last of the scaled ones. -/
theorem scaledFrame_one : scaledFrame 1 F = F := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [scaledFrame_apply, FloerAnalysis.Scaling.scaleToI_one (frameStructure_mul_self hF)
    (isUnit_frameStructure_add hF), frameStructure_apply hF, ← map_add, reVector_add_imVector]

/-- The scaled frame of a Lagrangian subspace is tame. -/
theorem scaledFrame_pos (hL : ∀ a ∈ CR.realSubspace d, ∀ b ∈ CR.realSubspace d,
      Continuation.standardForm d (F a) (F b) = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {v : Fin d → ℂ} (hv : v ≠ 0) :
    0 < Continuation.standardForm d (scaledFrame s F v) (scaledFrame s F (Complex.I • v)) := by
  have hpos := fun {w} => scaleToI_frameStructure_pos hF hs (v := w)
  set K := scaleToI s (frameStructure F) with hK
  have hKK (w : Fin d → ℂ) : K (K w) = -w := DFunLike.congr_fun
    (FloerAnalysis.Scaling.scaleToI_mul_self (isUnit_one_add_deviation hF hs)) w
  have h1 : scaledFrame s F (Complex.I • v) = K (scaledFrame s F v) := by
    rw [scaledFrame_apply, scaledFrame_apply, reVector_I_smul, imVector_I_smul, ← hK, map_add, hKK,
      map_neg, add_comm]
  rw [h1]
  refine hpos fun h2 => hv ?_
  have h3 : F (reVector d v) = -K (F (imVector d v)) := eq_neg_of_add_eq_zero_left h2
  have hinj {w : Fin d → ℂ} (hw : F w = 0) : w = 0 := by
    by_contra h
    have h1 := hF w h
    rw [hw, map_zero, zero_apply] at h1
    exact lt_irrefl _ h1
  have h4 : imVector d v = 0 := hinj (by
    by_contra h
    have h5 := hpos h
    have h6 := hL _ (imVector_mem v) _ (reVector_mem v)
    rw [h3, map_neg, neg_eq_zero] at h6
    exact h5.ne' h6)
  have h5 : reVector d v = 0 := hinj (by rw [h3, h4, map_zero, map_zero, neg_zero])
  rw [← reVector_add_imVector v, h4, h5, smul_zero, add_zero]

end Scaled

end ScaledHalfPlane

end
