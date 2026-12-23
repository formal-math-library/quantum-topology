/-
The change of coordinates to the frame of three flags.
-/
import Canon.Lemmas.FockGoncharov.TriangleFrame

/-!
# The frame of three flags

Three flags in general position give a class in `PGL_m`, the change to the frame of their first
side, which does not depend on the chosen frames and commutes with changes of coordinates.

## Main definitions and statements

* `FockGoncharov.projFrame`, `FockGoncharov.projFrame_smul`: the class and its equivariance.
* `FockGoncharov.isGenericTriple_smul`: genericity is invariant.
-/

open Matrix
open scoped MatrixGroups

namespace FockGoncharov


variable {K : Type*} [Field K] {m : ℕ}

open Classical in
/-- The change of coordinates to the frame of three frames of flags, in `PGL_m`. -/
noncomputable def projFrameOf (g : Fin 3 → GL (Fin m) K) : PGL(m, K) :=
  if h : (frameMatrix fun i => (g i : Matrix (Fin m) (Fin m) K)).det ≠ 0 then
    ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero _ h) else 1

/-- The change of coordinates to the frame of three flags. -/
noncomputable def projFrame (G : Fin 3 → Flag K m) : PGL(m, K) :=
  projFrameOf fun i => Quotient.out (G i)

theorem isGenericFrames_iff (g : Fin 3 → GL (Fin m) K) :
    IsGenericFrames (fun i => (g i : Matrix (Fin m) (Fin m) K)) ↔
      IsGenericTriple fun i => (g i : Flag K m) := by
  rw [isGenericTriple_mk_iff]
  refine ⟨fun h a ha => ?_, fun h a b c habc => ?_⟩
  · rw [Fin.sum_univ_three] at ha
    rw [wedgeMinor_three g a ha]
    exact h _ _ _ ha
  · have h1 := h ![a, b, c] (by simpa [Fin.sum_univ_three] using habc)
    rwa [wedgeMinor_three g _ (by simpa using habc)] at h1

theorem frameMatrix_eq_smul {A B : GL (Fin m) K} {κ : K}
    (h : (A : Matrix (Fin m) (Fin m) K) = κ • (B : Matrix (Fin m) (Fin m) K)) (hm : 0 < m) :
    ProjGenLinGroup.mk A = ProjGenLinGroup.mk B := by
  have hκ : κ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hd := ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
    rw [h, Matrix.det_zero] at hd
    exact hd rfl
  refine (ProjGenLinGroup.mk_eq_mk_iff.2 ⟨Units.mk0 κ hκ, Units.ext ?_⟩).symm
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, h]
  ext i j
  simp [Matrix.mul_apply, Matrix.diagonal, mul_comm]

/-- The frame of flags computed on any frames of them, after any change of coordinates. -/
theorem projFrame_smul_mk (A : GL (Fin m) K) (g : Fin 3 → GL (Fin m) K) (hm : 0 < m)
    (hg : IsGenericFrames fun i => (g i : Matrix (Fin m) (Fin m) K)) :
    projFrame (fun i => ProjGenLinGroup.mk A • (g i : Flag K m)) * ProjGenLinGroup.mk A =
      projFrameOf g := by
  have hout : ∀ i, ∃ u ∈ HigherTeichmuller.borelUpper m K,
      Quotient.out (ProjGenLinGroup.mk A • (g i : Flag K m)) = A * g i * u := fun i => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (HigherTeichmuller.borelUpper m K) (A * g i)
    exact ⟨u, u.2, hu⟩
  choose u hu hu' using hout
  obtain ⟨κ, hκ, h⟩ := frameMatrix_mul g A u hu
  have hA := ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
  have hg' := det_frameMatrix_ne_zero hg
  have hd : (frameMatrix fun i =>
      ((A * g i * u i : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)).det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ hκ) hg' this.symm
  rw [projFrame, funext hu', projFrameOf, dif_pos hd, projFrameOf, dif_pos hg', ← map_mul]
  exact frameMatrix_eq_smul (κ := κ) (by rw [Units.val_mul]; exact h) hm

theorem projFrame_mk (g : Fin 3 → GL (Fin m) K) (hm : 0 < m)
    (hg : IsGenericFrames fun i => (g i : Matrix (Fin m) (Fin m) K)) :
    projFrame (fun i => (g i : Flag K m)) = projFrameOf g := by
  simpa using projFrame_smul_mk 1 g hm hg

theorem isGenericTriple_smul {G : Fin 3 → Flag K m} (hG : IsGenericTriple G) (A : PGL(m, K)) :
    IsGenericTriple fun i => A • G i := by
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective A
  choose g hg using fun i => QuotientGroup.mk_surjective (G i)
  obtain rfl : G = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
  show IsGenericTriple fun i => ((A * g i : GL (Fin m) K) : Flag K m)
  rw [isGenericTriple_mk_iff] at hG ⊢
  intro a ha
  rw [HigherTeichmuller.wedgeMinor_mul_left]
  exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero (hG a ha)

/-- The frame commutes with changes of coordinates. -/
theorem projFrame_smul {G : Fin 3 → Flag K m} (hG : IsGenericTriple G) (A : PGL(m, K))
    (hm : 0 < m) : projFrame (fun i => A • G i) * A = projFrame G := by
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective A
  choose g hg using fun i => QuotientGroup.mk_surjective (G i)
  obtain rfl : G = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
  have hgen := (isGenericFrames_iff g).2 hG
  rw [projFrame_smul_mk A g hm hgen, projFrame_mk g hm hgen]

end FockGoncharov
