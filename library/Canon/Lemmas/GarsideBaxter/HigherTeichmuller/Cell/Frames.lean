/-
Diagonals of triangular classes and frames of translated flags.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Eigenframe
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Recognition
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Cycle
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.UnipotentInverse

/-!
# Diagonals and frames

The diagonal of a triangular class does not depend, up to a factor, on the frame in which its
fixed flag is the standard one, and frames move with the flags from which they are read.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_eq_mul_of_frames`: the diagonal at a fixed flag.
* `GarsideBaxter.HigherTeichmuller.eigenFrame_translate`: eigenframes move with their data.
* `GarsideBaxter.HigherTeichmuller.devFrame_eq_projFrame`: the frame of a side of the developed
  polygon.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {K : Type*} [Field K] {m : ℕ}

/-- The diagonal of an inverse. -/
theorem _root_.GarsideBaxter.DonaldsonThomas.IsTriangularClass.inv {A : PGL(m, K)} {d : Fin m → K}
    (h : IsTriangularClass A d) : IsTriangularClass A⁻¹ fun i => (d i)⁻¹ := by
  obtain ⟨B, hB, rfl, hd⟩ := h
  refine ⟨B⁻¹, inv_mem hB, map_inv _ _, fun i => ?_⟩
  have e := mul_apply_self_of_isUpperTriangular hB
    (inv_mem hB : B⁻¹ ∈ HigherTeichmuller.borelUpper m K) i
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq, hd] at e
  exact eq_inv_of_mul_eq_one_right e.symm

/-- The diagonal of a triangular class is determined up to a factor. -/
theorem exists_eq_mul_of_isTriangularClass {A : PGL(m, K)} {d d' : Fin m → K}
    (h : IsTriangularClass A d) (h' : IsTriangularClass A d') :
    ∃ c : K, c ≠ 0 ∧ ∀ i, d' i = c * d i := by
  obtain ⟨B, hB, rfl, hd⟩ := h
  obtain ⟨B', hB', he, hd'⟩ := h'
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 he.symm
  refine ⟨u, u.ne_zero, fun i => ?_⟩
  rw [← hd', ← hd, ← hu, Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, mul_diagonal,
    mul_comm]

/-- **The diagonal at a fixed flag**: two frames that send the flag to the standard one see the
same diagonal up to a factor. -/
theorem exists_eq_mul_of_frames {P R X : PGL(m, K)} {F : Flag K m} {d d' : Fin m → K}
    (h : IsTriangularClass (P * X * P⁻¹) d) (hP : P • F = ((1 : GL (Fin m) K) : Flag K m))
    (h' : IsTriangularClass (R * X * R⁻¹) d') (hR : R • F = ((1 : GL (Fin m) K) : Flag K m)) :
    ∃ c : K, c ≠ 0 ∧ ∀ i, d' i = c * d i := by
  obtain ⟨S, hS⟩ := ProjGenLinGroup.mk_surjective (R * P⁻¹)
  have hSB : S ∈ HigherTeichmuller.borelUpper m K := by
    have e : ProjGenLinGroup.mk S • ((1 : GL (Fin m) K) : Flag K m) =
        ((1 : GL (Fin m) K) : Flag K m) := by
      rw [hS, mul_smul, ← hP, inv_smul_smul, hR, hP]
    have := QuotientGroup.eq (a := S * 1) (b := 1) |>.1 e
    rw [mul_one, mul_one, inv_mem_iff] at this
    exact this
  have hmk : IsTriangularClass (ProjGenLinGroup.mk S) fun i =>
      (S : Matrix (Fin m) (Fin m) K) i i := ⟨S, hSB, rfl, fun _ => rfl⟩
  have h2 := (hmk.mul h).mul hmk.inv
  rw [hS, show R * P⁻¹ * (P * X * P⁻¹) * (R * P⁻¹)⁻¹ = R * X * R⁻¹ by group] at h2
  obtain ⟨c, hc, hcd⟩ := exists_eq_mul_of_isTriangularClass h2 h'
  refine ⟨c, hc, fun i => ?_⟩
  have hne : (S : Matrix (Fin m) (Fin m) K) i i ≠ 0 := fun h0 => by
    have e := mul_apply_self_of_isUpperTriangular hSB
      (inv_mem hSB : S⁻¹ ∈ HigherTeichmuller.borelUpper m K) i
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq, h0, zero_mul] at e
    exact one_ne_zero e
  rw [hcd, mul_right_comm ((S : Matrix (Fin m) (Fin m) K) i i) (d i), mul_inv_cancel₀ hne, one_mul]

/-- The frame of translated flags. -/
theorem projFrame_translate {G : Fin 3 → Flag K m} (hG : IsGenericTriple G) (A : PGL(m, K))
    (hm : 0 < m) : projFrame (fun i => A • G i) = projFrame G * A⁻¹ :=
  eq_mul_inv_of_mul_eq (projFrame_smul hG A hm)

/-- The eigenframe of translated data. -/
theorem eigenFrame_translate (P X A : PGL(m, K)) :
    eigenFrame (P * A⁻¹) (A * X * A⁻¹) = eigenFrame P X * A⁻¹ := by
  rw [eigenFrame, eigenFrame, show P * A⁻¹ * (A * X * A⁻¹) * (P * A⁻¹)⁻¹ = P * X * P⁻¹ by group,
    ← mul_assoc (eigenClass _)⁻¹]

variable {r : ℕ} (x : CellCoord r m)

/-- **The frame of a side of the developed polygon** is that of the three flags at its corners. -/
theorem devFrame_eq_projFrame (hm : 0 < m) (q : CellFace r × Fin 3) :
    devFrame x q =
      projFrame (sideTriple (fun t k => faceFlags (vertexFlag x) (t, k)) q) := by
  have e : sideTriple (fun t k => faceFlags (vertexFlag x) (t, k)) q =
      fun i => (develop x q.1)⁻¹ • sideTriple (cellTriple x) q i := by
    funext i
    show faceFlags (vertexFlag x) (q.1, q.2 + i) = (develop x q.1)⁻¹ • cellTriple x q.1 (q.2 + i)
    rw [← devFlag_eq_faceFlags x hm]
    rfl
  have hgen : IsGenericTriple (sideTriple (cellTriple x) q) :=
    (isGenericTriple_cellTriple x q.1).rotate q.2
  rw [e, projFrame_translate hgen _ hm, inv_inv, devFrame]

end GarsideBaxter.HigherTeichmuller
