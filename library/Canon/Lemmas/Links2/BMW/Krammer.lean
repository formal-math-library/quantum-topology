/-
The relations of the Birman–Wenzl–Murakami algebra for the matrices of Krammer's representation.
-/
import Canon.LawrenceKrammer.Basic
import Canon.Lemmas.BMW.Generation
import Canon.Lemmas.LawrenceKrammer.Cap

/-!
# Krammer's matrices and the relations of the Birman–Wenzl–Murakami algebra

For `q = -κ⁻²`, `m = κ (1 - q)` and `l⁻¹ = -κ t q²` the matrices `κ σ i` satisfy the relations
between the crossings of the algebra of Birman and Wenzl with the parameters `l` and `m`.

## Main results

* `Published2.BMW.Krammer.cupCap_smul_genUnit`: the element `e i` acts by a multiple of a matrix of
  rank one.
* `Published2.BMW.Krammer.g_mul_e`, `e_g_e`, `e_g_inv_e`: the relations that involve it.
-/

namespace Published2.BMW.Krammer

open LawrenceKrammer

variable {R : Type*} [CommRing R] {κ q t l m : Rˣ} {n : ℕ}

/-- The next crossing is the previous one when the strands are counted from the other end. -/
theorem val_rev {i j : Fin (n - 1)} (h : j.val = i.val + 1) : i.rev.val = j.rev.val + 1 := by
  have := j.2
  simp only [Fin.val_rev]
  omega

/-- Neighbours are neighbours when the strands are counted from the other end. -/
theorem val_rev_or {i j : Fin (n - 1)} (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    j.rev.val = i.rev.val + 1 ∨ i.rev.val = j.rev.val + 1 :=
  h.symm.imp val_rev val_rev

/-- Distant crossings are distant when the strands are counted from the other end. -/
theorem val_rev_le {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) : j.rev.val + 2 ≤ i.rev.val := by
  have := j.2
  simp only [Fin.val_rev]
  omega

/-- The inverse of a Krammer matrix on the cup–cap matrix. -/
theorem capMatrix_mul_inv (i : Fin (n - 1)) :
    capMatrix (q : R) (t : R) n i * (genUnit q t n i)⁻¹.val =
      -(((t * q ^ 2)⁻¹ : Rˣ) : R) • capMatrix (q : R) (t : R) n i := by
  have h := congrArg (-(((t * q ^ 2)⁻¹ : Rˣ) : R) • · * (genUnit q t n i)⁻¹.val)
    (capMatrix_mul_genMatrix (q : R) (t : R) i)
  have hu : -(((t * q ^ 2)⁻¹ : Rˣ) : R) * -((t : R) * q ^ 2) = 1 := by
    rw [neg_mul_neg, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  simp only [smul_smul, hu, one_smul] at h
  rw [← h, smul_mul_assoc, mul_assoc]
  exact congrArg (-(((t * q ^ 2)⁻¹ : Rˣ) : R) • ·)
    ((congrArg (capMatrix (q : R) (t : R) n i * ·) (genUnit q t n i).mul_inv).trans (mul_one _))

/-- The element `m⁻¹ (G + G⁻¹) - 1` for `G = κ σ i` is a multiple of the cup–cap matrix. -/
theorem cupCap_smul_genUnit (hq : q = -κ⁻¹ ^ 2) (hm : (m : R) = κ * (1 - q)) (i : Fin (n - 1)) :
    BMWAlgebraB.cupCap m (κ • genUnit q t n i) =
      -((κ * (m * t * q)⁻¹ : Rˣ) : R) • capMatrix (q : R) (t : R) n i := by
  have h1 : (genUnit q t n i).val = (1 - (q : R)) • 1 + (q : R) • (genUnit q t n i)⁻¹.val -
      (((t * q)⁻¹ : Rˣ) : R) • capMatrix (q : R) (t : R) n i := by
    have h := congrArg (· * (genUnit q t n i)⁻¹.val) (genMatrix_sq (q : R) (t : R) i)
    have hs : genMatrix (q : R) (t : R) n i * (genUnit q t n i)⁻¹.val = 1 :=
      (genUnit q t n i).mul_inv
    simp only [add_mul, smul_mul_assoc, one_mul, mul_assoc, hs, mul_one, capMatrix_mul_inv,
      smul_smul] at h
    refine h.trans ?_
    have hc : q * (t * q ^ 2)⁻¹ = (t * q)⁻¹ := by
      rw [sq, ← mul_assoc, mul_inv (t * q), mul_left_comm, mul_inv_cancel, mul_one]
    rw [mul_neg, ← Units.val_mul, hc, neg_smul, ← sub_eq_add_neg]
  have h2 : ((κ • genUnit q t n i)⁻¹).val = ((κ⁻¹ : Rˣ) : R) • (genUnit q t n i)⁻¹.val :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [Units.val_smul, Units.smul_def, smul_mul_smul_comm, Units.mul_inv, Units.mul_inv,
        one_smul])
  have h3 : (κ : R) * q = -(κ⁻¹ : Rˣ) := by
    rw [hq, ← Units.val_mul, mul_neg, sq, mul_inv_cancel_left, Units.val_neg]
  rw [BMWAlgebraB.cupCap, h2, Units.val_smul, h1, Units.smul_def]
  have h4 : ∀ S C : Matrix (Pair n) (Pair n) R,
      (κ : R) • ((1 - (q : R)) • 1 + (q : R) • S - (((t * q)⁻¹ : Rˣ) : R) • C) +
        ((κ⁻¹ : Rˣ) : R) • S = (m : R) • 1 - ((κ * (t * q)⁻¹ : Rˣ) : R) • C := fun S C => by
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul, h3, ← hm, Units.val_mul]
    module
  have hc : m⁻¹ * (κ * (t * q)⁻¹) = κ * (m * t * q)⁻¹ := by
    rw [mul_left_comm, ← mul_inv, mul_assoc m]
  rw [h4, smul_sub, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, hc, inv_mul_cancel,
    Units.val_one, one_smul, neg_smul, sub_sub_cancel_left]

/-- The braid relation. -/
theorem g_braid (i j : Fin (n - 1)) (h : j.val = i.val + 1) :
    (κ • genUnit q t n i).val * (κ • genUnit q t n j).val * (κ • genUnit q t n i).val =
      (κ • genUnit q t n j).val * (κ • genUnit q t n i).val * (κ • genUnit q t n j).val := by
  simp only [Units.val_smul, smul_mul_smul_comm]
  exact congrArg ((κ * κ * κ) • ·) (genMatrix_braid (q : R) (t : R) h.symm)

/-- Distant crossings commute. -/
theorem g_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (κ • genUnit q t n i).val * (κ • genUnit q t n j).val =
      (κ • genUnit q t n j).val * (κ • genUnit q t n i).val := by
  simp only [Units.val_smul, smul_mul_smul_comm]
  exact congrArg ((κ * κ) • ·) (genMatrix_comm (q : R) (t : R) h)

/-- The untwisting relation. -/
theorem g_mul_e (hq : q = -κ⁻¹ ^ 2) (hm : (m : R) = κ * (1 - q)) (hl : l⁻¹ = -(κ * t * q ^ 2))
    (i : Fin (n - 1)) :
    (κ • genUnit q t n i).val * BMWAlgebraB.cupCap m (κ • genUnit q t n i) =
      ((l⁻¹ : Rˣ) : R) • BMWAlgebraB.cupCap m (κ • genUnit q t n i) := by
  have h : (genUnit q t n i).val * capMatrix (q : R) (t : R) n i =
      -((t : R) * q ^ 2) • capMatrix (q : R) (t : R) n i := genMatrix_mul_capMatrix _ _ i
  rw [cupCap_smul_genUnit hq hm, Units.val_smul, Units.smul_def, smul_mul_smul_comm, h, smul_smul,
    smul_smul, hl]
  congr 1
  push_cast
  ring

private theorem l_eq (hq : q = -κ⁻¹ ^ 2) (hl : l⁻¹ = -(κ * t * q ^ 2)) :
    l = κ * (t * q)⁻¹ := by
  have h : κ ^ 2 * q = -1 := by rw [hq, mul_neg, inv_pow, mul_inv_cancel]
  have h' : l⁻¹ * (κ * (t * q)⁻¹) = 1 := by
    rw [hl, neg_mul, show κ * t * q ^ 2 * (κ * (t * q)⁻¹) = κ ^ 2 * q * (t * q * (t * q)⁻¹) by
      simp only [sq, mul_assoc, mul_left_comm, mul_comm], h, mul_inv_cancel, mul_one, neg_neg]
  exact (inv_mul_eq_one.1 h')

/-- The tangle relation between neighbours. -/
theorem e_g_e (hq : q = -κ⁻¹ ^ 2) (hm : (m : R) = κ * (1 - q)) (hl : l⁻¹ = -(κ * t * q ^ 2))
    (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    BMWAlgebraB.cupCap m (κ • genUnit q t n i) * (κ • genUnit q t n j).val *
        BMWAlgebraB.cupCap m (κ • genUnit q t n i) =
      (l : R) • BMWAlgebraB.cupCap m (κ • genUnit q t n i) := by
  have h : capMatrix (q : R) (t : R) n i * (genUnit q t n j).val * capMatrix (q : R) (t : R) n i =
      ((q : R) - 1) • capMatrix (q : R) (t : R) n i := by
    obtain h | h := hij
    · exact capMatrix_genMatrix_capMatrix _ _ h.symm
    · exact capMatrix_genMatrix_capMatrix' _ _ h.symm
  rw [cupCap_smul_genUnit hq hm, Units.val_smul, Units.smul_def, smul_mul_smul_comm,
    smul_mul_smul_comm, h, smul_smul, smul_smul]
  congr 1
  have hc : κ * (m * t * q)⁻¹ * m = l := by
    rw [l_eq hq hl, mul_assoc m, mul_inv m, mul_assoc, mul_right_comm, inv_mul_cancel, one_mul]
  have hc' : ((κ * (m * t * q)⁻¹ : Rˣ) : R) * (κ * (1 - q)) = l := by
    rw [← hm, ← Units.val_mul, hc]
  linear_combination -((κ * (m * t * q)⁻¹ : Rˣ) : R) * hc'

/-- The product of three cup–cap elements of neighbours. -/
theorem e_e_e (hq : q = -κ⁻¹ ^ 2) (hm : (m : R) = κ * (1 - q)) (i j : Fin (n - 1))
    (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    BMWAlgebraB.cupCap m (κ • genUnit q t n i) * BMWAlgebraB.cupCap m (κ • genUnit q t n j) *
        BMWAlgebraB.cupCap m (κ • genUnit q t n i) = BMWAlgebraB.cupCap m (κ • genUnit q t n i) := by
  have h : capMatrix (q : R) (t : R) n i * capMatrix (q : R) (t : R) n j *
      capMatrix (q : R) (t : R) n i = (((q : R) * t * (q - 1)) ^ 2) • capMatrix (q : R) (t : R) n i := by
    obtain h | h := hij
    · exact capMatrix_capMatrix_capMatrix _ _ h.symm
    · exact capMatrix_capMatrix_capMatrix' _ _ h.symm
  have hc : ((κ * (m * t * q)⁻¹ : Rˣ) : R) * (q * t * (1 - q)) = 1 := by
    have h1 : ((κ * (m * t * q)⁻¹ : Rˣ) : R) * (m * t * q) = κ := by
      rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
    refine κ.isUnit.mul_left_cancel ?_
    rw [hm] at h1
    linear_combination h1
  rw [cupCap_smul_genUnit hq hm, cupCap_smul_genUnit hq hm, smul_mul_smul_comm,
    smul_mul_smul_comm, h, smul_smul]
  congr 1
  linear_combination -((κ * (m * t * q)⁻¹ : Rˣ) : R) *
    (((κ * (m * t * q)⁻¹ : Rˣ) : R) * (q * t * (1 - q)) + 1) * hc

/-- The tangle relation between neighbours, with the inverse of a crossing. -/
theorem e_g_inv_e (hq : q = -κ⁻¹ ^ 2) (hm : (m : R) = κ * (1 - q)) (hl : l⁻¹ = -(κ * t * q ^ 2))
    (i j : Fin (n - 1)) (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    BMWAlgebraB.cupCap m (κ • genUnit q t n i) * ((κ • genUnit q t n j)⁻¹).val *
        BMWAlgebraB.cupCap m (κ • genUnit q t n i) =
      ((l⁻¹ : Rˣ) : R) • BMWAlgebraB.cupCap m (κ • genUnit q t n i) := by
  have hs := BMWAlgebraB.skein_cupCap m (κ • genUnit q t n j)
  rw [eq_sub_of_add_eq' hs, mul_sub, sub_mul, e_g_e hq hm hl i j hij, mul_smul_comm, smul_mul_assoc,
    mul_add, mul_one, add_mul, e_e_e hq hm i j hij,
    BMWAlgebraB.cupCap_mul_cupCap l m (fun i => κ • genUnit q t n i) (g_mul_e hq hm hl) i,
    BMWAlgebraB.delta]
  have hmm : (m : R) * (m⁻¹ : Rˣ) = 1 := m.mul_inv
  rw [← one_smul R (BMWAlgebraB.cupCap m (κ • genUnit q t n i)), smul_smul, ← add_smul, smul_smul,
    smul_smul, ← sub_smul, smul_smul]
  congr 1
  linear_combination ((l : R) + (l⁻¹ : Rˣ)) * hmm

end Published2.BMW.Krammer
