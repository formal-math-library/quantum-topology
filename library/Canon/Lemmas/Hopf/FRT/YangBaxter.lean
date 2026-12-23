/-
The quantum Yang–Baxter equation for a matrix indexed by pairs.
-/
import Canon.Lemmas.Hopf.FRT.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The quantum Yang–Baxter equation in coordinates

`IsQYBE R` is the equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` entry by entry. If `R` has the inverse `S`
then the matrix `(a, b), (c, d) ↦ S (b, a), (d, c)` is a solution too.
-/

open Matrix
open scoped Kronecker

universe u

namespace Bialgebra.FRT

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The quantum Yang–Baxter equation, entry by entry. -/
def IsQYBE (R : Matrix (ι × ι) (ι × ι) k) : Prop :=
  ∀ i j c m n e : ι,
    ∑ a, ∑ b, ∑ d, R (i, j) (a, b) * R (a, c) (m, d) * R (b, d) (n, e) =
      ∑ a, ∑ b, ∑ d, R (j, c) (b, d) * R (i, d) (a, e) * R (a, b) (m, n)

/-- The matrix acting as `R` on two of three factors, as an algebra homomorphism; the bijection
tells which. -/
private noncomputable def leg (e : (ι × ι) × ι ≃ ι × ι × ι)
    (R : Matrix (ι × ι) (ι × ι) k) : Matrix (ι × ι × ι) (ι × ι × ι) k :=
  reindexAlgEquiv k k e (R ⊗ₖ (1 : Matrix ι ι k))

/-- Placing on two legs is multiplicative. -/
private theorem leg_mul (e : (ι × ι) × ι ≃ ι × ι × ι) (R S : Matrix (ι × ι) (ι × ι) k) :
    leg e (R * S) = leg e R * leg e S := by
  simp [leg, ← mul_kronecker_mul]

/-- Placing one on two legs gives one. -/
private theorem leg_one (e : (ι × ι) × ι ≃ ι × ι × ι) :
    leg e (1 : Matrix (ι × ι) (ι × ι) k) = 1 := by
  simp [leg]

variable (ι) in
private def e12 : (ι × ι) × ι ≃ ι × ι × ι := Equiv.prodAssoc ι ι ι

variable (ι) in
private def e13 : (ι × ι) × ι ≃ ι × ι × ι where
  toFun p := (p.1.1, p.2, p.1.2)
  invFun p := ((p.1, p.2.2), p.2.1)

variable (ι) in
private def e23 : (ι × ι) × ι ≃ ι × ι × ι where
  toFun p := (p.2, p.1.1, p.1.2)
  invFun p := ((p.2.1, p.2.2), p.1)

/-- The equation as an equality of matrix products. -/
private theorem isQYBE_iff (R : Matrix (ι × ι) (ι × ι) k) :
    IsQYBE R ↔ leg (e12 ι) R * leg (e13 ι) R * leg (e23 ι) R =
      leg (e23 ι) R * leg (e13 ι) R * leg (e12 ι) R := by
  have l : ∀ i j c m n e, (leg (e12 ι) R * leg (e13 ι) R * leg (e23 ι) R) (i, j, c) (m, n, e) =
      ∑ a, ∑ b, ∑ d, R (i, j) (a, b) * R (a, c) (m, d) * R (b, d) (n, e) := by
    intro i j c m n e
    simp [leg, e12, e13, e23, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have r : ∀ i j c m n e, (leg (e23 ι) R * leg (e13 ι) R * leg (e12 ι) R) (i, j, c) (m, n, e) =
      ∑ a, ∑ b, ∑ d, R (j, c) (b, d) * R (i, d) (a, e) * R (a, b) (m, n) := by
    intro i j c m n e
    simp [leg, e12, e13, e23, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Finset.sum_mul]
  constructor
  · intro h
    ext ⟨i, j, c⟩ ⟨m, n, e⟩
    rw [l, r]
    exact h i j c m n e
  · intro h i j c m n e
    rw [← l, ← r, h]

/-- The inverse with both pairs of indices exchanged is again a solution. -/
theorem IsQYBE.swap_inverse {R S : Matrix (ι × ι) (ι × ι) k} (h : IsQYBE R) (hRS : R * S = 1)
    (hSR : S * R = 1) :
    IsQYBE (Matrix.reindex (Equiv.prodComm ι ι) (Equiv.prodComm ι ι) S) := by
  rw [isQYBE_iff] at h ⊢
  let R' : ∀ _ : (ι × ι) × ι ≃ ι × ι × ι, (Matrix (ι × ι × ι) (ι × ι × ι) k)ˣ := fun e =>
    ⟨leg e R, leg e S, by rw [← leg_mul, hRS, leg_one], by rw [← leg_mul, hSR, leg_one]⟩
  have hu : R' (e12 ι) * R' (e13 ι) * R' (e23 ι) = R' (e23 ι) * R' (e13 ι) * R' (e12 ι) :=
    Units.ext h
  have hi := congrArg (fun u : (Matrix (ι × ι × ι) (ι × ι × ι) k)ˣ => Units.val u⁻¹)
    hu
  simp only [_root_.mul_inv_rev, Units.val_mul] at hi
  simp only [R', Units.inv_mk] at hi
  let σ : ι × ι × ι ≃ ι × ι × ι :=
    { toFun := fun p => (p.2.2, p.2.1, p.1), invFun := fun p => (p.2.2, p.2.1, p.1) }
  have hs := congrArg (reindexAlgEquiv k k σ) hi
  simp only [map_mul, ← mul_assoc] at hs
  have t : ∀ e e' : (ι × ι) × ι ≃ ι × ι × ι, (∀ a b c, σ (e ((a, b), c)) = e' ((b, a), c)) →
      reindexAlgEquiv k k σ (leg e S) =
        leg e' (Matrix.reindex (Equiv.prodComm ι ι) (Equiv.prodComm ι ι) S) := by
    intro e e' he
    ext p q
    obtain ⟨⟨⟨a, b⟩, c⟩, rfl⟩ := e'.surjective p
    obtain ⟨⟨⟨a', b'⟩, c'⟩, rfl⟩ := e'.surjective q
    have i₁ : e.symm (σ.symm (e' ((a, b), c))) = ((b, a), c) := by
      rw [← he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have i₂ : e.symm (σ.symm (e' ((a', b'), c'))) = ((b', a'), c') := by
      rw [← he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp [leg, i₁, i₂]
  rw [t (e23 ι) (e12 ι) (fun _ _ _ => rfl), t (e13 ι) (e13 ι) (fun _ _ _ => rfl),
    t (e12 ι) (e23 ι) (fun _ _ _ => rfl)] at hs
  exact hs

end Bialgebra.FRT
