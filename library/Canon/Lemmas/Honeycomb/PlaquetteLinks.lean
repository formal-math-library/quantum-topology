import Canon.Honeycomb.Model
import Canon.Lemmas.Quantum.PauliProduct

/-!
# The plaquette operators of the honeycomb model as products of link operators

The link operator of an `x`-, `y`- or `z`-link of the honeycomb lattice is the product of the
Pauli operators of that kind at its two ends; the Hamiltonian is a sum of link operators. The
plaquette operator `W_p` is the product of the six link operators around the hexagon `p`, in
order, which is the second half of formula (6) of Kitaev's paper, and it commutes with the
Hamiltonian: the `W_p` are integrals of motion.

## Main results

* `Honeycomb.plaquetteOp_eq_mul_links`: `W_p = K₁₂ K₂₃ K₃₄ K₄₅ K₅₆ K₆₁`
* `Honeycomb.commute_plaquetteOp_hamiltonian`: `W_p` commutes with the Hamiltonian
-/

namespace Honeycomb

open Quantum

section Qubits

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `σᶻσˣ = i σʸ` on one qubit. -/
theorem pauliZ_mul_pauliX_eq (e : ι) : pauliZ e * pauliX e = Complex.I • pauliY e := by
  rw [pauliZ_eq_pauliString, pauliX_eq_pauliString, pauliY_eq_pauliString, pauliString_mul,
    smul_smul]
  simp [bitSign]

/-- `σˣσʸ = i σᶻ` on one qubit. -/
theorem pauliX_mul_pauliY_eq (e : ι) : pauliX e * pauliY e = Complex.I • pauliZ e := by
  rw [pauliZ_eq_pauliString, pauliX_eq_pauliString, pauliY_eq_pauliString, mul_smul_comm,
    pauliString_mul, ZModModule.add_self]
  simp

/-- `σʸσᶻ = i σˣ` on one qubit. -/
theorem pauliY_mul_pauliZ_eq (e : ι) : pauliY e * pauliZ e = Complex.I • pauliX e := by
  rw [pauliZ_eq_pauliString, pauliX_eq_pauliString, pauliY_eq_pauliString, smul_mul_assoc,
    pauliString_mul, ZModModule.add_self]
  simp

/-- `σᶻσʸ = -i σˣ` on one qubit. -/
theorem pauliZ_mul_pauliY_eq (e : ι) : pauliZ e * pauliY e = (-Complex.I) • pauliX e := by
  rw [pauliZ_eq_pauliString, pauliX_eq_pauliString, pauliY_eq_pauliString, mul_smul_comm,
    pauliString_mul, ZModModule.add_self, smul_smul]
  simp [bitSign]

/-- The algebra of six link operators around a hexagon: the two operators at each of the vertices
`2`, …, `6` are multiplied, and the last operator, at the vertex `1`, is moved to the first. -/
theorem mul_around_hexagon {R : Type*} [Ring R] [Algebra ℂ R]
    {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ x₄ y₄ z₄ x₅ y₅ z₅ x₆ y₆ z₆ : R}
    (h₁ : z₁ * y₁ = (-Complex.I) • x₁) (h₂ : z₂ * x₂ = Complex.I • y₂)
    (h₃ : x₃ * y₃ = Complex.I • z₃) (h₄ : y₄ * z₄ = Complex.I • x₄)
    (h₅ : z₅ * x₅ = Complex.I • y₅) (h₆ : x₆ * y₆ = Complex.I • z₆)
    (c₃ : y₄ * y₃ = y₃ * y₄) (c₄ : z₅ * z₄ = z₄ * z₅) (c₅ : x₆ * x₅ = x₅ * x₆)
    (d₂ : Commute y₂ y₁) (d₃ : Commute z₃ y₁) (d₄ : Commute x₄ y₁) (d₅ : Commute y₅ y₁)
    (d₆ : Commute z₆ y₁) :
    z₁ * z₂ * (x₂ * x₃) * (y₄ * y₃) * (z₅ * z₄) * (x₆ * x₅) * (y₆ * y₁) =
      x₁ * y₂ * z₃ * x₄ * y₅ * z₆ := by
  rw [c₃, c₄, c₅]
  calc z₁ * z₂ * (x₂ * x₃) * (y₃ * y₄) * (z₄ * z₅) * (x₅ * x₆) * (y₆ * y₁)
      = z₁ * ((z₂ * x₂) * (x₃ * y₃) * (y₄ * z₄) * (z₅ * x₅) * (x₆ * y₆) * y₁) := by
        simp only [mul_assoc]
    _ = Complex.I ^ 5 • (z₁ * (y₂ * z₃ * x₄ * y₅ * z₆ * y₁)) := by
        rw [h₂, h₃, h₄, h₅, h₆]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1
        ring
    _ = Complex.I ^ 5 • ((-Complex.I) • x₁ * (y₂ * z₃ * x₄ * y₅ * z₆)) := by
        rw [((((d₂.mul_left d₃).mul_left d₄).mul_left d₅).mul_left d₆).eq, ← mul_assoc, h₁]
    _ = x₁ * y₂ * z₃ * x₄ * y₅ * z₆ := by
        rw [smul_mul_assoc, smul_smul, show Complex.I ^ 5 * -Complex.I = 1 by
          linear_combination (-(Complex.I ^ 4) + Complex.I ^ 2 - 1) * Complex.I_sq, one_smul]
        simp only [mul_assoc]

/-- The six link operators around a hexagon with the vertices `v 0`, …, `v 5`, the first of which
is none of the others. -/
theorem links_around_hexagon {v : Fin 6 → ι} (h : ∀ i, i ≠ 0 → v 0 ≠ v i) :
    pauliZ (v 0) * pauliZ (v 1) * (pauliX (v 1) * pauliX (v 2)) *
        (pauliY (v 3) * pauliY (v 2)) * (pauliZ (v 4) * pauliZ (v 3)) *
        (pauliX (v 5) * pauliX (v 4)) * (pauliY (v 5) * pauliY (v 0)) =
      pauliX (v 0) * pauliY (v 1) * pauliZ (v 2) * pauliX (v 3) * pauliY (v 4) * pauliZ (v 5) :=
  mul_around_hexagon (pauliZ_mul_pauliY_eq _) (pauliZ_mul_pauliX_eq _)
    (pauliX_mul_pauliY_eq _) (pauliY_mul_pauliZ_eq _) (pauliZ_mul_pauliX_eq _)
    (pauliX_mul_pauliY_eq _) (pauliY_mul_pauliY_comm _ _) (pauliZ_mul_pauliZ_comm _ _)
    (pauliX_mul_pauliX_comm _ _) (pauliY_mul_pauliY_comm _ _)
    (pauliY_mul_pauliZ_comm_of_ne (h 2 (by decide))).symm
    (pauliX_mul_pauliY_comm_of_ne (h 3 (by decide)).symm) (pauliY_mul_pauliY_comm _ _)
    (pauliY_mul_pauliZ_comm_of_ne (h 5 (by decide))).symm

/-- If an operator commutes up to signs with two operators, it commutes with their product up to
the product of the signs. -/
theorem mul_mul_of_bitSign
    {A B C : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)} {s t : ZMod 2}
    (hB : A * B = bitSign s • (B * A)) (hC : A * C = bitSign t • (C * A)) :
    A * (B * C) = bitSign (s + t) • (B * C * A) := by
  rw [← mul_assoc, hB, smul_mul_assoc, mul_assoc, hC, mul_smul_comm, smul_smul, ← bitSign_add,
    mul_assoc]

/-- An operator that commutes with `B` commutes with its real multiples. -/
theorem commute_real_smul
    {A B : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : Commute A B) (r : ℝ) : Commute A (r • B) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hx : A (B x) = B (A x) := DFunLike.congr_fun h.eq x
  change A (r • B x) = r • B (A x)
  rw [← hx]
  exact A.map_smul_of_tower r _

end Qubits

variable (L : ℕ) [NeZero L]

/-- **The plaquette operator is the product of the link operators around the hexagon**,
`W_p = K₁₂ K₂₃ K₃₄ K₄₅ K₅₆ K₆₁`, formula (6) of Kitaev's paper: from the lower end of the left
`z`-link `p` clockwise around the hexagon, each link operator as it stands in the Hamiltonian. -/
theorem plaquetteOp_eq_mul_links (hL : 2 ≤ L) (p : ZMod L × ZMod (2 * L)) :
    plaquetteOp L p =
      pauliZ (p, (0 : Fin 2)) * pauliZ (p, (1 : Fin 2)) *
        (pauliX (p, (1 : Fin 2)) * pauliX (p + (1, 1), (0 : Fin 2))) *
        (pauliY (p + (1, 0), (1 : Fin 2)) * pauliY (p + (1, 0) + (0, 1), (0 : Fin 2))) *
        (pauliZ (p + (1, 0), (0 : Fin 2)) * pauliZ (p + (1, 0), (1 : Fin 2))) *
        (pauliX (p - (0, 1), (1 : Fin 2)) * pauliX (p - (0, 1) + (1, 1), (0 : Fin 2))) *
        (pauliY (p - (0, 1), (1 : Fin 2)) * pauliY (p - (0, 1) + (0, 1), (0 : Fin 2))) := by
  have : Fact (1 < L) := ⟨hL⟩
  have h3 : p + (1, 0) + (0, 1) = p + (1, 1) := by ext <;> simp
  have h5 : p - (0, 1) + (1, 1) = p + (1, 0) := by ext <;> simp
  rw [h3, h5, sub_add_cancel]
  refine (links_around_hexagon (v := ![(p, 0), (p, 1), (p + (1, 1), 0), (p + (1, 0), 1),
    (p + (1, 0), 0), (p - (0, 1), 1)]) fun i hi => ?_).symm
  fin_cases i <;> simp_all [Prod.ext_iff]

/-- The plaquette operator commutes with every Pauli string whose flips `e` and signs `z` fulfil
one equation at the six vertices of the hexagon. -/
theorem commute_plaquetteOp_pauliString (p : ZMod L × ZMod (2 * L))
    {e z : (ZMod L × ZMod (2 * L)) × Fin 2 → ZMod 2}
    (h : z (p, 0) + (e (p, 1) + z (p, 1)) + e (p + (1, 1), 0) + z (p + (1, 0), 1) +
      (e (p + (1, 0), 0) + z (p + (1, 0), 0)) + e (p - (0, 1), 1) = 0) :
    Commute (plaquetteOp L p) (pauliString e z) := by
  refine Commute.symm ?_
  have := mul_mul_of_bitSign (mul_mul_of_bitSign (mul_mul_of_bitSign (mul_mul_of_bitSign
    (mul_mul_of_bitSign (pauliString_mul_pauliX e z (p, (0 : Fin 2)))
      (pauliString_mul_pauliY e z (p, (1 : Fin 2))))
      (pauliString_mul_pauliZ e z (p + (1, 1), (0 : Fin 2))))
      (pauliString_mul_pauliX e z (p + (1, 0), (1 : Fin 2))))
      (pauliString_mul_pauliY e z (p + (1, 0), (0 : Fin 2))))
      (pauliString_mul_pauliZ e z (p - (0, 1), (1 : Fin 2)))
  rwa [h, bitSign_zero, one_smul] at this

/-- The plaquette operator commutes with the link operator of every `x`-link. -/
theorem commute_plaquetteOp_xLink (p j : ZMod L × ZMod (2 * L)) :
    Commute (plaquetteOp L p) (pauliX (j, (1 : Fin 2)) * pauliX (j + (1, 1), (0 : Fin 2))) := by
  rw [pauliX_eq_pauliString, pauliX_eq_pauliString, pauliString_mul]
  refine Commute.smul_right (commute_plaquetteOp_pauliString L p ?_) _
  have h : p + (1, 0) = j + (1, 1) ↔ p - (0, 1) = j := by
    rw [← sub_eq_iff_eq_add, show p + (1, 0) - (1, 1) = p - (0, 1) by ext <;> simp]
  simp only [Pi.add_apply, Pi.single_apply, Pi.zero_apply, Prod.mk.injEq, add_left_inj, h,
    and_true, and_false, zero_ne_one, one_ne_zero, if_false, add_zero, zero_add]
  generalize (if p = j then (1 : ZMod 2) else 0) = a
  generalize (if p - (0, 1) = j then (1 : ZMod 2) else 0) = b
  revert a b
  decide

/-- The plaquette operator commutes with the link operator of every `y`-link. -/
theorem commute_plaquetteOp_yLink (p j : ZMod L × ZMod (2 * L)) :
    Commute (plaquetteOp L p) (pauliY (j, (1 : Fin 2)) * pauliY (j + (0, 1), (0 : Fin 2))) := by
  rw [pauliY_eq_pauliString, pauliY_eq_pauliString, smul_mul_smul_comm, pauliString_mul, smul_smul]
  refine Commute.smul_right (commute_plaquetteOp_pauliString L p ?_) _
  have h : p = j + (0, 1) ↔ p - (0, 1) = j := sub_eq_iff_eq_add.symm
  have h' : p + (1, 1) = j + (0, 1) ↔ p + (1, 0) = j := by
    rw [← sub_eq_iff_eq_add, show p + (1, 1) - (0, 1) = p + (1, 0) by ext <;> simp]
  simp only [Pi.add_apply, Pi.single_apply, Prod.mk.injEq, h, h',
    and_true, and_false, zero_ne_one, one_ne_zero, if_false, add_zero, zero_add]
  generalize (if p = j then (1 : ZMod 2) else 0) = a
  generalize (if p - (0, 1) = j then (1 : ZMod 2) else 0) = b
  generalize (if p + (1, 0) = j then (1 : ZMod 2) else 0) = c
  generalize (if p + (1, 0) = j + (0, 1) then (1 : ZMod 2) else 0) = d
  revert a b c d
  decide

/-- The plaquette operator commutes with the link operator of every `z`-link. -/
theorem commute_plaquetteOp_zLink (p j : ZMod L × ZMod (2 * L)) :
    Commute (plaquetteOp L p) (pauliZ (j, (0 : Fin 2)) * pauliZ (j, (1 : Fin 2))) := by
  rw [pauliZ_eq_pauliString, pauliZ_eq_pauliString, pauliString_mul]
  refine Commute.smul_right (commute_plaquetteOp_pauliString L p ?_) _
  simp only [Pi.add_apply, Pi.single_apply, Pi.zero_apply, Prod.mk.injEq,
    and_true, and_false, zero_ne_one, one_ne_zero, if_false, add_zero, zero_add]
  generalize (if p = j then (1 : ZMod 2) else 0) = a
  generalize (if p + (1, 0) = j then (1 : ZMod 2) else 0) = b
  revert a b
  decide

/-- **The plaquette operators are integrals of motion**: `W_p` commutes with the Hamiltonian of
the honeycomb model, for all coupling constants and on every torus. -/
theorem commute_plaquetteOp_hamiltonian (p : ZMod L × ZMod (2 * L)) (Jx Jy Jz : ℝ) :
    Commute (plaquetteOp L p) (hamiltonian L Jx Jy Jz) := by
  have hx := commute_real_smul (Commute.sum_right Finset.univ _ _ fun j _ =>
    commute_plaquetteOp_xLink L p j) Jx
  have hy := commute_real_smul (Commute.sum_right Finset.univ _ _ fun j _ =>
    commute_plaquetteOp_yLink L p j) Jy
  have hz := commute_real_smul (Commute.sum_right Finset.univ _ _ fun j _ =>
    commute_plaquetteOp_zLink L p j) Jz
  exact (hx.neg_right.sub_right hy).sub_right hz

end Honeycomb
