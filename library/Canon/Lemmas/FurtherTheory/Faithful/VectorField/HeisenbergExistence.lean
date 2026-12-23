/-
Existence of Heisenberg representations of a closed surface group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergPoint
import Canon.Lemmas.QuantumRep.SUnCentraliser

/-!
# Existence of Heisenberg representations

The commutator of the clock matrix and the shift matrix is the central value of the relator, so the
two matrices on one handle, with trivial values on the others, are a representation.

## Main results

* `FurtherTheory.Faithful.exists_isHeisenberg`: when all classes are irreducible, every handle has a
  Heisenberg representation.
-/

open Complex FlatConnection Matrix QuantumRep.SUn Set LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} [NeZero n]

/-- Two special unitary matrices whose commutator is the central value `d` and that are the clock
matrix and the shift matrix up to constants. -/
theorem exists_clock_shift (d : ZMod n) : ∃ a b : specialUnitaryGroup (Fin n) ℂ,
    (∃ c : ℂ, a.1 = c • diagonal fun j => (ZMod.toCircle (d * ZMod.finEquiv n j) : ℂ)) ∧
    (∃ c : ℂ, b.1 =
      c • Matrix.of fun i j => if ZMod.finEquiv n i = ZMod.finEquiv n j + 1 then 1 else 0) ∧
    ⁅a, b⁆ = (specialUnitaryCentre n d).1 := by
  set A : Matrix (Fin n) (Fin n) ℂ :=
    diagonal fun j => (ZMod.toCircle (d * ZMod.finEquiv n j) : ℂ) with hA
  set B : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => if ZMod.finEquiv n i = ZMod.finEquiv n j + 1 then 1 else 0 with hB
  have hAu : A ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hA, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    rw [Pi.star_apply, Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      mul_inv_cancel, Circle.coe_one]
  have hBu : B ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single ((ZMod.finEquiv n).symm (ZMod.finEquiv n i - 1))]
    · simp [hB, Matrix.one_apply, eq_comm]
    · intro b _ hb
      rw [hB, of_apply, if_neg fun h => hb ?_, zero_mul]
      rw [h, add_sub_cancel_right, RingEquiv.symm_apply_apply]
    · simp
  have hAB : A * B = (ZMod.toCircle d : ℂ) • (B * A) := by
    ext i j
    rw [hA, hB, diagonal_mul, Matrix.smul_apply, mul_diagonal, of_apply]
    by_cases h : ZMod.finEquiv n i = ZMod.finEquiv n j + 1
    · rw [if_pos h, h, mul_one, one_mul, smul_eq_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
      ring_nf
    · rw [if_neg h, mul_zero, zero_mul, smul_zero]
  obtain ⟨r, -, hr⟩ := exists_smul_mem_specialUnitaryGroup (NeZero.pos n) hAu
  obtain ⟨s, -, hs⟩ := exists_smul_mem_specialUnitaryGroup (NeZero.pos n) hBu
  refine ⟨⟨_, hr⟩, ⟨_, hs⟩, ⟨r, rfl⟩, ⟨s, rfl⟩, ?_⟩
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  refine Subtype.ext ?_
  have hz : ((specialUnitaryCentre n d).1 : Matrix (Fin n) (Fin n) ℂ) =
      (ZMod.toCircle d : ℂ) • 1 := by
    rw [ZMod.toCircle_apply]
    change Complex.exp ((2 * Real.pi * d.val / n : ℝ) * I) • _ = _
    congr 2
    push_cast
    ring
  simp only [Submonoid.coe_mul, hz]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, hAB, smul_smul, mul_left_comm]

/-- When all classes are irreducible, every handle has a Heisenberg representation. -/
theorem exists_isHeisenberg (hirr : irreducibleModuli g n d = univ) (k : Fin g) :
    ∃ ρ : IrreducibleRep g n d, IsHeisenberg k ρ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_clock_shift d
  obtain ⟨ρ, hρ⟩ := exists_tuple_eq_of_univ hirr
    (a := fun x => if x = (k, 0) then a else if x = (k, 1) then b else 1) (by
      rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn,
        List.ofFn_eq_map, List.prod_map_eq_pow_single k _ fun i hi _ => ?_,
        List.count_eq_one_of_mem (List.nodup_finRange g) (List.mem_finRange k), pow_one, ← hab]
      · simp
      · simp [hi])
  have h1 : ∀ x, ρ.holonomy (FreeGroup.of x) = (tuple ρ x).1 := fun x => by
    rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of, tuple]
  refine ⟨ρ, ?_, ?_, fun x h0 h2 => ⟨1, ?_⟩⟩
  · simpa [h1, hρ] using ha
  · simpa [h1, hρ] using hb
  · simp [h1, hρ, h0, h2]

end FurtherTheory.Faithful
