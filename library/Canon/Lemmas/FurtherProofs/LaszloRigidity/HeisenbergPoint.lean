/-
A Heisenberg representation on two handles.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergExistence
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Reducible

/-!
# A point with many symmetries

For every central value of the relator a surface group of genus at least two has a representation
with the shift matrix as value at one generator, the clock matrix at a generator of another handle,
and powers of the clock matrix elsewhere.  It rotates the coordinate lines, and it is conjugate to
one of its twists by the shift matrix.

## Main results

* `LaszloRigidity.lift_apply_eq_zero`: the pattern of the values at all words.
* `LaszloRigidity.exists_conjugate_twistRep_eq`: the representation.
-/

open Complex FlatConnection Function Matrix QuantumRep.SUn Set
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups commutatorElement

noncomputable section

namespace LaszloRigidity

variable {g n : ℕ}

/-- The values at all words permute the coordinate lines when those at the generators do. -/
theorem lift_apply_eq_zero {σ : RelatorGroup g →* Equiv.Perm (Fin n)} {a : Tuple g n}
    (ha : ∀ y i j, i ≠ σ (PresentedGroup.of y) j → (a y).1 i j = 0)
    (w : FreeGroup (Fin g × Fin 2)) (i j : Fin n) (hij : i ≠ σ (PresentedGroup.mk _ w) j) :
    (FreeGroup.lift a w).1 i j = 0 := by
  induction w using FreeGroup.induction_on generalizing i j with
  | C1 =>
    rw [map_one, map_one, Equiv.Perm.one_apply] at hij
    rw [map_one, OneMemClass.coe_one, one_apply_ne hij]
  | of y =>
    rw [FreeGroup.lift_apply_of]
    exact ha y i j hij
  | inv_of y _ =>
    rw [map_inv, FreeGroup.lift_apply_of]
    refine (congrArg star (ha y j i fun h => hij ?_)).trans (star_zero ℂ)
    rw [map_inv, map_inv, h]
    exact (Equiv.symm_apply_apply _ _).symm
  | mul v w hv hw =>
    rw [map_mul, Submonoid.coe_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m = σ (PresentedGroup.mk _ w) j
    · rw [hv i m fun h => hij (by rw [h, hm, map_mul, map_mul, Equiv.Perm.mul_apply]), zero_mul]
    · rw [hw m j hm, mul_zero]

variable [NeZero n]

/-- The first central value is the commutator of `A` and `B`, so the others are those of the powers
of `A`. -/
theorem commutator_pow_eq {A B : specialUnitaryGroup (Fin n) ℂ}
    (h : ⁅A, B⁆ = (specialUnitaryCentre n 1).1) (m : ℕ) :
    ⁅A ^ m, B⁆ = (specialUnitaryCentre n m).1 := by
  induction m with
  | zero =>
    have hc1 : (specialUnitaryCentre n 0).1 = 1 := Subtype.ext (by
      show exp _ • 1 = (1 : Matrix (Fin n) (Fin n) ℂ)
      simp)
    rw [pow_zero, commutatorElement_one_left, Nat.cast_zero, hc1]
  | succ m ih =>
    rw [pow_succ', commutatorElement_mul_left_eq_conj_mul, ih, h,
      Subgroup.mem_center_iff.1 (specialUnitaryCentre n m).2 A, mul_inv_cancel_right,
      ← Subgroup.coe_mul, ← specialUnitaryCentre_add, Nat.cast_succ]

/-- **A representation with many symmetries** on two handles: it rotates the coordinate lines, it is
conjugate to one of its twists by a matrix `k`, and the diagonal matrices that commute with `k` are
scalars. -/
theorem exists_conjugate_twistRep_eq (d : ZMod n) (hg : 2 ≤ g) (x : Fin g × Fin 2) :
    ∃ (ρ : IrreducibleRep g n d) (k : specialUnitaryGroup (Fin n) ℂ) (χ : Fin g × Fin 2 → ZMod n),
      IsMonomial ρ (rotationHom n x) ∧ conjugate k (twistRep χ ρ) = ρ ∧
        ∀ b : Fin n → ℂ, Commute k.1 (diagonal b) → ∃ μ : ℂ, diagonal b = μ • 1 := by
  obtain ⟨A, B, ⟨c, hA⟩, ⟨c', hB⟩, hAB⟩ := exists_clock_shift (1 : ZMod n)
  obtain ⟨l, hl⟩ : ∃ l : Fin g, l ≠ x.1 := by
    have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
    exact exists_ne x.1
  have hlx : (l, 0) ≠ x := fun h => hl (congrArg Prod.fst h)
  have hc1 : (specialUnitaryCentre n 0).1 = 1 := Subtype.ext (by
    show exp _ • 1 = (1 : Matrix (Fin n) (Fin n) ℂ)
    simp)
  -- the exponents of the clock matrix
  let m : Fin g × Fin 2 → ℕ := fun y =>
    if y.1 = x.1 then (if y.2 = 0 then d else -d).val else if y = (l, 0) then 1 else 0
  set a : Tuple g n := fun y => if y = x then B else A ^ m y
  have hax : a x = B := if_pos rfl
  have ha : ∀ {y}, y ≠ x → a y = A ^ m y := fun h => if_neg h
  have hal : a (l, 0) = A := by
    rw [ha hlx, show m (l, 0) = 1 from (if_neg hl).trans (if_pos rfl), pow_one]
  have hdiag : ∀ k : ℕ, (A ^ k).1 = diagonal fun j => (A ^ k).1 j j := fun k => by
    rw [SubmonoidClass.coe_pow, hA, smul_pow, diagonal_pow]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hij, Matrix.smul_apply, diagonal_apply_ne _ hij, smul_zero]
  have hpat : ∀ y i j, i ≠ rotationHom n x (PresentedGroup.of y) j → (a y).1 i j = 0 := by
    intro y i j hij
    by_cases hy : y = x
    · rw [hy, hax, hB, Matrix.smul_apply, of_apply, if_neg fun h => hij ?_, smul_zero]
      rw [hy]
      exact (ZMod.finEquiv n).injective (by
        rw [h, finEquiv_rotationHom, exponentSum_of, if_pos rfl, toAdd_ofAdd])
    rw [rotationHom_of_ne hy, Equiv.Perm.one_apply] at hij
    rw [ha hy, hdiag, diagonal_apply_ne _ hij]
  have hirr : IsIrreducible a := by
    refine isIrreducible_of_rotation (x := x) (lift_apply_eq_zero hpat) fun i j hij =>
      ⟨FreeGroup.of (l, 0), rotationHom_of_ne hlx, fun h => hij ?_⟩
    have h0 : c ≠ 0 := fun h0 => by
      have h1 := congrFun (congrFun (su_mul_star A) 0) 0
      rw [hA, h0, zero_smul, zero_mul, one_apply_eq] at h1
      exact zero_ne_one h1
    rw [FreeGroup.lift_apply_of, hal, hA, Matrix.smul_apply, Matrix.smul_apply, diagonal_apply_eq,
      diagonal_apply_eq, one_mul, one_mul] at h
    exact (ZMod.finEquiv n).injective (ZMod.injective_toCircle (Circle.ext
      (mul_left_cancel₀ h0 h)))
  obtain ⟨ρ, hρ⟩ := exists_tuple_eq (d := d) hirr (by
    rw [map_surfaceWord_eq_commutator _ x.1 fun i hi => ?_]
    · rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      obtain ⟨i, s⟩ := x
      fin_cases s
      · rw [ha (y := (i, 1)) (by simp), ← _root_.inv_inj, commutatorElement_inv]
        refine (congrArg (fun y => ⁅A ^ m (i, 1), y⁆) hax).trans
          ((commutator_pow_eq hAB _).trans ?_)
        rw [show m (i, 1) = (-d).val from if_pos rfl, ZMod.natCast_zmod_val, eq_inv_iff_mul_eq_one,
          ← Subgroup.coe_mul, ← specialUnitaryCentre_add, neg_add_cancel, hc1]
      · rw [ha (y := (i, 0)) (by simp)]
        refine (congrArg (fun y => ⁅A ^ m (i, 0), y⁆) hax).trans
          ((commutator_pow_eq hAB _).trans ?_)
        rw [show m (i, 0) = d.val from if_pos rfl, ZMod.natCast_zmod_val]
    · rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, ha fun h => hi (congrArg Prod.fst h),
        ha fun h => hi (congrArg Prod.fst h)]
      exact (Commute.refl A).pow_pow _ _)
  refine ⟨ρ, B, fun y => if y = x then 0 else m y, fun w i j hij => ?_,
    irreducibleRep_ext fun y => ?_,
    fun b hb => exists_eq_smul_one (isIrreducible_tuple ρ) fun y => ?_⟩
  · have h1 := lift_apply_eq_zero hpat w i j hij
    rw [← hρ] at h1
    exact h1
  · rw [holonomy_conjugate, ← values_tuple, ← values_tuple, values, values, tuple_twistRep, hρ]
    refine congrArg Subtype.val (?_ : B * ((specialUnitaryCentre n _).1 * a y) * B⁻¹ = a y)
    rw [mul_inv_eq_iff_eq_mul]
    by_cases hy : y = x
    · rw [if_pos hy, hc1, one_mul, hy, hax]
    · rw [if_neg hy, ha hy, ← mul_assoc, Subgroup.mem_center_iff.1 (specialUnitaryCentre n _).2 B,
        ← commutator_pow_eq hAB, commutatorElement_def]
      group
  · rw [hρ]
    by_cases hy : y = x
    · rw [hy, hax]
      exact hb
    · rw [ha hy, hdiag]
      exact (commute_diagonal _ b).eq

end LaszloRigidity

end
