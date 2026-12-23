/-
The vacuum of the standard spinors of a complex vector space.
-/
import Canon.Lemmas.KTheory.Spinors.Planes

/-!
# The vacuum

The standard spinors of `ℂ^P` have a line that is killed by the annihilation operators
`c(z) - i c(i z)` of all vectors.

## Main definitions

* `KTheory.Spinors.unitaryClifford`: Clifford multiplication by vectors of `ℂ^P`.
* `KTheory.Spinors.annihilation`: the annihilation operators.
* `KTheory.Spinors.vacuum`: the vacuum.

## Main results

* `KTheory.Spinors.exists_eq_smul_vacuum`: the annihilation operators kill no other spinors.
-/

noncomputable section

open Matrix

namespace KTheory.Spinors

variable (P : ℕ)

/-- Clifford multiplication by the vectors of `ℂ^P`. -/
def unitaryClifford : (Fin P → ℂ) →ₗ[ℝ] Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + P))) ℂ :=
  complexGammaₗ (0 + P) ∘ₗ planeCoords 0 P ∘ₗ LinearMap.inr ℝ _ _

variable {P}

/-- The annihilation operator of a vector of `ℂ^P`. -/
def annihilation (z : Fin P → ℂ) : Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + P))) ℂ :=
  unitaryClifford P z - Complex.I • unitaryClifford P (Complex.I • z)

theorem annihilation_zero : annihilation (0 : Fin P → ℂ) = 0 := by
  rw [annihilation, smul_zero, map_zero, smul_zero, sub_zero]

theorem annihilation_succ (z : Fin (P + 1) → ℂ) : annihilation z =
    spinorBlock (annihilation fun j => z j.castSucc) ((2 * z (Fin.last P)) • spinorGrading (0 + P))
      0 (annihilation fun j => z j.castSucc) := by
  have h : ∀ z : Fin (P + 1) → ℂ, unitaryClifford (P + 1) z = spinorBlock
      (unitaryClifford P fun j => z j.castSucc) (z (Fin.last P) • spinorGrading (0 + P))
        (starRingEnd ℂ (z (Fin.last P)) • spinorGrading (0 + P))
          (unitaryClifford P fun j => z j.castSucc) := complexGamma_planeCoords_succ 0
  have h' : ∀ a b c d : Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + P))) ℂ,
      -(Complex.I • spinorBlock a b c d) = spinorBlock (-(Complex.I • a)) (-(Complex.I • b))
        (-(Complex.I • c)) (-(Complex.I • d)) := fun a b c d => by
    rw [← neg_spinorBlock]
    exact congrArg (fun x => -x.submatrix (doublingEquiv (0 + P)).symm (doublingEquiv (0 + P)).symm)
      (fromBlocks_smul Complex.I a b c d)
  rw [annihilation, h, h, sub_eq_add_neg, h', spinorBlock_add]
  simp only [← sub_eq_add_neg, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I, smul_smul,
    ← sub_smul, ← mul_assoc, Complex.I_mul_I, mul_neg, neg_neg, one_mul, neg_mul, sub_neg_eq_add,
    sub_self, ← two_mul]
  rfl

/-- The vacuum: the spinor killed by the annihilation operators. -/
def vacuum : ∀ P : ℕ, Fin (2 ^ (0 + P)) → ℂ
  | 0 => 1
  | P + 1 => Sum.elim (vacuum P) 0 ∘ (doublingEquiv (0 + P)).symm

theorem vacuum_ne_zero : ∀ P : ℕ, vacuum P ≠ 0
  | 0 => one_ne_zero
  | P + 1 => fun h => vacuum_ne_zero P (funext fun i => by
      simpa [vacuum] using congrFun h (doublingEquiv (0 + P) (Sum.inl i)))

/-- A block matrix acts blockwise. -/
theorem spinorBlock_mulVec {m : ℕ} (a b c d : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (x y : Fin (2 ^ m) → ℂ) : spinorBlock a b c d *ᵥ (Sum.elim x y ∘ (doublingEquiv m).symm) =
      Sum.elim (a *ᵥ x + b *ᵥ y) (c *ᵥ x + d *ᵥ y) ∘ (doublingEquiv m).symm := by
  rw [spinorBlock, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm,
    Function.comp_id, fromBlocks_mulVec]
  rfl

/-- The vacuum is even. -/
theorem spinorGrading_mulVec_vacuum : ∀ P : ℕ, spinorGrading (0 + P) *ᵥ vacuum P = vacuum P
  | 0 => funext fun i => by simp [spinorGrading, spinorParity, vacuum]
  | P + 1 => by
    refine (congrArg (· *ᵥ vacuum (P + 1)) (spinorGrading_succ (0 + P))).trans ?_
    refine (spinorBlock_mulVec _ _ _ _ _ _).trans ?_
    simp [spinorGrading_mulVec_vacuum P, vacuum]

theorem annihilation_mulVec_vacuum : ∀ {P : ℕ} (z : Fin P → ℂ), annihilation z *ᵥ vacuum P = 0
  | 0, z => by rw [Subsingleton.elim z 0, annihilation_zero, zero_mulVec]
  | P + 1, z => by
    rw [annihilation_succ]
    refine (spinorBlock_mulVec _ _ _ _ _ _).trans ?_
    simp [annihilation_mulVec_vacuum]

/-- **The vacuum is unique** up to a factor. -/
theorem exists_eq_smul_vacuum : ∀ {P : ℕ} {x : Fin (2 ^ (0 + P)) → ℂ},
    (∀ z : Fin P → ℂ, annihilation z *ᵥ x = 0) → ∃ r : ℂ, x = r • vacuum P
  | 0, x, _ => ⟨x 0, funext fun i => by
      have : Subsingleton (Fin (2 ^ (0 + 0))) := inferInstanceAs (Subsingleton (Fin 1))
      simp [vacuum, Subsingleton.elim i 0]⟩
  | P + 1, x, h => by
    obtain ⟨a, b, rfl⟩ : ∃ a b, x = Sum.elim a b ∘ (doublingEquiv (0 + P)).symm :=
      ⟨fun i => x (doublingEquiv _ (Sum.inl i)), fun i => x (doublingEquiv _ (Sum.inr i)),
        funext fun i => by
          obtain ⟨i | i, rfl⟩ := (doublingEquiv (0 + P)).surjective i <;> simp⟩
    have h₁ : ∀ z : Fin (P + 1) → ℂ, (annihilation fun j => z j.castSucc) *ᵥ a +
        ((2 * z (Fin.last P)) • spinorGrading (0 + P)) *ᵥ b = 0 := fun z => funext fun i => by
      have h₂ := h z
      rw [annihilation_succ] at h₂
      have h₃ := congrFun ((spinorBlock_mulVec _ _ _ _ _ _).symm.trans h₂)
        (doublingEquiv (0 + P) (Sum.inl i))
      simpa using h₃
    have hb : b = 0 := by
      have h₂ := congrArg (spinorGrading (0 + P) *ᵥ ·) (h₁ (Fin.snoc 0 1 : Fin (P + 1) → ℂ))
      have h₃ : annihilation (fun _ : Fin P => 0) = 0 := annihilation_zero
      simpa [h₃, smul_mulVec, mulVec_smul, spinorGrading_mul_self] using h₂
    obtain ⟨r, rfl⟩ := exists_eq_smul_vacuum (x := a) fun z => by
      simpa [hb] using h₁ (Fin.snoc z 0 : Fin (P + 1) → ℂ)
    refine ⟨r, funext fun i => ?_⟩
    obtain ⟨i | i, rfl⟩ := (doublingEquiv (0 + P)).surjective i <;> simp [vacuum, hb]

end KTheory.Spinors

end
