import Canon.Lemmas.OblomkovRozansky.PairFactorization
import Canon.OblomkovRozansky.Closure
import Canon.OblomkovRozansky.ReducedSpace

/-!
# Factorizations of the reduced potential of two strands

For `GL₂` minus the reduced potential is the product of the entry `g₂₁`, of
`x̃₀ = (x₁₁ - x₂₂) g₁₁ + x₁₂ g₂₁` and of `y₁₂ / det g`.  All three are semi-invariant, so a way to
write the potential as a product of two functions is an equivariant factorization without
corrections.

## Main definitions

* `FurtherTheory.ReducedPair.identityBraid`: the factorization `[g₂₁, x̃₀ y₁₂ / det g]`.
* `FurtherTheory.ReducedPair.crossing`: the factorization `[x̃₀, g₂₁ y₁₂ / det g]`.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky
open OblomkovRozansky.PairFactorization (pairObj)

namespace FurtherTheory.ReducedPair

/-! ### Three semi-invariant functions -/

/-- The entry `g₂₁`. -/
def lowerEntry (z : (reducedSpace 2).Point) : ℂ :=
  z.g.val 1 0

/-- The function `(x₁₁ - x₂₂) g₁₁ + x₁₂ g₂₁`. -/
def framedEntry (z : (reducedSpace 2).Point) : ℂ :=
  (z.X 0 0 - z.X 1 1) * z.g.val 0 0 + z.X 0 1 * z.g.val 1 0

/-- The entry `y₁₂`, divided by the determinant of `g`. -/
def scaledEntry (z : (reducedSpace 2).Point) : ℂ :=
  z.Y 0 1 * (z.g.val.det)⁻¹

/-- The entry `g₂₁` is a regular function. -/
theorem lowerEntry_mem : lowerEntry ∈ (reducedSpace 2).ring :=
  g_mem_reducedRing 1 0

/-- The function `x̃₀` is regular. -/
theorem framedEntry_mem : framedEntry ∈ (reducedSpace 2).ring :=
  add_mem (mul_mem (sub_mem (X_mem_reducedRing 0 0) (X_mem_reducedRing 1 1))
    (g_mem_reducedRing 0 0)) (mul_mem (X_mem_reducedRing 0 1) (g_mem_reducedRing 1 0))

/-- The function `y₁₂ / det g` is regular. -/
theorem scaledEntry_mem : scaledEntry ∈ (reducedSpace 2).ring :=
  mul_mem (Y_mem_reducedRing 0 1) detInv_mem_reducedRing

/-- Minus the reduced potential of two strands is the product of the three functions. -/
theorem neg_reducedPotential (z : (reducedSpace 2).Point) :
    lowerEntry z * (framedEntry z * scaledEntry z) = -reducedPotential 2 z := by
  have hX : z.X 1 0 = 0 := z.upper (by decide)
  have hY : z.Y 0 0 = 0 ∧ z.Y 1 0 = 0 ∧ z.Y 1 1 = 0 :=
    ⟨z.strictlyUpper _ _ le_rfl, z.strictlyUpper _ _ (by decide), z.strictlyUpper _ _ le_rfl⟩
  simp [reducedPotential, lowerEntry, framedEntry, scaledEntry, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, hX, hY, Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
  ring

/-- A matrix of the Borel subgroup and its inverse. -/
theorem borel_two (b : borelSubgroup 2) :
    (b : GL (Fin 2) ℂ).val = !![(borelEntry 0 b : ℂ), (b : GL (Fin 2) ℂ).val 0 1;
      0, (borelEntry 1 b : ℂ)] ∧
    ((b : GL (Fin 2) ℂ)⁻¹).val = !![(borelEntry 0 b : ℂ)⁻¹,
      -((borelEntry 0 b : ℂ)⁻¹ * (borelEntry 1 b : ℂ)⁻¹ * (b : GL (Fin 2) ℂ).val 0 1);
      0, (borelEntry 1 b : ℂ)⁻¹] := by
  have h : (b : GL (Fin 2) ℂ).val = !![(borelEntry 0 b : ℂ), (b : GL (Fin 2) ℂ).val 0 1;
      0, (borelEntry 1 b : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact b.2 (show (0 : Fin 2) < 1 by decide)
    · rfl
  refine ⟨h, ?_⟩
  rw [Matrix.coe_units_inv, h, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

variable (h : EquivGroup Unit 2 2) (z : (reducedSpace 2).Point)

/-- The weight of `g₂₁`. -/
theorem lowerEntry_smul : lowerEntry (h • z) =
    (borelEntry 1 (h.2.1 0) : ℂ) * (borelEntry 0 (h.2.1 1) : ℂ)⁻¹ * lowerEntry z := by
  show ((h.2.1 0 : GL (Fin 2) ℂ).val * z.g.val * ((h.2.1 1 : GL (Fin 2) ℂ)⁻¹).val) 1 0 = _
  rw [(borel_two (h.2.1 0)).1, (borel_two (h.2.1 1)).2]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, lowerEntry]
  simp
  ring

/-- The weight of `x̃₀`. -/
theorem framedEntry_smul : framedEntry (h • z) = ((h.2.2.1 : ℂ)⁻¹) ^ 2 *
    (borelEntry 0 (h.2.1 0) : ℂ) * (borelEntry 0 (h.2.1 1) : ℂ)⁻¹ * framedEntry z := by
  have hX : z.X 1 0 = 0 := z.upper (by decide)
  have e : (h • z).X = ((h.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) •
      ((h.2.1 0 : GL (Fin 2) ℂ).val * z.X * ((h.2.1 0 : GL (Fin 2) ℂ)⁻¹).val) := rfl
  have e' : (h • z).g.val =
      (h.2.1 0 : GL (Fin 2) ℂ).val * z.g.val * ((h.2.1 1 : GL (Fin 2) ℂ)⁻¹).val := rfl
  rw [framedEntry, e, e', (borel_two (h.2.1 0)).1, (borel_two (h.2.1 0)).2,
    (borel_two (h.2.1 1)).2]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, framedEntry, hX]
  simp
  field_simp
  ring

/-- The weight of `y₁₂ / det g`. -/
theorem scaledEntry_smul : scaledEntry (h • z) = ((h.2.2.1 : ℂ) * (h.2.2.2 : ℂ)) ^ 2 *
    (borelEntry 0 (h.2.1 1) : ℂ) ^ 2 *
      ((borelEntry 0 (h.2.1 0) : ℂ) * (borelEntry 1 (h.2.1 0) : ℂ))⁻¹ * scaledEntry z := by
  show (((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
      ((h.2.1 1 : GL (Fin 2) ℂ).val * z.Y * ((h.2.1 1 : GL (Fin 2) ℂ)⁻¹).val)) 0 1 *
    (((h.2.1 0 : GL (Fin 2) ℂ).val * z.g.val * ((h.2.1 1 : GL (Fin 2) ℂ)⁻¹).val).det)⁻¹ = _
  have hY : z.Y 0 0 = 0 ∧ z.Y 1 0 = 0 ∧ z.Y 1 1 = 0 :=
    ⟨z.strictlyUpper _ _ le_rfl, z.strictlyUpper _ _ (by decide), z.strictlyUpper _ _ le_rfl⟩
  have hu := mul_inv_cancel₀ (Units.ne_zero (borelEntry 1 (h.2.1 1)))
  rw [Matrix.det_mul, Matrix.det_mul, (borel_two (h.2.1 0)).1, (borel_two (h.2.1 1)).1,
    (borel_two (h.2.1 1)).2]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, scaledEntry, hY,
    Matrix.det_fin_two]
  simp
  linear_combination ((h.2.2.1 : ℂ) * (h.2.2.2 : ℂ)) ^ 2 * (borelEntry 0 (h.2.1 1) : ℂ) ^ 2 *
    z.Y 0 1 * (z.g.val 0 0 * z.g.val 1 1 - z.g.val 0 1 * z.g.val 1 0)⁻¹ *
    ((borelEntry 0 (h.2.1 0) : ℂ) * (borelEntry 1 (h.2.1 0) : ℂ))⁻¹ * hu

/-! ### Two factorizations -/

/-- The character `λ^(2 i) μ (b₂)₁₁ (b₁)_kk⁻¹`. -/
def oddWeight (i : ℕ) (k : Fin 2) : EquivGroup Unit 2 2 →* ℂˣ where
  toFun h := h.2.2.1 ^ (2 * i) * h.2.2.2 * (borelEntry 0 (h.2.1 1) * (borelEntry k (h.2.1 0))⁻¹)
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, map_mul, mul_inv, mul_pow]
    ac_rfl

/-- The character is a regular function. -/
theorem oddWeight_mem (i : ℕ) (k : Fin 2) :
    (fun h => (oddWeight i k h : ℂ)) ∈ equivGroupRing unitFunctions 2 2 := by
  have hl : (fun h : EquivGroup Unit 2 2 => (h.2.2.1 : ℂ)) ∈ equivGroupRing unitFunctions 2 2 :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have hm : (fun h : EquivGroup Unit 2 2 => (h.2.2.2 : ℂ)) ∈ equivGroupRing unitFunctions 2 2 :=
    Algebra.subset_adjoin (Or.inr (by simp))
  convert mul_mem (mul_mem (pow_mem hl (2 * i)) hm) (mul_mem
    (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(1, 0, 0), rfl⟩))))
    (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, k), rfl⟩)))) using 1
  funext h
  simp [oddWeight, borelEntry]

/-- The diagonal of a root subgroup is trivial. -/
theorem oddWeight_rootSubgroup (i : ℕ) (k : Fin 2) (r : Root 2 2) (t : ℂ) :
    oddWeight i k (rootSubgroup r t) = 1 := by
  have hd : ∀ j c, borelEntry j ((rootSubgroup (G := Unit) r t).2.1 c) = 1 := fun j c => by
    refine Units.ext ?_
    have hne : ¬(r.row = j ∧ r.col = j) := fun e => r.row_lt_col.ne (e.1.trans e.2.symm)
    by_cases hc : c = r.copy
    · subst hc
      simp [borelEntry, rootSubgroup, transvection, hne]
    · simp [borelEntry, rootSubgroup, Function.update_of_ne hc]
  simp only [oddWeight, MonoidHom.coe_mk, OneHom.coe_mk, hd]
  simp [rootSubgroup]

/-- The factorization `[g₂₁, x̃₀ y₁₂ / det g]` of the identity braid on two strands. -/
def identityBraid : MixedFactorization (reducedSpace 2) fun z => -reducedPotential 2 z :=
  EquivariantFactorization.ofPotentialEqObj neg_reducedPotential <|
    pairObj (reducedSpace 2) lowerEntry_mem (mul_mem framedEntry_mem scaledEntry_mem)
      (oddWeight 0 1) (oddWeight_mem 0 1) (oddWeight_rootSubgroup 0 1)
      (fun h z => by
        rw [lowerEntry_smul]
        simp [oddWeight]
        field_simp)
      (fun h z => by
        rw [framedEntry_smul, scaledEntry_smul]
        simp [oddWeight]
        field_simp)

/-- The factorization `[x̃₀, g₂₁ y₁₂ / det g]` of the crossing of two strands. -/
def crossing : MixedFactorization (reducedSpace 2) fun z => -reducedPotential 2 z :=
  EquivariantFactorization.ofPotentialEqObj
    (fun z => (mul_left_comm _ _ _).trans (neg_reducedPotential z)) <|
    pairObj (reducedSpace 2) framedEntry_mem (mul_mem lowerEntry_mem scaledEntry_mem)
      (oddWeight 1 0) (oddWeight_mem 1 0) (oddWeight_rootSubgroup 1 0)
      (fun h z => by
        rw [framedEntry_smul]
        simp [oddWeight]
        field_simp)
      (fun h z => by
        rw [lowerEntry_smul, scaledEntry_smul]
        simp [oddWeight]
        field_simp)

/-- The differential of the identity braid. -/
theorem identityBraid_diff (w : ℂ × ℂ) :
    identityBraid.diff ∅ z w = (lowerEntry z * w.2, framedEntry z * scaledEntry z * w.1) :=
  rfl

/-- The differential of the crossing. -/
theorem crossing_diff (w : ℂ × ℂ) :
    crossing.diff ∅ z w = (framedEntry z * w.2, lowerEntry z * scaledEntry z * w.1) :=
  rfl

end FurtherTheory.ReducedPair
