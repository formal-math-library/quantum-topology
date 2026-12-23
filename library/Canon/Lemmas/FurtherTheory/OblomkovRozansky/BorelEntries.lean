import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FreeInvariants

/-!
# The entries of the elements of the Borel subgroup

The Borel subgroup acts on itself by right translations.  An elementary matrix of its radical adds a
multiple of one column to another.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ}

/-- The functions on a space, as a factorization of zero. -/
abbrev functionFactorization (S : BorelSpace Unit unitFunctions n 1) :
    MixedFactorization S fun _ => 0 :=
  zeroFactorization S (ρ := (1 : Representation ℂ (EquivGroup Unit n 1) ℂ)) isRationalRep_trivial

/-- An entry of the elements of the Borel subgroup, as a function on it. -/
def entryFunction (i j : Fin n) : (rightTranslations n).Point → ℂ := fun b : borelSubgroup n =>
  (b : GL (Fin n) ℂ).val i j

theorem entryFunction_mem_ring (i j : Fin n) : entryFunction i j ∈ (rightTranslations n).ring :=
  entry_mem_borelRing i j

/-- An elementary matrix of the radical adds a multiple of one column to another. -/
theorem entryFunction_smul (i j : Fin n) (r : Root n 1) (t : ℂ)
    (b : (rightTranslations n).Point) : entryFunction i j (rootSubgroup (G := Unit) r t • b) =
      entryFunction i j b - t * if j = r.col then entryFunction i r.row b else 0 := by
  have h : ((rootSubgroup (G := Unit) r t).2.1 0)⁻¹ =
      borelTransvection r.row r.col r.row_lt_col (-t) := by
    refine (congrArg (fun g : EquivGroup Unit n 1 => g.2.1 0) (rootSubgroup_inv r t)).trans ?_
    rw [Subsingleton.elim (0 : Fin 1) r.copy]
    simp [rootSubgroup]
  let c : borelSubgroup n := b
  show ((c * ((rootSubgroup (G := Unit) r t).2.1 0)⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val i j = _
  rw [h]
  show (c.1.val * (borelTransvection r.row r.col r.row_lt_col (-t) : GL (Fin n) ℂ).val) i j = _
  rw [coe_borelTransvection]
  by_cases hj : j = r.col
  · subst hj
    simp [mul_transvection_apply_same, entryFunction, sub_eq_add_neg, c]
  · simp [mul_transvection_apply_of_ne, hj, entryFunction, c]

/-- The derivative of an entry along a root. -/
theorem lie_entryFunction (i j : Fin n) (r : Root n 1) :
    (rightTranslations n).lie (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) r (entryFunction i j) =
      fun b => if j = r.col then entryFunction i r.row b else 0 := by
  refine curveDeriv_quadratic (entryFunction i j) _ 0 fun t => funext fun b => ?_
  refine (congrArg (fun g : EquivGroup Unit n 1 => entryFunction i j (g • b))
    (rootSubgroup_inv r t)).trans ((entryFunction_smul i j r (-t) b).trans ?_)
  show _ = entryFunction i j b + t • _ + (t * t) • (0 : ℂ)
  split_ifs <;> simp

end FurtherTheory

end
