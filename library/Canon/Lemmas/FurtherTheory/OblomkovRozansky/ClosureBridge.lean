import Canon.Lemmas.FurtherTheory.OblomkovRozansky.DescentQuotient
import Canon.Lemmas.OblomkovRozansky.KnorrerSwitch
import Canon.OblomkovRozansky.ClosureRestriction
import Canon.OblomkovRozansky.KnorrerReduction

/-!
# The closure of a factorization without its Knörrer reduction

The Knörrer reduction of a factorization on `𝒳_2`, pulled back along the closure map, consists of
the regular maps in the matrix `Y'` with values in its restriction to the points `(X, 1, Y', 1, Y)`.
So its descent is the complex of the invariants of this restriction.

## Main results

* `FurtherTheory.nonempty_closure_iso`: the isomorphism of the periodic complexes.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ} (X : MixedFactorization (configurationSpace n 2) (potential n))

theorem slicePoint_unitPoint (p : FreeTriple n) (A : strictUpper n) :
    slicePoint (unitPoint p) A = closurePoint (p, A) :=
  ConfigPoint.ext rfl (funext fun k => by fin_cases k <;> rfl) rfl

theorem finrank_strictUpper (n : ℕ) : Module.finrank ℂ (strictUpper n) = lowerCount n :=
  (Module.finrank_eq_card_basis (strictBasis n)).trans card_root_one

/-- The Knörrer reduction of a factorization, pulled back along the closure map. -/
abbrev closedReduction : MixedFactorization (freeTripleSpace n) fun _ => 0 :=
  closurePullbackObj (fun p => neg_eq_zero.2 (reducedPotential_unitPoint p)) (knorrerReductionObj X)

theorem diff_closedReduction (T : Finset (Root n 1)) (p : FreeTriple n)
    (u : fibreMaps n X.carrier) (A : strictUpper n) :
    ((closedReduction X).diff T p u).1 A = (restrictToClosureObj X).diff T (p, A) (u.1 A) := by
  let E : fibreMaps n X.carrier →ₗ[ℂ] X.carrier :=
    (LinearMap.proj A).comp (Submodule.subtype _)
  have h₁ : (closedReduction X).diff T p u = ∑ U ∈ T.powerset, Forms.shuffle U (T \ U) •
      sliceField X.diff X.homogeneous.regular (splitRoots U T) (unitPoint p) u :=
    closureField_apply _ T p u
  have h₂ : (restrictToClosureObj X).diff T (p, A) (u.1 A) = ∑ U ∈ T.powerset,
      Forms.shuffle U (T \ U) • X.diff (splitRoots U T) (closurePoint (p, A)) (u.1 A) := by
    show restrictField X.diff T (p, A) (u.1 A) = _
    simp [restrictField, BorelSpace.mergeField, mergeForms, LinearMap.sum_apply]
  rw [h₂]
  refine (congrArg E h₁).trans ((map_sum E _ _).trans (Finset.sum_congr rfl fun U _ => ?_))
  rw [map_smul, ← slicePoint_unitPoint]
  rfl

theorem sign_closedReduction (u : fibreMaps n X.carrier) (A : strictUpper n) :
    ((closedReduction X).sign u).1 A = (restrictToClosureObj X).sign (u.1 A) := by
  show (-1 : ℂ) ^ Module.finrank ℂ (strictUpper n) • X.sign (u.1 A) =
    (-1 : ℂ) ^ lowerCount n • X.sign (u.1 A)
  rw [finrank_strictUpper]

/-- On the diagonal the character of the reduction is that of the closure. -/
theorem topCharacter_diagonalHom (h : EquivGroup Unit n 1) :
    topCharacter n (diagonalHom n h) = (closureCharacter n h : ℂ) := by
  have hd : ∀ k, ((h.2.1 0 : GL (Fin n) ℂ)⁻¹).val k k =
      ((OblomkovRozansky.borelEntry k (h.2.1 0))⁻¹ : ℂˣ) := fun k =>
    (eq_inv_of_mul_eq_one_right (borel_diag_mul_inv (h.2.1 0) k)).trans
      (Units.val_inv_eq_inv_val (OblomkovRozansky.borelEntry k (h.2.1 0))).symm
  have e : closureCharacter n h = (∏ a : Root n 1, OblomkovRozansky.borelEntry a.col (h.2.1 0) *
      (OblomkovRozansky.borelEntry a.row (h.2.1 0))⁻¹) *
        (h.2.2.1 ^ 2 * h.2.2.2)⁻¹ ^ lowerCount n := by
    show _ * (h.2.2.1⁻¹ ^ (2 * lowerCount n) * h.2.2.2⁻¹ ^ lowerCount n) = _
    rw [pow_mul, ← mul_pow, mul_inv, inv_pow]
  rw [e, Units.val_mul, topCharacter_apply, det_strictConj, finrank_strictUpper, Units.coe_prod]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Units.val_mul, ← hd, mul_comm]
  simp [diagonalHom, OblomkovRozansky.borelEntry]

theorem rep_closedReduction (h : EquivGroup Unit n 1) (u : fibreMaps n X.carrier)
    (A : strictUpper n) : ((closedReduction X).rep h u).1 A =
      (restrictToClosureObj X).rep h (u.1 ((diagonalHom n h)⁻¹ • A)) := by
  show topCharacter n (diagonalHom n h) • X.rep _ (u.1 _) =
    (closureCharacter n h : ℂ) • X.rep _ (u.1 _)
  rw [topCharacter_diagonalHom]
  rfl

/-- The complex of a factorization is that of the invariants of its restriction to the points
`(X, 1, Y', 1, Y)`. -/
theorem nonempty_closure_iso :
    Nonempty ((descent n).obj ((closurePullback fun p =>
        neg_eq_zero.2 (reducedPotential_unitPoint p)).obj ((knorrerReduction n).obj X)) ≅
      invariantComplex (restrictToClosureObj X)) :=
  nonempty_descent_iso (P := closedReduction X) (R := restrictToClosureObj X)
    (LinearEquiv.refl ℂ (fibreMaps n X.carrier)) (diff_closedReduction X) (sign_closedReduction X)
    (rep_closedReduction X)

end FurtherTheory
