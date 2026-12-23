/-
The graded Euler characteristic of the homology of a drawn diagram.
-/
import Canon.FoamCategories.Lasagna.LinkHomology
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecial
import Canon.Lemmas.LinkPoly.FoamEvaluation.RationalHomology
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies

/-!
# The Euler characteristic of Khovanov–Rozansky homology

Over `ℚ` the homology of every drawn diagram is finite dimensional, and its graded Euler
characteristic is the invariant of Murakami, Ohtsuki and Yamada.  The quantum degree of the
summands of `FoamCat.KhR` is that of the blackboard framed link, so there the invariant is divided
by `q ^ ((N - 1) w)`, with `w` the writhe.

## Main results

* `Supplements.EulerCharacteristic.finsum_finrank_part`: in the degrees that Reidemeister moves
  keep.
* `Supplements.EulerCharacteristic.finsum_finrank_summand`: in the degrees of the summands.
-/

open GlFoam FoamCat FoamCat.KhR LaurentPolynomial
open scoped DirectSum

namespace Supplements.EulerCharacteristic

set_option maxSynthPendingDepth 3

variable (N : ℕ) (D : DrawnDiagram)

/-- The homology of rational foams is finite and categorifies the invariant. -/
theorem eulerChar_rat : {x : ℤ × ℤ | Nontrivial (D.specialHomology N ℚ ℚ x.1 x.2)}.Finite ∧
    ∑ᶠ x : ℤ × ℤ, C (((x.1.negOnePow : ℤˣ) : ℤ) *
      (Module.finrank ℚ (D.specialHomology N ℚ ℚ x.1 x.2) : ℤ)) * T x.2 =
        D.colouredMOYInvariant N :=
  (D.eulerChar_specialHomology N (fun r => (D.hasDualFamilies_resolution_of_moves N
    (isTraceInvariant_hasDualFamilies N) (Brick.brickMoves_hasDualFamilies N)
      r).hasHomogeneousBasis) (D.isComplex N ℚ)).2

/-- Over `ℚ` a part has the dimension of the homology of rational foams. -/
theorem finrank_part_rat (p : ℤ × ℤ) :
    Module.finrank ℚ (part N ℚ D p) = Module.finrank ℚ (D.specialHomology N ℚ ℚ p.1 p.2) := by
  obtain ⟨e⟩ := D.nonempty_specialHomology_rat N p.1 p.2
  exact ((LinearEquiv.ofInjective _ (of_injective p.1 p.2)).symm.trans e).finrank_eq

/-- **The homology categorifies the `gl_N` invariant**: over `ℚ` the sum of the dimensions of the
parts, with the sign of the homological and the power of `q` of the quantum degree, is the
invariant of Murakami, Ohtsuki and Yamada. -/
theorem finsum_finrank_part :
    ∑ᶠ p : ℤ × ℤ, C (((p.1.negOnePow : ℤˣ) : ℤ) * (Module.finrank ℚ (part N ℚ D p) : ℤ)) *
      T p.2 = D.colouredMOYInvariant N := by
  simp only [finrank_part_rat]
  exact (eulerChar_rat N D).2

/-- Over `ℚ` only finitely many parts are not zero. -/
theorem finite_support_part :
    (Function.support fun p : ℤ × ℤ => C (((p.1.negOnePow : ℤˣ) : ℤ) *
      (Module.finrank ℚ (part N ℚ D p) : ℤ)) * (T p.2 : LaurentPolynomial ℤ)).Finite := by
  refine (eulerChar_rat N D).1.subset fun p hp => ?_
  by_contra h
  refine hp ?_
  have h' : Subsingleton (D.specialHomology N ℚ ℚ p.1 p.2) := not_nontrivial_iff_subsingleton.1 h
  simp [finrank_part_rat, Module.finrank_zero_of_subsingleton]

/-- The same in the degrees of the summands: a diagram of writhe `w` has the invariant divided by
`q ^ ((N - 1) w)`. -/
theorem finsum_finrank_summand :
    ∑ᶠ p : ℤ × ℤ, C (((p.1.negOnePow : ℤˣ) : ℤ) * (Module.finrank ℚ
        (LinearMap.range (DirectSum.lof ℚ (ℤ × ℤ) _ p : _ →ₗ[ℚ] KhR N ℚ D)) : ℤ)) * T p.2 =
      D.colouredMOYInvariant N * T (-(((N : ℤ) - 1) * ∑ c, D.crossingSign c)) := by
  rw [← finsum_finrank_part, finsum_mul]
  refine Eq.trans (finsum_congr fun p => ?_)
    (finsum_comp_equiv ((Equiv.refl ℤ).prodCongr (Equiv.addRight (shift N D))))
  have h : LinearMap.range (DirectSum.lof ℚ (ℤ × ℤ) _ p : _ →ₗ[ℚ] KhR N ℚ D) =
      part N ℚ D (p.1, p.2 + shift N D) :=
    (congrArg LinearMap.range (of_add_shift (N := N) (k := ℚ) (D := D) p.1 p.2)).symm
  rw [h, mul_assoc, ← T_add]
  show _ = _ * T (p.2 + shift N D + -shift N D)
  rw [add_neg_cancel_right]
  rfl

end Supplements.EulerCharacteristic
