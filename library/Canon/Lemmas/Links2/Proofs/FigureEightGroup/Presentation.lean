/-
The group of the figure-eight knot in the proofs and its official presentation.
-/
import Canon.Lemmas.APolynomial.Examples
import Canon.Published2.FigureEightGroup

/-!
# The group of the figure-eight knot

The proofs about the figure-eight knot present its group by `⟨a, b | a⁻¹ b a b⁻¹ a b = b a⁻¹ b a⟩`.
This is the official group `Published2.FigureEightGroup` with the same generators: the two relators
are conjugate up to inversion.  The longitude of the proofs is the inverse of the official one, and
the two polynomials that describe the representations are the values of the official polynomials.

## Main definitions

* `Published2.Links.FigureEightGroup.equiv`: the isomorphism of the groups.

## Main results

* `Published2.Links.FigureEightGroup.relator_eq`: the relator.
* `Published2.Links.FigureEightGroup.equiv_a`, `Published2.Links.FigureEightGroup.equiv_b`: the
  generators.
* `Published2.Links.FigureEightGroup.equiv_longitude`: the longitude.
* `Published2.Links.FigureEightGroup.riley_eq`: the Riley polynomial.
* `Published2.Links.FigureEightGroup.curve_eq`: the A-polynomial.
-/

namespace Published2.Links.FigureEightGroup

open Published2 (FigureEightGroup)

/-- The official relator of the figure-eight knot is the inverse of the relator in the proofs,
conjugated by the first generator. -/
theorem relator_eq :
    FigureEightGroup.relator =
      MulAut.conj (FreeGroup.of 0) FigureEightPresentation.relator⁻¹ := by
  rw [MulAut.conj_apply, FigureEightGroup.relator, FigureEightPresentation.relator]
  group

/-- Inverting an element and conjugating it does not change the normal subgroup that it
generates. -/
theorem normalClosure_conj_inv {G : Type*} [Group G] (g x : G) :
    Subgroup.normalClosure {MulAut.conj g x⁻¹} = Subgroup.normalClosure {x} := by
  refine le_antisymm (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_))
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_))
  · exact Subgroup.normalClosure_normal.conj_mem _
      (inv_mem (Subgroup.subset_normalClosure (Set.mem_singleton x))) g
  · have h := Subgroup.normalClosure_normal.conj_mem _ (inv_mem (Subgroup.subset_normalClosure
      (Set.mem_singleton (MulAut.conj g x⁻¹)))) g⁻¹
    simpa [mul_assoc] using h

/-- The relator of the proofs and the official relator generate the same normal subgroup. -/
theorem normalClosure_relator :
    Subgroup.normalClosure {FigureEightPresentation.relator} =
      Subgroup.normalClosure {FigureEightGroup.relator} := by
  rw [relator_eq, normalClosure_conj_inv]

/-- The group of the figure-eight knot in the proofs is the official one. -/
def equiv : FigureEightPresentation.Grp ≃* FigureEightGroup :=
  QuotientGroup.quotientMulEquivOfEq normalClosure_relator

/-- The generator `a` of the proofs is the official first generator. -/
theorem equiv_a : equiv FigureEightPresentation.a = FigureEightGroup.a :=
  rfl

/-- The generator `b` of the proofs is the official second generator. -/
theorem equiv_b : equiv FigureEightPresentation.b = FigureEightGroup.b :=
  rfl

/-- The longitude of the proofs is the inverse of the official longitude: the same curve with the
opposite orientation. -/
theorem equiv_longitude :
    equiv FigureEightPresentation.longitude = FigureEightGroup.longitude⁻¹ := by
  rw [FigureEightPresentation.longitude, FigureEightGroup.longitude]
  simp only [map_mul, map_inv, equiv_a, equiv_b]
  group

/-- Riley's polynomial in the proofs, at a nonzero element `μ` of a field, is the official Riley
polynomial of `μ`, evaluated at the second argument. -/
theorem riley_eq {K : Type*} [Field K] (μ : Kˣ) (τ : K) :
    FigureEightPresentation.riley (μ : K) τ = (FigureEightGroup.rileyPolynomial μ).eval τ := by
  simp only [FigureEightPresentation.riley, FigureEightGroup.rileyPolynomial,
    Units.val_inv_eq_inv_val, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  ring

/-- The polynomial `curve l m` of the proofs is the official A-polynomial of the figure-eight knot,
evaluated at the eigenvalue `l` of the longitude and the eigenvalue `m` of the meridian. -/
theorem curve_eq {K : Type*} [Field K] (l m : K) :
    FigureEightPresentation.curve l m =
      MvPolynomial.aeval ![l, m] FigureEightGroup.aPolynomial := by
  simp only [FigureEightPresentation.curve, FigureEightGroup.aPolynomial, map_add, map_sub,
    map_neg, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

end Published2.Links.FigureEightGroup
