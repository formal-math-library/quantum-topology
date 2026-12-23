/-
The words of the discs of a conormal torus, and the coefficients of their count.
-/
import Canon.Lemmas.KnotContact.BoundaryOrder.ClassSum
import Canon.Lemmas.KnotContact.FramedWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MapSpace
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordAlgebra
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Words of discs

The word of a disc has the classes of its boundary arcs between its negative chords; together with
the exponent of `U` it refines the weight and the word that the differential of the conormal torus
uses.

## Main definitions

* `KnotContact.ConeDisc.halfMap`: a disc as a map of the open half plane.
* `KnotContact.ConeDisc.HasDiscWord`: the word and the exponent of `U` of a disc.
* `KnotContact.fibreScalar`, `KnotContact.torusScalar`: the coefficients with `λ`, `μ` central.
-/

open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space}

namespace ConeDisc

/-- The restriction of a disc to the open half plane. -/
def halfMap (D : ConeDisc K J) : HalfMap where
  toFun z := D.toFun z
  continuous_toFun := D.contDiffOn.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    fun z => ⟨z.im_pos.le, fun i h => z.im_pos.ne' (by
      rw [← UpperHalfPlane.coe_im, h, Complex.ofReal_im])⟩

/-- The disc has the word `w`, made of the classes of its boundary arcs and its negative chords,
and the exponent `m` of `U`. -/
def HasDiscWord (D : ConeDisc K J) (hN : IsSeifertNormal K N)
    (path : ∀ c, FramedPath K N c) (w : ChordWord (ReebChord K)) (m : ℤ) : Prop :=
  ∃ (A : Fin (D.arity + 1) → Fin 2 → ℤ) (n : Fin 3 → ℤ),
    D.HasArcTurns hN (fun c => (path c).toCappingCoord) A ∧ D.HasFramedWeight hN path n ∧
      w = alternatingWord (fun j => Multiplicative.ofAdd (A j 0, A j 1)) D.negative ∧ m = n 2

end ConeDisc

/-- The unit `λ`, `μ` or `U` of the coefficients of the conormal torus. -/
def weightUnit (i : Fin 3) : Coefficientˣ :=
  Units.map (AddMonoidAlgebra.of ℤ (Fin 3 →₀ ℤ))
    (toUnits (Multiplicative.ofAdd (Finsupp.single i 1)))

/-- The Laurent polynomials in `U` among the coefficients. -/
def fibreScalar : ℤ[T;T⁻¹] →+* Coefficient :=
  LaurentPolynomial.eval₂ (Int.castRingHom Coefficient) (weightUnit 2)

/-- The classes of the torus among the coefficients. -/
def torusScalar : Multiplicative (ℤ × ℤ) →* Coefficient :=
  (Units.coeHom Coefficient).comp
    { toFun γ := weightUnit 0 ^ γ.toAdd.1 * weightUnit 1 ^ γ.toAdd.2
      map_one' := by simp
      map_mul' γ δ := by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        exact mul_mul_mul_comm .. }

end KnotContact

end
