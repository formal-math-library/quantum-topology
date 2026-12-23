/-
The conormal Legendrian algebra and the combinatorial knot DGA: the last step.
-/
import Canon.Lemmas.KnotContact.FramedDifferential
import Canon.Lemmas.NgDGA.IntegerTame
import Canon.Lemmas.FurtherProofs.KnotContact.Top.ReversedWords

/-!
# From invariance and one braid to all braids

The Legendrian algebra of the conormal of a knot does not depend on the data up to stable tame
isomorphism, and for one knot in each isotopy class and one braid it is the framed knot DGA.  Then it
is the framed knot DGA of every braid that closes to the knot.

## Main results

* `KnotContact.conormal_of_invariance`: the last step.
-/

open scoped Manifold

noncomputable section

namespace KnotContact

/-- The units `λ`, `μ`, `U` of the coefficients. -/
def coefficientUnit (i : Fin 3) : Coefficientˣ :=
  Units.map (AddMonoidAlgebra.of ℤ (Fin 3 →₀ ℤ))
    (toUnits (Multiplicative.ofAdd (Finsupp.single i 1)))

/-- If the Legendrian algebras of isotopic knots are stable tame isomorphic, and each knot is the
closure of a braid word whose framed knot DGA is that of some data on an isotopic knot, then the
Legendrian algebra of every datum is the framed knot DGA of every braid. -/
theorem conormal_of_invariance
    (hinv : ∀ (K K' : SpaceKnot) (J J' : Phase → Phase →L[ℝ] Phase)
      (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K))
      (d' : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')), K.IsotopicB K' →
      IsFramedDifferential K J d → IsFramedDifferential K' J' d' →
      IsStableTameIsomorphic ReebChord.degree d ReebChord.degree d')
    (hthin : ∀ K : SpaceKnot, ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (K' : SpaceKnot)
      (J : Phase → Phase →L[ℝ] Phase) (d : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K ∧ K'.IsotopicB K ∧
      IsFramedDifferential K' J d ∧
      IsStableTameIsomorphic ReebChord.degree d Generator.degree
        (differentialGen n (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1
          w.reverse)) (K : SpaceKnot) :
    (∃ (K' : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
      (d : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')),
      K'.IsotopicB K ∧ IsStandardRegular K' J ∧ IsFramedDifferential K' J d) ∧
    ∀ (K' : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
      (d : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')),
      K'.IsotopicB K → IsFramedDifferential K' J d → ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
      IsStableTameIsomorphic ReebChord.degree d Generator.degree
        (differentialGen n (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1
          w.reverse) := by
  obtain ⟨n₀, w₀, K₀, J₀, d₀, hw₀, hK₀, hd₀, h₀⟩ := hthin K
  refine ⟨⟨K₀, J₀, d₀, hK₀, hd₀.1, hd₀⟩, fun K' J d hK' hd n w hw => ?_⟩
  have h1 := hinv K' K₀ J J₀ d d₀ (hK'.trans hK₀.symm) hd hd₀
  have h2 := (stableEquiv_differentialGen_reverse (-coefficientUnit 0) (-coefficientUnit 1)
    (coefficientUnit 2) 1 w₀ w hw₀ hw (Knot.Link.Equivalent.refl K)).isStableTameIsomorphic
  exact NgDGA.isStableTameIsomorphic_trans (NgDGA.isStableTameIsomorphic_trans h1 h₀) h2

end KnotContact
