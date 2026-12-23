import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Independence
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.Conjugation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.JoinedImage
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.SignedFibres

/-!
# Floer cohomology of data with signs

All data of a braid have coherent orientations, their differentials are differentials, and their
Floer cohomology over a commutative ring is the same.  It does not change when the braid is
conjugated.

## Main results

* `SeidelSmith.nonempty_orientations`, `SeidelSmith.differentialOver_comp_differentialOver`
* `SeidelSmith.nonempty_cohomologyOver_equiv_of_data`
* `SeidelSmith.nonempty_cohomologyOver_equiv_conj`
-/

open Set Function EmbeddedKahler SymplecticKhovanov Braid FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov KhovanovStudies.SymplecticKhovanov
open HeegaardFloer (CoherentOrientation)

namespace SeidelSmith

variable {n : ℕ} {β β' : BraidGroup n}

/-- The image of the Lagrangian submanifold of data is a product of spheres. -/
theorem isSpherePower_image (hn : 1 ≤ n) (D : InvariantData n β) :
    SymplecticKhovanov.IsSpherePower n
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) := by
  obtain ⟨p, hp⟩ := exists_hasTrace_loop D.isBraidLoop.1 (isConfigurationOf_real D.strictMono)
  obtain ⟨c, q, hc, hq, -, h⟩ := joinedAlong_image hn D hp
  exact isSpherePower_of_areJoined h
    (isSpherePower_of_isNested D.isNestedMatchingLagrangian)

/-- Joined data have coherent orientations, and the same cohomology with signs. -/
theorem IsJoinedTo.sameSigned (hn : 1 ≤ n) {D : InvariantData n β} {D' : InvariantData n β'}
    (h : IsJoinedTo D D') (R : Type) [CommRing R] :
    (Nonempty (CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) ∧
      ∀ o, D.floer.differentialOver R o ∘ₗ D.floer.differentialOver R o = 0) ∧
      ∀ (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
        (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet) (k : ℤ),
        Nonempty (D.floer.cohomologyOver R o k ≃ₗ[R] D'.floer.cohomologyOver R o' k) := by
  obtain ⟨c, m, hc, hi, h0, h1, h₀, h₁⟩ := h
  have key := sameSigned_of_areJoined hn hc hi h₀
    (isSpherePower_of_isNested D.isNestedMatchingLagrangian) h₁
    (isSpherePower_image hn D) h0 h1 D.floer (shiftFloer D'.floer m) R
  exact ⟨key.1, fun o o' k => (key.2 o (shiftOrientations D'.floer m o') k).map2 LinearEquiv.trans
    (cohomologyOver_shiftFloer D'.floer m k R o')⟩

/-- **Data have coherent orientations.** -/
theorem nonempty_orientations (hn : 1 ≤ n) (D : InvariantData n β) :
    Nonempty (CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) :=
  ((isJoinedTo_of_data hn D D).sameSigned hn ℚ).1.1

/-- **The differentials of data are differentials.** -/
theorem differentialOver_comp_differentialOver (hn : 1 ≤ n) (D : InvariantData n β) (R : Type)
    [CommRing R] (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) :
    D.floer.differentialOver R o ∘ₗ D.floer.differentialOver R o = 0 :=
  ((isJoinedTo_of_data hn D D).sameSigned hn R).1.2 o

/-- **All data of one braid** have the same cohomology. -/
theorem nonempty_cohomologyOver_equiv_of_data (hn : 1 ≤ n) (R : Type) [CommRing R]
    (D D' : InvariantData n β)
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet) (k : ℤ) :
    Nonempty (D.floer.cohomologyOver R o k ≃ₗ[R] D'.floer.cohomologyOver R o' k) :=
  ((isJoinedTo_of_data hn D D').sameSigned hn R).2 o o' k

/-- **The first Markov move**: conjugation with a generator. -/
theorem nonempty_cohomologyOver_equiv_conj (hn : 1 ≤ n) (R : Type) [CommRing R] (i : Fin (n - 1))
    (D : InvariantData n β) (D' : InvariantData n ((BraidGroup.σ i)⁻¹ * β * BraidGroup.σ i))
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet)
    (o' : CoherentOrientation {D'.floer.J} D'.floer.firstSet D'.floer.secondSet) (k : ℤ) :
    Nonempty (D.floer.cohomologyOver R o k ≃ₗ[R] D'.floer.cohomologyOver R o' k) := by
  obtain ⟨D₁, D₁', h⟩ := exists_isJoinedTo_conj hn i β
  obtain ⟨o₁⟩ := nonempty_orientations hn D₁
  obtain ⟨o₁'⟩ := nonempty_orientations hn D₁'
  obtain ⟨e₁⟩ := nonempty_cohomologyOver_equiv_of_data hn R D D₁ o o₁ k
  obtain ⟨e₂⟩ := (h.sameSigned hn R).2 o₁' o₁ k
  obtain ⟨e₃⟩ := nonempty_cohomologyOver_equiv_of_data hn R D₁' D' o₁' o' k
  exact ⟨(e₁.trans e₂.symm).trans e₃⟩

end SeidelSmith
