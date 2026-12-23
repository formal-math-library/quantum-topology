import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SchemeMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Weights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LargeDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumPoints

/-!
# The weights of the dual at the points of schemes

Let an affine scheme over a finite field have a smooth map to a quotient stack. Then isomorphisms of
its geometric points with their images under powers of the Frobenius map give such isomorphisms for
the quotient stack. For a complex, these are the ones that act on the stalks of the dual of the
inverse image on the scheme.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsFromScheme R φ`: the isomorphism `φ` comes from a scheme.
* `FurtherNotions.WebsterWilliamson.HasDualWeights v X`: the weights of the dual of `X` for these
  isomorphisms are at most `-v`.

## Main results

* `FurtherNotions.WebsterWilliamson.IsFromScheme.map`: the images under smooth maps.
* `FurtherNotions.WebsterWilliamson.exists_isFromScheme`: the points of schemes over finite fields.
-/

open CategoryTheory WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {P : GeometricPoint S F} {r : ℕ}

/-- An isomorphism of a geometric point with its image under a power of the Frobenius map comes from
a scheme, if it acts on the stalks of Weil sheaves as such an isomorphism for a scheme with a smooth
map to the quotient stack acts on the stalks of the inverse images. -/
def IsFromScheme (R : Type) [CommRing R] (φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.FiniteType k A) (x : S.Points A)
    (hx : IsSmooth x) (Q : GeometricPoint (affineStack k A) F)
    (ψ : frobeniusPoint^[r] Q.toPoint ≅ Q.toPoint),
      Nonempty (Weil.inverseImage F (isSmooth_ofPoint hx) R ⋙ systemStalk ψ ≅ systemStalk φ)

/-- The isomorphisms that come from schemes are preserved by smooth maps of quotient stacks. -/
theorem IsFromScheme.map {R : Type} [CommRing R] {φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint}
    (h : IsFromScheme R φ) {T : QuotientStack k} {f : Map S T} (hf : f.IsSmooth)
    {Q : GeometricPoint T F} {ψ : frobeniusPoint^[r] Q.toPoint ≅ Q.toPoint}
    (e : Nonempty (Weil.inverseImage F hf R ⋙ systemStalk φ ≅ systemStalk ψ)) :
    IsFromScheme R ψ := by
  obtain ⟨A, _, _, _, x, hx, Q', g, ⟨i⟩⟩ := h
  exact ⟨A, _, _, ‹_›, f.onPoints x, hf hx, Q', g, e.map fun e ↦
    Functor.isoWhiskerRight (ofPointMapIso F hf hx R) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ i ≪≫ e⟩

variable (F) in
/-- The points of a scheme over a finite field have such isomorphisms. -/
theorem exists_isFromScheme (R : Type) [CommRing R] {A : Type} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {x : S.Points A} (hx : IsSmooth x) (e : A →ₐ[k] F) :
    ∃ r ≠ 0, ∃ φ : frobeniusPoint^[r] (atlasPoint F hx e).toPoint ≅ (atlasPoint F hx e).toPoint,
      IsFromScheme R φ := by
  obtain ⟨r, hr, h⟩ := exists_pow_card_pow e
  obtain ⟨ψ⟩ := nonempty_iterate_atlasPoint_iso F isSmooth_identityPoint e h
  obtain ⟨ε, hε⟩ := exists_toPoint_hom (isSmooth_ofPoint hx) (atlasPoint F isSmooth_identityPoint e)
  obtain ⟨φ, i⟩ := exists_iso_inverseImage _ (R := R) hε ψ
  exact ⟨r, hr, φ, _, _, _, ‹_›, x, hx, _, ψ, i⟩

variable [S.IsAlgebraic] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The stalks of the dual of the complex `X` in degree `j` have weights at most `-v + j`, for the
Frobenius isomorphisms that come from schemes. -/
structure HasDualWeights (v : ℤ) (X : Weil.RationalComplex S F E) : Prop where
  hasEigenvaluesIn {P : GeometricPoint S F} {r : ℕ} {φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint}
    (hr : r ≠ 0) (hφ : IsFromScheme (IntegerRing E) φ) (j : ℤ) :
    HasEigenvaluesIn {α | ∃ u ≤ -v + j, IsWeilNumber (Nat.card k ^ r) u α}
      ((largeDual E φ j).obj ((toLarge S F E).obj X)).unop

theorem HasDualWeights.mono {v w : ℤ} {X : Weil.RationalComplex S F E} (h : HasDualWeights v X)
    (hw : w ≤ v) : HasDualWeights w X where
  hasEigenvaluesIn hr hφ j α x h₁ h₂ h₃ :=
    (h.hasEigenvaluesIn hr hφ j α x h₁ h₂ h₃).imp fun _ h ↦ ⟨h.1.trans (by lia), h.2⟩

end FurtherNotions.WebsterWilliamson
