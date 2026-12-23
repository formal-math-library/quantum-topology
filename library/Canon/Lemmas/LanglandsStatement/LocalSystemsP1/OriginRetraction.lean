import Canon.LanglandsStatement.AdjointQuotient
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.FibreRetraction
import Canon.Lemmas.InfinityCat.LocalAlongInjective

/-!
# The origin of the adjoint quotient has a retraction

A model of the adjoint quotient stack over `BG` turns the origin `z : BG ⟶ Q` into a strict
section, so `z` has a retraction up to homotopy over animated algebras; in particular it is
injective on the components of every fibre.

## Main results

* `LanglandsStatement.ProjectiveLine.exists_adjointQuotient_section`: the strict section.
* `LanglandsStatement.ProjectiveLine.injective_mapπ₀_overFibreMap_origin`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.CatTransfer DerivedGeometry

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **The origin as a strict section.** Up to an equivalence over animated algebras the adjoint
quotient stack is a left fibration over `BG` of which the origin is a strict section. -/
theorem exists_adjointQuotient_section {BG Q : Over (animatedAlgebras k)}
    (η : classifyingPoints k H ⟶ BG) (η' : (adjointQuotient k H).animatedPoints ⟶ Q) (z : BG ⟶ Q)
    (hη : IsUniversalMapTo IsDerivedStack η) (hη' : IsUniversalMapTo IsDerivedStack η')
    (hz : AreNaturallyEquivalentOver Q.hom (η ≫ z).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left) :
    ∃ (W : Over (animatedAlgebras k)) (φ : W ⟶ BG) (e : Q ⟶ W)
      (η'' : (adjointQuotient k H).animatedPoints ⟶ W) (z₁ : BG ⟶ W),
      leftFibrations φ.left ∧ IsEquivalenceOver Q.hom W.hom e.left ∧
        IsUniversalMapTo IsDerivedStack η'' ∧
        η''.left ≫ φ.left = nerveMap (adjointActedFunctor k H).torsorFunctor ≫ η.left ∧
        z₁ ≫ φ = 𝟙 BG ∧ AreNaturallyEquivalentOver W.hom (z ≫ e).left z₁.left ∧
        AreNaturallyEquivalentOver φ.left (η ≫ z₁).left
          (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η'').left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨W, φ, e, η'', hφ, he, hη'', hfac, heq⟩ := exists_quotientModel η η' hη.2.1 hη'
  obtain ⟨z₁, hz₁, hz₁η⟩ :=
    exists_quotientModel_section η hη η'' φ hfac hφ hη''.2.1 (zeroSection k H)
  have hW : IsCoCartesianFibration W.hom := hη''.1.isCoCartesianFibration
  have := hη''.1.innerFibration
  refine ⟨W, φ, e, η'', z₁, hφ, he, hη'', hfac, hz₁, ?_, hz₁η⟩
  refine hη.areNaturallyEquivalentOver hη''.1 hη''.2.1 ?_
  have h₁ : AreNaturallyEquivalentOver W.hom (η ≫ z₁).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η'').left := by
    obtain ⟨K, K₀, K₁, hK, -⟩ := hz₁η.exists_invertibleTransformation
    refine areNaturallyEquivalentOver_of_overHomotopy (T := classifyingPoints k H) hη''.1 K K₀ K₁ ?_
    rw [← Over.w (η ≫ z₁), ← Over.w φ, reassoc_of% hK]
  refine areNaturallyEquivalentOver_trans hW ?_ (areNaturallyEquivalentOver_symm hW h₁)
  refine areNaturallyEquivalentOver_trans hW
    (areNaturallyEquivalentOver_comp_right (r := W.hom) e.left (Over.w e) hz) ?_
  exact areNaturallyEquivalentOver_comp_left
    (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H)).left heq

/-- **The origin is injective on the components of every fibre**: it has a retraction up to
homotopy over animated algebras. -/
theorem injective_mapπ₀_overFibreMap_origin {BG Q : Over (animatedAlgebras k)}
    {η : classifyingPoints k H ⟶ BG} {η' : (adjointQuotient k H).animatedPoints ⟶ Q} {z : BG ⟶ Q}
    (hη : IsUniversalMapTo IsDerivedStack η) (hη' : IsUniversalMapTo IsDerivedStack η')
    (hz : AreNaturallyEquivalentOver Q.hom (η ≫ z).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left)
    (b : (animatedAlgebras k) _⦋0⦌) : Function.Injective (SSet.mapπ₀ (overFibreMap z b)) := by
  have := hη.1.innerFibration
  obtain ⟨W, φ, e, η'', z₁, -, -, -, -, hz₁, hze, -⟩ :=
    exists_adjointQuotient_section η η' z hη hη' hz
  refine injective_mapπ₀_overFibreMap_of_retraction (r := e ≫ φ) ?_ b
  have h : AreNaturallyEquivalentOver BG.hom (z ≫ e ≫ φ).left (z₁ ≫ φ).left :=
    areNaturallyEquivalentOver_comp_right (r := BG.hom) φ.left (Over.w φ) hze
  rwa [hz₁, Over.id_left] at h

end LanglandsStatement.ProjectiveLine

end
