import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.LanglandsSpectral.LS.SplitPredicates
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.GeneratorDetects

/-!
# Maps out of a derived point that are constant

A derived point `O` is corepresented over `k ⊕ k[1]` and has one point over each ordinary algebra.
So a map from `O` to a prestack whose points over ordinary algebras have one component of
deformations of degree one is constant.

## Main results

* `LanglandsSpectral.areNaturallyEquivalentOver_const`
-/

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap)
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {O W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **Maps out of a derived point are constant** if their target has one component of deformations
of degree one of its points over ordinary algebras. -/
theorem areNaturallyEquivalentOver_const (hO : leftFibrations O.hom) (hW : leftFibrations W.hom)
    {c : (algebraFibre O (squareZeroShift k k k 1)) _⦋0⦌}
    (hc : IsStronglyInitial ((pullback.fst _ _ : _ ⟶ O.left).app _ c))
    (hO₀ : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre O B)))
    (hi : InjectiveOnShift W 1) (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ O)
    (b : O ⟶ W) : AreNaturallyEquivalentOver W.hom b.left
      ((Over.homMk O.hom : O ⟶ Over.mk (𝟙 _)) ≫ o ≫ b).left := by
  have := animatedAlgebras.quasicategory k
  refine areNaturallyEquivalentOver_of_mapπ₀_eq hW hc ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  let Q := commQuotient (splitSquareZero k k k 1).isDGIdeal_ann
  obtain ⟨c', hc'⟩ := Transports.exists_right hO
    (resolvedClass (commQuotientMap (splitSquareZero k k k 1).isDGIdeal_ann)) c
  refine hi k k _ _ _ (hc'.map b) ((hc'.map _).congr hW rfl ?_)
  have : Subsingleton (SSet.π₀ (𝟙_ SSet.{u + 1})) :=
    HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero.bijective_mapπ₀.2.subsingleton
  have hs : Subsingleton (SSet.π₀ (algebraFibre O Q)) :=
    (hO₀ Q (splitSquareZero_quotient_discrete k k k 1)).bijective_mapπ₀.1.subsingleton
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, ← Category.assoc, InfinityCat.overFibreMap_comp_apply]
  exact congrArg _ (hs.elim _ _)

end SatakeTheory.RankOne.LanglandsSpectral

end
