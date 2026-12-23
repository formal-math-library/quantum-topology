import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Transfer
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge

/-!
# Sections with a parameter in a simplex

A section with a parameter in a standard simplex is equivalent to one that does not depend on the
parameter exactly when it sends the edges along the parameter to equivalences, and then to its
restriction to the first vertex.

## Main results

* `Published2.Links.FactorizationHomology.isEquivalentTo_of_invertsPair`
* `Published2.Links.FactorizationHomology.invertsPair_of_isEquivalentTo`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open Canon (NerveSection)

noncomputable section

namespace Published2.Links.FactorizationHomology

/-- The contraction of a standard simplex to its first vertex. -/
def shrink (a : SimplexCategory) :
    (SSet.stdSimplex.obj a : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ SSet.stdSimplex.obj a where
  app m := ↾fun z => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun i => if SSet.stdSimplex.asOrderHom z.2 i = 0 then 0
        else SSet.stdSimplex.asOrderHom z.1 i
      monotone' := fun i j hij => by
        by_cases hi : SSet.stdSimplex.asOrderHom z.2 i = 0
        · simp [hi]
        · have hj : SSet.stdSimplex.asOrderHom z.2 j ≠ 0 := fun hj =>
            hi (le_antisymm (((SSet.stdSimplex.asOrderHom z.2).monotone hij).trans_eq hj)
              (Fin.zero_le _))
          simpa [hi, hj] using (SSet.stdSimplex.asOrderHom z.1).monotone hij })
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun z => SSet.stdSimplex.ext _ _ fun i => rfl

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}
  {a : SimplexCategory}

/-- The parameter moved to the first vertex. -/
def shrinkMap (X : SSet.{0}) (a : SimplexCategory) :
    (X ⊗ (SSet.stdSimplex.obj a : SSet.{0})) ⊗ (Δ[1] : SSet.{0}) ⟶
      X ⊗ (SSet.stdSimplex.obj a : SSet.{0}) :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ shrink a)

/-- A section with a parameter is equivalent to its restriction to the first vertex when it sends
the edges along the parameter to equivalences. -/
theorem isEquivalentTo_of_invertsPair (s : NerveSection (fst X (SSet.stdSimplex.obj a) ≫ p) F)
    (h : ∀ (y : X _⦋0⦌) (e : (SSet.stdSimplex.obj a : SSet.{0}) _⦋1⦌),
      NerveSection.InvertsPair s (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) e) :
    ((s.atParam (SSet.stdSimplex.obj₀Equiv.symm 0)).pullback
      (fst X (SSet.stdSimplex.obj a))).IsEquivalentTo s.app := by
  refine ⟨{
    app := fun {m} z => s.app ((shrinkMap X a).app m z)
    compat := fun {m m'} g z => (s.pullback (shrinkMap X a)).compat g z }, fun {m} z => ?_,
    fun {m} z => ?_, fun z => ?_⟩
  · exact eq_of_heq (NerveSection.app_heq s (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => rfl)))
  · exact eq_of_heq (NerveSection.app_heq s (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => rfl)))
  · exact h z.1 _

/-- A section with a parameter that is equivalent to one not depending on the parameter sends the
edges along the parameter to equivalences. -/
theorem invertsPair_of_isEquivalentTo (hF : ∀ i, SSet.Quasicategory (F.obj i))
    {s : NerveSection (fst X (SSet.stdSimplex.obj a) ≫ p) F} {r : NerveSection p F}
    (h : (r.pullback (fst X (SSet.stdSimplex.obj a))).IsEquivalentTo s.app)
    (y : X _⦋0⦌) (e : (SSet.stdSimplex.obj a : SSet.{0}) _⦋1⦌) :
    NerveSection.InvertsPair s (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) e :=
  (h.symm hF).isEquivalenceEdge_app hF _ (NerveSection.isEquivalenceEdge_app_degenerate r y)

end Published2.Links.FactorizationHomology
