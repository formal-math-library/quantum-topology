import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.Mates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.FreeSquare

/-!
# Squares of quotient stacks and fibre products with charts

In a square of smooth maps of quotient stacks, let the fibre products of the charts with both maps
exist. If they represent the same morphisms, then the canonical map between them is an isomorphism.

## Main definitions

* `WebsterWilliamson.QuotientStack.squareTrans`: the charts in a square of quotient stacks.

## Main results

* `WebsterWilliamson.QuotientStack.isIso_mateEquiv_squareTrans`: the isomorphism.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S₀ S T₀ T : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {φ : Map S₀ S} (hφ : φ.IsSmooth) {π₀ : Map T₀ S₀}
  (hπ₀ : π₀.IsSmooth) {π : Map T S} (hπ : π.IsSmooth) {a : Map T₀ T} (ha : a.IsSmooth)
  (t : (π.comp a).Translation (φ.comp π₀))

/-- The isomorphisms of the images of a chart in a square of quotient stacks. -/
def squareTrans : chartMap (F := F) ha ⋙ chartMap hπ ⟶ chartMap hπ₀ ⋙ chartMap hφ where
  app r := (t.chartMapIso F (hπ.comp ha) (hφ.comp hπ₀)).hom.app r
  naturality p q f := Chart.Hom.ext rfl (add_comm _ _) <| by
    change mapGroup f.algHom (t.elem q.point) * (π.comp a).onGroup p.ring f.translation =
      mapGroup (AlgHom.id k p.ring) ((φ.comp π₀).onGroup p.ring f.translation) * t.elem p.point
    rw [← t.elem_mapPoint, ← f.translation_smul, t.elem_smul, mapGroup_id]

variable {v₀ : Chart S₀ F ⥤ Chart T₀ F} (adj₀ : chartMap hπ₀ ⊣ v₀) {v : Chart S F ⥤ Chart T F}
  (adj : chartMap hπ ⊣ v)

/-- In a square of quotient stacks, the fibre products with the charts are isomorphic, if they
represent the same morphisms. -/
theorem isIso_mateEquiv_squareTrans
    (h : ∀ p q, Function.Bijective fun f : q ⟶ (chartMap ha).obj (v₀.obj p) ↦
      (chartMap hπ).map f ≫ squareHom hφ hπ₀ hπ ha t (adj₀.counit.app p)) :
    IsIso (mateEquiv adj₀ adj (.mk _ _ _ _ (squareTrans hφ hπ₀ hπ ha t))).natTrans := by
  have (p : Chart S₀ F) : IsIso ((mateEquiv adj₀ adj
      (.mk _ _ _ _ (squareTrans hφ hπ₀ hπ ha t))).natTrans.app p) :=
    (isIso_mateEquiv_app_iff adj₀ adj _).2 (h p)
  exact NatIso.isIso_of_isIso_app _

end QuotientStack

end WebsterWilliamson
