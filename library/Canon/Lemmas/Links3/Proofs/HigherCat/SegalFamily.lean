import Canon.CobordismGeneral.Values.Proofs.Exchange.Family
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# Families of bisimplicial Segal spaces

Some proofs use families of bisimplicial spaces that satisfy the Segal condition in both directions.
These are the families whose values are 2-uple Segal spaces, as functors of two indices.

## Main results

* `Published3.Links.SegalFamily.isSegalFamily_iff`
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat

namespace Published3.Links.SegalFamily

variable (W : SimplicialObject (SimplicialObject SSet.{w})) (k : Fin 2 → SimplexCategory)

/-- A bisimplicial space as a functor of two indices. -/
def pairSpace : NUpleSimplicialSpace.{w} 2 :=
  (Pi.eval _ 0).op.prod' (Pi.eval _ 1).op ⋙ Functor.uncurry.obj W

/-- The simplicial spaces in the first direction. -/
def sliceZero : (pairSpace W).slice 0 k ≅ W ⋙ (evaluation _ _).obj (op (k 1)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (W.map f).app (op (k 1)) ≫ (W.obj b).map (𝟙 (op (k 1))) = _
    simp

/-- The simplicial spaces in the second direction. -/
def sliceOne : (pairSpace W).slice 1 k ≅ W.obj (op (k 0)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (W.map (𝟙 (op (k 0)))).app a ≫ (W.obj (op (k 0))).map f = _
    simp

/-- **Families of Segal spaces.** A family of bisimplicial spaces satisfies the Segal condition in
both directions exactly when its values are 2-uple Segal spaces. -/
theorem isSegalFamily_iff {K : Type u} [Category.{v} K]
    (Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})) :
    CobordismGeneral.Exchange.IsSegalFamily Y ↔ ∀ x, IsNUpleSegal (pairSpace (Y.obj x)) := by
  refine ⟨fun h x i k => ?_, fun h => ⟨fun x a => ?_, fun x b => ?_⟩⟩
  · fin_cases i
    · exact (h.column x _).of_iso (sliceZero _ k).symm
    · exact (h.row x _).of_iso (sliceOne _ k).symm
  · exact (h x 1 fun _ => a.unop).of_iso (sliceOne _ _)
  · exact (h x 0 fun _ => b.unop).of_iso (sliceZero _ _)

end Published3.Links.SegalFamily
