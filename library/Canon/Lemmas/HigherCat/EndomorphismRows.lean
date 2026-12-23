import Canon.Lemmas.HigherCat.LabelledDiagram
import Canon.Lemmas.InfinityCat.EndomorphismFamilies

/-!
# The rows of endomorphisms of a unit object by differences

The endomorphisms of a unit object by the differences along `[k]` form rows indexed by the
multi-indices of length one.  The morphisms without endomorphisms form a section of them.

## Main definitions

* `HigherCat.endomorphismRows`, `HigherCat.zeroEndomorphisms`
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.EndFam

variable (A : Type) [AddCommMonoid A]

/-- The pointed finite sets as families without endomorphisms. -/
def ofPtd : FinPtd.{0} ⥤ EndFam A where
  obj c := ⟨c.down⟩
  map α := ofMap α
  map_id _ := rfl
  map_comp α β := hom_ext rfl
    (show (0 : Fin _ → A) = 0 + SumFam.push β (0 : Fin _ → A) by rw [LabFam.push_zero, add_zero])

/-- If `0` is the only element, the families are the pointed finite sets. -/
theorem isIso_nerveMap_ofPtd [Subsingleton A] : IsIso (nerveMap (ofPtd A)) :=
  isIso_nerveMap_of_bijective _
    ⟨fun c d h => congrArg (fun x : EndFam A => ULift.up x.card) h, fun x => ⟨⟨x.card⟩, rfl⟩⟩
    fun c d => ⟨fun f g h => congrArg Hom.map h,
      fun f => ⟨f.map, hom_ext rfl (funext fun _ => Subsingleton.elim _ _)⟩⟩

end InfinityCat.EndFam

namespace HigherCat

open InfinityCat

/-- The rows of endomorphisms of a unit object by differences along simplices. -/
def endomorphismRowsFunctor : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj l := nerve (EndFam (Differences (l.unop 0)))
  map f := nerveMap (EndFam.mapLab (Differences.restrict (f.unop 0)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The maps of the rows of endomorphisms to pointed finite sets. -/
def endomorphismRows : endomorphismRowsFunctor ⟶ (Functor.const _).obj NFin.{0} where
  app l := EndFam.proj (Differences (l.unop 0))
  naturality _ _ _ := rfl

/-- The families without endomorphisms in all rows. -/
def zeroEndomorphisms : (Functor.const _).obj NFin.{0} ⟶ endomorphismRowsFunctor where
  app l := nerveMap (EndFam.ofPtd (Differences (l.unop 0)))
  naturality _ _ _ := rfl

/-- The maps between the rows keep coCartesian edges. -/
theorem isCoCartesianEdge_endomorphismRows ⦃l l' : (Fin 1 → SimplexCategory)ᵒᵖ⦄ (f : l ⟶ l')
    (e : (endomorphismRowsFunctor.obj l) _⦋1⦌)
    (he : IsCoCartesianEdge (endomorphismRows.app l) e) :
    IsCoCartesianEdge (endomorphismRows.app l') ((endomorphismRowsFunctor.map f).app _ e) :=
  EndFam.isCoCartesianEdge_mapLab _ Differences.eq_zero_of_add_eq_zero e he

end HigherCat
