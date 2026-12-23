import Canon.FoamCategories.Webster.Diagram
import Canon.TensorCat.TangleCalculus

/-!
# The value of a slice of a diagram

The rebracketing `rowJoin L M` identifies the object of a juxtaposition of two rows with the
tensor product of their objects. Through it the graphical calculus sends a slice to the value of
its crossing, cup or cap tensored with the identities of the strands beside it.

## Main results

* `FloerLinks.Webster.map_slice`
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster RibbonDiagramB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The rebracketing from the tensor product of the objects of two rows to the object of their
juxtaposition. -/
def rowJoin (L M : List (V × Bool)) :
    RibbonDiagramB.obj (listRow L) ⊗ RibbonDiagramB.obj (listRow M) ⟶
      RibbonDiagramB.obj (listRow (L ++ M)) :=
  (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map (joinRow L M)

/-- The rebracketing from the object of a juxtaposition of two rows to the tensor product of
their objects. -/
def rowSplit (L M : List (V × Bool)) :
    RibbonDiagramB.obj (listRow (L ++ M)) ⟶
      RibbonDiagramB.obj (listRow L) ⊗ RibbonDiagramB.obj (listRow M) :=
  (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map (splitRow L M)

/-- The rebracketing of a juxtaposition is undone by the opposite one. -/
theorem rowJoin_comp_rowSplit (L M : List (V × Bool)) :
    rowJoin L M ≫ rowSplit L M =
      𝟙 _ := by
  exact ((FreeMonoidalCategory.project RibbonDiagramB.signedObj).map_comp _ _).symm.trans
    ((congrArg (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map
      (Subsingleton.elim (joinRow L M ≫ splitRow L M) (𝟙 _))).trans
        (CategoryTheory.Functor.map_id _ _))

variable [BraidedCategory V]

/-- **The value of a slice** is that of its graph beside the identities of the other strands. -/
theorem map_slice (θ : TensorCat.RibbonStructure V) {K K' L R M M' : List (V × Bool)}
    (T : RibbonDiagramB V (listRow M) (listRow M')) (hK : K = L ++ (M ++ R))
    (hK' : K' = L ++ (M' ++ R)) :
    RibbonDiagramB.obj (listRow L) ◁ rowJoin M R ≫ rowJoin L (M ++ R) ≫
        eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J)) hK.symm) ≫
        θ.tangleCalculus.map (slice (GraphCat.homMk T : graphRow M ⟶ graphRow M') hK hK') =
      RibbonDiagramB.obj (listRow L) ◁
          (RibbonDiagramB.eval θ.twist T ▷ RibbonDiagramB.obj (listRow R)) ≫
        RibbonDiagramB.obj (listRow L) ◁ rowJoin M' R ≫ rowJoin L (M' ++ R) ≫
          eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J)) hK'.symm) := by
  subst hK hK'
  simp only [slice, eqToHom_refl, Category.id_comp, Category.comp_id]
  show RibbonDiagramB.obj (listRow L) ◁ rowJoin M R ≫ rowJoin L (M ++ R) ≫ 𝟙 _ ≫
      (rowSplit L (M ++ R) ≫
        (𝟙 (RibbonDiagramB.obj (listRow L)) ⊗ₘ
          (rowSplit M R ≫
            (RibbonDiagramB.eval θ.twist T ⊗ₘ 𝟙 (RibbonDiagramB.obj (listRow R))) ≫
              rowJoin M' R)) ≫ rowJoin L (M' ++ R)) = _
  erw [Category.id_comp]
  rw [id_tensorHom, tensorHom_id, ← Category.assoc (rowJoin L (M ++ R)), rowJoin_comp_rowSplit,
    Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← Category.assoc (rowJoin M R), rowJoin_comp_rowSplit, Category.id_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

end FloerLinks.Webster

end
