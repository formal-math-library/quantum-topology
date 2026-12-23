/-
Corners and maps of the sets that number them.
-/
import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Corner

/-!
# Corners with other numbers

A morphism of linear Gray monoids that takes one family of endomorphisms of the identity of the unit
to members of another one gives a morphism of the corners along the map of the indices.

## Main definitions

* `FurtherProofs.MultifusionClassification.Framed.reindex`: families of endomorphisms along a map
  of their indices.
* `FurtherProofs.MultifusionClassification.Framed.relabel`: the morphism of corners.

## Main results

* `FurtherProofs.MultifusionClassification.Framed.relabel_comp`: composites.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs

/-- A part of a linear Gray category along a map of indices. -/
def GrayCategories.GrayPart.reindex {k : Type w} [Field k] {ι₀ ι ι' : Type}
    {D : LinearGrayCat.{w, u} k ι₀} {s : ι → ι₀} (R : GrayPart D s) (f : ι' → ι) :
    GrayPart D (s ∘ f) where
  obj {i j} x := R.obj (i := f i) (j := f j) x
  ideal i j := R.ideal (f i) (f j)
  unit i := R.unit (f i)
  tensor hx hy := R.tensor hx hy
  left ha _ _ _ _ _ hθ := R.left ha hθ
  right ha _ _ _ _ _ hθ := R.right ha hθ

namespace MultifusionClassification

open Cells

variable {k : Type w} [Field k] {ι ι' ι'' : Type} {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]

namespace Framed

/-- Families of endomorphisms of the identity of the unit along a map of their indices. -/
def reindex (f : ι → ι') : Framed.{w, u} k ι' E ⥤ Framed.{w, u} k ι E where
  obj X := ⟨X.toCentralCat, X.frame ∘ f⟩
  map Φ := ⟨Φ.1, fun i => Φ.2 (f i)⟩

variable {X : Framed.{w, u} k ι E} {Y : Framed.{w, u} k ι' E} {Z : Framed.{w, u} k ι'' E}
  {f : ι → ι'} {g : ι' → ι''}

/-- The morphism of corners along a map of indices. -/
def relabel (Φ : X ⟶ (reindex f).obj Y) : corners.obj X ⟶ (corners.obj Y).reindex f :=
  partHom X.part (Y.part.reindex f) Φ.1 (obj_map Φ) fun _ _ => ideal_map Φ

/-- The isomorphisms of the morphism of corners. -/
theorem cell_compatIso_relabel (Φ : X ⟶ (reindex f).obj Y) (i : ι) (e : E) :
    Cells.cell (compatIso (relabel Φ) i e).hom =
      classes (Y.part.ideal (f i) (f i)) Y.part.obj (Cells.cell (compatIso Φ.1 0 e).hom) :=
  cell_compatIso_partHom X.part (Y.part.reindex f) Φ.1 (obj_map Φ) (fun _ _ => ideal_map Φ) i e

/-- Composites of morphisms of corners. -/
theorem relabel_comp (Φ : X ⟶ (reindex f).obj Y) (Ψ : Y ⟶ (reindex g).obj Z) :
    relabel (f := g ∘ f) (Y := Z) (Φ ≫ (reindex f).map Ψ) =
      relabel Φ ≫ CentralCat.reindexHom f (relabel Ψ) := by
  refine centralHom_ext (GrayCategories.functor_ext ?_) fun i e => ?_
  · rintro i j x y f g ⟨θ⟩
    rfl
  · refine (cell_compatIso_relabel _ i e).trans ?_
    refine (congrArg _ (cell_compatIso_comp Φ.1 Ψ.1 0 e)).trans ?_
    refine (map_mul _ _ _).trans ?_
    refine Eq.trans ?_ (cell_compatIso_comp _ _ i e).symm
    refine congrArg₂ (· * ·) ?_ (cell_compatIso_relabel Ψ (f i) e).symm
    refine (classes_mapFun Y.part (Z.part.reindex g) Ψ.1 (obj_map Ψ) (fun _ _ => ideal_map Ψ)
      (x := Y.part.toGrayCat.unit (f i)) (y := Y.part.toGrayCat.unit (f i))
      (compatIso Φ.1 0 e).hom).trans ?_
    refine congrArg (mapFun _) ?_
    exact (classes_unit Y.part _).symm.trans (cell_compatIso_relabel Φ i e).symm

/-- The corners respect the twists by monoidal involutions. -/
theorem corners_map_twist (θ : MonoidalInvolution E) (Φ : X ⟶ X)
    (h : Φ.1 = (CentralCat.twist θ).app X.toCentralCat) :
    corners.map Φ = (CentralCat.twist θ).app (corners.obj X) := by
  obtain ⟨Φ, hΦ⟩ := Φ
  obtain rfl : Φ = _ := h
  refine centralHom_ext (GrayCategories.functor_ext ?_) fun i e => ?_
  · rintro i j x y f g ⟨η⟩
    rfl
  · refine (cell_compatIso_relabel (f := id) (⟨_, hΦ⟩ : X ⟶ X) i e).trans ?_
    refine (congrArg (classes _ _) (congrArg Cells.cell
      (CentralCat.Hom.twist_app θ X.toCentralCat 0 e))).trans ?_
    refine (classes_unit X.part _).trans ?_
    exact (congrArg Cells.cell (CentralCat.Hom.twist_app θ (corners.obj X) i e)).symm

end Framed

end MultifusionClassification

end FurtherProofs
