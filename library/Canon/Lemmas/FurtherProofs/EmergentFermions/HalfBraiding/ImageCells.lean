/-
Cells over a 1-morphism between half-braidings are determined on the image of a biequivalence.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageModifications
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PastedCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PointCommutation

/-!
# Cells from the image of a biequivalence

Let `X` and `X'` be half-braided objects of a monoidal bicategory `D`, and let `e : C ⥤ᵖ D` be a
biequivalence. Cells over a 1-morphism `X ⟶ X'` at the images of `e` which commute with the images
of 1-morphisms extend to natural cells at all objects. These are monoidal if the cells pasted from
those at `e a` and `e b` correspond to the given ones along an equivalence from `e a ⊗ e b` to an
image.

## Main results

* `FurtherProofs.EmergentFermions.cellsCommute_iff_naturality`: commutation with a 1-morphism as
  naturality of a 2-morphism of transformations.
* `FurtherProofs.EmergentFermions.exists_cells_of_image`: the extension.
* `FurtherProofs.EmergentFermions.cellCompatible_of_image`: 2-morphisms are compatible with
  natural cells if they are so at the images.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {MD : MonoidalBicategory D} (e : C ⥤ᵖ D) {X X' : HalfBraided MD}

/-- Cells at two objects commute with a 1-morphism if and only if they do as 2-morphisms of
transformations. -/
theorem cellsCommute_iff_naturality {s : X.obj ⟶ X'.obj} {x x' : D} (g : x ⟶ x')
    (γ : CellAt X.braiding.app X'.braiding.app s x)
    (γ' : CellAt X.braiding.app X'.braiding.app s x') :
    CellsCommute X.braiding.squares X'.braiding.squares g γ γ' ↔
      (tensorLeftBy MD.toTensorAssociator X.obj).map g ◁ γ'.hom ≫
          ((X.braiding.braid ≫ tensorEndRight (MC := MD) s).naturality g).hom =
        ((tensorEndLeft (MC := MD) s ≫ X'.braiding.braid).naturality g).hom ≫
          γ.hom ▷ (tensorRightBy MD.toTensorAssociator X'.obj).map g := by
  have h₁ : (tensorEndLeft (MC := MD) s ≫ X'.braiding.braid).naturality g =
      pasteNat (MD.tensorInterchange s g).symm (X'.braiding.squares g) := by
    rw [← tensorEndLeft_naturality]
    rfl
  have h₂ : (X.braiding.braid ≫ tensorEndRight (MC := MD) s).naturality g =
      pasteNat (X.braiding.squares g) (MD.tensorInterchange g s) := by
    rw [← tensorEndRight_naturality]
    rfl
  rw [h₁, h₂]
  rfl

/-- **Natural and monoidal cells from those at the images of a biequivalence.** -/
theorem exists_cells_of_image (he : e.IsBiequivalence) {T : C → C → C}
    (p : ∀ a b, MD.tensorObj (e.obj a) (e.obj b) ⟶ e.obj (T a b))
    (hp : ∀ a b, Bicategory.IsEquivalence (p a b)) {s : X.obj ⟶ X'.obj}
    (q : ∀ c, CellAt X.braiding.app X'.braiding.app s (e.obj c))
    (hn : ∀ {c c' : C} (f : c ⟶ c'),
      CellsCommute X.braiding.squares X'.braiding.squares (e.map f) (q c) (q c'))
    (hm : ∀ (a b : C) (r : CellAt X.braiding.app X'.braiding.app s
        (MD.tensorObj (e.obj a) (e.obj b))),
      CellsPaste X.braiding.monoidality X'.braiding.monoidality (q a) (q b) r →
        CellsCommute X.braiding.squares X'.braiding.squares (p a b) r (q (T a b))) :
    ∃ γ : CellOver MD.toTensorAssociator X.braiding.app X'.braiding.app s,
      CellNatural X.braiding.squares X'.braiding.squares γ ∧
        CellMonoidal X.braiding.monoidality X'.braiding.monoidality γ ∧ ∀ c, γ (e.obj c) = q c := by
  let θ := tensorEndLeft (MC := MD) s ≫ X'.braiding.braid
  let θ' := X.braiding.braid ≫ tensorEndRight (MC := MD) s
  obtain ⟨γ, hγ, hq⟩ := Pseudofunctor.StrongTrans.exists_isoFamily_of_biequivalence (θ := θ)
    (θ' := θ') he q fun f => (cellsCommute_iff_naturality _ _ _).1 (hn f)
  have hγ' {x x' : D} (g : x ⟶ x') :
      CellsCommute X.braiding.squares X'.braiding.squares g (γ x) (γ x') :=
    (cellsCommute_iff_naturality g _ _).2 (hγ g)
  refine ⟨γ, hγ', fun x y => ?_, hq⟩
  obtain ⟨a, ⟨v⟩⟩ := he.1 x
  obtain ⟨b, ⟨w⟩⟩ := he.1 y
  obtain ⟨r, hr⟩ := exists_cellsPaste X.braiding.monoidality X'.braiding.monoidality (q a) (q b)
  have hr' : r = γ (MD.tensorObj (e.obj a) (e.obj b)) := Iso.ext <|
    Pseudofunctor.StrongTrans.eq_of_commutes_source (θ := θ) (θ' := θ') (hp a b)
      ((cellsCommute_iff_naturality _ _ _).1 (hm a b r hr)) (by rw [← hq]; exact hγ _)
  rw [hr', ← hq, ← hq] at hr
  exact CellsPaste.of_commutes (g := v.inv) (g' := w.inv) ⟨v.hom, ⟨v.symm.unit⟩, ⟨v.symm.counit⟩⟩
    ⟨w.hom, ⟨w.symm.unit⟩, ⟨w.symm.counit⟩⟩ (X.braiding.monoidality_naturality _ _)
    (X'.braiding.monoidality_naturality _ _) (hγ' _) (hγ' _) (hγ' _) hr

/-- A 2-morphism is compatible with natural cells if it is at the images of a pseudofunctor that
is essentially surjective. -/
theorem cellCompatible_of_image
    (he : ∀ x : D, ∃ c : C, Nonempty (Bicategory.Equivalence (e.obj c) x)) {f g : X.obj ⟶ X'.obj}
    {γ : CellOver MD.toTensorAssociator X.braiding.app X'.braiding.app f}
    {δ : CellOver MD.toTensorAssociator X.braiding.app X'.braiding.app g}
    (hγ : CellNatural X.braiding.squares X'.braiding.squares γ)
    (hδ : CellNatural X.braiding.squares X'.braiding.squares δ) {η : f ⟶ g}
    (h : ∀ c : C, rightMap₂ η (e.obj c) ▷ X'.braiding.app (e.obj c) ≫ (δ (e.obj c)).hom =
      (γ (e.obj c)).hom ≫ X.braiding.app (e.obj c) ◁ leftMap₂ (e.obj c) η) :
    CellCompatible γ δ η := by
  intro x
  obtain ⟨c, ⟨w⟩⟩ := he x
  exact Related.of_equivalence hγ hδ w (h c)

end FurtherProofs.EmergentFermions
