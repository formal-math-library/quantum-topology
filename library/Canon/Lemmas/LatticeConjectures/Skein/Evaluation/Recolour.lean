/-
Diagrams of coloured ribbon graphs carried along a braided functor that is strict on objects.
-/
import Canon.Lemmas.Autonomous.ListTensorCongr
import Canon.Lemmas.RibbonGraph.MapColours
import Canon.RibbonDiagram.Figure
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.DrinfeldCenter.Rigid

/-!
# Recoloured diagrams and their values

A braided functor that carries tensor products, the unit and right duals to those of its target,
with identities as structure morphisms, and that respects the duality morphisms and the twists,
carries every diagram of a coloured ribbon graph to a diagram with the same drawing in the
carried colours, and the value of the carried diagram is the image of the value. The embedding
of a braided category into its Drinfeld centre is such a functor.

## Main definitions

* `LatticeConjectures.Skein.IsRecolouring`: the conditions on the functor.
* `LatticeConjectures.Skein.mapSigned`: signed colours carried along.
* `LatticeConjectures.Skein.mapRow`: bracketed rows with the colours carried along.
* `LatticeConjectures.Skein.mapDiagram`: diagrams with the colours carried along.

## Main results

* `LatticeConjectures.Skein.figure_mapDiagram`, `LatticeConjectures.Skein.eval_mapDiagram`: the
  drawing and the value of a carried diagram.
* `LatticeConjectures.Skein.isRecolouring_ofBraided`: the embedding into the centre is a
  recolouring.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open CategoryTheory.Functor.LaxMonoidal (ε μ)

universe v u v' u'

noncomputable section

namespace LatticeConjectures.Skein

/-! ### Morphisms between equal objects -/

section Heq

variable {D : Type*} [Category D] [MonoidalCategory D]

omit [MonoidalCategory D] in
/-- Identities of equal objects are equal, up to renaming objects. -/
theorem id_heq {X X' : D} (h : X = X') : 𝟙 X ≍ 𝟙 X' := by
  subst h
  rfl

omit [MonoidalCategory D] in
/-- Inverses of equal isomorphisms are equal, up to renaming objects. -/
theorem inv_heq {X X' Y Y' : D} (e : X ≅ Y) (e' : X' ≅ Y') (hX : X = X') (hY : Y = Y')
    (h : e.hom ≍ e'.hom) : e.inv ≍ e'.inv := by
  subst hX hY
  rw [Iso.ext (eq_of_heq h)]

omit [MonoidalCategory D] in
/-- Equal morphisms, up to renaming objects, are equal arrows. -/
theorem arrow_mk_eq_of_heq {X X' Y Y' : D} {f : X ⟶ Y} {f' : X' ⟶ Y'} (hX : X = X')
    (hY : Y = Y') (h : f ≍ f') : Arrow.mk f = Arrow.mk f' := by
  subst hX hY h
  rfl

omit [MonoidalCategory D] in
/-- Components at equal objects are equal, up to renaming objects. -/
theorem app_heq {E : Type*} [Category E] {G H : E ⥤ D} (τ : G ⟶ H) {X X' : E} (h : X = X') :
    τ.app X ≍ τ.app X' := by
  subst h
  rfl

/-- Right unitors of equal objects are equal, up to renaming objects. -/
theorem rightUnitor_heq {X X' : D} (hX : X = X') : (ρ_ X).hom ≍ (ρ_ X').hom := by
  subst hX
  rfl

/-- Braidings of equal objects are equal, up to renaming objects. -/
theorem braiding_heq [BraidedCategory D] {X X' Y Y' : D} (hX : X = X') (hY : Y = Y') :
    (β_ X Y).hom ≍ (β_ X' Y').hom := by
  subst hX hY
  rfl

/-- Splittings of equal lists are equal, up to renaming objects. -/
theorem tensorListAppend_heq {l l' m m' : List D} (hl : l = l') (hm : m = m') :
    (tensorListAppend l m).hom ≍ (tensorListAppend l' m').hom := by
  subst hl hm
  rfl

omit [MonoidalCategory D] in
/-- A union over the members of a mapped list is the union over the list. -/
theorem iSup_mem_map {α β L : Type*} [CompleteLattice L] (g : α → β) (l : List α) (f : β → L) :
    (⨆ z ∈ l.map g, f z) = ⨆ z ∈ l, f (g z) :=
  le_antisymm
    (iSup₂_le fun z hz => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      exact le_iSup₂ (f := fun a (_ : a ∈ l) => f (g a)) a ha)
    (iSup₂_le fun a ha => le_iSup₂ (f := fun z (_ : z ∈ l.map g) => f z) (g a)
      (List.mem_map_of_mem ha))

/-- The functor out of the free monoidal category keeps products of morphisms. -/
theorem project_map_tensorHom {α : Type*} (f : α → D) {X Y Z W : FreeMonoidalCategory α}
    (s : X ⟶ Y) (t : Z ⟶ W) :
    (FreeMonoidalCategory.project f).map (s ⊗ₘ t) =
      (FreeMonoidalCategory.project f).map s ⊗ₘ (FreeMonoidalCategory.project f).map t := by
  induction s using Quotient.inductionOn
  induction t using Quotient.inductionOn
  rfl

end Heq

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V]

/-- A braided functor carries unit, tensor products and duals to those of its target with
identities as structure morphisms, and respects the duality morphisms and the twists. -/
structure IsRecolouring (F : C ⥤ V) [F.Braided] (θ : 𝟭 C ≅ 𝟭 C) (θV : 𝟭 V ≅ 𝟭 V) : Prop
    extends IsStrictOnObjects F where
  map_ε : ε F ≍ 𝟙 (𝟙_ V)
  map_μ : ∀ X Y : C, μ F X Y ≍ 𝟙 (F.obj X ⊗ F.obj Y)
  map_coevaluation : ∀ X : C, F.map (η_ X Xᘁ) ≍ η_ (F.obj X) (F.obj X)ᘁ
  map_evaluation : ∀ X : C, F.map (ε_ X Xᘁ) ≍ ε_ (F.obj X) (F.obj X)ᘁ
  map_twist : ∀ X : C, F.map (θ.hom.app X) = θV.hom.app (F.obj X)

variable (F : C ⥤ V)

/-- A signed colour carried along the functor. -/
def mapSigned (a : C × Bool) : V × Bool :=
  (F.obj a.1, a.2)

/-- Bracketed rows of signed colours, and their rebracketings, carried along the functor. -/
def mapRow : FreeMonoidalCategory (C × Bool) ⥤ FreeMonoidalCategory (V × Bool) :=
  FreeMonoidalCategory.project fun a => FreeMonoidalCategory.of (mapSigned F a)

section Figures

omit [BraidedCategory C] [BraidedCategory V]

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- Carrying the colours along keeps unions. -/
theorem mapSpaceFigure_sup (T T' : Figure C) :
    mapSpaceFigure F (T ⊔ T') = mapSpaceFigure F T ⊔ mapSpaceFigure F T' :=
  Prod.ext (image_union _ T.1 T'.1) (image_union _ T.2 T'.2)

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- Carrying the colours along keeps unions of families. -/
theorem mapSpaceFigure_iSup {ι : Sort*} (T : ι → Figure C) :
    mapSpaceFigure F (⨆ i, T i) = ⨆ i, mapSpaceFigure F (T i) := by
  refine Prod.ext ?_ ?_
  · simp only [mapSpaceFigure, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
  · simp only [mapSpaceFigure, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion]

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- The points of a carried row are the points of the row in the carried colours. -/
theorem pts_boundary_mapRow : ∀ X : FreeMonoidalCategory (C × Bool),
    (boundary ((mapRow F).obj X)).pts = mapPt F '' (boundary X).pts
  | .of a => by
    change ({_} : Set _) = mapPt F '' {_}
    rw [image_singleton]
    rfl
  | .unit => by
    change (∅ : Set _) = mapPt F '' ∅
    rw [image_empty]
  | .tensor X Y => by
    change _ '' (boundary ((mapRow F).obj X)).pts ∪ _ '' (boundary ((mapRow F).obj Y)).pts = _
    simp only [pts_boundary_mapRow X, pts_boundary_mapRow Y, boundary, Boundary.tensor, image_union,
      image_image]
    rfl

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- The vertical ribbons over carried points. -/
theorem cylinder_of_pts {A : Boundary C} {B : Boundary V} (h : B.pts = mapPt F '' A.pts) :
    B.cylinder = mapSpaceFigure F A.cylinder := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _).symm
  · rintro ⟨b, hb, t, ht, x, hx, y, hy, w, rfl⟩
    rw [h] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨mapPt F a, h ▸ mem_image_of_mem _ ha, t, ht, x, hx, y, hy, w, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- The tubes over carried points. -/
theorem tubeFigure_of_pts {A : Boundary C} {B : Boundary V} (h : B.pts = mapPt F '' A.pts)
    (P : ℝ → Block) : B.tubeFigure P = mapSpaceFigure F (A.tubeFigure P) := by
  rw [Boundary.tubeFigure, Boundary.tubeFigure, mapSpaceFigure_map, cylinder_of_pts F h]

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- The arcs over carried points. -/
theorem arcsFigure_of_pts {A : Boundary C} {B : Boundary V} (h : B.pts = mapPt F '' A.pts)
    (top : Bool) (c : ℝ) : B.arcsFigure top c = mapSpaceFigure F (A.arcsFigure top c) := by
  simp only [Boundary.arcsFigure, mapSpaceFigure_iSup, h, iSup_image]
  refine iSup_congr fun a => iSup_congr fun _ => Prod.ext (Set.ext fun z => ⟨?_, ?_⟩)
    (image_empty _).symm
  · rintro ⟨s, hs, x, hx, b, hb, e, rfl⟩
    exact ⟨_, ⟨s, hs, x, hx, b, hb, e, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, hs, x, hx, b, hb, e, rfl⟩, rfl⟩
    exact ⟨s, hs, x, hx, b, hb, e, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- A carried leg of a coupon. -/
theorem legFigure_mapSigned (top : Bool) (m : Block) (a : C × Bool) :
    legFigure top m (mapSigned F a) = mapSpaceFigure F (legFigure top m a) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _).symm
  · rintro ⟨s, hs, x, hx, b, hb, c, rfl⟩
    exact ⟨_, ⟨s, hs, x, hx, b, hb, c, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, hs, x, hx, b, hb, c, rfl⟩, rfl⟩
    exact ⟨s, hs, x, hx, b, hb, c, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- The signed colours of a carried row. -/
theorem ends_mapRow : ∀ X : FreeMonoidalCategory (C × Bool),
    ends ((mapRow F).obj X) = (ends X).map (mapSigned F)
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => by
    change ends ((mapRow F).obj X) ++ ends ((mapRow F).obj Y) = _
    rw [ends, List.map_append, ends_mapRow X, ends_mapRow Y]

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- The places of a carried row. -/
theorem places_mapRow : ∀ X : FreeMonoidalCategory (C × Bool),
    places ((mapRow F).obj X) = places X
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => by
    change (places ((mapRow F).obj X)).map _ ++ (places ((mapRow F).obj Y)).map _ = _
    rw [places, places_mapRow X, places_mapRow Y]

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- The legs of a coupon at a carried row. -/
theorem legs_mapRow (top : Bool) (X : FreeMonoidalCategory (C × Bool)) :
    (⨆ z ∈ (places ((mapRow F).obj X)).zip (ends ((mapRow F).obj X)), legFigure top z.1 z.2) =
      mapSpaceFigure F (⨆ z ∈ (places X).zip (ends X), legFigure top z.1 z.2) := by
  rw [places_mapRow, ends_mapRow, List.zip_map_right, iSup_mem_map]
  simp only [mapSpaceFigure_iSup, Prod.map, legFigure_mapSigned]
  rfl

end Figures

variable {F} {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V} [F.Braided] (hF : IsRecolouring F θ θV)

include hF

/-- The object of a carried row is the image of the object of the row. -/
theorem IsRecolouring.obj_mapRow : ∀ X : FreeMonoidalCategory (C × Bool),
    F.obj (RibbonDiagramB.obj X) = RibbonDiagramB.obj ((mapRow F).obj X)
  | .of (_, true) => rfl
  | .of (_, false) => hF.obj_dual _
  | .unit => hF.obj_unit
  | .tensor X Y => by
    change F.obj (RibbonDiagramB.obj X ⊗ RibbonDiagramB.obj Y) =
      RibbonDiagramB.obj ((mapRow F).obj X) ⊗ RibbonDiagramB.obj ((mapRow F).obj Y)
    rw [hF.obj_tensor, IsRecolouring.obj_mapRow X, IsRecolouring.obj_mapRow Y]

/-- The structure morphism of a product is a renaming of objects. -/
theorem IsRecolouring.μ_eq (X Y : C) : μ F X Y = eqToHom (hF.obj_tensor X Y).symm :=
  eq_of_heq ((hF.map_μ X Y).trans (eqToHom_heq_id_dom _ _ (hF.obj_tensor X Y).symm).symm)

/-- The structure morphism of the unit is a renaming of objects. -/
theorem IsRecolouring.ε_eq : ε F = eqToHom hF.obj_unit.symm :=
  eq_of_heq (hF.map_ε.trans (eqToHom_heq_id_dom _ _ hF.obj_unit.symm).symm)

/-- The functor carries products of morphisms to products. -/
theorem IsRecolouring.map_tensorHom {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    F.map (f ⊗ₘ g) ≍ F.map f ⊗ₘ F.map g := by
  have h := Functor.LaxMonoidal.μ_natural F f g
  rw [hF.μ_eq, hF.μ_eq] at h
  exact ((eqToHom_comp_heq _ _).symm.trans (heq_of_eq h.symm)).trans (comp_eqToHom_heq _ _)

/-- The functor carries associators to associators. -/
theorem IsRecolouring.map_associator (X Y Z : C) :
    F.map (α_ X Y Z).hom ≍ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom := by
  have h := Functor.LaxMonoidal.associativity F X Y Z
  simp only [hF.μ_eq, eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans,
    eqToHom_trans_assoc] at h
  exact ((eqToHom_comp_heq _ _).symm.trans (heq_of_eq h)).trans (comp_eqToHom_heq _ _)

/-- The functor carries left unitors to left unitors. -/
theorem IsRecolouring.map_leftUnitor (X : C) : F.map (λ_ X).hom ≍ (λ_ (F.obj X)).hom := by
  have h := Functor.LaxMonoidal.left_unitality F X
  simp only [hF.μ_eq, hF.ε_eq, eqToHom_whiskerRight, eqToHom_trans_assoc] at h
  exact (eqToHom_comp_heq _ _).symm.trans (heq_of_eq h.symm)

/-- The functor carries right unitors to right unitors. -/
theorem IsRecolouring.map_rightUnitor (X : C) : F.map (ρ_ X).hom ≍ (ρ_ (F.obj X)).hom := by
  have h := Functor.LaxMonoidal.right_unitality F X
  simp only [hF.μ_eq, hF.ε_eq, whiskerLeft_eqToHom, eqToHom_trans_assoc] at h
  exact (eqToHom_comp_heq _ _).symm.trans (heq_of_eq h.symm)

/-- The functor carries braidings to braidings. -/
theorem IsRecolouring.map_braiding (X Y : C) :
    F.map (β_ X Y).hom ≍ (β_ (F.obj X) (F.obj Y)).hom := by
  have h := Functor.LaxBraided.braided (F := F) X Y
  rw [hF.μ_eq, hF.μ_eq] at h
  exact ((eqToHom_comp_heq _ _).symm.trans (heq_of_eq h)).trans (comp_eqToHom_heq _ _)

/-- The functor carries the rebracketings of a row to the rebracketings of the carried row. -/
theorem IsRecolouring.map_project {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    F.map ((FreeMonoidalCategory.project signedObj).map s) ≍
      (FreeMonoidalCategory.project signedObj).map ((mapRow F).map s) := by
  have hob := hF.obj_mapRow
  have hid (X : FreeMonoidalCategory (C × Bool)) :
      F.map ((FreeMonoidalCategory.project signedObj).map (𝟙 X)) ≍
        (FreeMonoidalCategory.project signedObj).map ((mapRow F).map (𝟙 X)) :=
    (heq_of_eq (F.map_id _)).trans (id_heq (hob X))
  have htensor {W X Y Z : FreeMonoidalCategory (C × Bool)} (f : W ⟶ Y) (g : X ⟶ Z)
      (hf : F.map ((FreeMonoidalCategory.project signedObj).map f) ≍
        (FreeMonoidalCategory.project signedObj).map ((mapRow F).map f))
      (hg : F.map ((FreeMonoidalCategory.project signedObj).map g) ≍
        (FreeMonoidalCategory.project signedObj).map ((mapRow F).map g)) :
      F.map ((FreeMonoidalCategory.project signedObj).map (f ⊗ₘ g)) ≍
        (FreeMonoidalCategory.project signedObj).map ((mapRow F).map (f ⊗ₘ g)) :=
    (heq_of_eq (congrArg F.map (project_map_tensorHom _ f g))).trans
      ((hF.map_tensorHom _ _).trans ((tensorHom_heq (hob _) (hob _) (hob _) (hob _) hf hg).trans
        (heq_of_eq ((congrArg (FreeMonoidalCategory.project signedObj).map
          (project_map_tensorHom _ f g)).trans (project_map_tensorHom _ _ _)).symm)))
  induction s using Quotient.inductionOn with
  | h s =>
    induction s with
    | id X => exact hid X
    | α_hom X Y Z =>
      exact (hF.map_associator _ _ _).trans (associator_hom_heq (hob X) (hob Y) (hob Z))
    | α_inv X Y Z =>
      exact inv_heq (F.mapIso (α_ _ _ _)) (α_ (RibbonDiagramB.obj ((mapRow F).obj X))
        (RibbonDiagramB.obj ((mapRow F).obj Y)) (RibbonDiagramB.obj ((mapRow F).obj Z)))
        (hob ((X.tensor Y).tensor Z)) (hob (X.tensor (Y.tensor Z)))
        ((hF.map_associator _ _ _).trans (associator_hom_heq (hob X) (hob Y) (hob Z)))
    | l_hom X => exact (hF.map_leftUnitor _).trans (leftUnitor_hom_heq (hob X))
    | l_inv X =>
      exact inv_heq (F.mapIso (λ_ _)) (λ_ (RibbonDiagramB.obj ((mapRow F).obj X)))
        (hob (FreeMonoidalCategory.unit.tensor X)) (hob X)
        ((hF.map_leftUnitor _).trans (leftUnitor_hom_heq (hob X)))
    | ρ_hom X => exact (hF.map_rightUnitor _).trans (rightUnitor_heq (hob X))
    | ρ_inv X =>
      exact inv_heq (F.mapIso (ρ_ _)) (ρ_ (RibbonDiagramB.obj ((mapRow F).obj X)))
        (hob (X.tensor FreeMonoidalCategory.unit)) (hob X)
        ((hF.map_rightUnitor _).trans (rightUnitor_heq (hob X)))
    | @comp X Y Z f g hf hg =>
      change F.map ((FreeMonoidalCategory.project signedObj).map
          ((⟦f⟧ : X ⟶ Y) ≫ (⟦g⟧ : Y ⟶ Z))) ≍
        (FreeMonoidalCategory.project signedObj).map ((mapRow F).map
          ((⟦f⟧ : X ⟶ Y) ≫ (⟦g⟧ : Y ⟶ Z)))
      simp only [Functor.map_comp]
      exact heq_comp (hob _) (hob _) (hob _) hf hg
    | @whiskerLeft X Y Z f hf =>
      change F.map ((FreeMonoidalCategory.project signedObj).map (X ◁ (⟦f⟧ : Y ⟶ Z))) ≍
        (FreeMonoidalCategory.project signedObj).map ((mapRow F).map (X ◁ (⟦f⟧ : Y ⟶ Z)))
      rw [← id_tensorHom]
      exact htensor _ _ (hid X) hf
    | @whiskerRight X Y f Z hf =>
      change F.map ((FreeMonoidalCategory.project signedObj).map ((⟦f⟧ : X ⟶ Y) ▷ Z)) ≍
        (FreeMonoidalCategory.project signedObj).map ((mapRow F).map ((⟦f⟧ : X ⟶ Y) ▷ Z))
      rw [← tensorHom_id]
      exact htensor _ _ hf (hid Z)
    | @tensor W X Y Z f g hf hg => exact htensor ⟦f⟧ ⟦g⟧ hf hg

/-- The objects of the entries of a carried row. -/
theorem IsRecolouring.endObjs_mapRow : ∀ X : FreeMonoidalCategory (C × Bool),
    endObjs ((mapRow F).obj X) = (endObjs X).map F.obj
  | .of (_, true) => rfl
  | .of (_, false) => by
    change [_] = [_]
    exact congrArg (· :: []) (hF.obj_dual _).symm
  | .unit => rfl
  | .tensor X Y => by
    change endObjs ((mapRow F).obj X) ++ endObjs ((mapRow F).obj Y) = _
    rw [endObjs, List.map_append, IsRecolouring.endObjs_mapRow X, IsRecolouring.endObjs_mapRow Y]

/-- The functor carries the splitting of a product of lists to the splitting. -/
theorem IsRecolouring.map_tensorListAppend : ∀ l m : List C,
    F.map (tensorListAppend l m).hom ≍ (tensorListAppend (l.map F.obj) (m.map F.obj)).hom
  | [], m => by
    refine inv_heq (F.mapIso (λ_ (tensorList m))) (λ_ (tensorList (m.map F.obj))) ?_
      (hF.obj_tensorList m) ?_
    · rw [hF.obj_tensor, hF.obj_unit, hF.obj_tensorList]
    · refine (hF.map_leftUnitor _).trans ?_
      rw [hF.obj_tensorList]
  | [a], [] => inv_heq (F.mapIso (ρ_ a)) (ρ_ (F.obj a))
      ((hF.obj_tensor a (𝟙_ C)).trans (by rw [hF.obj_unit])) rfl (hF.map_rightUnitor a)
  | [a], b :: m => by
    refine (heq_of_eq (F.map_id _)).trans (id_heq ?_)
    change F.obj (a ⊗ tensorList (b :: m)) = F.obj a ⊗ tensorList ((b :: m).map F.obj)
    rw [hF.obj_tensor, hF.obj_tensorList]
  | a :: b :: l, m => by
    change F.map (a ◁ (tensorListAppend (b :: l) m).hom ≫
        (α_ a (tensorList (b :: l)) (tensorList m)).inv) ≍
      F.obj a ◁ (tensorListAppend ((b :: l).map F.obj) (m.map F.obj)).hom ≫
        (α_ (F.obj a) (tensorList ((b :: l).map F.obj)) (tensorList (m.map F.obj))).inv
    rw [F.map_comp]
    refine heq_comp ?_ ?_ ?_ ?_ ?_
    · rw [hF.obj_tensor, hF.obj_tensorList, List.map_append]
    · rw [hF.obj_tensor, hF.obj_tensor, hF.obj_tensorList, hF.obj_tensorList]
    · rw [hF.obj_tensor, hF.obj_tensor, hF.obj_tensorList, hF.obj_tensorList]
    · refine (heq_of_eq (congrArg F.map (id_tensorHom _ _).symm)).trans
        (((hF.map_tensorHom _ _).trans (tensorHom_heq rfl rfl ?_ ?_ (heq_of_eq (F.map_id _))
          (IsRecolouring.map_tensorListAppend (b :: l) m))).trans (heq_of_eq (id_tensorHom _ _)))
      · rw [hF.obj_tensorList, List.map_append]
      · rw [hF.obj_tensor, hF.obj_tensorList, hF.obj_tensorList]
    · refine inv_heq (F.mapIso (α_ a (tensorList (b :: l)) (tensorList m)))
        (α_ (F.obj a) (tensorList ((b :: l).map F.obj)) (tensorList (m.map F.obj))) ?_ ?_ ?_
      · rw [hF.obj_tensor, hF.obj_tensor, hF.obj_tensorList, hF.obj_tensorList]
      · rw [hF.obj_tensor, hF.obj_tensor, hF.obj_tensorList, hF.obj_tensorList]
      · refine (hF.map_associator _ _ _).trans ?_
        rw [hF.obj_tensorList, hF.obj_tensorList]

/-- The product of the objects of a carried row. -/
theorem IsRecolouring.obj_rowProduct (X : FreeMonoidalCategory (C × Bool)) :
    F.obj (tensorList (endObjs X)) = tensorList (endObjs ((mapRow F).obj X)) := by
  rw [hF.obj_tensorList, hF.endObjs_mapRow]

/-- The functor carries the bracketing of a row to that of the carried row. -/
theorem IsRecolouring.map_rowIso : ∀ X : FreeMonoidalCategory (C × Bool),
    F.map (rowIso X).hom ≍ (rowIso ((mapRow F).obj X)).hom
  | .of a => (heq_of_eq (F.map_id _)).trans (id_heq (hF.obj_mapRow (.of a)))
  | .unit => (heq_of_eq (F.map_id _)).trans (id_heq hF.obj_unit)
  | .tensor X Y => by
    change F.map ((tensorListAppend (endObjs X) (endObjs Y)).hom ≫
        ((rowIso X).hom ⊗ₘ (rowIso Y).hom)) ≍
      (tensorListAppend (endObjs ((mapRow F).obj X)) (endObjs ((mapRow F).obj Y))).hom ≫
        ((rowIso ((mapRow F).obj X)).hom ⊗ₘ (rowIso ((mapRow F).obj Y)).hom)
    rw [F.map_comp]
    refine heq_comp (hF.obj_rowProduct (X.tensor Y)) ?_ (hF.obj_mapRow (X.tensor Y)) ?_ ?_
    · rw [hF.obj_tensor, hF.obj_rowProduct, hF.obj_rowProduct]
    · exact (hF.map_tensorListAppend _ _).trans
        (tensorListAppend_heq (hF.endObjs_mapRow X).symm (hF.endObjs_mapRow Y).symm)
    · exact (hF.map_tensorHom _ _).trans (tensorHom_heq (hF.obj_rowProduct X) (hF.obj_mapRow X)
        (hF.obj_rowProduct Y) (hF.obj_mapRow Y) (IsRecolouring.map_rowIso X)
        (IsRecolouring.map_rowIso Y))

/-- A diagram with the colours carried along. -/
def mapDiagram : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y →
    RibbonDiagramB V ((mapRow F).obj X) ((mapRow F).obj Y)
  | _, _, .id X => .id ((mapRow F).obj X)
  | _, _, .comp f g => (mapDiagram f).comp (mapDiagram g)
  | _, _, .tensor f g => (mapDiagram f).tensor (mapDiagram g)
  | _, _, .struct s => .struct ((mapRow F).map s)
  | _, _, .crossing X Y => .crossing ((mapRow F).obj X) ((mapRow F).obj Y)
  | _, _, .crossingInv X Y => .crossingInv ((mapRow F).obj X) ((mapRow F).obj Y)
  | _, _, .twist X => .twist ((mapRow F).obj X)
  | _, _, .twistInv X => .twistInv ((mapRow F).obj X)
  | _, _, .cup W => .cup (F.obj W)
  | _, _, .cap W => .cap (F.obj W)
  | _, _, .coupon X Y f => .coupon ((mapRow F).obj X) ((mapRow F).obj Y)
      (eqToHom (hF.obj_mapRow X).symm ≫ F.map f ≫ eqToHom (hF.obj_mapRow Y))

/-- The drawing of a carried diagram is the drawing in the carried colours. -/
theorem figure_mapDiagram {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) :
    RibbonDiagramB.figure (mapDiagram hF D) = mapSpaceFigure F (RibbonDiagramB.figure D) := by
  induction D with
  | id X => exact cylinder_of_pts F (pts_boundary_mapRow F X)
  | comp f g hf hg =>
    simp only [mapDiagram, RibbonDiagramB.figure, mapSpaceFigure_sup, mapSpaceFigure_map, hf, hg]
  | tensor f g hf hg =>
    change (RibbonDiagramB.figure (mapDiagram hF f)).map _ ⊔
      (RibbonDiagramB.figure (mapDiagram hF g)).map _ = mapSpaceFigure F (_ ⊔ _)
    rw [hf, hg, mapSpaceFigure_sup, mapSpaceFigure_map, mapSpaceFigure_map]
  | @struct X Y s =>
    simp only [mapDiagram, RibbonDiagramB.figure]
    rw [places_mapRow, places_mapRow, ends_mapRow, List.zip_map_right, iSup_mem_map]
    simp only [mapSpaceFigure_iSup]
    exact iSup_congr fun z => iSup_congr fun _ =>
      tubeFigure_of_pts F (pts_boundary_mapRow F (.of z.2)) _
  | crossing X Y =>
    simp only [mapDiagram, RibbonDiagramB.figure, Boundary.braidFigure, mapSpaceFigure_sup,
      tubeFigure_of_pts F (pts_boundary_mapRow F X), tubeFigure_of_pts F (pts_boundary_mapRow F Y)]
  | crossingInv X Y =>
    simp only [mapDiagram, RibbonDiagramB.figure, mapSpaceFigure_sup,
      tubeFigure_of_pts F (pts_boundary_mapRow F X), tubeFigure_of_pts F (pts_boundary_mapRow F Y)]
  | twist X => exact tubeFigure_of_pts F (pts_boundary_mapRow F X) _
  | twistInv X => exact tubeFigure_of_pts F (pts_boundary_mapRow F X) _
  | cup W => exact arcsFigure_of_pts F (pts_boundary_mapRow F (.of (W, true))) _ _
  | cap W => exact arcsFigure_of_pts F (pts_boundary_mapRow F (.of (W, true))) _ _
  | coupon X Y f =>
    simp only [mapDiagram, RibbonDiagramB.figure, mapSpaceFigure_sup, legs_mapRow]
    refine congrArg _ (Prod.ext (image_empty _).symm ?_)
    simp only [mapSpaceFigure, image_singleton, Functor.mapArrow_obj]
    refine congrArg (fun a => ({(_, a)} : Set _)) ?_
    refine arrow_mk_eq_of_heq (hF.obj_rowProduct X).symm (hF.obj_rowProduct Y).symm ?_
    change _ ≍ F.map ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)
    rw [F.map_comp, F.map_comp]
    exact heq_comp (hF.obj_rowProduct X).symm (hF.obj_mapRow X).symm (hF.obj_rowProduct Y).symm
      (hF.map_rowIso X).symm (heq_comp (hF.obj_mapRow X).symm (hF.obj_mapRow Y).symm
        (hF.obj_rowProduct Y).symm
        ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
        (inv_heq _ (F.mapIso (rowIso Y)) (hF.obj_rowProduct Y).symm (hF.obj_mapRow Y).symm
          (hF.map_rowIso Y).symm))

/-- The value of a carried diagram is the image of the value. -/
theorem eval_mapDiagram {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) :
    RibbonDiagramB.eval θV (mapDiagram hF D) =
      eqToHom (hF.obj_mapRow X).symm ≫ F.map (RibbonDiagramB.eval θ D) ≫
        eqToHom (hF.obj_mapRow Y) := by
  rw [conj_eqToHom_iff_heq']
  have hob := hF.obj_mapRow
  induction D with
  | id X => exact (id_heq (hob X).symm).trans (heq_of_eq (F.map_id _).symm)
  | comp f g hf hg =>
    exact (heq_comp (hob _).symm (hob _).symm (hob _).symm hf hg).trans
      (heq_of_eq (F.map_comp _ _).symm)
  | tensor f g hf hg =>
    exact (tensorHom_heq (hob _).symm (hob _).symm (hob _).symm (hob _).symm hf hg).trans
      (hF.map_tensorHom _ _).symm
  | struct s => exact (hF.map_project s).symm
  | crossing X Y =>
    exact (braiding_heq (hob X).symm (hob Y).symm).trans (hF.map_braiding _ _).symm
  | crossingInv X Y =>
    exact inv_heq (β_ _ _) (F.mapIso (β_ _ _)) (hob (X.tensor Y)).symm (hob (Y.tensor X)).symm
      ((braiding_heq (hob X).symm (hob Y).symm).trans (hF.map_braiding _ _).symm)
  | twist X =>
    exact (app_heq θV.hom (hob X).symm).trans (heq_of_eq (hF.map_twist _).symm)
  | twistInv X =>
    refine inv_heq (θV.app _) (F.mapIso (θ.app _)) (hob X).symm (hob X).symm ?_
    exact (app_heq θV.hom (hob X).symm).trans (heq_of_eq (hF.map_twist _).symm)
  | cup W => exact (hF.map_coevaluation W).symm
  | cap W => exact (hF.map_evaluation W).symm
  | coupon X Y f => exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

omit hF

open TensorCat in
/-- The embedding of a braided category into its Drinfeld centre by the braiding carries
diagrams, for every twist of the centre that extends the twist of the category. -/
theorem isRecolouring_ofBraided :
    letI : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
    ∀ (θ : 𝟭 C ≅ 𝟭 C) (θZ : 𝟭 (DrinfeldCenter C) ≅ 𝟭 (DrinfeldCenter C)),
      (∀ X : C, (DrinfeldCenter.ofBraided C).map (θ.hom.app X) =
        θZ.hom.app ((DrinfeldCenter.ofBraided C).obj X)) →
      IsRecolouring (DrinfeldCenter.ofBraided C) θ θZ := by
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  intro θ θZ hθ
  have ext_β : ∀ {X : C} {b b' : HalfBraiding X}, (∀ U, (b.β U).hom = (b'.β U).hom) → b = b' := by
    intro X b b' h
    obtain ⟨β, _, _⟩ := b
    obtain ⟨β', _, _⟩ := b'
    obtain rfl : β = β' := funext fun U => Iso.ext (h U)
    rfl
  have hdual : ∀ X : C, (DrinfeldCenter.ofBraided C).obj Xᘁ =
      ((DrinfeldCenter.ofBraided C).obj X)ᘁ := fun X =>
    Sigma.ext rfl (heq_of_eq (ext_β fun U => (ExactPairing.rotate_braiding_inv X Xᘁ U).symm))
  have hunit : (DrinfeldCenter.ofBraided C).obj (𝟙_ C) = 𝟙_ (DrinfeldCenter C) :=
    Sigma.ext rfl (heq_of_eq (ext_β fun U => braiding_tensorUnit_left U))
  have htensor : ∀ X Y : C, (DrinfeldCenter.ofBraided C).obj (X ⊗ Y) =
      (DrinfeldCenter.ofBraided C).obj X ⊗ (DrinfeldCenter.ofBraided C).obj Y := fun X Y =>
    Sigma.ext rfl (heq_of_eq (ext_β fun U => BraidedCategory.braiding_tensor_left_hom X Y U))
  have key : ∀ {A B A' B' : DrinfeldCenter C} (f : A ⟶ B) (g : A' ⟶ B'), A = A' → B = B' →
      (DrinfeldCenter.forget C).map f ≍ (DrinfeldCenter.forget C).map g → f ≍ g := by
    intro A B A' B' f g hA hB h
    subst hA hB
    exact heq_of_eq (DrinfeldCenter.hom_ext (eq_of_heq h))
  exact
    { obj_unit := hunit
      obj_tensor := htensor
      obj_dual := hdual
      map_ε := key _ _ rfl hunit HEq.rfl
      map_μ := fun X Y => key _ _ rfl (htensor X Y) HEq.rfl
      map_coevaluation := fun X =>
        key _ _ hunit (by rw [htensor, hdual]) HEq.rfl
      map_evaluation := fun X =>
        key _ _ (by rw [htensor, hdual]) hunit HEq.rfl
      map_twist := hθ }

end LatticeConjectures.Skein
