/-
The linear Gray category of summands of objects and of 1-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.GrayCore
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Summand.Basic

/-!
# The linear Gray category of summands

The summands of the objects and 1-morphisms of a linear Gray category form a linear Gray category.

* `FurtherProofs.GrayCategories.Summand.grayCore D`: its products.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type} {D : GrayBox.{w, u} k ι} {i j l m : ι}

namespace GrayBox

variable (D)

/-- Products respect horizontal composition with endomorphisms of an identity on the left. -/
theorem map_horiz_left_end {x x' : D.hom i j} {y y' y'' : D.hom j l} {f₁ f₂ : x ⟶ x'}
    {g₁ g₂ : y ⟶ y'} {e : x' ⟶ x'} (he : e = 𝟙 x') {g₁' g₂' : y' ⟶ y''} (α : f₁ ⟶ f₂)
    (β : g₁ ⟶ g₂) (α' : e ⟶ e) (β' : g₁' ⟶ g₂') : cell (D.map α β) * cell (D.map α' β') =
      cell (D.map (α ▷ e ≫ f₂ ◁ α') (β ▷ g₁' ≫ g₂ ◁ β')) := by
  subst he
  have h := D.map_horiz α β α' β'
  rw [D.comp_id_left, D.comp_id_left, arr_vert_of (by rw [Strict.comp_id])] at h
  rw [← h, cell_horiz, ← dom_eq (D.comp_id_left f₂ g₂ g₂'), vert_arr]

/-- Products respect horizontal composition with endomorphisms of an identity on the right. -/
theorem map_horiz_right_end {x x' x'' : D.hom i j} {y y' : D.hom j l} {f₁ f₂ : x ⟶ x'}
    {f₁' f₂' : x' ⟶ x''} {e : y ⟶ y} (he : e = 𝟙 y) {g₁' g₂' : y ⟶ y'} (α : f₁ ⟶ f₂)
    (β : e ⟶ e) (α' : f₁' ⟶ f₂') (β' : g₁' ⟶ g₂') : cell (D.map α β) * cell (D.map α' β') =
      cell (D.map (α ▷ f₁' ≫ f₂ ◁ α') (β ▷ g₁' ≫ e ◁ β')) := by
  subst he
  have h := D.map_horiz α β α' β'
  rw [D.comp_id_right, D.comp_id_right, arr_vert_of (by rw [Strict.id_comp])] at h
  rw [← h, cell_horiz, ← dom_eq (D.comp_id_right f₂ f₂' g₂'), vert_arr]

/-- The cell of a product of composites. -/
theorem cell_map_comp {x x' : D.hom i j} {y y' : D.hom j l} {f f' f'' : x ⟶ x'}
    {g g' g'' : y ⟶ y'} (α : f ⟶ f') (α' : f' ⟶ f'') (β : g ⟶ g') (β' : g' ⟶ g'') :
    cell (D.map (α ≫ α') (β ≫ β')) = cell (D.map α β) ++ cell (D.map α' β') := by
  rw [D.map_comp, cell_comp]

/-- The comparison is trivial when the second factor on the left is an identity. -/
theorem comp_one_left {x x' : D.hom i j} {y y' y'' : D.hom j l} (f : x ⟶ x') (g : y ⟶ y')
    {e : x' ⟶ x'} (he : e = 𝟙 x') (g' : y' ⟶ y'') :
    cell (D.comp f g e g').hom = arr (D.box f (g ≫ g')) := by
  subst he
  exact D.comp_id_left f g g'

/-- The comparison is trivial when the first factor on the right is an identity. -/
theorem comp_one_right {x x' x'' : D.hom i j} {y y' : D.hom j l} (f : x ⟶ x') {e : y ⟶ y}
    (he : e = 𝟙 y) (f' : x' ⟶ x'') (g' : y ⟶ y') :
    cell (D.comp f e f' g').hom = arr (D.box (f ≫ f') g') := by
  subst he
  exact D.comp_id_right f f' g'

end GrayBox

namespace Summand

/-- The product of two summands of objects. -/
abbrev tensor (P : Summand (D.hom i j)) (Q : Summand (D.hom j l)) : Summand (D.hom i l) where
  obj := D.tensor P.obj Q.obj
  one := D.box P.one Q.one
  one_eq := by rw [P.one_eq, Q.one_eq, D.box_id]
  idem := D.map P.idem Q.idem
  idem_comp := by rw [← D.map_comp, P.idem_comp, Q.idem_comp]

namespace Hom

variable {P P' P'' P''' : Summand (D.hom i j)} {Q Q' Q'' Q''' : Summand (D.hom j l)}
  {R R' R'' : Summand (D.hom l m)}

/-- The product of two summands of 1-morphisms. -/
abbrev box (F : Hom P P') (G : Hom Q Q') : Hom (tensor P Q) (tensor P' Q') where
  obj := D.box F.obj G.obj
  idem := D.map F.idem G.idem
  idem_comp := by rw [← D.map_comp, F.idem_comp, G.idem_comp]
  left := (D.map_horiz_right_end Q.one_eq _ _ _ _).trans
    (D.map_congr ((cell_horiz _ _).symm.trans F.left) ((cell_horiz _ _).symm.trans G.left))
  right := (D.map_horiz_left_end P'.one_eq _ _ _ _).trans
    (D.map_congr ((cell_horiz _ _).symm.trans F.right) ((cell_horiz _ _).symm.trans G.right))

/-- The product of two 2-morphisms. -/
def boxMap {F F' : Hom P P'} {G G' : Hom Q Q'} (α : F ⟶ F') (β : G ⟶ G') : box F G ⟶ box F' G' :=
  ⟨D.map α.1 β.1, by rw [← D.map_comp, α.2.1, β.2.1], by rw [← D.map_comp, α.2.2, β.2.2]⟩

section

variable (F : Hom P P') (G : Hom Q Q') (F' : Hom P' P'') (G' : Hom Q' Q'')

/-- The comparison commutes with the idempotents. -/
theorem comp_idem : ((box F G).comp (box F' G')).idem ≫ (D.comp F.obj G.obj F'.obj G'.obj).hom =
    (D.comp F.obj G.obj F'.obj G'.obj).hom ≫ (box (F.comp F') (G.comp G')).idem :=
  D.comp_natural F.idem G.idem F'.idem G'.idem

/-- The inverse comparison commutes with the idempotents. -/
theorem inv_idem : (D.comp F.obj G.obj F'.obj G'.obj).inv ≫ ((box F G).comp (box F' G')).idem =
    (box (F.comp F') (G.comp G')).idem ≫ (D.comp F.obj G.obj F'.obj G'.obj).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← comp_idem, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The comparison of products with composition. -/
def boxComp : (box F G).comp (box F' G') ≅ box (F.comp F') (G.comp G') where
  hom := ⟨(D.comp F.obj G.obj F'.obj G'.obj).hom ≫ (box (F.comp F') (G.comp G')).idem, by
    rw [← Category.assoc, comp_idem, Category.assoc, idem_comp], by
    rw [Category.assoc, idem_comp]⟩
  inv := ⟨(box (F.comp F') (G.comp G')).idem ≫ (D.comp F.obj G.obj F'.obj G'.obj).inv, by
    rw [← Category.assoc, idem_comp], by
    rw [Category.assoc, inv_idem, ← Category.assoc, idem_comp]⟩
  hom_inv_id := Subtype.ext (by
    change (_ ≫ _) ≫ _ ≫ _ = ((box F G).comp (box F' G')).idem
    rw [← comp_idem, ← inv_idem, Category.assoc, Iso.hom_inv_id_assoc, idem_comp])
  inv_hom_id := Subtype.ext (by
    change (_ ≫ _) ≫ _ ≫ _ = (box (F.comp F') (G.comp G')).idem
    rw [Category.assoc, Iso.inv_hom_id_assoc, idem_comp])

/-- The cell of the comparison. -/
theorem cell_boxComp : cell (boxComp F G F' G').hom.1 =
    cell (D.comp F.obj G.obj F'.obj G'.obj).hom ++ cell (box (F.comp F') (G.comp G')).idem :=
  cell_comp _ _

/-- The idempotent of a composite of products commutes with the comparison. -/
theorem cell_idem_comp : (cell (box F G).idem * cell (box F' G').idem) ++
        (cell (D.comp F.obj G.obj F'.obj G'.obj).hom ++ cell (box (F.comp F') (G.comp G')).idem) =
      cell (D.comp F.obj G.obj F'.obj G'.obj).hom ++ cell (box (F.comp F') (G.comp G')).idem := by
  rw [← vert_assoc, cell_horiz, ← cell_comp, comp_idem, cell_comp, vert_assoc, cell_idem]

end

/-- The comparison is natural. -/
theorem boxComp_natural {F₁ F₂ : Hom P P'} {G₁ G₂ : Hom Q Q'} {F₁' F₂' : Hom P' P''}
    {G₁' G₂' : Hom Q' Q''} (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) (α' : F₁' ⟶ F₂') (β' : G₁' ⟶ G₂') :
    (horiz (boxMap α β) (𝟙 (box F₁' G₁')) ≫ horiz (𝟙 (box F₂ G₂)) (boxMap α' β')) ≫
        (boxComp F₂ G₂ F₂' G₂').hom =
      (boxComp F₁ G₁ F₁' G₁').hom ≫ boxMap (horiz α (𝟙 F₁') ≫ horiz (𝟙 F₂) α')
        (horiz β (𝟙 G₁') ≫ horiz (𝟙 G₂) β') := by
  rw [horiz_eq, horiz_eq, horiz_eq]
  have h := (boxMap (horiz α α') (horiz β β')).2
  refine Subtype.ext (?_ : (_ ≫ _) ≫ _ ≫ _ = (_ ≫ _) ≫ _)
  rw [← Category.assoc, Category.assoc _ _ (boxMap _ _).1, h.1]
  refine (congrArg (· ≫ _) (D.comp_natural α.1 β.1 α'.1 β'.1)).trans ?_
  rw [Category.assoc]
  exact congrArg (_ ≫ ·) h.2

/-- The comparison is associative. -/
theorem boxComp_assoc (F : Hom P P') (G : Hom Q Q') (F' : Hom P' P'') (G' : Hom Q' Q'')
    (F'' : Hom P'' P''') (G'' : Hom Q'' Q''') :
    cell (horiz (boxComp F G F' G').hom (𝟙 (box F'' G'')) ≫
        (boxComp (F.comp F') (G.comp G') F'' G'').hom).1 =
      cell (horiz (𝟙 (box F G)) (boxComp F' G' F'' G'').hom ≫
        (boxComp F G (F'.comp F'') (G'.comp G'')).hom).1 := by
  have h := D.comp_assoc F.obj G.obj F'.obj G'.obj F''.obj G''.obj
  have e₁ := cell_idem_comp (F.comp F') (G.comp G') F'' G''
  have e₂ := cell_idem_comp F G (F'.comp F'') (G'.comp G'')
  have h₁ := horiz_vert (D.comp F.obj G.obj F'.obj G'.obj).hom (box (F.comp F') (G.comp G')).idem
    (𝟙 _) (box F'' G'').idem
  have h₂ := horiz_vert (𝟙 _) (box F G).idem (D.comp F'.obj G'.obj F''.obj G''.obj).hom
    (box (F'.comp F'') (G'.comp G'')).idem
  rw [cell_comp_val, cell_comp_val, cell_horiz_val, cell_horiz_val, cell_boxComp, cell_boxComp,
    cell_boxComp, cell_boxComp, cell_id_val, cell_id_val]
  rw [cell_id, arr_vert] at h₁ h₂
  rw [← h₁, ← h₂, vert_assoc, vert_assoc, e₁, e₂, ← vert_assoc, ← vert_assoc, h, comp_assoc,
    comp_assoc]

/-- The comparison is compatible with products of three factors. -/
theorem boxComp_tensor (F : Hom P P') (G : Hom Q Q') (H : Hom R R') (F' : Hom P' P'')
    (G' : Hom Q' Q'') (H' : Hom R' R'') :
    cell ((boxComp (box F G) H (box F' G') H').hom ≫
        boxMap (boxComp F G F' G').hom (𝟙 (H.comp H'))).1 =
      cell ((boxComp F (box G H) F' (box G' H')).hom ≫
        boxMap (𝟙 (F.comp F')) (boxComp G H G' H').hom).1 := by
  have h := D.comp_tensor F.obj G.obj H.obj F'.obj G'.obj H'.obj
  have h₁ := D.cell_map_comp (D.comp F.obj G.obj F'.obj G'.obj).hom
    (box (F.comp F') (G.comp G')).idem (𝟙 _) (H.comp H').idem
  have h₂ := D.cell_map_comp (𝟙 _) (F.comp F').idem (D.comp G.obj H.obj G'.obj H'.obj).hom
    (box (G.comp G') (H.comp H')).idem
  rw [Category.id_comp] at h₁ h₂
  rw [cell_comp_val, cell_comp_val, cell_boxComp, cell_boxComp, vert_assoc, vert_assoc,
    idem_vert (boxMap (boxComp F G F' G').hom (𝟙 (H.comp H'))),
    idem_vert (boxMap (𝟙 (F.comp F')) (boxComp G H G' H').hom)]
  refine (congrArg (_ ++ ·) h₁).trans (Eq.trans ?_ (congrArg (_ ++ ·) h₂).symm)
  rw [← vert_assoc, ← vert_assoc, h, D.map_assoc]

/-- Composites of products of three factors are associative. -/
theorem box_assoc (F : Hom P P') (G : Hom Q Q') (H : Hom R R') (F' : Hom P' P'')
    (G' : Hom Q' Q'') (H' : Hom R' R'') : cell ((box (box F G) H).comp (box (box F' G') H')).idem =
      cell ((box F (box G H)).comp (box F' (box G' H'))).idem :=
  (cell_comp_idem _ _).trans ((congrArg₂ (· * ·) (D.map_assoc _ _ _) (D.map_assoc _ _ _)).trans
    (cell_comp_idem (box F (box G H)) (box F' (box G' H'))).symm)

end Hom

/-- The comparison is trivial when the second factor on the left is an identity. -/
theorem total_boxComp_one_left {P P' : Summand (D.hom i j)} {Q Q' Q'' : Summand (D.hom j l)}
    (F : Hom P P') (G : Hom Q Q') (G' : Hom Q' Q'') :
    (core (D.hom i l)).total (Hom.boxComp F G (Hom.one P') G').hom =
      (core (D.hom i l)).total (𝟙 (Hom.box F (G.comp G'))) := by
  have h : cell (F.comp (Hom.one P')).idem = cell F.idem := (Hom.cell_comp_idem _ _).trans F.right
  refine total_eq rfl rfl ?_ (D.map_congr h rfl) ?_
  · exact (Hom.cell_comp_idem _ _).trans
      ((D.map_horiz_left_end P'.one_eq _ _ _ _).trans (D.map_congr h rfl))
  · refine (Hom.cell_boxComp _ _ _ _).trans ?_
    rw [D.comp_one_left _ _ P'.one_eq, arr_vert_of (congrArg (D.box · _)
      ((congrArg (F.obj ≫ ·) P'.one_eq).trans (Strict.comp_id F.obj)).symm)]
    exact D.map_congr h rfl

/-- The comparison is trivial when the first factor on the right is an identity. -/
theorem total_boxComp_one_right {P P' P'' : Summand (D.hom i j)} {Q Q' : Summand (D.hom j l)}
    (F : Hom P P') (F' : Hom P' P'') (G' : Hom Q Q') :
    (core (D.hom i l)).total (Hom.boxComp F (Hom.one Q) F' G').hom =
      (core (D.hom i l)).total (𝟙 (Hom.box (F.comp F') G')) := by
  have h : cell ((Hom.one Q).comp G').idem = cell G'.idem := (Hom.cell_comp_idem _ _).trans G'.left
  refine total_eq rfl rfl ?_ (D.map_congr rfl h) ?_
  · exact (Hom.cell_comp_idem _ _).trans
      ((D.map_horiz_right_end Q.one_eq _ _ _ _).trans (D.map_congr rfl h))
  · refine (Hom.cell_boxComp _ _ _ _).trans ?_
    rw [D.comp_one_right _ Q.one_eq, arr_vert_of (congrArg (D.box _)
      ((congrArg (· ≫ G'.obj) Q.one_eq).trans (Strict.id_comp G'.obj)).symm)]
    exact D.map_congr rfl h

variable (D) in
/-- The linear Gray category of the summands of objects and 1-morphisms. -/
def grayCore : GrayCore.{w, u} k ι where
  hom i j := core (D.hom i j)
  unit i := whole (D.unit i)
  tensor := tensor
  box := Hom.box
  map := Hom.boxMap
  map_id _ _ := rfl
  map_comp α α' β β' := Subtype.ext (D.map_comp α.1 α'.1 β.1 β'.1)
  map_add_left α α' β := Subtype.ext (D.map_add_left α.1 α'.1 β.1)
  map_add_right α β β' := Subtype.ext (D.map_add_right α.1 β.1 β'.1)
  map_smul_left c α β := Subtype.ext (D.map_smul_left c α.1 β.1)
  map_smul_right c α β := Subtype.ext (D.map_smul_right c α.1 β.1)
  box_one _ _ := rfl
  comp := Hom.boxComp
  comp_natural := Hom.boxComp_natural
  comp_assoc F G F' G' F'' G'' := total_eq rfl rfl
    (congrArg (fun X : Hom _ _ => cell X.idem) (Hom.comp_assoc _ _ _))
    (congrArg₂ (fun (X : Hom _ _) (Y : Hom _ _) => cell (Hom.box X Y).idem)
      (Hom.comp_assoc F F' F'') (Hom.comp_assoc G G' G''))
    (Hom.boxComp_assoc F G F' G' F'' G'')
  comp_one_left := total_boxComp_one_left
  comp_one_right := total_boxComp_one_right
  unit_map α := total_eq (D.unit_map _) (D.unit_map _) (D.unit_map _) (D.unit_map _)
    (D.unit_map α.1)
  map_unit α := total_eq (D.map_unit _) (D.map_unit _) (D.map_unit _) (D.map_unit _)
    (D.map_unit α.1)
  map_assoc α β γ := total_eq (D.map_assoc _ _ _) (D.map_assoc _ _ _) (D.map_assoc _ _ _)
    (D.map_assoc _ _ _) (D.map_assoc α.1 β.1 γ.1)
  comp_tensor F G H F' G' H' := total_eq (D.map_assoc _ _ _) (D.map_assoc _ _ _)
    (Hom.box_assoc F G H F' G' H') (D.map_assoc _ _ _) (Hom.boxComp_tensor F G H F' G' H')

end Summand

end FurtherProofs.GrayCategories
