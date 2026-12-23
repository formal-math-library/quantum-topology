import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Linear
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.TensorLaws

/-!
# The linear Gray category of coherent sections

## Main definitions

* `GrayDiagram.sections`: the linear Gray category of coherent sections of a diagram of linear Gray
  categories over a category with finitely many connected components.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (GrayBox arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {ι : Type}

namespace GrayDiagram

section

variable (G : GrayBox.{w, u} k ι) {i j l m : ι}

theorem boxInv_eq_one {x x' x'' : G.hom i j} {y y' y'' : G.hom j l} {f : x ⟶ x'} {g : y ⟶ y'}
    {f' : x' ⟶ x''} {g' : y' ⟶ y''} (h : boxComp G f g f' g' = 1) : boxInv G f g f' g' = 1 := by
  simpa [h] using boxComp_boxInv G f g f' g'

/-- The product of two trivial squares on identities is trivial. -/
theorem boxSquare_one {x x₁ : G.hom i j} {y y₁ : G.hom j l} {s : x ⟶ x₁} {s' : y ⟶ y₁}
    {f : x ⟶ x} {f₁ : x₁ ⟶ x₁} {g : y ⟶ y} {g₁ : y₁ ⟶ y₁} (α : f ≫ s ⟶ s ≫ f₁)
    (β : g ≫ s' ⟶ s' ≫ g₁) (hf : f = 𝟙 x) (hf₁ : f₁ = 𝟙 x₁) (hg : g = 𝟙 y) (hg₁ : g₁ = 𝟙 y₁)
    (hα : cell α = 1) (hβ : cell β = 1) : boxSquare G α β = 1 := by
  subst hf hf₁ hg hg₁
  rw [boxSquare, boxComp_id_right, boxInv_eq_one G (boxComp_id_left G _ _ _), cell_map, hα, hβ,
    map_one, map_one, one_mul, one_mul, one_mul]

/-- The product of a square with a trivial square on the unit. -/
theorem boxSquare_unit {x x' x₁ x₁' : G.hom i j} {y y' y₁ y₁' : G.hom j j} {f : x ⟶ x'}
    {f₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁} {t : x' ⟶ x₁'} {g : y ⟶ y'} {g₁ : y₁ ⟶ y₁'} {s' : y ⟶ y₁}
    {t' : y' ⟶ y₁'} (α : f ≫ t ⟶ s ≫ f₁) (β : g ≫ t' ⟶ s' ≫ g₁)
    (hg : arr g = arr (𝟙 (G.unit j))) (hg₁ : arr g₁ = arr (𝟙 (G.unit j)))
    (hs : arr s' = arr (𝟙 (G.unit j))) (ht : arr t' = arr (𝟙 (G.unit j))) (hβ : cell β = 1) :
    boxSquare G α β = cell α := by
  rw [boxSquare_congr G (α' := α) (β' := 𝟙 (𝟙 (G.unit j) ≫ 𝟙 (G.unit j))) rfl hg rfl ht rfl hs rfl
    hg₁ rfl (by rw [hβ, cell_id]), boxSquare, boxComp_id_right, one_mul,
    boxInv_eq_one G (boxComp_id_right G _ _ _), mul_one, cell_map, cell_id, map_one, mul_one,
    boxRight_arr G (g' := 𝟙 (G.unit j)) (by rw [Bicategory.Strict.id_comp]), boxRight_unit]

/-- The product of a trivial square on the unit with a square. -/
theorem unit_boxSquare {x x' x₁ x₁' : G.hom i i} {y y' y₁ y₁' : G.hom i j} {f : x ⟶ x'}
    {f₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁} {t : x' ⟶ x₁'} {g : y ⟶ y'} {g₁ : y₁ ⟶ y₁'} {s' : y ⟶ y₁}
    {t' : y' ⟶ y₁'} (α : f ≫ t ⟶ s ≫ f₁) (β : g ≫ t' ⟶ s' ≫ g₁)
    (hf : arr f = arr (𝟙 (G.unit i))) (hf₁ : arr f₁ = arr (𝟙 (G.unit i)))
    (hs : arr s = arr (𝟙 (G.unit i))) (ht : arr t = arr (𝟙 (G.unit i))) (hα : cell α = 1) :
    boxSquare G α β = cell β := by
  rw [boxSquare_congr G (α' := 𝟙 (𝟙 (G.unit i) ≫ 𝟙 (G.unit i))) (β' := β) hf rfl ht rfl hs rfl hf₁
    rfl (by rw [hα, cell_id]) rfl, boxSquare, boxComp_id_left, one_mul,
    boxInv_eq_one G (boxComp_id_left G _ _ _), mul_one, cell_map, cell_id, map_one, one_mul,
    boxLeft_arr G (f' := 𝟙 (G.unit i)) (by rw [Bicategory.Strict.id_comp]), boxLeft_unit]

theorem arr_box_box {a a' : G.hom i j} {b b' : G.hom j l} {c c' : G.hom l m}
    (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    arr (G.box (G.box f g) h) = arr (G.box f (G.box g h)) := by
  have := G.map_assoc (𝟙 f) (𝟙 g) (𝟙 h)
  rwa [G.map_id, G.map_id, G.map_id, G.map_id] at this

end

variable {D : GrayDiagram.{w, u} k P ι} {i j l m : ι}

section

variable {x x' : (D.hom i j).Section} {y y' : (D.hom j l).Section} {z z' : (D.hom l m).Section}

theorem boxHom_id (x : (D.hom i j).Section) (y : (D.hom j l).Section) :
    boxHom (𝟙 x) (𝟙 y) = 𝟙 (tensor x y) :=
  Section.hom_ext (fun p => (D.box p).box_id _ _) fun {p q} u => by
    refine ((cell_tensorSquare _ _ u).trans (boxSquare_one _ _ _ (act_id _ u _) rfl
      (act_id _ u _) rfl (Section.Hom.cell_id x u) (Section.Hom.cell_id y u))).trans
        (Section.Hom.cell_id (tensor x y) u).symm

theorem arr_act_unit {p q : P} (u : p ⟶ q) :
    arr ((D.hom i i).act u ((𝟙 (D.unit i) : D.unit i ⟶ D.unit i).app p)) =
      arr (𝟙 ((D.box q).unit i)) :=
  (congrArg arr (act_id _ u _)).trans (congrArg (fun a => arr (𝟙 a)) ((D.map u).obj_unit i))

theorem arr_unit_boxHom (f : x ⟶ x') : arr (boxHom (𝟙 (D.unit i)) f) = arr f :=
  Section.arr_ext (unit_tensor x) (unit_tensor x') (fun p => arr_unit_box _ _) fun {p q} u => by
    refine (cell_tensorSquare _ _ u).trans (unit_boxSquare _ _ _ ?_ rfl
      (arr_eqToHom ((D.map u).obj_unit i)) (arr_eqToHom ((D.map u).obj_unit i))
      (Section.Hom.cell_id _ u))
    exact arr_act_unit u

theorem arr_boxHom_unit (f : x ⟶ x') : arr (boxHom f (𝟙 (D.unit j))) = arr f :=
  Section.arr_ext (tensor_unit x) (tensor_unit x') (fun p => arr_box_unit _ _) fun {p q} u => by
    refine (cell_tensorSquare _ _ u).trans (boxSquare_unit _ _ _ ?_ rfl
      (arr_eqToHom ((D.map u).obj_unit j)) (arr_eqToHom ((D.map u).obj_unit j))
      (Section.Hom.cell_id _ u))
    exact arr_act_unit u

theorem arr_boxHom_boxHom (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    arr (boxHom (boxHom f g) h) = arr (boxHom f (boxHom g h)) :=
  Section.arr_ext (tensor_assoc x y z) (tensor_assoc x' y' z')
    (fun p => arr_box_box (D.box p) _ _ _) fun {p q} u => by
    refine (cell_tensorSquare _ _ u).trans (Eq.trans ?_ (cell_tensorSquare _ _ u).symm)
    refine (boxSquare_congr (D.box q) (α' := (boxSquareIso (D.box q) (f.naturality u)
      (g.naturality u)).hom) ?_ rfl ?_ rfl ?_ rfl rfl rfl ?_ rfl).trans
        ((boxSquare_assoc (D.box q) (f.naturality u) (g.naturality u) (h.naturality u)).trans
          (boxSquare_congr (D.box q) rfl ?_ rfl ?_ rfl ?_ rfl rfl rfl ?_))
    · exact arr_act_box D u _ _
    · exact arr_tensor_map x' y' u
    · exact arr_tensor_map x y u
    · exact cell_castIso _ _ _
    · exact (arr_act_box D u _ _).symm
    · exact (arr_tensor_map y' z' u).symm
    · exact (arr_tensor_map y z u).symm
    · exact (cell_castIso _ _ _).symm

variable {x'' x₃ : (D.hom i j).Section} {y'' y₃ : (D.hom j l).Section} {z'' : (D.hom l m).Section}

theorem boxCompIso_assoc (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') (f'' : x'' ⟶ x₃)
    (g'' : y'' ⟶ y₃) :
    GrayCategories.cell (boxCompIso f g f' g').hom * arr (boxHom f'' g'') ++
        GrayCategories.cell (boxCompIso (f ≫ f') (g ≫ g') f'' g'').hom =
      arr (boxHom f g) * GrayCategories.cell (boxCompIso f' g' f'' g'').hom ++
        GrayCategories.cell (boxCompIso f g (f' ≫ f'') (g' ≫ g'')).hom := by
  rw [← GrayCategories.cell_whiskerRight, ← GrayCategories.cell_whiskerLeft,
    ← GrayCategories.cell_comp, ← GrayCategories.cell_comp]
  refine Section.cell_ext (by rw [Bicategory.Strict.assoc]) (by rw [Bicategory.Strict.assoc,
    Bicategory.Strict.assoc]) fun p => ?_
  have h := (D.box p).comp_assoc (f.app p) (g.app p) (f'.app p) (g'.app p) (f''.app p) (g''.app p)
  rw [← GrayCategories.cell_whiskerRight, ← GrayCategories.cell_whiskerLeft,
    ← GrayCategories.cell_comp, ← GrayCategories.cell_comp] at h
  exact cell_of_cell h

theorem boxCompIso_id_left (f : x ⟶ x') (g : y ⟶ y') (g' : y' ⟶ y'') :
    GrayCategories.cell (boxCompIso f g (𝟙 x') g').hom = arr (boxHom f (g ≫ g')) := by
  refine (Section.cell_eq_arr fun p => ((D.box p).comp_id_left _ _ _).trans ?_).trans
    (by rw [Bicategory.Strict.comp_id])
  exact arr_box_congr _ (congrArg arr (Bicategory.Strict.comp_id _).symm) rfl

theorem boxCompIso_id_right (f : x ⟶ x') (f' : x' ⟶ x'') (g' : y ⟶ y') :
    GrayCategories.cell (boxCompIso f (𝟙 y) f' g').hom = arr (boxHom (f ≫ f') g') := by
  refine (Section.cell_eq_arr fun p => ((D.box p).comp_id_right _ _ _).trans ?_).trans
    (by rw [Bicategory.Strict.id_comp])
  exact arr_box_congr _ rfl (congrArg arr (Bicategory.Strict.id_comp _).symm)

theorem boxCompIso_tensor (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') (f' : x' ⟶ x'') (g' : y' ⟶ y'')
    (h' : z' ⟶ z'') :
    GrayCategories.cell (boxCompIso (boxHom f g) h (boxHom f' g') h').hom ++
        GrayCategories.cell (boxMap (boxCompIso f g f' g').hom (𝟙 (h ≫ h'))) =
      GrayCategories.cell (boxCompIso f (boxHom g h) f' (boxHom g' h')).hom ++
        GrayCategories.cell (boxMap (𝟙 (f ≫ f')) (boxCompIso g h g' h').hom) := by
  rw [← GrayCategories.cell_comp, ← GrayCategories.cell_comp]
  refine Section.cell_ext ?_ (arr_boxHom_boxHom _ _ _) fun p => ?_
  · rw [arr_comp, arr_comp, arr_boxHom_boxHom, arr_boxHom_boxHom]
  · have e := (D.box p).comp_tensor (f.app p) (g.app p) (h.app p) (f'.app p) (g'.app p) (h'.app p)
    rw [← GrayCategories.cell_comp, ← GrayCategories.cell_comp] at e
    exact cell_of_cell e

end

variable (D) in
/-- The linear Gray category of coherent sections. -/
def sections [Finite (ConnectedComponents P)] : GrayBox.{w, u} k ι where
  hom i j := (D.hom i j).sections
  unit := D.unit
  tensor x y := tensor x y
  box f g := boxHom f g
  map α β := boxMap α β
  map_id _ _ := Section.hom₂_ext fun p => (D.box p).map_id _ _
  map_comp _ _ _ _ := Section.hom₂_ext fun p => (D.box p).map_comp _ _ _ _
  map_add_left _ _ _ := Section.hom₂_ext fun p => (D.box p).map_add_left _ _ _
  map_add_right _ _ _ := Section.hom₂_ext fun p => (D.box p).map_add_right _ _ _
  map_smul_left _ _ _ := Section.hom₂_ext fun p => (D.box p).map_smul_left _ _ _
  map_smul_right _ _ _ := Section.hom₂_ext fun p => (D.box p).map_smul_right _ _ _
  box_id x y := boxHom_id x y
  comp f g f' g' := boxCompIso f g f' g'
  comp_natural _ _ _ _ := Section.hom₂_ext fun p => (D.box p).comp_natural _ _ _ _
  comp_assoc f g f' g' f'' g'' := boxCompIso_assoc f g f' g' f'' g''
  comp_id_left f g g' := boxCompIso_id_left f g g'
  comp_id_right f f' g' := boxCompIso_id_right f f' g'
  unit_map _ := Section.cell_ext (arr_unit_boxHom _) (arr_unit_boxHom _) fun p =>
    cell_of_cell ((D.box p).unit_map _)
  map_unit _ := Section.cell_ext (arr_boxHom_unit _) (arr_boxHom_unit _) fun p =>
    cell_of_cell ((D.box p).map_unit _)
  map_assoc _ _ _ := Section.cell_ext (arr_boxHom_boxHom _ _ _) (arr_boxHom_boxHom _ _ _) fun p =>
    cell_of_cell ((D.box p).map_assoc _ _ _)
  comp_tensor f g h f' g' h' := boxCompIso_tensor f g h f' g' h'

end GrayDiagram

end FurtherProofs.CoherentSections
