import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Box
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Ext

/-!
# Products of coherent sections are associative and unital
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (GrayBox arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {ι : Type}

namespace GrayDiagram

variable (D : GrayDiagram.{w, u} k P ι) {i j l m : ι}

/-- The unit section. -/
@[reducible]
def unit (i : ι) : (D.hom i i).Section where
  obj p := (D.box p).unit i
  map u := eqToHom ((D.map u).obj_unit i)
  isEquivalence u := isEquivalence_eqToHom _
  comp u v := eqToIso (by rw [act_eqToHom, eqToHom_trans, eqToHom_trans])
  assoc u v w := by
    rw [eqToIso.hom, eqToIso.hom, eqToIso.hom, eqToIso.hom, cell_eqToHom, cell_eqToHom,
      cell_eqToHom, map_one, cell_act₂_eqToHom, map_one]

variable {D}

theorem arr_act_tensor_map (x : (D.hom i j).Section) (y : (D.hom j l).Section) {p q r : P}
    (u : p ⟶ q) (v : q ⟶ r) : arr ((D.hom i l).act v ((tensor x y).map u)) =
      arr ((D.box r).box ((D.hom i j).act v (x.map u)) ((D.hom j l).act v (y.map u))) :=
  (arr_act_congr _ v (arr_tensor_map x y u)).trans (arr_act_box D v _ _)

theorem arr_tensor_map_comp (x : (D.hom i j).Section) (y : (D.hom j l).Section) {p q r : P}
    (u : p ⟶ q) (v : q ⟶ r) :
    arr (eqToHom ((D.hom i l).onObj_comp u v ((tensor x y).obj p)).symm ≫
        (tensor x y).map (u ≫ v)) =
      arr ((D.box r).box (eqToHom ((D.hom i j).onObj_comp u v (x.obj p)).symm ≫ x.map (u ≫ v))
        (eqToHom ((D.hom j l).onObj_comp u v (y.obj p)).symm ≫ y.map (u ≫ v))) := by
  rw [arr_eqToHom_comp, arr_tensor_map]
  exact arr_box_congr _ (arr_eqToHom_comp _ _).symm (arr_eqToHom_comp _ _).symm

theorem tensor_assoc (x : (D.hom i j).Section) (y : (D.hom j l).Section) (z : (D.hom l m).Section) :
    tensor (tensor x y) z = tensor x (tensor y z) := by
  have h (G : GrayBox.{w, u} k ι) {a a' : G.hom i j} {b b' : G.hom j l} {c c' : G.hom l m}
      (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
      arr (G.box (G.box f g) h) = arr (G.box f (G.box g h)) := by
    have := G.map_assoc (𝟙 f) (𝟙 g) (𝟙 h)
    rwa [G.map_id, G.map_id, G.map_id, G.map_id] at this
  refine Section.ext_arr (fun {p q} u => ?_) fun {p q r} u v => ?_
  · rw [arr_tensor_map, arr_tensor_map, arr_box_congr _ (arr_tensor_map x y u) rfl,
      arr_box_congr _ rfl (arr_tensor_map y z u), h]
  · refine (cell_tensor_comp _ _ u v).trans (Eq.trans ?_ (cell_tensor_comp _ _ u v).symm)
    exact (boxTriangle_congr (D.box r) (arr_act_tensor_map x y u v) (arr_tensor_map x y v)
      (arr_tensor_map_comp x y u v) rfl rfl rfl (cell_castIso _ _ _) rfl).trans
        ((boxTriangle_assoc (D.box r) (x.comp u v) (y.comp u v) (z.comp u v)).trans
          (boxTriangle_congr (D.box r) rfl rfl rfl (arr_act_tensor_map y z u v).symm
            (arr_tensor_map y z v).symm (arr_tensor_map_comp y z u v).symm rfl
            (cell_castIso _ _ _).symm))

theorem arr_box_unit (G : GrayBox.{w, u} k ι) {a a' : G.hom i j} (f : a ⟶ a') :
    arr (G.box f (𝟙 (G.unit j))) = arr f := by
  rw [G.arr_box, G.map_unit]

theorem arr_unit_box (G : GrayBox.{w, u} k ι) {a a' : G.hom i j} (f : a ⟶ a') :
    arr (G.box (𝟙 (G.unit i)) f) = arr f := by
  rw [G.arr_box, G.unit_map]

theorem boxTriangle_unit (G : GrayBox.{w, u} k ι) {x₀ x₁ x₂ : G.hom i j} {y₀ y₁ y₂ : G.hom j j}
    {s₁ : x₀ ⟶ x₁} {s₂ : x₁ ⟶ x₂} {s : x₀ ⟶ x₂} {t₁ : y₀ ⟶ y₁} {t₂ : y₁ ⟶ y₂} {t : y₀ ⟶ y₂}
    (σ : s₁ ≫ s₂ ⟶ s) (τ : t₁ ≫ t₂ ⟶ t) (h₁ : arr t₁ = arr (𝟙 (G.unit j)))
    (h₂ : arr t₂ = arr (𝟙 (G.unit j))) (h : arr t = arr (𝟙 (G.unit j))) (hτ : cell τ = 1) :
    boxTriangle G σ τ = cell σ := by
  rw [boxTriangle_congr G (σ' := σ) (τ' := (λ_ (𝟙 (G.unit j))).hom) rfl rfl rfl h₁ h₂ h rfl
    (by rw [hτ, cell_leftUnitor_hom]), boxTriangle, boxComp_id_right, one_mul, cell_map,
    cell_leftUnitor_hom, map_one, mul_one, boxRight_arr G (g' := 𝟙 (G.unit j))
      (by rw [Bicategory.Strict.id_comp]), boxRight_unit]

theorem unit_boxTriangle (G : GrayBox.{w, u} k ι) {x₀ x₁ x₂ : G.hom i i} {y₀ y₁ y₂ : G.hom i j}
    {s₁ : x₀ ⟶ x₁} {s₂ : x₁ ⟶ x₂} {s : x₀ ⟶ x₂} {t₁ : y₀ ⟶ y₁} {t₂ : y₁ ⟶ y₂} {t : y₀ ⟶ y₂}
    (σ : s₁ ≫ s₂ ⟶ s) (τ : t₁ ≫ t₂ ⟶ t) (h₁ : arr s₁ = arr (𝟙 (G.unit i)))
    (h₂ : arr s₂ = arr (𝟙 (G.unit i))) (h : arr s = arr (𝟙 (G.unit i))) (hσ : cell σ = 1) :
    boxTriangle G σ τ = cell τ := by
  rw [boxTriangle_congr G (σ' := (λ_ (𝟙 (G.unit i))).hom) (τ' := τ) h₁ h₂ h rfl rfl rfl
    (by rw [hσ, cell_leftUnitor_hom]) rfl, boxTriangle, boxComp_id_left, one_mul, cell_map,
    cell_leftUnitor_hom, map_one, one_mul, boxLeft_unit]

theorem cell_unit_comp {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    cell ((D.unit i).comp u v).hom = 1 := by
  rw [eqToIso.hom, cell_eqToHom]

theorem tensor_unit (x : (D.hom i j).Section) : tensor x (D.unit j) = x := by
  refine Section.ext_arr (fun {p q} u => ?_) fun {p q r} u v => ?_
  · rw [arr_tensor_map, arr_box_congr _ rfl (arr_eqToHom _), arr_box_unit]
  · refine (cell_tensor_comp _ _ u v).trans (boxTriangle_unit _ _ _ ?_ ?_ ?_
      (cell_unit_comp u v))
    · rw [act_eqToHom, arr_eqToHom]
      exact congrArg (fun a => arr (𝟙 a)) ((D.map v).obj_unit _)
    · rw [arr_eqToHom]
    · rw [arr_eqToHom_comp, arr_eqToHom]

theorem unit_tensor (x : (D.hom i j).Section) : tensor (D.unit i) x = x := by
  refine Section.ext_arr (fun {p q} u => ?_) fun {p q r} u v => ?_
  · rw [arr_tensor_map, arr_box_congr _ (arr_eqToHom _) rfl, arr_unit_box]
  · refine (cell_tensor_comp _ _ u v).trans (unit_boxTriangle _ _ _ ?_ ?_ ?_
      (cell_unit_comp u v))
    · rw [act_eqToHom, arr_eqToHom]
      exact congrArg (fun a => arr (𝟙 a)) ((D.map v).obj_unit _)
    · rw [arr_eqToHom]
    · rw [arr_eqToHom_comp, arr_eqToHom]

end GrayDiagram

end FurtherProofs.CoherentSections
