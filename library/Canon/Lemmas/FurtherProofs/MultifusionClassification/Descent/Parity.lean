import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Shift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Unit

/-!
# The parity of coherent sections

Let an involution `τ` of the identity functor of the index category act trivially on a diagram of
2-categories. Then the comparisons of a coherent section along `τ` are an involution of it, its
*parity*, which commutes with all 1-morphisms.

## Main definitions

* `TwoDiagram.Section.parity`: the parity of a coherent section;
* `TwoDiagram.Section.parityComp`: it is an involution;
* `TwoDiagram.Section.parityIso`: it commutes with 1-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}
  {τ : IdInvolution P}

namespace TwoDiagram

variable (D τ) in
/-- An involution acts trivially on a diagram. -/
def ActsTrivially : Prop :=
  ∀ (p : P) {a b : D.cat p} {f g : a ⟶ b} (η : f ⟶ g),
    GrayCategories.cell (D.act₂ (τ.app p) η) = GrayCategories.cell η

namespace ActsTrivially

variable (hD : D.ActsTrivially τ) {p : P}

include hD

theorem onObj (a : D.cat p) : D.onObj (τ.app p) a = a := (cell_eq_iff.1 (hD p (𝟙 (𝟙 a)))).1

theorem arr_act {a b : D.cat p} (f : a ⟶ b) : arr (D.act (τ.app p) f) = arr f := by
  have h := hD p (𝟙 f)
  rwa [act₂_id] at h

theorem left_act {a b : D.cat p} (f : a ⟶ b) : left (D.act (τ.app p) f) = left f :=
  left_arr (hD.arr_act f)

theorem cell_act₂ {a b : D.cat p} {f g : a ⟶ b} (η : f ⟶ g) :
    cell (D.act₂ (τ.app p) η) = cell η := cell_of_cell (hD p η)

end ActsTrivially

namespace Section

variable (hD : D.ActsTrivially τ) (x : D.Section)

/-- The comparison along the involution. -/
def parityMap (p : P) : x.obj p ⟶ x.obj p := eqToHom (hD.onObj _).symm ≫ x.map (τ.app p)

theorem arr_parityMap (p : P) : arr (x.parityMap hD p) = arr (x.map (τ.app p)) :=
  arr_eqToHom_comp _ _

/-- The square of the parity. -/
def paritySquare {p q : P} (u : p ⟶ q) :
    D.act u (x.parityMap hD p) ≫ x.map u ≅ x.map u ≫ x.parityMap hD q :=
  castIso (by rw [arr_comp, arr_comp, arr_act_congr D u (x.arr_parityMap hD p)])
    (by rw [arr_comp, arr_eqToHom_comp, arr_comp, hD.arr_act, arr_parityMap])
    (x.square (τ.naturality u).symm)

theorem heq_paritySquare {p q : P} (u : p ⟶ q) : GrayCategories.cell (x.paritySquare hD u).hom =
    GrayCategories.cell (x.square (τ.naturality u).symm).hom := castIso_heq _ _ _

theorem cell_paritySquare {p q : P} (u : p ⟶ q) : cell (x.paritySquare hD u).hom =
    cell (x.comp (τ.app p) u).hom * cell (x.comp u (τ.app q)).inv :=
  (cell_castIso _ _ _).trans (x.cell_square _)

/-- The parity of a coherent section. -/
def parity : x ⟶ x where
  app := x.parityMap hD
  naturality u := x.paritySquare hD u
  comp {p q r} u v := by
    have h := x.cell_square_comp (τ.naturality u).symm (τ.naturality v).symm
      (τ.naturality (u ≫ v)).symm
    rw [left_arr (arr_act_congr D v (hD.arr_act _)), hD.cell_act₂,
      ← right_arr (x.arr_parityMap hD r)] at h
    rw [left_arr (arr_act_congr D v (arr_act_congr D u (x.arr_parityMap hD p))),
      cell_of_cell (x.heq_paritySquare hD (u ≫ v)), cell_of_cell (x.heq_paritySquare hD v),
      cell_of_cell (cell_act₂_congr D v (x.heq_paritySquare hD u))]
    exact h

variable (p : P) in
/-- The square of the comparison along the involution is trivial. -/
noncomputable def parityMapIso : x.parityMap hD p ≫ x.parityMap hD p ≅ 𝟙 (x.obj p) :=
  castIso (by rw [arr_comp, arr_comp, arr_parityMap, hD.arr_act])
      (by rw [arr_eqToHom_comp, arr_eqToHom_comp, x.arr_map_congr (τ.square p)])
      (x.comp (τ.app p) (τ.app p)) ≪≫
    castIso (arr_eqToHom_comp (D.onObj_id p _).symm _) (arr_eqToHom _).symm (x.unitIso p)

theorem cell_parityMapIso (p : P) : cell (x.parityMapIso hD p).hom =
    cell (x.comp (τ.app p) (τ.app p)).hom * cell (x.unitIso p).hom := by
  rw [parityMapIso, Iso.trans_hom, cell_comp, cell_castIso, cell_castIso]

theorem left_parityMapIso {p q : P} (u : q ⟶ p) :
    left (x.map u) (cell (x.parityMapIso hD p).hom) =
      right (x.map (τ.app p)) (cell (x.comp u (τ.app p)).hom) *
        cell (x.comp (u ≫ τ.app p) (τ.app p)).hom := by
  have h := x.assoc u (τ.app p) (τ.app p)
  rw [hD.cell_act₂, hD.left_act, hD.left_act] at h
  rw [cell_parityMapIso, map_mul, ← cell_comp_id, h,
    cell_of_cell (x.cell_comp_congr rfl (τ.square p))]

theorem right_parityMapIso {p q : P} (u : p ⟶ q) :
    right (x.map u) (cell (D.act₂ u (x.parityMapIso hD p).hom)) =
      left (D.act u (x.map (τ.app p))) (cell (x.comp (τ.app p) u).hom) *
        cell (x.comp (τ.app p) (τ.app p ≫ u)).hom := by
  have h := x.assoc (τ.app p) (τ.app p) u
  rw [left_arr (arr_act_congr D u (hD.arr_act _))] at h
  rw [← mapFun_fn_cell, cell_parityMapIso, map_mul, map_mul, mapFun_fn_cell, mapFun_fn_cell,
    ← cell_id_comp, ← h, cell_of_cell (x.cell_comp_congr (τ.square p) rfl)]

/-- The parity is an involution. -/
noncomputable def parityComp : x.parity hD ≫ x.parity hD ≅ 𝟙 x :=
  isoOfCells (x.parityMapIso hD) fun {p q} u => by
    have h := x.assoc (τ.app p) u (τ.app q)
    have h₁ := Hom.cell_comp₁ (x.parity hD) (x.parity hD) u
    have h₂ : cell ((x.parity hD).naturality u).hom =
        cell (x.comp (τ.app p) u).hom * cell (x.comp u (τ.app q)).inv := x.cell_paritySquare hD u
    have h₃ : left (D.act u ((x.parity hD).app p)) = left (D.act u (x.map (τ.app p))) :=
      left_arr (arr_act_congr D u (x.arr_parityMap hD p))
    have h₄ : right ((x.parity hD).app q) = right (x.map (τ.app q)) :=
      right_arr (x.arr_parityMap hD q)
    rw [h₂, h₃, h₄] at h₁
    refine (congrArg₂ (fun a b => a * b) (x.right_parityMapIso hD u) (Hom.cell_id x u)).trans
      (Eq.trans ?_ (congrArg₂ (fun a b => a * b) h₁ (x.left_parityMapIso hD u)).symm)
    have e₁ : right (x.map (τ.app q)) (cell (x.comp u (τ.app q)).inv) *
        right (x.map (τ.app q)) (cell (x.comp u (τ.app q)).hom) = 1 := by
      rw [← map_mul, cell_inv_hom, map_one]
    have e₂ : left (D.act u (x.map (τ.app p))) (cell (x.comp u (τ.app q)).inv) *
        left (D.act u (x.map (τ.app p))) (cell (x.comp u (τ.app q)).hom) = 1 := by
      rw [← map_mul, cell_inv_hom, map_one]
    rw [hD.cell_act₂, left_arr (hD.arr_act _),
      cell_of_cell (x.cell_comp_congr (τ.naturality u).symm rfl),
      cell_of_cell (x.cell_comp_congr rfl (τ.naturality u))] at h
    rw [mul_one, map_mul, map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (right _ (cell (x.comp u (τ.app q)).inv)), e₁, one_mul, h,
      ← mul_assoc _ _ (cell (x.comp _ (_ ≫ _)).hom), e₂, one_mul]

/-- The two ways to contract the cube of the parity agree. -/
theorem parityComp_whiskerRight : (x.parityComp hD).hom ▷ x.parity hD ≫ (λ_ (x.parity hD)).hom =
    (α_ _ _ _).hom ≫ x.parity hD ◁ (x.parityComp hD).hom ≫ (ρ_ (x.parity hD)).hom := by
  refine hom₂_ext fun p => cell_injective ?_
  change cell ((x.parityMapIso hD p).hom ▷ x.parityMap hD p ≫ (λ_ (x.parityMap hD p)).hom) =
    cell ((α_ _ _ _).hom ≫ x.parityMap hD p ◁ (x.parityMapIso hD p).hom ≫
      (ρ_ (x.parityMap hD p)).hom)
  have h := x.assoc (τ.app p) (τ.app p) (τ.app p)
  have h₁ := x.left_parityMapIso hD (τ.app p)
  have h₂ := x.right_parityMapIso hD (τ.app p)
  rw [hD.cell_act₂, hD.left_act] at h h₂
  rw [hD.left_act, ← h₁, ← h₂] at h
  rw [cell_comp, cell_comp, cell_comp, cell_leftUnitor_hom, cell_rightUnitor_hom,
    cell_associator_hom, mul_one, one_mul, mul_one, ← left_cell, ← right_cell,
    left_arr (x.arr_parityMap hD p), right_arr (x.arr_parityMap hD p), h]

variable {x} {y : D.Section} (f : x ⟶ y)

/-- The component of the parity commutes with 1-morphisms. -/
def parityAppIso (p : P) : f.app p ≫ y.parityMap hD p ≅ x.parityMap hD p ≫ f.app p :=
  castIso (by rw [arr_comp, arr_comp, arr_parityMap, hD.arr_act])
    (by rw [arr_comp, arr_comp, arr_parityMap]) (f.naturality (τ.app p))

theorem heq_parityAppIso (p : P) : GrayCategories.cell (parityAppIso hD f p).hom =
    GrayCategories.cell (f.naturality (τ.app p)).hom := castIso_heq _ _ _

/-- The parity commutes with 1-morphisms. -/
def parityIso : f ≫ y.parity hD ≅ x.parity hD ≫ f :=
  isoOfCells (parityAppIso hD f) fun {p q} u => by
    have h := f.cell_square (τ.naturality u).symm
    have h₁ := Hom.cell_comp₁ (x.parity hD) f u
    have h₂ := Hom.cell_comp₁ f (y.parity hD) u
    have h₃ {x : D.Section} : cell ((x.parity hD).naturality u).hom =
        cell (x.square (τ.naturality u).symm).hom := cell_of_cell (x.heq_paritySquare hD u)
    have h₄ : left (D.act u ((x.parity hD).app p)) = left (D.act u (x.map (τ.app p))) :=
      left_arr (arr_act_congr D u (x.arr_parityMap hD p))
    have h₅ : right ((y.parity hD).app q) = right (y.map (τ.app q)) :=
      right_arr (y.arr_parityMap hD q)
    rw [h₃, h₄] at h₁
    rw [h₃, h₅] at h₂
    rw [left_arr (arr_act_congr D u (hD.arr_act _)), hD.cell_act₂, hD.left_act, ← h₁, ← h₂,
      ← cell_of_cell (cell_act₂_congr D u (heq_parityAppIso hD f p)),
      ← cell_of_cell (heq_parityAppIso hD f q)] at h
    exact h

theorem Hom.left_parityMapIso (p : P) : left (f.app p) (cell (y.parityMapIso hD p).hom) =
    right (y.map (τ.app p)) (cell (f.naturality (τ.app p)).hom) *
      left (x.map (τ.app p)) (cell (f.naturality (τ.app p)).hom) *
        right (f.app p) (cell (x.parityMapIso hD p).hom) := by
  have h := f.comp (τ.app p) (τ.app p)
  rw [cell_of_cell (f.cell_naturality_congr (τ.square p)), hD.left_act, hD.left_act, hD.left_act,
    hD.cell_act₂] at h
  rw [cell_parityMapIso, cell_parityMapIso, map_mul, map_mul, f.cell_unitIso, ← mul_assoc, h,
    mul_assoc]

end Section

end TwoDiagram

end FurtherProofs.CoherentSections
