import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Parity
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Components

/-!
# Coherent sections with a trivial parity

If the parity of a coherent section is trivial, its comparisons along the morphisms of an orbit of
the involution are isomorphic, and the isomorphisms are compatible with composition.

## Main definitions

* `TwoDiagram.Section.orbitIso`: the isomorphisms.
-/

universe w u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp)

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P]

namespace TwoDiagram.Section

section

variable {D : TwoDiagram.{w, u} k P} {τ : IdInvolution P} {hD : D.ActsTrivially τ} {x : D.Section}
  (t : x.parity hD ≅ 𝟙 x) {p q r : P} (u : p ⟶ q) (v : q ⟶ r)

/-- The components of a trivialisation of the parity. -/
def trivialIso (p : P) : x.parityMap hD p ≅ 𝟙 (x.obj p) where
  hom := t.hom.app p
  inv := t.inv.app p
  hom_inv_id := congrArg (fun η => Hom₂.app η p) t.hom_inv_id
  inv_hom_id := congrArg (fun η => Hom₂.app η p) t.inv_hom_id

/-- The comparisons along the morphisms of an orbit are isomorphic. -/
def orbitIso : eqToHom (by rw [D.onObj_comp, hD.onObj]) ≫ x.map (u ≫ τ.app q) ≅ x.map u :=
  (castIso (by rw [arr_eqToHom_comp, arr_eqToHom_comp])
    (by rw [arr_comp, arr_comp, arr_parityMap, hD.arr_act]) (x.comp u (τ.app q)).symm :
      _ ≅ x.map u ≫ x.parityMap hD q) ≪≫ whiskerLeftIso _ (trivialIso t q) ≪≫ ρ_ _

theorem cell_orbitIso : cell (orbitIso t u).hom =
    cell (x.comp u (τ.app q)).inv * left (x.map u) (cell (trivialIso t q).hom) := by
  rw [orbitIso, Iso.trans_hom, Iso.trans_hom, cell_comp, cell_comp, cell_castIso,
    cell_rightUnitor_hom, mul_one, whiskerLeftIso_hom, ← left_cell, Iso.symm_hom]

theorem cell_parity_trivial : right (x.map u) (cell (D.act₂ u (trivialIso t p).hom)) =
    cell (x.comp (τ.app p) u).hom * cell (orbitIso t u).hom := by
  have h := t.hom.cell_naturality u
  have h₁ : cell ((𝟙 x : x ⟶ x).naturality u).hom = 1 := Hom.cell_id x u
  have h₂ : cell ((x.parity hD).naturality u).hom =
    cell (x.comp (τ.app p) u).hom * cell (x.comp u (τ.app q)).inv := x.cell_paritySquare hD u
  rw [h₁, mul_one, h₂, mul_assoc] at h
  rw [cell_orbitIso]
  exact h

theorem exchange_trivialIso {a : D.cat q} {f f' : a ⟶ x.obj q} (η : f ⟶ f') :
    left f (cell (trivialIso t q).hom) * cell η =
      right (x.map (τ.app q)) (cell η) * left f' (cell (trivialIso t q).hom) := by
  have h := exchange η (trivialIso t q).hom
  rwa [right_id_cell, right_arr (x.arr_parityMap hD q)] at h

theorem cell_orbitIso_mul
    (ht : x.parity hD ◁ t.hom ≫ (ρ_ _).hom ≫ t.hom = (x.parityComp hD).hom) :
    cell (orbitIso t (u ≫ τ.app q)).hom * cell (orbitIso t u).hom = 1 := by
  have h₁ : left (x.map (τ.app q)) (cell (trivialIso t q).hom) * cell (trivialIso t q).hom =
      cell (x.parityMapIso hD q).hom := by
    have h := congrArg (fun η => cell (Hom₂.app η q)) ht
    simp only [cell_app_comp, cell_app_whiskerLeft, cell_app_rightUnitor_hom, one_mul] at h
    rw [← left_arr (x.arr_parityMap hD q)]
    exact h
  have h₂ := exchange_trivialIso t (x.comp u (τ.app q)).inv
  have h₃ := x.left_parityMapIso hD u
  rw [left_eqToHom_comp, left_comp_apply, hD.left_act] at h₂
  rw [cell_orbitIso, cell_orbitIso, mul_assoc, ← mul_assoc (left _ _), h₂, mul_assoc, ← map_mul,
    h₁, h₃, ← mul_assoc (right _ _), ← map_mul, cell_inv_hom, map_one, one_mul, cell_inv_hom]

theorem left_orbitIso : left (D.act v (x.map u)) (cell (orbitIso t v).hom) *
    cell (x.comp u v).hom = cell (x.comp u (v ≫ τ.app r)).hom * cell (orbitIso t (u ≫ v)).hom := by
  have h := x.assoc u v (τ.app r)
  have h₁ := exchange_trivialIso t (x.comp u v).hom
  rw [left_eqToHom_comp, left_comp_apply] at h₁
  rw [hD.cell_act₂, hD.left_act] at h
  rw [cell_orbitIso, cell_orbitIso, map_mul, mul_assoc, h₁]
  exact mul_mul_eq (mul_swap h.symm (by rw [← map_mul, cell_inv_hom, map_one]) (cell_hom_inv _)) _

theorem right_orbitIso : right (x.map v) (cell (D.act₂ v (orbitIso t u).hom)) *
    cell (x.comp u v).hom = cell (x.comp (u ≫ τ.app q) v).hom * cell (orbitIso t (u ≫ v)).hom := by
  have h := x.assoc u (τ.app q) v
  have h₁ := left_orbitIso t u v
  rw [left_arr (arr_act_congr D v (hD.arr_act _))] at h
  have h₂ : right (x.map v) (cell (D.act₂ v (x.comp u (τ.app q)).inv)) *
      right (x.map v) (cell (D.act₂ v (x.comp u (τ.app q)).hom)) = 1 := by
    rw [← map_mul, ← mapFun_fn_cell, ← mapFun_fn_cell, ← map_mul, cell_inv_hom, map_one, map_one]
  rw [← mapFun_fn_cell, cell_orbitIso, map_mul, mapFun_fn_left, mapFun_fn_cell, map_mul,
    ← left_right_apply, cell_parity_trivial, map_mul, mul_assoc, mul_assoc, h₁,
    cell_of_cell (x.cell_comp_congr rfl (τ.naturality v)), ← mul_assoc (left _ _), ← h, mul_assoc,
    ← mul_assoc, h₂, one_mul]

end

end TwoDiagram.Section

end FurtherProofs.CoherentSections
