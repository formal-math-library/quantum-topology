/-
Modifications of words of free modules over algebroids with one element.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.Cores
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Modifications
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.UnitValues

/-!
# Values of transformations of words

Let 2-morphisms between values of homomorphisms of free modules over some algebroids with one
element be maps of modules.  Then 2-morphisms between values of transformations of words are
modifications.

## Main definitions

* `Algebroid.IsFull A hA`: 2-morphisms are maps of modules, and the evaluation has a free section.

## Main results

* `Algebroid.IsFull.exists_modification`: 2-morphisms are modifications.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun)

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {ι : Type}

/-- Naturality at the second factor of a composite if whiskering with the first is faithful. -/
theorem ActedFamily.IsNaturalAt.of_comp_of_faithful {Q : Type u} [Quiver.{u} Q]
    {M : ActedFamily.{w, u} k ι Q} {i j : ι} {U V : M.Fun i j} {F F' : Trans U V}
    {Γ : ∀ x, F.app x ⟶ F'.app x} {x y z : M.hom j} {p : x ⟶ y} {q : y ⟶ z}
    (hp : IsNaturalAt Γ p) (h : IsNaturalAt Γ (p ≫ q))
    (hU : ∀ {f g : U.obj y ⟶ V.obj z} (θ κ : f ⟶ g), U.arrow p ◁ θ = U.arrow p ◁ κ → θ = κ) :
    IsNaturalAt Γ q := by
  rw [IsNaturalAt, F.nat_comp, F'.nat_comp, V.fn.map_comp, U.fn.map_comp, Cells.right_comp_apply,
    Cells.left_comp_apply, ← mul_assoc, ← map_mul, hp, map_mul, mul_assoc, mul_assoc,
    ← Cells.left_right_apply, ← map_mul, ← map_mul] at h
  have h' := ((CoherentSections.isUnit_cell (F.nat p)).map _).mul_left_cancel h
  rw [Cells.right_cell, Cells.left_cell, ← Cells.cell_comp, ← Cells.cell_comp, Cells.left_cell,
    Cells.left_cell] at h'
  rw [IsNaturalAt, Cells.right_cell, Cells.left_cell, ← Cells.cell_comp, ← Cells.cell_comp,
    hU _ _ (Cells.cell_injective h')]

namespace Algebroid

open ModuleHom

section

variable {G : ι → Type u} {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent} {i j : ι}
  {U V : (moduleFamily hA).Fun i j}

/-- The components of a transformation are products with those at free modules of rank one. -/
theorem arr_app_free (F : ActedFamily.Trans U V) (X : (moduleFamily hA).hom j) (g : G i) :
    arr (ModuleHom.app (F.app X) g) =
      rightArr D X.2 (arr (ModuleHom.app (F.app (X.1, D.unit 0)) g)) := by
  have e : arr (F.app X) = arr ((((moduleFamily hA).fn X.2).map _ _).obj
      (F.app (X.1, D.unit 0))) :=
    (congrArg (fun Y => arr (F.app Y)) (congrArg (Prod.mk X.1) (D.unit_tensor X.2).symm)).trans
      (arr_eq_of_heq (U.obj_act X.2 (X.1, D.unit 0)) (V.obj_act X.2 (X.1, D.unit 0))
        (F.app_act X.2 (X.1, D.unit 0)))
  exact (congrArg (mapArr (valueFun (hA i) g)) e).trans (ModuleHom.arr_actApp X.2 _ g)

/-- The extension of 2-morphisms is natural at free left modules of 1-morphisms. -/
theorem isNaturalAt_freeHom {F F' : ActedFamily.Trans U V}
    (Γ : ∀ l : G j, F.app (l, D.unit 0) ⟶ F'.app (l, D.unit 0)) (l : G j) {r s : D.hom 0 0}
    (f : r ⟶ s) : ActedFamily.IsNaturalAt (extend Γ) (x := (l, r)) (y := (l, s))
      ((A j).freeHom l f) :=
  (isNaturalAt_edge (cell_extend_act Γ) f (l, D.unit 0)).of_arr (arr_actEdge_unit (hA j) l f)

end

/-- 2-morphisms between the values of homomorphisms of free modules are maps of modules, and the
evaluation has a free section that is faithful for whiskering. -/
structure IsFull {G : Type u} [Unique G] (A : Algebroid D G) (hA : A.IsCoherent) : Prop where
  /-- 2-morphisms are maps of modules. -/
  exists_component {X Y : G × D.hom 0 0} {p q : A.ModuleHom X Y}
    (κ : p.app default ⟶ q.app default) : ∃ κ' : p ⟶ q, component κ' default = κ
  /-- The free section. -/
  exists_section : ∃ η : D.unit 0 ⟶ A.value (default, D.unit 0) default,
    Nonempty ((A.freeHom default η).comp (evaluation hA (default, D.unit 0) default) ≅
      ModuleHom.id (default, D.unit 0)) ∧
    ∀ {c x y a : D.hom 0 0} {p : x ⟶ y}, arr p =
      leftArr D c (arr (ModuleHom.app (A.freeHom default η) default)) →
        ∀ {f g : y ⟶ a} (θ κ : f ⟶ g), p ◁ θ = p ◁ κ → θ = κ

variable {G : ι → Type u} [∀ i, Unique (G i)] {A : ∀ i, Algebroid D (G i)}
  {hA : ∀ i, (A i).IsCoherent} {i j : ι} {U V : (moduleFamily hA).Fun i j}
  {F F' : ActedFamily.Trans U V}

/-- **2-morphisms between values at the free module of rank one are modifications.** -/
theorem IsFull.exists_modification (hi : (A i).IsFull (hA i)) (hj : (A j).IsFull (hA j))
    (hU : IsWord hA U) (κ : ModuleHom.app (F.app (default, D.unit 0)) default ⟶
      ModuleHom.app (F'.app (default, D.unit 0)) default) :
    ∃ Γ : ActedFamily.modifications F F', component (Γ.1 (default, D.unit 0)) default = κ := by
  obtain ⟨κ', rfl⟩ := hi.exists_component κ
  obtain ⟨η, ⟨e⟩, hη⟩ := hj.exists_section
  obtain ⟨c, hc⟩ := exists_isCore hU
  have hl (l : G j) : l = default := Unique.eq_default l
  let Γ (l : G j) : F.app (l, D.unit 0) ⟶ F'.app (l, D.unit 0) :=
    castCell κ' (congrArg (fun l => arr (F.app (l, D.unit 0))) (hl l).symm)
      (congrArg (fun l => arr (F'.app (l, D.unit 0))) (hl l).symm)
  have h : extend Γ ∈ ActedFamily.modifications F F' := by
    refine extend_mem_modifications Γ fun l m => ?_
    obtain rfl := hl l
    obtain rfl := hl m
    have h₁ := isNaturalAt_freeHom Γ default η
    have h₂ := isNaturalAt_freeHom Γ default (𝟙 (D.unit 0))
    refine h₁.of_comp_of_faithful (ActedFamily.IsNaturalAt.of_iso (h₂.of_arr ?_) e) ?_
    · exact congrArg (arr (B := modules (hA j))) (freeHom_id default)
    · exact fun θ κ' e' => maps_ext fun g => by
        obtain rfl := Unique.eq_default g
        exact congrArg Cells.cell (hη (hc.arr_app _) _ _ (congrArg (component · default) e'))
  exact ⟨⟨extend Γ, h⟩, congrArg (component · default) (extend_unit Γ default)⟩

end Algebroid

end FurtherProofs.MultifusionClassification
