/-
Lifts of homomorphisms of free left modules along strict functors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ModuleMaps

/-!
# Lifts of homomorphisms of free left modules

Let `Φ` be a strict functor of linear Gray monoids which is fully faithful on 2-morphisms.  Then so
is the image of free left modules over an algebroid.  If `Φ` is surjective on 1-morphisms, all
homomorphisms between images of free left modules are images.

## Main results

* `Algebroid.full_mapModules`: images of free left modules are fully faithful on 2-morphisms.
* `Algebroid.surjective_mapModules`: they are surjective on homomorphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.Algebroid

open Cells (mapFun)
open ModuleHom (cell_of_cell component maps_ext)

variable {k : Type w} [Field k] {D D' : LinearGrayCat.{w, u} k (Fin 1)}
  (Φ : LinearGrayCat.Functor D D') {G : Type u} {A : Algebroid D G}

section

variable {X Y : G × D.hom 0 0} (hΦ : ∀ x y, ((Φ.fn 0 0).map x y).IsEquivalence)

include hΦ

/-- Maps between images of homomorphisms are images. -/
theorem ModuleHom.exists_mapMap_eq {p q : A.ModuleHom X Y} (κ : p.map Φ ⟶ q.map Φ) :
    ∃ κ' : p ⟶ q, ModuleHom.mapMap Φ κ' = κ := by
  have key (g : G) : ∃ c : p.app g ⟶ q.app g,
      mapFun (Φ.fn 0 0) (Cells.cell c) = Cells.cell (component κ g) := by
    have := hΦ (A.value X g) (A.value Y g)
    refine ⟨((Φ.fn 0 0).map _ _).preimage (castCell (component κ g)
      (ModuleHom.arr_map_app Φ p g) (ModuleHom.arr_map_app Φ q g)), ?_⟩
    rw [Cells.mapFun_cell, Functor.map_preimage]
    exact cell_of_cell (cell_castCell _ _ _)
  choose c hc using key
  have hX (X : G × D.hom 0 0) (g h : G) := arr_map_action (A := A) Φ X g h
  have h₁ (g : G) : IsOver (Φ.fn 0 0) (arr (p.app g)) (arr (q.app g)) (Cells.cell (c g))
      (Cells.cell (component κ g)) := ⟨cell (c g), rfl, rfl, rfl, hc g⟩
  refine ⟨⟨c, ModuleHom.mem_maps fun g h => ?_⟩, maps_ext fun g => ?_⟩
  · exact IsOver.eq_of_map hΦ (.mul (.left (r := arr (A.action X g h)) (h₁ g) (hX X g h).symm rfl)
      rfl (isOver_nat Φ (ModuleHom.cell_map_nat Φ q) g h)) (.mul
        (isOver_nat Φ (ModuleHom.cell_map_nat Φ p) g h) rfl (isOver_right Φ (hX Y g h)
          (.tensorLeft (h₁ h) _) rfl)) (ModuleHom.cell_maps κ g h)
  · exact (ModuleHom.cell_mapMap Φ _ g).trans (hc g)

/-- Homomorphisms between images are images if `Φ` is surjective on 1-morphisms. -/
theorem ModuleHom.exists_map_eq (hs : ∀ x y, Function.Surjective ((Φ.fn 0 0).map x y).obj)
    (p : (A.map Φ).ModuleHom (X.1, Φ.obj 0 0 X.2) (Y.1, Φ.obj 0 0 Y.2)) :
    ∃ q : A.ModuleHom X Y, q.map Φ = p := by
  have key (g : G) : ∃ a : A.value X g ⟶ A.value Y g,
      arr (p.app g) = mapArr (Φ.fn 0 0) (arr a) := by
    obtain ⟨a, ha⟩ := hs _ _ (castArr (p.app g) (Φ.obj_tensor _ _).symm (Φ.obj_tensor _ _).symm)
    exact ⟨a, ((congrArg arr ha).trans (arr_castArr _ _ _)).symm⟩
  choose a ha using key
  have key (g h : G) : ∃ n : A.action X g h ≫ a g ≅
      ((D.left (A.obj g h)).map _ _).obj (a h) ≫ A.action Y g h,
        Cells.cell (p.nat g h).hom = mapFun (Φ.fn 0 0) (Cells.cell n.hom) := by
    have := hΦ (D.tensor (A.obj g h) (A.value X h)) (A.value Y g)
    refine ⟨((Φ.fn 0 0).map _ _).preimageIso (castIso (p.nat g h) ?_ ?_), ?_⟩
    · refine ((arr_comp_eq _ _).trans ?_).trans (congrArg arr ((Φ.fn 0 0).map_comp _ _)).symm
      rw [arr_comp_eq, arr_map_action, ha]
      rfl
    · refine ((arr_comp_eq _ _).trans ?_).trans (congrArg arr ((Φ.fn 0 0).map_comp _ _)).symm
      rw [arr_comp_eq, arr_map_action]
      exact congrArg (hcomp · _) ((congrArg (leftArr D' _) (ha h)).trans
        (mapArr_leftArr Φ (A.obj g h) (arr (a h))).symm)
    · rw [Cells.mapFun_cell, Functor.preimageIso_hom, Functor.map_preimage]
      exact (cell_of_cell (cell_castIso_hom _ _ _)).symm
  choose n hn using key
  refine ⟨⟨a, n, fun g h l => ?_⟩, ModuleHom.ext' (fun g => ?_) fun g h => ?_⟩
  · obtain ⟨_, _, h₁, h₂⟩ := exists_isOver_nat Φ ha hn g h l
    exact h₁.eq_of_map hΦ h₂ (p.nat_mul g h l)
  · exact eq_of_arr ((ModuleHom.arr_map_app Φ _ g).trans (ha g).symm)
  · exact (ModuleHom.cell_map_nat Φ _ g h).trans (hn g h).symm

end

variable (hA : A.IsCoherent) (hA' : (A.map Φ).IsCoherent)
  (hΦ : ∀ x y, ((Φ.fn 0 0).map x y).IsEquivalence)

include hΦ

/-- Images of free left modules are **fully faithful** on 2-morphisms. -/
theorem full_mapModules (X Y : modules hA) :
    ((mapModules Φ hA hA').map X Y).Full ∧ ((mapModules Φ hA hA').map X Y).Faithful :=
  ⟨⟨ModuleHom.exists_mapMap_eq Φ hΦ⟩, ⟨fun {p q κ κ'} h => maps_ext fun g => by
    have := hΦ (A.value X g) (A.value Y g)
    refine congrArg Cells.cell (((Φ.fn 0 0).map _ _).map_injective (Cells.cell_injective ?_))
    rw [← Cells.mapFun_cell, ← Cells.mapFun_cell]
    exact (ModuleHom.cell_mapMap Φ κ g).symm.trans ((congrArg (fun κ =>
      Cells.cell (component κ g)) h).trans (ModuleHom.cell_mapMap Φ κ' g))⟩⟩

/-- Images of free left modules are **surjective** on homomorphisms. -/
theorem surjective_mapModules (hΦ' : ∀ x y, Function.Surjective ((Φ.fn 0 0).map x y).obj)
    (X Y : modules hA) :
    Function.Surjective ((mapModules Φ hA hA').map X Y).obj :=
  ModuleHom.exists_map_eq Φ hΦ hΦ'

end FurtherProofs.MultifusionClassification.Algebroid
