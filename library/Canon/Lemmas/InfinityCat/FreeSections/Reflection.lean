import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy

/-!
# Maps out of the source of a reflection

A retraction `j` of a map `r` with a homotopy from the identity to their composite that both of
them see as constant exhibits the maps out of `j m` as the maps out of `m` into the image of `r`.

## Main results

* `InfinityCat.FreeSections.bijective_unit_comp`
* `InfinityCat.FreeSections.bijective_mapHo_map`
-/

universe v v' u u' w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp homotopyHo)

namespace CategoryTheory.Functor

/-- A unit that the retraction and the section see as an identity gives bijections. -/
theorem bijective_unit_comp_map {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    (J : A ⥤ B) (R : B ⥤ A) (hRJ : R ⋙ J = 𝟭 B) (η : 𝟭 A ⟶ J ⋙ R)
    (hJ : ∀ m, J.map (η.app m) = eqToHom (Functor.congr_obj hRJ (J.obj m)).symm)
    (hR : ∀ M, η.app (R.obj M) = eqToHom (congrArg R.obj (Functor.congr_obj hRJ M)).symm)
    (m : A) (M : B) :
    Function.Bijective fun g : J.obj m ⟶ M => η.app m ≫ R.map g := by
  have h : ∀ {a b : B} (g : a ⟶ b), J.map (R.map g) =
      eqToHom (Functor.congr_obj hRJ a) ≫ g ≫ eqToHom (Functor.congr_obj hRJ b).symm :=
    fun g => Functor.congr_hom hRJ g
  refine ⟨fun g g' e => ?_, fun k => ⟨J.map k ≫ eqToHom (Functor.congr_obj hRJ M), ?_⟩⟩
  · have e' := congrArg J.map e
    simp only [Functor.map_comp, hJ, h] at e'
    exact (cancel_mono (eqToHom (Functor.congr_obj hRJ M).symm)).1 (by simpa using e')
  · have nat : k ≫ η.app (R.obj M) = η.app m ≫ R.map (J.map k) := η.naturality k
    simp only [Functor.map_comp, ← reassoc_of% nat, hR, eqToHom_map, eqToHom_trans,
      eqToHom_refl, Category.comp_id]

end CategoryTheory.Functor

namespace InfinityCat.FreeSections

variable {A B : SSet.{w}}

/-- The identity induces the identity of homotopy categories. -/
theorem mapHo_id (A : SSet.{w}) : mapHo (𝟙 A) = 𝟭 _ :=
  HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A map with an inverse gives bijections on morphisms. -/
theorem bijective_mapHo_map (f : A ⟶ B) [IsIso f]
    (a b : ((truncation 2).obj A).HomotopyCategory) :
    Function.Bijective ((mapHo f).map : (a ⟶ b) → _) := by
  have h₁ : mapHo f ⋙ mapHo (inv f) = 𝟭 _ := by
    rw [← mapHo_comp, IsIso.hom_inv_id, mapHo_id]
  have h₂ : mapHo (inv f) ⋙ mapHo f = 𝟭 _ := by
    rw [← mapHo_comp, IsIso.inv_hom_id, mapHo_id]
  let e := CategoryTheory.Equivalence.mk (mapHo f) (mapHo (inv f)) (eqToIso h₁.symm) (eqToIso h₂)
  exact ⟨fun x y h => e.functor.map_injective h, fun z => e.functor.map_surjective z⟩

/-- The class of a degenerate edge between equal vertices is the identity. -/
theorem homMk_eq_eqToHom_of_degenerate {a b : A _⦋0⦌} (h : a = b) (e : Edge a b)
    (he : e.edge = (Edge.id a).edge) :
    HomotopyCategory.homMk e.toTruncated = eqToHom (congrArg HomotopyCategory.mk h) := by
  subst h
  obtain rfl : e = Edge.id a := Edge.ext he
  exact HomotopyCategory.homMk_id _

variable [Quasicategory A]

/-- **Maps out of the reflection of `m` are maps out of `m`.** -/
theorem bijective_unit_comp (j : A ⟶ B) (r : B ⟶ A) (T : A ⊗ Δ[1] ⟶ A) (hrj : r ≫ j = 𝟙 B)
    (h₀ : ι₀ ≫ T = 𝟙 A) (h₁ : ι₁ ≫ T = j ≫ r) (hTj : T ≫ j = fst A Δ[1] ≫ j)
    (hrT : r ▷ Δ[1] ≫ T = fst B Δ[1] ≫ r) (m : A _⦋0⦌) (M : B _⦋0⦌) :
    Function.Bijective fun g : HomotopyCategory.mk (V := (truncation 2).obj B) (j.app _ m) ⟶
        HomotopyCategory.mk M =>
      HomotopyCategory.homMk (MapEdge.component T h₀ h₁ m).toTruncated ≫ (mapHo r).map g := by
  let η : 𝟭 _ ⟶ mapHo j ⋙ mapHo r :=
    eqToHom (mapHo_id A).symm ≫ homotopyHo T h₀ h₁ ≫ eqToHom (mapHo_comp j r)
  have hη : ∀ a : A _⦋0⦌, η.app (HomotopyCategory.mk a) =
      HomotopyCategory.homMk (MapEdge.component T h₀ h₁ a).toTruncated := fun a => by
    simp only [η, NatTrans.comp_app, eqToHom_app]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hrj' : mapHo r ⋙ mapHo j = 𝟭 _ := by rw [← mapHo_comp, hrj, mapHo_id]
  have hv : ∀ N : B _⦋0⦌, j.app _ (r.app _ N) = N := fun N =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hrj (op ⦋0⦌)) N
  refine (congrArg (fun t : HomotopyCategory.mk m ⟶ _ => Function.Bijective fun g => t ≫
    (mapHo r).map g) (hη m)).mp
      (Functor.bijective_unit_comp_map (mapHo j) (mapHo r) hrj' η (fun a => ?_) (fun N => ?_) _ _)
  · obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    refine ((congrArg (mapHo j).map (hη a)).trans (Truncated.mapHomotopyCategory_homMk _ _)).trans
      (homMk_eq_eqToHom_of_degenerate (hv (j.app _ a)).symm
        ((MapEdge.component T h₀ h₁ a).map j) ?_)
    change j.app _ (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ T)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hTj]
    exact component_fst_comp j a
  · obtain ⟨N, rfl⟩ := HomotopyCategory.mk_surjective N
    refine (hη (r.app _ N)).trans
      (homMk_eq_eqToHom_of_degenerate (congrArg (r.app _) (hv N)).symm
        (MapEdge.component T h₀ h₁ (r.app _ N)) ?_)
    change SSet.yonedaEquiv (lift (SSet.const (r.app _ N)) (𝟙 Δ[1]) ≫ T) = _
    rw [← SSet.const_comp N r, ← lift_whiskerRight_assoc, hrT]
    exact component_fst_comp r N

end InfinityCat.FreeSections
