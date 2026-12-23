/-
Lifts of transformations and modifications along maps of families.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.MapClosure
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.CentralLift

/-!
# Lifts along maps of 2-categories with an action

If a map of families is fully faithful on 2-morphisms, transformations of strict 2-functors lift
along it if their components do, and modifications lift.

## Main results

* `ActedFamily.Map.exists_modificationOver`: modifications lift.
* `ActedFamily.Map.exists_transOver`: transformations lift if their components do.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells

section

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {G : B → C} (Φ : LinearTwoFun B C G)
  {x y : B} {a b : C} (ha : a = G x) (hb : b = G y) {f f' : x ⟶ y} {g g' : a ⟶ b}

include ha hb

/-- 2-morphisms between images lift along strict 2-functors that are full on 2-morphisms. -/
theorem exists_hom_of_full (h : (Φ.map x y).Full) (hg : g ≍ (Φ.map x y).obj f)
    (hg' : g' ≍ (Φ.map x y).obj f') (θ : g ⟶ g') :
    ∃ η : f ⟶ f', cell θ = mapFun Φ (cell η) := by
  subst ha hb
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hg'
  exact ⟨(Φ.map x y).preimage θ, by rw [mapFun_cell, Functor.map_preimage]⟩

/-- Isomorphisms between images lift along strict 2-functors that are fully faithful on
2-morphisms. -/
theorem exists_iso_of_full (h : (Φ.map x y).Full) (h' : (Φ.map x y).Faithful)
    (hg : g ≍ (Φ.map x y).obj f) (hg' : g' ≍ (Φ.map x y).obj f') (e : g ≅ g') :
    ∃ e' : f ≅ f', cell e.hom = mapFun Φ (cell e'.hom) := by
  subst ha hb
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hg'
  exact ⟨(Φ.map x y).preimageIso e, by rw [mapFun_cell, Functor.preimageIso_hom,
    Functor.map_preimage]⟩

end

namespace ActedFamily

variable {k : Type w} [Field k] {ι κ : Type} {S S' : Type u} [Quiver.{u} S] [Quiver.{u} S']
  {M : ActedFamily.{w, u} k ι S} {M' : ActedFamily.{w, u} k κ S'} {f : κ → ι} {σ : S ⥤q S'}

/-- The naturality of edges does not depend on the names of objects. -/
theorem cell_swap_heq {i : ι} {r s : S} (φ : r ⟶ s) {x y x' y' : M.hom i} (hx : x = x')
    (hy : y = y') {p : x ⟶ y} {p' : x' ⟶ y'} (h : p ≍ p') :
    cell (M.swap φ p).hom = cell (M.swap φ p').hom := by
  subst hx hy
  rw [eq_of_heq h]

namespace Map

variable {F : Map M M' f σ} {i j : κ}

variable (F) in
/-- A map of families commutes with the actions on words. -/
theorem mapFun_act (r : S) (W : Cells (M.hom (f i))) :
    mapFun (F.fn i) (mapFun (M.fn r) W) = mapFun (M'.fn (σ.obj r)) (mapFun (F.fn i) W) := by
  refine DFunLike.congr_fun (f := (mapFun (F.fn i)).comp (mapFun (M.fn r)))
    (g := (mapFun (M'.fn (σ.obj r))).comp (mapFun (F.fn i))) (hom_ext fun {x y f g} η => ?_) W
  exact cell_of_cell (GrayCategories.cell_functor (F.obj_act r x) (F.obj_act r y)
    (F.fn_act r x y) η)

variable {U' V' : M'.Fun i j} {U V : M.Fun (f i) (f j)}

/-- Modifications lift in at most one way. -/
theorem ModificationOver.eq (hF : ∀ x y, (((F.fn i).map x y).Faithful))
    {T₁' T₂' : Trans U' V'} {T₁ T₂ : Trans U V} {Γ' : T₁' ⟶ T₂'} {Γ Δ : T₁ ⟶ T₂}
    (h : F.ModificationOver Γ' Γ) (h' : F.ModificationOver Γ' Δ) : Γ = Δ :=
  Subtype.ext (funext fun x => cell_injective (cell_of_mapFun (F.fn i) hF rfl rfl HEq.rfl HEq.rfl
    ((h x).symm.trans (h' x))))

variable (hU : F.FunOver U' U) (hV : F.FunOver V' V) (hF : ∀ x y, ((F.fn i).map x y).Full)
  (hF' : ∀ x y, ((F.fn i).map x y).Faithful)

include hU hV hF hF'

/-- Modifications lift. -/
theorem exists_modificationOver {T₁' T₂' : Trans U' V'} {T₁ T₂ : Trans U V}
    (h₁ : F.TransOver T₁' T₁) (h₂ : F.TransOver T₂' T₂) (Γ' : T₁' ⟶ T₂') :
    ∃ Γ : T₁ ⟶ T₂, F.ModificationOver Γ' Γ := by
  choose Γ hΓ using fun x => exists_hom_of_full (F.fn i) (hU.obj x) (hV.obj x) (hF _ _) (h₁.app x)
    (h₂.app x) (component Γ' (F.obj x))
  refine ⟨⟨Γ, fun {x y} p => ?_, fun r x => ?_⟩, hΓ⟩
  · have := hF' (U.obj x) (V.obj y)
    refine ((F.fn i).map _ _).map_injective (cell_injective ?_)
    rw [← mapFun_cell, ← mapFun_cell, cell_comp, cell_comp, map_mul, map_mul, ← left_cell,
      ← right_cell, mapFun_left, mapFun_right, ← h₁.nat, ← h₂.nat, ← mapFun_cell, ← mapFun_cell,
      ← hΓ, ← hΓ]
    exact (congrArg (· * _) (DFunLike.congr_fun (right_heq (hV.obj x) (hV.obj y) (hV.fn_obj p)).symm
      _)).trans ((cell_modification Γ' _).trans (congrArg (_ * ·) (DFunLike.congr_fun
        (left_heq (hU.obj x) (hU.obj y) (hU.fn_obj p)) _)))
  · refine heq_of_cell (U.obj_act r x) (V.obj_act r x) (T₁.app_act r x) (T₂.app_act r x)
      (cell_of_mapFun (F.fn i) hF' (U.obj_act r x) (V.obj_act r x) (T₁.app_act r x)
        (T₂.app_act r x) ?_)
    rw [← hΓ, ← mapFun_cell, F.mapFun_act, ← hΓ]
    exact (cell_component_congr Γ' (F.obj_act r x)).trans (cell_modification_act Γ' _ _)

/-- Transformations lift if their components do. -/
theorem exists_transOver (T' : Trans U' V') (a : ∀ x, U.obj x ⟶ V.obj x)
    (ha : ∀ x, T'.app (F.obj x) ≍ ((F.fn i).map _ _).obj (a x))
    (ha' : ∀ r x, a (M.act r x) ≍ ((M.fn r).map _ _).obj (a x)) :
    ∃ T : Trans U V, F.TransOver T' T := by
  have h₁ {x y : M.hom (f j)} (p : x ⟶ y) : T'.app (F.obj x) ≫
      (V'.fn.map _ _).obj (((F.fn j).map x y).obj p) ≍
        ((F.fn i).map _ _).obj (a x ≫ (V.fn.map x y).obj p) :=
    (LinearTwoCat.heq_comp (hU.obj x) (hV.obj x) (hV.obj y) (ha x) (hV.fn_obj p)).trans
      (heq_of_eq ((F.fn i).map_comp _ _).symm)
  have h₂ {x y : M.hom (f j)} (p : x ⟶ y) : (U'.fn.map _ _).obj (((F.fn j).map x y).obj p) ≫
      T'.app (F.obj y) ≍ ((F.fn i).map _ _).obj ((U.fn.map x y).obj p ≫ a y) :=
    (LinearTwoCat.heq_comp (hU.obj x) (hU.obj y) (hV.obj y) (hU.fn_obj p) (ha y)).trans
      (heq_of_eq ((F.fn i).map_comp _ _).symm)
  choose n hn using fun {x y : M.hom (f j)} (p : x ⟶ y) => exists_iso_of_full (F.fn i) (hU.obj x)
    (hV.obj y) (hF _ _) (hF' _ _) (h₁ p) (h₂ p) (T'.nat (((F.fn j).map x y).obj p))
  refine ⟨{ app := a
            nat := n
            natural := fun {x y p q} θ => ?_
            nat_id := fun x => ?_
            nat_comp := fun {x y z} p q => ?_
            app_act := ha'
            nat_act := fun r {x y} p => ?_
            nat_edge := fun φ x => ?_ }, ha, hn⟩
  · have := hF' (U.obj x) (V.obj y)
    refine ((F.fn i).map _ _).map_injective (cell_injective ?_)
    rw [← mapFun_cell, ← mapFun_cell, cell_comp, cell_comp, map_mul, map_mul, ← left_cell,
      ← right_cell, mapFun_left, mapFun_right, ← hn, ← hn]
    refine Eq.trans ?_ ((T'.cell_natural (((F.fn j).map x y).map θ)).trans ?_)
    · exact congrArg (· * _) (congrArg₂ (fun f t => f t)
        (left_heq (hU.obj x) (hV.obj x) (ha x)).symm (hV.mapFun (cell θ)).symm)
    · exact congrArg (_ * ·) (congrArg₂ (fun f t => f t) (right_heq (hU.obj y) (hV.obj y) (ha y))
        (hU.mapFun (cell θ)))
  · rw [← cell_id (a x)]
    refine cell_of_mapFun (F.fn i) hF' rfl rfl ?_ ?_ ?_
    · rw [V.fn.map_id, Strict.comp_id]
    · rw [U.fn.map_id, Strict.id_comp]
    · rw [← hn, cell_id, map_one, ← T'.nat_id]
      exact T'.cell_nat_heq rfl rfl (heq_of_eq ((F.fn j).map_id x))
  · let e := eqToIso ((congrArg (a x ≫ ·) (V.fn.map_comp p q)).trans (Strict.assoc _ _ _).symm) ≪≫
      whiskerRightIso (n p) _ ≪≫ eqToIso (Strict.assoc _ _ _) ≪≫ whiskerLeftIso _ (n q) ≪≫
        eqToIso ((Strict.assoc _ _ _).symm.trans (congrArg (· ≫ a z) (U.fn.map_comp p q).symm))
    have he : cell e.hom = right ((V.fn.map y z).obj q) (cell (n p).hom) *
        left ((U.fn.map x y).obj p) (cell (n q).hom) := by
      simp only [e, Iso.trans_hom, cell_comp, eqToIso.hom, cell_eqToHom, one_mul, mul_one,
        whiskerLeftIso_hom, whiskerRightIso_hom, left_cell, right_cell]
    rw [← he]
    refine cell_of_mapFun (F.fn i) hF' rfl rfl HEq.rfl HEq.rfl ?_
    rw [he, map_mul, mapFun_left, mapFun_right, ← mapFun_cell, ← mapFun_cell, ← hn, ← hn, ← hn]
    refine (T'.cell_nat_heq rfl rfl (heq_of_eq ((F.fn j).map_comp p q))).trans
      ((T'.nat_comp _ _).trans (congrArg₂ (· * ·) ?_ ?_))
    · exact DFunLike.congr_fun (right_heq (hV.obj y) (hV.obj z) (hV.fn_obj q)) _
    · exact DFunLike.congr_fun (left_heq (hU.obj x) (hU.obj y) (hU.fn_obj p)) _
  · rw [mapFun_cell]
    refine cell_of_mapFun (F.fn i) hF' (U.obj_act r x) (V.obj_act r y) ?_ ?_ ?_
    · exact (LinearTwoCat.heq_comp (U.obj_act r x) (V.obj_act r x) (V.obj_act r y) (ha' r x)
        (V.fn_act_obj r p)).trans (heq_of_eq ((M.fn r).map_comp _ _).symm)
    · exact (LinearTwoCat.heq_comp (U.obj_act r x) (U.obj_act r y) (V.obj_act r y)
        (U.fn_act_obj r p) (ha' r y)).trans (heq_of_eq ((M.fn r).map_comp _ _).symm)
    · rw [← hn, ← mapFun_cell, F.mapFun_act, ← hn, ← T'.nat_act]
      exact T'.cell_nat_heq (F.obj_act r x) (F.obj_act r y)
        (LinearTwoCat.heq_obj (F.obj_act r x) (F.obj_act r y) (F.fn_act r x y) p)
  · refine cell_of_mapFun (F.fn i) hF' (U.obj_act _ x) (V.obj_act _ x) ?_ ?_ ?_
    · exact LinearTwoCat.heq_comp (U.obj_act _ x) (V.obj_act _ x) (V.obj_act _ x) (ha' _ x)
        (V.fn_edge φ x)
    · exact LinearTwoCat.heq_comp (U.obj_act _ x) (U.obj_act _ x) (V.obj_act _ x) (U.fn_edge φ x)
        (ha' _ x)
    · rw [← hn, mapFun_cell, F.fn_swap]
      exact (T'.cell_nat_heq (F.obj_act _ x) (F.obj_act _ x) (F.fn_edge φ x)).trans
        ((T'.nat_edge _ _).trans (cell_swap_heq _ (hU.obj x) (hV.obj x) (ha x)))

end Map

end ActedFamily

end FurtherProofs.MultifusionClassification
