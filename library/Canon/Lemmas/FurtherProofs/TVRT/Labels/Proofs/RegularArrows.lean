import Canon.FusionFieldTheory.Proofs.Core.Endpoints
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.TensorCat.TC.Presentation
import Mathlib.CategoryTheory.Retract

/-!
# Regular arrows

An arrow `f` of a fold Segal space is regular when it is a retract of `f ≫ g ≫ f` for some `g`, as
an arrow with an adjoint is. Regular arrows pass along maps, back along maps that are equivalences
on arrows, and to equivalent ends.

* `FurtherProofs.TVRT.IsRegularArrow`
* `FurtherProofs.TVRT.exists_endsTransfer`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace FurtherProofs.TVRT

universe v

/-- A fully faithful functor reflects retracts. -/
def retractOfMap {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D) [H.Full] [H.Faithful]
    {a b : C} {a' b' : D} (i : H.obj a ≅ a') (j : H.obj b ≅ b') (r : Retract a' b') :
    Retract a b where
  i := H.preimage (i.hom ≫ r.i ≫ j.inv)
  r := H.preimage (j.hom ≫ r.r ≫ i.inv)
  retract := H.map_injective (by simp)

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 2)} {x y : X.Obj}

/-- An arrow `f` that is a retract of `f ≫ g ≫ f` for some `g`, as an arrow with an adjoint is. -/
def IsRegularArrow (f : (X.homSpace x y).Obj) : Prop :=
  ∃ (g : (X.homSpace y x).Obj) (t : (X.homSpace x y).Obj),
    hoCat.homMk t = hoCat.homMk f ≫ hoCat.homMk g ≫ hoCat.homMk f ∧
      Nonempty (Retract (hoCat.mk f) (hoCat.mk t))

/-- Isomorphic arrows have one class. -/
theorem homMk_eq_of_nonempty_iso (hX : IsCompleteNFoldSegal X) {f f' : (X.homSpace x y).Obj}
    (h : Nonempty (hoCat.mk f ≅ hoCat.mk f')) : hoCat.homMk f = hoCat.homMk f' :=
  hoCat.homMk_eq_of_isEquivalentObj
    (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hX x y) h.some)

/-- An arrow isomorphic to a regular one is regular. -/
theorem IsRegularArrow.of_iso (hX : IsCompleteNFoldSegal X) {f f' : (X.homSpace x y).Obj}
    (h : IsRegularArrow f) (i : hoCat.mk f ≅ hoCat.mk f') : IsRegularArrow f' := by
  obtain ⟨g, t, ht, ⟨r⟩⟩ := h
  exact ⟨g, t, by rw [ht, homMk_eq_of_nonempty_iso hX ⟨i⟩],
    ⟨{ i := i.inv ≫ r.i, r := r.r ≫ i.hom, retract := by simp }⟩⟩

/-- A map carries regular arrows to regular ones. -/
theorem IsRegularArrow.map (F : X ⟶ Y) {f : (X.homSpace x y).Obj} (h : IsRegularArrow f) :
    IsRegularArrow (objMap (homSpaceMap F x y) f) := by
  obtain ⟨g, t, ht, ⟨r⟩⟩ := h
  refine ⟨objMap (homSpaceMap F y x) g, objMap (homSpaceMap F x y) t, ?_,
    ⟨r.map (hoCat.map (homSpaceMap F x y))⟩⟩
  rw [← hoCat.map_map_homMk, ← hoCat.map_map_homMk, ← hoCat.map_map_homMk, ht, Functor.map_comp,
    Functor.map_comp]
  rfl

/-- An equivalence on arrows hits every arrow. -/
theorem exists_homSpaceMap_iso (F : X ⟶ Y) (x y : X.Obj)
    [(hoCat.map (homSpaceMap F x y)).IsEquivalence]
    (f : (Y.homSpace (objMap F x) (objMap F y)).Obj) :
    ∃ f₀ : (X.homSpace x y).Obj,
      Nonempty (hoCat.mk (objMap (homSpaceMap F x y) f₀) ≅ hoCat.mk f) :=
  ⟨((hoCat.map (homSpaceMap F x y)).objPreimage (hoCat.mk f)).as,
    ⟨(hoCat.map (homSpaceMap F x y)).objObjPreimageIso (hoCat.mk f)⟩⟩

/-- Along a map that is an equivalence on arrows, regular arrows come from regular ones. -/
theorem IsRegularArrow.of_map (hY : IsCompleteNFoldSegal Y) (F : X ⟶ Y) [(hoCat.map F).Faithful]
    [∀ a b, (hoCat.map (homSpaceMap F a b)).IsEquivalence] {f : (X.homSpace x y).Obj}
    (h : IsRegularArrow (objMap (homSpaceMap F x y) f)) : IsRegularArrow f := by
  obtain ⟨g', t', ht, ⟨r⟩⟩ := h
  obtain ⟨g, hg⟩ := exists_homSpaceMap_iso F y x g'
  obtain ⟨t, ⟨i⟩⟩ := exists_homSpaceMap_iso F x y t'
  refine ⟨g, t, (hoCat.map F).map_injective ?_, ⟨?_⟩⟩
  · rw [Functor.map_comp, Functor.map_comp, hoCat.map_map_homMk, hoCat.map_map_homMk,
      hoCat.map_map_homMk, homMk_eq_of_nonempty_iso hY ⟨i⟩, homMk_eq_of_nonempty_iso hY hg, ht]
    rfl
  · exact retractOfMap (hoCat.map (homSpaceMap F x y)) (Iso.refl _) i r

/-- A map of spaces keeps the component of an arrow, isomorphic arrows having the same one. -/
theorem π₀_mk_homSpaceArrow_of_iso (hY : IsCompleteNFoldSegal Y) (F : X ⟶ Y)
    {f : (X.homSpace x y).Obj} {f' : (Y.homSpace (objMap F x) (objMap F y)).Obj}
    (i : Nonempty (hoCat.mk (objMap (homSpaceMap F x y) f) ≅ hoCat.mk f')) :
    SSet.π₀.mk (objMap ((curryMap F).app (op ⦋1⦌)) (objMap (homSpaceArrow X x y) f)) =
      SSet.π₀.mk (objMap (homSpaceArrow Y (objMap F x) (objMap F y)) f') := by
  have e : homSpaceMap F x y ≫ homSpaceArrow Y (objMap F x) (objMap F y) =
      homSpaceArrow X x y ≫ (curryMap F).app (op ⦋1⦌) :=
    NatTrans.ext (funext fun k => homSpaceMap_app_comp_fst F x y k)
  have h := congrArg (SSet.mapπ₀ ((homSpaceArrow Y (objMap F x) (objMap F y)).app
    (op (zeroIndex (n + 1))))) ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hY _ _) _ _).1
        (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hY _ _) i.some))
  exact (congrArg (fun t : X.homSpace x y ⟶ Y.curry _⦋1⦌ => SSet.π₀.mk (objMap t f)) e).symm.trans h

/-- The two ends of a path of a space lie in one component. -/
theorem π₀_mk_ends_eq {Z : SSet.{v}} (d : (pathSpace Z) _⦋0⦌) :
    SSet.π₀.mk ((pathSpace.ev Z 1).app (op ⦋0⦌) d) =
      SSet.π₀.mk ((pathSpace.ev Z 0).app (op ⦋0⦌) d) := by
  have he : ∀ i, SSet.yonedaEquiv.symm d ≫ pathSpace.ev Z i =
      SSet.const ((pathSpace.ev Z i).app (op ⦋0⦌) d) := fun i => by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1 ⟨_, he 0, he 1⟩
  exact (SSet.π₀.sound e).symm

/-- **Moving the ends.** Arrows between two objects correspond to those between equivalent ones,
keeping their components and regular arrows. -/
theorem exists_endsTransfer (hX : IsCompleteNFoldSegal X) {x' y' : X.Obj}
    (hx : IsEquivalentObj X x x') (hy : IsEquivalentObj X y y') :
    ∃ T : hoCat (X.homSpace x y) ⥤ hoCat (X.homSpace x' y'), T.IsEquivalence ∧
      ∀ (f : (X.homSpace x y).Obj) (f' : (X.homSpace x' y').Obj),
        Nonempty (T.obj (hoCat.mk f) ≅ hoCat.mk f') →
          SSet.π₀.mk (objMap (homSpaceArrow X x' y') f') =
              SSet.π₀.mk (objMap (homSpaceArrow X x y) f) ∧
            (IsRegularArrow f → IsRegularArrow f') := by
  obtain ⟨γ, rfl, rfl⟩ := FusionFieldTheory.Core.exists_pathUple_obj hX hx
  obtain ⟨δ, rfl, rfl⟩ := FusionFieldTheory.Core.exists_pathUple_obj hX hy
  have hP := FusionFieldTheory.Core.isCompleteNFoldSegal_pathUple hX
  have hw : ∀ (i : Fin 2) M, IsWeakEquivalence ((pathUple.ev X i).app M) := fun i M =>
    isWeakEquivalence_pathSpace_ev (X.obj M) i
  have : ∀ (i : Fin 2) a b, (hoCat.map (homSpaceMap (pathUple.ev X i) a b)).IsEquivalence := by
    intro i a b
    rw [← homSpaceMapOfEq_rfl]
    exact FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq hP hX (hw i) rfl rfl
  have : (hoCat.map (pathUple.ev X 0)).IsEquivalence :=
    HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal hP.1 hX.1 _
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (fun M => hP.2.1 M.unop)
        (fun M => hX.2.1 M.unop) (hw 0))
  let E := hoCat.map (homSpaceMap (pathUple.ev X 0) γ δ)
  refine ⟨E.inv ⋙ hoCat.map (homSpaceMap (pathUple.ev X 1) γ δ), inferInstance,
    fun f f' ⟨i⟩ => ?_⟩
  obtain ⟨f₀, ⟨j⟩⟩ := exists_homSpaceMap_iso (pathUple.ev X 0) γ δ f
  have i' : hoCat.mk (objMap (homSpaceMap (pathUple.ev X 1) γ δ) f₀) ≅ hoCat.mk f' :=
    (hoCat.map (homSpaceMap (pathUple.ev X 1) γ δ)).mapIso
      (E.asEquivalence.unitIso.app (hoCat.mk f₀) ≪≫ E.inv.mapIso j) ≪≫ i
  refine ⟨(π₀_mk_homSpaceArrow_of_iso hX _ ⟨i'⟩).symm.trans (Eq.trans ?_
    (π₀_mk_homSpaceArrow_of_iso hX _ ⟨j⟩)), fun h => ?_⟩
  · exact π₀_mk_ends_eq _
  · exact ((IsRegularArrow.of_map hX (pathUple.ev X 0) (h.of_iso hX j.symm)).map _).of_iso hX i'

end FurtherProofs.TVRT
