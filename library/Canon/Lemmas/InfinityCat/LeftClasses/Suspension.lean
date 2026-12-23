import Canon.Lemmas.InfinityCat.LeftClasses.Family
import Canon.Lemmas.InfinityCat.CompactObjects.StableHomotopy
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Finite support is invariant under suspension

Meeting coproducts finitely and lifting along maps are properties of a category with zero
morphisms, so they are invariant under equivalences.  Suspension is an autoequivalence of the
homotopy category of a stable ∞-category, so it keeps them, and they pass from a suspension back.

## Main results

* `InfinityCat.LeftClass.meetsFinitely_obj_iff`, `InfinityCat.LeftClass.liftsAlong_obj_iff`:
  invariance under equivalences.
* `InfinityCat.LeftClass.meetsFinitely_iff_of_isSuspension`,
  `InfinityCat.LeftClass.liftsAlong_iff_of_isSuspension`: suspension.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet Limits InfinityFoundations

namespace InfinityCat.LeftClass

section Category

variable {D : Type u} [Category D] [HasZeroMorphisms D]

/-- Meeting coproducts finitely passes along isomorphisms. -/
theorem MeetsFinitely.of_iso {X X' : D} (e : X ≅ X') (h : MeetsFinitely.{w} X) :
    MeetsFinitely.{w} X' := fun J hJ Y c hc α => by
  obtain ⟨s, hs⟩ := h J hJ Y c hc (e.hom ≫ α)
  exact ⟨s, fun Z g hg => (cancel_epi e.hom).1
    ((Category.assoc _ _ _).symm.trans ((hs Z g hg).trans comp_zero.symm))⟩

/-- Lifting along maps passes along isomorphisms. -/
theorem LiftsAlong.of_iso {X X' : D} (e : X ≅ X') (h : LiftsAlong X) : LiftsAlong X' :=
  fun A B g α hα => by
    obtain ⟨β, hβ⟩ := h A B g (e.hom ≫ α) fun Z f hf => by
      rw [Category.assoc, hα Z f hf, comp_zero]
    exact ⟨e.inv ≫ β, by rw [Category.assoc, hβ, Iso.inv_hom_id_assoc]⟩

variable {D' : Type u} [Category D'] [HasZeroMorphisms D'] (F : D ⥤ D') [F.IsEquivalence]

/-- An equivalence reflects meeting coproducts finitely. -/
theorem meetsFinitely_of_obj {X : D} (h : MeetsFinitely.{w} (F.obj X)) : MeetsFinitely.{w} X :=
  fun J hJ Y c hc α => by
    obtain ⟨s, hs⟩ := h J hJ (fun j => F.obj (Y j)) _
      (isColimitCofanMkObjOfIsColimit F Y _
        (hc.ofIsoColimit (Cofan.ext (Iso.refl _) fun j => Category.comp_id _) :
          IsColimit (Cofan.mk c.pt fun j => c.inj j))) (F.map α)
    refine ⟨s, fun Z g hg => F.map_injective ?_⟩
    rw [F.map_comp, F.map_zero]
    refine hs _ (F.map g) fun j hj => ?_
    change F.map (c.inj j) ≫ F.map g = 0
    rw [← F.map_comp, hg j hj, F.map_zero]

/-- An equivalence reflects lifting along maps. -/
theorem liftsAlong_of_obj {X : D} (h : LiftsAlong (F.obj X)) : LiftsAlong X := fun A B g α hα => by
  obtain ⟨β, hβ⟩ := h _ _ (F.map g) (F.map α) fun Z f hf => by
    obtain ⟨f', hf'⟩ := F.map_surjective (f ≫ (F.objObjPreimageIso Z).inv)
    refine (cancel_mono (F.objObjPreimageIso Z).inv).1 ?_
    rw [Category.assoc, ← hf', ← F.map_comp, hα _ f' (F.map_injective ?_), F.map_zero, zero_comp]
    rw [F.map_comp, hf', ← Category.assoc, hf, zero_comp, F.map_zero]
  obtain ⟨β, rfl⟩ := F.map_surjective β
  exact ⟨β, F.map_injective ((F.map_comp _ _).trans hβ)⟩

/-- Meeting coproducts finitely is invariant under equivalences. -/
theorem meetsFinitely_obj_iff {X : D} : MeetsFinitely.{w} (F.obj X) ↔ MeetsFinitely.{w} X :=
  ⟨meetsFinitely_of_obj F, fun h => meetsFinitely_of_obj F.inv
    (h.of_iso (F.asEquivalence.unitIso.app X))⟩

/-- Lifting along maps is invariant under equivalences. -/
theorem liftsAlong_obj_iff {X : D} : LiftsAlong (F.obj X) ↔ LiftsAlong X :=
  ⟨liftsAlong_of_obj F, fun h => liftsAlong_of_obj F.inv
    (h.of_iso (F.asEquivalence.unitIso.app X))⟩

end Category

variable {C : SSet.{u}} [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory]

omit [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- A suspension is the value of an autoequivalence. -/
theorem exists_equivalence_of_isSuspension (hC : IsStableCategory C) :
    ∃ (E : ((truncation 2).obj C).HomotopyCategory ⥤ ((truncation 2).obj C).HomotopyCategory),
      E.IsEquivalence ∧ ∀ x y : C _⦋0⦌, InfinityCat.IsSuspension C x y →
        Nonempty (E.obj (hoObj x) ≅ hoObj y) := by
  let a := (hoFunctor.map (suspensionSource C)).toFunctor
  let b := (hoFunctor.map (suspensionTarget C)).toFunctor
  have : a.IsEquivalence := isEquivalence_hoFunctor_suspensionSource hC
  have : b.IsEquivalence := isEquivalence_hoFunctor_suspensionTarget hC
  have : a.inv.IsEquivalence := a.asEquivalence.isEquivalence_inverse
  refine ⟨a.inv ⋙ b, Functor.isEquivalence_trans a.inv b, fun x y => ?_⟩
  rintro ⟨F, hF, rfl, rfl⟩
  let G : (suspensionDiagrams C : SSet.{u}) _⦋0⦌ := ⟨F, hF⟩
  have hs : (suspensionSource C).app _ G = squareCorner C F 0 0 :=
    evalAt_app_eq_homOfVertex_app F (unitSquareVertex 0 0)
  have ht : (suspensionTarget C).app _ G = squareCorner C F 1 1 :=
    evalAt_app_eq_homOfVertex_app F (unitSquareVertex 1 1)
  exact ⟨(a.inv ⋙ b).mapIso (eqToIso (congrArg SSet.hoObj hs.symm)) ≪≫
    b.mapIso (a.asEquivalence.unitIso.app (SSet.hoObj G)).symm ≪≫
      eqToIso (congrArg SSet.hoObj ht)⟩

/-- Suspension keeps and reflects meeting coproducts finitely. -/
theorem meetsFinitely_iff_of_isSuspension (hC : IsStableCategory C) {x y : C _⦋0⦌}
    (h : InfinityCat.IsSuspension C x y) :
    MeetsFinitely.{w} (hoObj y) ↔ MeetsFinitely.{w} (hoObj x) := by
  obtain ⟨E, hE, hiso⟩ := exists_equivalence_of_isSuspension hC
  obtain ⟨e⟩ := hiso x y h
  exact ⟨fun h => (meetsFinitely_obj_iff E).1 (h.of_iso e.symm),
    fun h => ((meetsFinitely_obj_iff E).2 h).of_iso e⟩

/-- Suspension keeps and reflects lifting along maps. -/
theorem liftsAlong_iff_of_isSuspension (hC : IsStableCategory C) {x y : C _⦋0⦌}
    (h : InfinityCat.IsSuspension C x y) : LiftsAlong (hoObj y) ↔ LiftsAlong (hoObj x) := by
  obtain ⟨E, hE, hiso⟩ := exists_equivalence_of_isSuspension hC
  obtain ⟨e⟩ := hiso x y h
  exact ⟨fun h => (liftsAlong_obj_iff E).1 (h.of_iso e.symm),
    fun h => ((liftsAlong_obj_iff E).2 h).of_iso e⟩

end InfinityCat.LeftClass
