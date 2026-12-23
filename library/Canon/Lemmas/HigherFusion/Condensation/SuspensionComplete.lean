import Canon.HigherFusion.Condensation.Completeness
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.Suspension

/-!
# Condensation completeness of suspensions

Condensation completeness passes along isomorphisms in every dimension, a higher category with at
most one simplex in each level is condensation complete, and so the suspension of a condensation
complete higher category is locally condensation complete: its arrows from `0` to `1` are those
of the category suspended, those from an object to itself the point and those from `1` to `0`
none.

## Main results

* `HigherFusion.Condensation.isCondensationComplete_of_spaceIso`
* `HigherFusion.Condensation.isCondensationComplete_of_subsingleton`
* `HigherFusion.Condensation.isLocallyCondensationComplete_suspension`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

/-- Condensation completeness passes along isomorphisms. -/
theorem isCondensationComplete_of_spaceIso : ∀ {n : ℕ} {A B : NUpleSimplicialSpace.{u} n},
    (A ≅ B) → IsCondensationComplete A → IsCondensationComplete B
  | 0, _, _, _, _ => trivial
  | n + 1, A, B, e, h => by
    have key : ∀ {R : NUpleSimplicialSpace.{u} (n + 1)}
        (i : condensationPresentation.{u} (n + 1) ⟶ R),
        (∀ φ : (coherentNat (modelMonad i) A) _⦋0⦌, SplitsIn i φ) →
          ∀ φ : (coherentNat (modelMonad i) B) _⦋0⦌, SplitsIn i φ := fun {R} i h φ => by
      obtain ⟨ψ, hψ⟩ := h ((coherentNat.postcomp _ e.inv).app (op ⦋0⦌) φ)
      refine ⟨(coherentNat.postcomp _ e.hom).app (op ⦋0⦌) ψ, ?_⟩
      have h' := congrArg (SSet.mapπ₀ (coherentNat.postcomp (modelMonad i) e.hom)) hψ
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
        ← coherentNat.precomp_postcomp, ← coherentNat.postcomp_comp, e.inv_hom_id,
        coherentNat.postcomp_id] at h'
      exact h'
    refine ⟨fun x y => ?_, key (condensationShapeUnit (n + 1)) h.2⟩
    have := isIso_homSpaceMap e.inv x y
    exact isCondensationComplete_of_spaceIso (asIso (homSpaceMap e.inv x y)).symm (h.1 _ _)

/-- A higher category without objects is condensation complete: it has no condensation monads,
as each of these has an object. -/
theorem isCondensationComplete_of_isEmpty_obj : ∀ {n : ℕ} {A : NUpleSimplicialSpace.{u} n},
    IsEmpty A.Obj → IsCondensationComplete A
  | 0, _, _ => trivial
  | n + 1, A, h => by
    refine ⟨fun x => h.elim x, fun φ => h.elim ?_⟩
    let i := condensationShapeUnit.{u} (n + 1)
    let x₀ : (walkingCondensationMonad (n + 1)).Obj :=
      ⟨objMap i (condensationPresentationX (n + 1)), fun v => mem_componentsSubcomplex_zero.2 (by
        rw [hom_zeroIndex_ext v (𝟙 _), op_id, (condensationShape (n + 1)).map_id]
        exact rfl)⟩
    exact (coherentNat.evalAt (op (zeroIndex (n + 1))) x₀).app (op ⦋0⦌) φ

/-- A homotopy fibre product of simplicial sets with at most one simplex in each degree has at
most one simplex in each degree. -/
theorem subsingleton_hoPullback {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (hA : ∀ L, Subsingleton (A.obj L)) (hB : ∀ L, Subsingleton (B.obj L))
    (hC : ∀ L, Subsingleton (C.obj L)) (L : SimplexCategoryᵒᵖ) :
    Subsingleton ((hoPullback f g).obj L) := by
  have key : ∀ {S W : SSet.{u}}, (∀ L, Subsingleton (S.obj L)) → ∀ a b : W ⟶ S, a = b :=
    fun h a b => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun _ => (h L).elim _ _
  obtain ⟨L⟩ := L
  induction L using SimplexCategory.rec with | _ l => ?_
  exact ⟨fun s t => SSet.yonedaEquiv.symm.injective (hoPullback.hom_ext (key hA _ _) (key hB _ _)
    (MonoidalClosed.uncurry_injective (key hC _ _)))⟩

/-- A higher category with at most one simplex in each degree of each level, such as the point,
is condensation complete. -/
theorem isCondensationComplete_of_subsingleton : ∀ {n : ℕ} {A : NUpleSimplicialSpace.{u} n},
    (∀ k L, Subsingleton ((A.obj k).obj L)) → IsCondensationComplete A
  | 0, _, _ => trivial
  | n + 1, A, h => by
    rcases isEmpty_or_nonempty A.Obj with hA | ⟨⟨a⟩⟩
    · exact isCondensationComplete_of_isEmpty_obj hA
    · refine ⟨fun x y => isCondensationComplete_of_subsingleton fun k L => ?_, fun φ => ?_⟩
      · dsimp only [NUpleSimplicialSpace.homSpace, hoPullbackFunctor]
        exact subsingleton_hoPullback _ _ (fun L => h _ L)
          (fun L => ⟨fun s t => point_obj_ext s t⟩)
          (fun L => @instSubsingletonProd _ _ (h _ L) (h _ L)) L
      · let a' : ∀ k L, (A.obj k).obj L := fun k L =>
          (A.obj k).map (SimplexCategory.const L.unop ⦋0⦌ 0).op
            ((A.map (toZero k.unop).op).app (op ⦋0⦌) a)
        let α : condensationShape (n + 1) ⟶ A :=
          { app := fun k =>
              { app := fun L => ↾fun _ => a' k L
                naturality := fun _ L' _ =>
                  ConcreteCategory.hom_ext _ _ fun _ => (h k L').elim _ _ }
            naturality := fun _ k _ => SSet.hom_ext fun L =>
              ConcreteCategory.hom_ext _ _ fun _ => (h k L).elim _ _ }
        refine ⟨coherentNat.ofNatTrans α, congrArg SSet.π₀.mk (Subtype.ext ?_)⟩
        funext m σ
        exact SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun _ => (h _ L).elim _ _

/-- **Suspensions.** The suspension of a condensation complete higher category is locally
condensation complete. -/
theorem isLocallyCondensationComplete_suspension {n : ℕ} (Z : NUpleSimplicialSpace.{u} n)
    (h : IsCondensationComplete Z) : IsLocallyCondensationComplete (suspension.obj Z) := by
  intro x y
  obtain ⟨i, rfl⟩ := exists_eq_suspensionPt Z x
  obtain ⟨j, rfl⟩ := exists_eq_suspensionPt Z y
  have hid : ∀ i, IsCondensationComplete
      ((suspension.obj Z).homSpace (suspensionPt Z i) (suspensionPt Z i)) := fun i =>
    have := isIso_idHomMap_suspension Z i
    isCondensationComplete_of_spaceIso (asIso (idHomMap (suspension.obj Z) (suspensionPt Z i)))
      (isCondensationComplete_of_subsingleton fun _ _ => ⟨fun s t => point_obj_ext s t⟩)
  fin_cases i <;> fin_cases j
  · exact hid 0
  · have := isIso_suspensionToHom Z
    exact isCondensationComplete_of_spaceIso (asIso (suspensionToHom Z)) h
  · exact isCondensationComplete_of_isEmpty_obj (isEmpty_homSpace_suspension_one_zero Z _)
  · exact hid 1

end HigherFusion.Condensation
