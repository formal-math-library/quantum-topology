import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.InfinityCat.MeetFamiliesColimit
import Canon.Lemmas.InfinityCat.RightAdjointValueNerve
import Canon.Lemmas.InfinityCat.SumFamilies
import Canon.InfinityCat.LinearFunctors

/-!
# Lax monoidal maps of ordered commutative monoids and their right adjoints

A monotone map `φ` between ordered commutative monoids with `0 ≤ φ 0` and `φ a + φ b ≤ φ (a + b)` is
a lax monoidal functor and acts on finite families.  On the underlying infinity-categories it has at
`b` the right adjoint value `a` exactly when `a` is the greatest element with `φ a ≤ b`.

## Main results

* `InfinityCat.SumFam.mapLax φ`: the functor of families.
* `InfinityCat.SumFam.isUnitVertex_objectOf_zero`, `InfinityCat.SumFam.eq_of_isUnitVertex`: the
  unit is zero.
* `InfinityCat.SumFam.isRightAdjointValueAt_fibreMap_iff`
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.SumFam

variable {L L' : Type} [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L]
  [AddCommMonoid L'] [PartialOrder L'] [IsOrderedAddMonoid L']

omit [PartialOrder L] [IsOrderedAddMonoid L] in
/-- The sum of the values is at most the value of the sum. -/
theorem sum_map_le {φ : L → L'} (h₀ : 0 ≤ φ 0) (hφ : ∀ a b, φ a + φ b ≤ φ (a + b)) {ι : Type*}
    (s : Finset ι) (x : ι → L) : ∑ i ∈ s, φ (x i) ≤ φ (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h₀
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (hφ _ _)

/-- The functor of families of a lax monoidal map. -/
def mapLax (φ : L →o L') (h₀ : 0 ≤ φ 0) (hφ : ∀ a b, φ a + φ b ≤ φ (a + b)) :
    SumFam L ⥤ SumFam L' where
  obj X := ⟨X.card, fun a => φ (X.mem a)⟩
  map {X Y} f := ⟨f.1, fun b => by
    refine le_trans ?_ (φ.monotone (f.2 b))
    rw [push, push, ← Finset.sum_filter, ← Finset.sum_filter]
    exact sum_map_le h₀ hφ _ _⟩

/-- The underlying infinity-category is the nerve of `L`. -/
noncomputable def underlyingIso : (underlying (proj L) : SSet.{0}) ≅ nerve L :=
  (fibreIso 1).symm ≪≫ JoinFam.fibreOneIso

/-- The object of an element. -/
noncomputable def objectOf (a : L) : (underlying (proj L) : SSet.{0}) _⦋0⦌ :=
  underlyingIso.inv.app _ (nerveEquiv.symm a)

/-- The vertex under an object is the family of its one element. -/
theorem coe_objectOf (a : L) :
    (objectOf a).1 = ComposableArrows.mk₀ (⟨1, fun _ => a⟩ : SumFam L) := by
  have h := JoinFam.nerveEquiv_fibreOneInv_app (nerveEquiv.symm a : (nerve L) _⦋0⦌)
  rw [Equiv.apply_symm_apply] at h
  refine nerveEquiv.injective ?_
  exact congrArg (fibreIncl (L := L) 1).obj h

/-- Zero is a unit. -/
theorem isUnitVertex_objectOf_zero : IsUnitVertex (proj L) (objectOf (0 : L)).1 := by
  let f : (⟨0, Fin.elim0⟩ : SumFam L) ⟶ ⟨1, fun _ => 0⟩ := ⟨Fin.elim0, fun b => le_of_eq (by simp [push])⟩
  refine ⟨ComposableArrows.mk₁ f, ?_, (isCoCartesianEdge_iff f).2 fun b => le_of_eq (by simp [push]), ?_⟩
  · refine (nerveMap_app_mk₁ (index L) f).trans (congrArg ComposableArrows.mk₁ ?_)
    funext i
    exact i.elim0
  · rw [coe_objectOf]
    exact ComposableArrows.ext₀ rfl

/-- A unit is the family of the one element zero. -/
theorem eq_of_isUnitVertex {x : (nerve (SumFam L)) _⦋0⦌} (h : IsUnitVertex (proj L) x) :
    x = ComposableArrows.mk₀ (⟨1, fun _ => 0⟩ : SumFam L) := by
  obtain ⟨e, he, hc, rfl⟩ := h
  obtain ⟨⟨m, x⟩, ⟨n, y⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hp : ComposableArrows.mk₁ ((index L).map f) = ComposableArrows.mk₁ (FinPtd.fold 0) :=
    (nerveMap_app_mk₁ (index L) f).symm.trans he
  obtain ⟨h₁, h₂, -⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
  obtain rfl : m = 0 := congrArg ULift.down h₁
  obtain rfl : n = 1 := congrArg ULift.down h₂
  obtain rfl : y = fun _ => 0 := funext fun b =>
    le_antisymm (((isCoCartesianEdge_iff f).1 hc b).trans_eq (Finset.sum_of_isEmpty _))
      ((Finset.sum_of_isEmpty _).symm.trans_le (f.2 b))
  exact ComposableArrows.ext₀ rfl

/-- The values of right adjoints of the underlying functor of a lax monoidal map. -/
theorem isRightAdjointValueAt_fibreMap_iff (φ : L →o L') (h₀ : 0 ≤ φ 0)
    (hφ : ∀ a b, φ a + φ b ≤ φ (a + b)) (h : nerveMap (mapLax φ h₀ hφ) ≫ proj L' = proj L)
    (b : L') (a : L) :
    IsRightAdjointValueAt (fibreMap (nerveMap (mapLax φ h₀ hφ)) h (NFin.pt 1)) (objectOf b)
      (objectOf a) ↔ IsGreatest {x | φ x ≤ b} a := by
  have hn : ∀ {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] (c : M),
      (underlyingIso (L := M)).hom.app (op ⦋0⦌) (objectOf c) = nerveEquiv.symm c := fun c =>
    Iso.inv_hom_id_app_apply underlyingIso (op ⦋0⦌) _
  have hw : fibreMap (nerveMap (mapLax φ h₀ hφ)) h (NFin.pt 1) ≫ (underlyingIso (L := L')).hom =
      (underlyingIso (L := L)).hom ≫ nerveMap φ.monotone.functor := by
    rw [← cancel_epi (underlyingIso (L := L)).inv, Iso.inv_hom_id_assoc]
    refine nerve_hom_ext fun k => ?_
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective k
    have hx : (fibreMap (nerveMap (mapLax φ h₀ hφ)) h (NFin.pt 1)).app (op ⦋0⦌) (objectOf x) =
        objectOf (φ x) := Subtype.ext <| by
      refine Eq.trans ?_ (coe_objectOf (φ x)).symm
      refine (congrArg ((nerveMap (mapLax φ h₀ hφ)).app (op ⦋0⦌)) (coe_objectOf x)).trans ?_
      exact nerveMap_app_mk₀ _ _
    refine (congrArg ((underlyingIso (L := L')).hom.app (op ⦋0⦌)) hx).trans ((hn _).trans ?_)
    exact (nerveMap_app_mk₀ φ.monotone.functor x).symm
  refine (isRightAdjointValueAt_iff_of_iso underlyingIso underlyingIso hw _ _).trans ?_
  rw [hn, hn]
  exact isRightAdjointValueAt_nerveMap_iff_isGreatest φ.monotone b a

end InfinityCat.SumFam
