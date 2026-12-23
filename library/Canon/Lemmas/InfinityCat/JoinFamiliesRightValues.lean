import Canon.Lemmas.InfinityCat.JoinFamiliesTensor
import Canon.Lemmas.InfinityCat.JoinFamiliesUnit
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.InfinityCat.RightAdjointValueNerve

/-!
# Right adjoints and units of maps of families in join-semilattices

On the underlying infinity-categories of the families in join-semilattices, a map of families
given by a monotone map `φ` has at an element `b` the right adjoint value `a` exactly when `a` is
the greatest element with `φ a ≤ b`, and the units are the least elements.

## Main results

* `InfinityCat.JoinFam.isRightAdjointValueAt_fibreMap_iff`
* `InfinityCat.JoinFam.isUnitVertex_iff_val_eq_bot`
* `InfinityCat.JoinFam.objectOf a`: the object of an element.
-/

universe w

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.JoinFam

variable {L L' : Type} [SemilatticeSup L] [OrderBot L] [SemilatticeSup L'] [OrderBot L']

/-- The object of an element. -/
noncomputable def objectOf (a : L) : (underlying (proj L) : SSet.{0}) _⦋0⦌ :=
  (underlyingIso (L := L)).inv.app _ (nerveEquiv.symm a)

omit [OrderBot L] in
/-- The object of an element carries that element. -/
theorem val_objectOf (a : L) : val (objectOf a) = a :=
  (val_underlyingIso_inv _).trans (nerveEquiv.apply_symm_apply a)

omit [OrderBot L] in
/-- The vertex under an object is the family of its one element. -/
theorem coe_eq_point (x : (underlying (proj L) : SSet.{0}) _⦋0⦌) :
    x.1 = ComposableArrows.mk₀ (point (val x)) := by
  refine nerveEquiv.injective ?_
  refine (nerveEquiv_coe_eq x).trans ?_
  have h : family x = fun _ => val x := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  rw [h]
  rfl

/-- The units are the objects of the least element. -/
theorem isUnitVertex_iff_val_eq_bot (x : (underlying (proj L) : SSet.{0}) _⦋0⦌) :
    IsUnitVertex (proj L) x.1 ↔ val x = ⊥ := by
  rw [coe_eq_point]
  constructor
  · rintro ⟨e, he, hc, h0⟩
    exact JoinFam.mk₀_point_eq_iff.1
      (h0.symm.trans (JoinFam.δ_zero_eq_point_bot_of_isCoCartesianEdge e he hc))
  · intro h
    rw [h]
    exact ⟨_, JoinFam.proj_app_mk₁_emptyHom _, JoinFam.isCoCartesianEdge_emptyHom_point_bot,
      JoinFam.δ_zero_mk₁ _⟩

omit [OrderBot L] [OrderBot L'] in
/-- The values of right adjoints of the functor of a monotone map. -/
theorem isRightAdjointValueAt_fibreMap_iff (φ : L →o L')
    (h : nerveMap (mapMonotone φ) ≫ proj L' = proj L)
    (b : (underlying (proj L') : SSet.{0}) _⦋0⦌) (a : (underlying (proj L) : SSet.{0}) _⦋0⦌) :
    IsRightAdjointValueAt (fibreMap (nerveMap (mapMonotone φ)) h (NFin.pt 1)) b a ↔
      IsGreatest {x | φ x ≤ val b} (val a) := by
  have hw : fibreMap (nerveMap (mapMonotone φ)) h (NFin.pt 1) ≫
      (underlyingIso (L := L')).hom =
        (underlyingIso (L := L)).hom ≫ nerveMap φ.monotone.functor := by
    rw [← cancel_epi (underlyingIso (L := L)).symm.hom, ← Category.assoc,
      fibreMap_nerveMap_mapMonotone φ h]
    simp
  have hn : ∀ {M : Type} [SemilatticeSup M] (c : (underlying (proj M) : SSet.{0}) _⦋0⦌),
      (underlyingIso (L := M)).hom.app (op ⦋0⦌) c = nerveEquiv.symm (val c) := fun c =>
    nerveEquiv.injective ((nerveEquiv_underlyingIso_hom c).trans
      (nerveEquiv.apply_symm_apply _).symm)
  refine (isRightAdjointValueAt_iff_of_iso (underlyingIso (L := L)) (underlyingIso (L := L'))
    hw b a).trans ?_
  rw [hn b, hn a]
  exact isRightAdjointValueAt_nerveMap_iff_isGreatest φ.monotone (val b) (val a)

end InfinityCat.JoinFam
