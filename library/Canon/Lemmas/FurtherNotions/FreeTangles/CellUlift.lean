import Canon.HigherCat.Cell
import Canon.Lemmas.HigherCat.Pointed

/-!
# Cells and their boundaries in a larger universe

A represented space of a larger universe is the lift of the small one, and so is its boundary.  The
map that classifies a lifted point is the lift of the map that classifies the point.

## Main definitions

* `FurtherNotions.FreeTangles.cellUlift c`, `FurtherNotions.FreeTangles.boundaryUlift c`

## Main results

* `FurtherNotions.FreeTangles.cellUlift_desc`, `FurtherNotions.FreeTangles.boundaryι_cellUlift`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace FurtherNotions.FreeTangles

variable {N : ℕ} (c : Fin N → SimplexCategory)

/-- The represented space of a larger universe is the lift of the small one. -/
def cellUlift : representable.{u} c ≅ representable.{0} c ⋙ SSet.uliftFunctor.{u, 0} :=
  NatIso.ofComponents (fun m => NatIso.ofComponents
    (fun _ => (Equiv.ulift.trans (Equiv.ulift.symm.trans Equiv.ulift.symm) :
      ULift.{u} (m.unop ⟶ c) ≃ ULift.{u} (ULift.{0} (m.unop ⟶ c))).toIso)
    fun _ => rfl) fun _ => rfl

/-- The boundary of a represented space of a larger universe is the lift of the small one. -/
def boundaryUlift : representableBoundary.{u} c ≅
    representableBoundary.{0} c ⋙ SSet.uliftFunctor.{u, 0} :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents
    (fun _ => Equiv.toIso
      { toFun := fun f => ULift.up ⟨ULift.up f.1.down, f.2⟩
        invFun := fun f => ⟨ULift.up f.down.1.down, f.down.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    fun _ => rfl) fun _ => rfl

/-- The lifts of a represented space and of its boundary are compatible. -/
@[reassoc]
theorem boundaryι_cellUlift : representableBoundaryι.{u} c ≫ (cellUlift.{u} c).hom =
    (boundaryUlift.{u} c).hom ≫
      Functor.whiskerRight (representableBoundaryι.{0} c) SSet.uliftFunctor.{u, 0} :=
  rfl

variable {c}

/-- The map that classifies a point, followed by `f`, classifies the image of the point. -/
theorem desc_comp {A B : NUpleSimplicialSpace.{u} N} (f : A ⟶ B) (a : A.obj (op c) _⦋0⦌) :
    representable.desc a ≫ f = representable.desc ((f.app _).app _ a) := by
  ext m l g : 6
  exact (NatTrans.naturality_apply (f.app m) (l.unop.const ⦋0⦌ 0).op _).trans
    (congrArg _ (ConcreteCategory.congr_hom (congr_app (f.naturality _) (op ⦋0⦌)) a))

/-- The map that classifies a lifted point is the lifted classifying map. -/
@[reassoc]
theorem cellUlift_desc {A : NUpleSimplicialSpace.{0} N} (a : A.obj (op c) _⦋0⦌) :
    (cellUlift.{u} c).hom ≫ Functor.whiskerRight (representable.desc a) SSet.uliftFunctor.{u, 0} =
      representable.desc (C := A ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up a) :=
  rfl

/-- A monomorphism of spaces lifts to a monomorphism in a larger universe. -/
theorem mono_whiskerRight_uliftFunctor {A B : NUpleSimplicialSpace.{0} N} (f : A ⟶ B) [Mono f] :
    Mono (Functor.whiskerRight f SSet.uliftFunctor.{u, 0}) :=
  (NatTrans.mono_iff_mono_app _).2 fun K => (NatTrans.mono_iff_mono_app _).2 fun m =>
    (mono_iff_injective _).2 fun _ _ h => ULift.ext _ _
      ((mono_iff_injective ((f.app K).app m)).1 inferInstance (congrArg ULift.down h))

end FurtherNotions.FreeTangles
