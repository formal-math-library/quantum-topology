import Canon.HigherFusion.Ribbon.Truncation
import Canon.HigherFusion.Ribbon.FixedPoint
import Canon.HigherFusion.Ribbon.Functors
import Canon.Lemmas.CobordismLurie.FirstHoCat.Complete
import Canon.Lemmas.CobordismLurie.FirstHoCat.HoCat
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.KMonoidalLevel
import Canon.Lemmas.HigherFusion.Ribbon.CoherentEdge

/-!
# Components of the space of objects are isomorphism classes

In a complete Segal space the components of the space of objects are the isomorphism classes of
the homotopy category.  For a complete ribbon category this identifies the components of the
space of objects with the isomorphism classes of the truncation of its underlying braided
category.

## Main results

* `HigherCat.hoCat.nonempty_iso_iff_π₀_eq`: isomorphism classes in a complete Segal space.
* `HigherFusion.isCompleteSegalSpace_truncationLevels`: the underlying category of a 2-monoidal
  space is complete.
* `HigherFusion.RotatedPictureExtension.exists_objectClasses_equiv`: the components of the objects are
  the isomorphism classes of the truncation.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace HigherCat

/-- In a complete Segal space with a Kan complex of objects, two objects are isomorphic in the
homotopy category exactly when they lie in one component. -/
theorem hoCat.nonempty_iso_iff_π₀_eq {X : NUpleSimplicialSpace.{u} 1}
    (hc : IsCompleteSegalSpace X.zeroSlice) [SSet.KanComplex (X.obj (op (zeroIndex 1)))]
    (x y : X.Obj) :
    Nonempty (hoCat.mk x ≅ hoCat.mk y) ↔ SSet.π₀.mk x = SSet.π₀.mk y := by
  let a : CobordismLurie.FirstHoCat X hc.1 := ⟨x⟩
  let b : CobordismLurie.FirstHoCat X hc.1 := ⟨y⟩
  have := CobordismLurie.FirstHoCat.isEquivalence_toHoCat (Y := X) (h := hc.1)
  exact ⟨fun ⟨i⟩ => CobordismLurie.FirstHoCat.π₀_eq_of_iso hc (a := a) (b := b)
      ((CobordismLurie.FirstHoCat.toHoCat (Y := X) (h := hc.1)).preimageIso i),
    fun e => ((CobordismLurie.FirstHoCat.nonempty_iso_iff_of_complete hc a b).2 e).map
      (CobordismLurie.FirstHoCat.toHoCat (Y := X) (h := hc.1)).mapIso⟩

/-- The value of a coherent transformation at a vertex is that of its component. -/
theorem coherentNat.pointAt_eq_component {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}
    (φ : (coherentNat F G) _⦋0⦌) (d : D) (x : (F.obj d) _⦋0⦌) :
    φ.1.pointAt d x = (coherentNat.component φ d).app (op ⦋0⦌) x :=
  congrArg ((φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌))
    (Prod.ext ((congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => (F.obj d).map θ.op x)
        (SimplexCategory.isTerminalZero.hom_ext _ _)).trans
          (Functor.map_id_apply (F.obj d) _ x)) (Prod.ext
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))))

end HigherCat

namespace HigherFusion

open HigherCat

variable {Y : NUpleSimplicialSpace.{u} (2 + 1)}

/-- The underlying category of a 2-monoidal space is a complete Segal space. -/
theorem isCompleteSegalSpace_truncationLevels (hY : IsKMonoidal 2 0 Y) :
    IsCompleteSegalSpace ((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)).zeroSlice := by
  have h := (IsHybrid.curry_obj (IsHybrid.curry_obj (m := 1) hY.1 ⦋1⦌) ⦋1⦌).2.2.1 0 le_rfl
    (zeroIndex 1)
  rwa [show zeroAfter (0 : Fin 1) (zeroIndex 1) = zeroIndex 1 from
    funext fun j => ite_self _, slice_first_eq_zeroSlice] at h

/-- In a 2-monoidal space two objects are isomorphic in the truncation exactly when they lie in
one component of the level `(1, 1, 0)`. -/
theorem nonempty_truncation_iso_iff (hY : IsKMonoidal 2 0 Y)
    (x y : ((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)).Obj) :
    Nonempty ((hoCat.mk x : BraidedTruncation Y) ≅ hoCat.mk y) ↔
      SSet.π₀.mk x = SSet.π₀.mk y :=
  haveI : SSet.KanComplex (((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)).obj (op (zeroIndex 1))) :=
    hY.1.2.1 _
  hoCat.nonempty_iso_iff_π₀_eq (isCompleteSegalSpace_truncationLevels hY) x y

namespace RotatedPictureExtension

/-- The comparison at the cell of one point is a bijection from the components of the objects to
those of the objects of the truncation. -/
theorem bijective_mapπ₀_objects (C : RotatedPictureExtension) :
    Function.Bijective (SSet.mapπ₀
      (coherentNat.component C.comparison (op (squareBox 0)) ≫ C.squareObjects)) :=
  ((C.isWeakEquivalence_comparison _).comp
    (isWeakEquivalence_of_isIso (C.Y.map (eqToHom toIndex_squareBox.symm).op))).bijective_mapπ₀

variable {C : RotatedPictureExtension} (hC : C.IsFixedPoint)

include hC in
/-- Two objects of a complete ribbon category are isomorphic in the truncation exactly when they
lie in one component of the space of objects. -/
theorem IsFixedPoint.nonempty_truncationObj_iso_iff (a b : C.objects _⦋0⦌) :
    Nonempty (C.objectClass a ≅ C.objectClass b) ↔ SSet.π₀.mk a = SSet.π₀.mk b := by
  have e : ∀ x : C.objects _⦋0⦌, SSet.mapπ₀
      (coherentNat.component C.comparison (op (squareBox 0)) ≫ C.squareObjects) (SSet.π₀.mk x) =
      SSet.π₀.mk (C.objectClass x).as := fun x =>
    (SSet.mapπ₀_mk _ _).trans (congrArg (fun v => SSet.π₀.mk (C.squareObjects.app (op ⦋0⦌) v))
      (coherentNat.pointAt_eq_component C.comparison (op (squareBox 0)) x).symm)
  refine (nonempty_truncation_iso_iff hC.isKMonoidal _ _).trans ?_
  exact Iff.trans ⟨fun h => (e a).trans (h.trans (e b).symm),
    fun h => (e a).symm.trans (h.trans (e b))⟩ C.bijective_mapπ₀_objects.1.eq_iff

/-- Every object of the truncation is isomorphic to a value on the cell of one point. -/
theorem exists_truncationObj_iso (C : RotatedPictureExtension) (X : BraidedTruncation C.Y) :
    ∃ a : C.objects _⦋0⦌, Nonempty (C.objectClass a ≅ X) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 X
  obtain ⟨c, hc⟩ := C.bijective_mapπ₀_objects.2 (SSet.π₀.mk x)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨a, CobordismLow.nonempty_hoCat_iso_of_π₀_mk_eq ?_⟩
  exact (congrArg (fun v => SSet.π₀.mk (C.squareObjects.app (op ⦋0⦌) v))
    (coherentNat.pointAt_eq_component C.comparison (op (squareBox 0)) a)).trans
      ((SSet.mapπ₀_mk _ _).symm.trans hc)

include hC in
/-- The components of the space of objects of a complete ribbon category are the isomorphism
classes of the truncation of its underlying braided category. -/
theorem IsFixedPoint.exists_objectClasses_equiv :
    ∃ e : SSet.π₀ C.objects ≃ Quotient (isIsomorphicSetoid (BraidedTruncation C.Y)),
      ∀ a, e (SSet.π₀.mk a) = Quotient.mk _ (C.objectClass a) := by
  let f : SSet.π₀ C.objects → Quotient (isIsomorphicSetoid (BraidedTruncation C.Y)) :=
    SSet.π₀.lift (fun a => Quotient.mk _ (C.objectClass a)) fun a b e =>
      Quotient.sound ((hC.nonempty_truncationObj_iso_iff a b).2 (SSet.π₀.sound e))
  refine ⟨Equiv.ofBijective f ⟨fun p q h => ?_, fun q => ?_⟩, fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective p
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective q
    exact (hC.nonempty_truncationObj_iso_iff a b).1 (Quotient.exact h)
  · obtain ⟨X, rfl⟩ := Quotient.exists_rep q
    obtain ⟨a, ha⟩ := C.exists_truncationObj_iso X
    exact ⟨SSet.π₀.mk a, Quotient.sound ha⟩

end RotatedPictureExtension

end HigherFusion

end
