import Canon.HigherCat.PointedMorita
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.InfinityCat.Operators.UnitEdge
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject

/-!
# Pointed objects that map to the unit

The unit is initial among pointed objects.  So a pointed object with a map to the unit has the unit
as a retract, and if its underlying object is zero, then so is the unit.

## Main results

* `InfinityCat.IsPointedObjects.subsingleton_end`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}

/-- If a pointed object without underlying object maps to a unit, the unit has one endomorphism. -/
theorem IsPointedObjects.subsingleton_end (h : IsPointedObjects q q' U) (hq : IsSymmetricMonoidal q)
    {x z : (underlying q' : SSet.{u}) _⦋0⦌} (hx : IsTensorOf q' ![] x.1)
    {w : (underlying q : SSet.{u}) _⦋0⦌} (hw : U.app _ z.1 = w.1) (hz : Limits.IsZero (hoObj w))
    (g : hoObj z ⟶ hoObj x) {o : (underlying q : SSet.{u}) _⦋0⦌} (ho : IsTensorOf q ![] o.1) :
    Subsingleton (hoObj o ⟶ hoObj o) := by
  obtain ⟨hq', hU, -, -, e, i, he, hec, hei, hi⟩ := h
  let F : (underlying q' : SSet.{u}) ⟶ (underlying q : SSet.{u}) :=
    Subcomplex.lift ((underlying q').ι ≫ U) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hU.1, fibre_ι_comp]))
  let Φ := (SSet.hoFunctor.map F).toFunctor
  have hti : IsTensorOf q' ![] i.1 := ⟨V'.δ 1 e, fun j => j.elim0, Edge.mk e rfl hei, hec, he⟩
  obtain ⟨a⟩ := Operators.nonempty_iso_underlyingClass_of_isTensorOf (C := ⟨V', q', hq'⟩) hx hti
  have : Quasicategory (underlying q' : SSet.{u}) :=
    Operators.quasicategory_fibre_proj ⟨V', q', hq'⟩ _
  obtain ⟨v⟩ := nonempty_unique_hom_of_isStronglyInitial (y := z) hi
  obtain ⟨w'⟩ := nonempty_unique_hom_of_isStronglyInitial (y := i) hi
  let b : hoObj z ⟶ hoObj i := g ≫ a.hom
  have e₁ : v.default ≫ b = 𝟙 (hoObj i) := (w'.uniq _).trans (w'.uniq _).symm
  have e₂ : Φ.map v.default ≫ Φ.map b = 𝟙 _ :=
    (Φ.map_comp _ _).symm.trans ((congrArg Φ.map e₁).trans (Φ.map_id _))
  have hz' : Limits.IsZero (Φ.obj (hoObj z)) := by
    rwa [show w = F.app _ z from Subtype.ext hw.symm] at hz
  have : Subsingleton (hoObj (F.app _ i) ⟶ hoObj (F.app _ i)) := ⟨fun f f' => by
    have e₃ (f : Φ.obj (hoObj i) ⟶ Φ.obj (hoObj i)) :
        f = Φ.map v.default ≫ Φ.map b ≫ f :=
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) e₂).trans (Category.id_comp f))).symm
    exact (e₃ f).trans ((congrArg (_ ≫ ·) (hz'.eq_of_src _ _)).trans (e₃ f').symm)⟩
  exact DerivedGeometry.Prestack.ZeroOnPoint.subsingleton_end_of_units (C := ⟨V, q, hq⟩)
    (x := F.app _ i) ((congrArg (fun x => IsTensorOf q x _) (funext fun i => i.elim0)).mp
      (hti.map hU)) ho

end InfinityCat
