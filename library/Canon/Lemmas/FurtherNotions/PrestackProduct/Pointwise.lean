import Canon.DerivedGeometry.ExteriorProduct
import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.InfinityCat.CatTransfer.SectionSpace
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Products of prestacks

Two maps out of a prestack exhibit a product exactly if over every algebra its points are the
pairs of points of the two factors, up to equivalence.  The prestack of pairs is a product, and
products are symmetric and unique up to equivalence.

## Main results

* `FurtherNotions.isProduct_iff_forall_isEquivalence`
* `FurtherNotions.isProduct_prod`
* `FurtherNotions.IsProduct.symm`
* `FurtherNotions.IsProduct.comp_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherNotions

/-- The points of a fibre product over a vertex of the base are the pairs of points. -/
theorem isIso_lift_fibreMap_pullback {X Y S : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S) (s : S _⦋0⦌) :
    IsIso (lift (fibreMap (pullback.fst p q) rfl s)
      (fibreMap (pullback.snd p q) pullback.condition.symm s) :
        (fibre (pullback.fst p q ≫ p) s : SSet.{u}) ⟶ (fibre p s : SSet.{u}) ⊗ fibre q s) := by
  have hl : (fst (fibre p s : SSet.{u}) (fibre q s : SSet.{u}) ≫ (fibre p s).ι) ≫ p =
      (snd _ _ ≫ (fibre q s).ι) ≫ q := by
    rw [Category.assoc, Category.assoc, fibre_ι_comp, fibre_ι_comp, comp_const, comp_const]
  have hc : pullback.lift _ _ hl ≫ pullback.fst p q ≫ p = SSet.const s := by
    rw [pullback.lift_fst_assoc, Category.assoc, fibre_ι_comp, comp_const]
  refine ⟨Subcomplex.lift (pullback.lift _ _ hl) (range_le_fibre _ _ _ hc), ?_, ?_⟩
  · refine (cancel_mono (fibre _ s).ι).1 (pullback.hom_ext ?_ ?_)
    · simp [fibreMap, pullback.lift_fst]
    · simp [fibreMap, pullback.lift_snd]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (cancel_mono (fibre p s).ι).1 (by simp [fibreMap, pullback.lift_fst])
    · exact (cancel_mono (fibre q s).ι).1 (by simp [fibreMap, pullback.lift_snd])

/-- A map of left fibrations is an equivalence exactly if it is one on fibres. -/
theorem isEquivalence_iff_forall_fibreMap {X Y S : SSet.{u}} [Quasicategory S] {p : X ⟶ S}
    {q : Y ⟶ S} (hp : leftFibrations p) (hq : leftFibrations q) {F : X ⟶ Y} (hF : F ≫ q = p) :
    IsEquivalence F ↔ ∀ s, IsEquivalence (fibreMap F hF s) := by
  have hp' := isCoCartesianFibration_of_leftFibrations hp
  have hq' := isCoCartesianFibration_of_leftFibrations hq
  have := hp'.1
  have := hq'.1
  refine ⟨fun h s => (h.isEquivalenceOver hp' hq' hF).isEquivalence_fibreMap s, fun h => ?_⟩
  subst hF
  exact isEquivalence_of_fibrewise hq' hp'
    (fun e _ => CatTransfer.isCoCartesianEdge_of_leftFibrations hq _) h

variable {k : Type u} [CommRing k] {X Y Z W : Prestack k}

/-- **Products of prestacks are taken pointwise**: two maps exhibit a product exactly if over
every animated algebra the points of the source are the pairs of points of the targets. -/
theorem isProduct_iff_forall_isEquivalence (p : Z ⟶ X) (q : Z ⟶ Y) :
    IsProduct p q ↔ ∀ A : (animatedAlgebras k) _⦋0⦌,
      IsEquivalence (lift (fibreMap (Hom.points p) (Hom.points_proj p) A)
        (fibreMap (Hom.points q) (Hom.points_proj q) A)) := by
  have := animatedAlgebras.quasicategory k
  have hL := (pullback.lift_fst_assoc (Hom.points p) (Hom.points q)
    ((Hom.points_proj p).trans (Hom.points_proj q).symm) X.proj).trans (Hom.points_proj p)
  refine (isEquivalence_iff_forall_fibreMap Z.2 (SSet.leftFibrations.fst_comp_pullback X.2 Y.2)
    hL).trans (forall_congr' fun A => ?_)
  have := isIso_lift_fibreMap_pullback X.proj Y.proj A
  have e : fibreMap _ hL A ≫ lift (fibreMap (pullback.fst X.proj Y.proj) rfl A)
      (fibreMap (pullback.snd X.proj Y.proj) pullback.condition.symm A) =
        lift (fibreMap (Hom.points p) (Hom.points_proj p) A)
          (fibreMap (Hom.points q) (Hom.points_proj q) A) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (cancel_mono (fibre X.proj A).ι).1 (by simp [fibreMap, pullback.lift_fst])
    · exact (cancel_mono (fibre Y.proj A).ι).1 (by simp [fibreMap, pullback.lift_snd])
  let i := asIso (lift (fibreMap (pullback.fst X.proj Y.proj) rfl A)
    (fibreMap (pullback.snd X.proj Y.proj) pullback.condition.symm A))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.iso_comp_iso (Iso.refl _) i
    rwa [Iso.refl_hom, Category.id_comp, asIso_hom, e] at this
  · have := h.iso_comp_iso (Iso.refl _) i.symm
    rwa [Iso.refl_hom, Category.id_comp, ← e, Category.assoc, Iso.symm_hom,
      asIso_inv, IsIso.hom_inv_id, Category.comp_id] at this

/-- The prestack of pairs of points is a product. -/
theorem isProduct_prod (X Y : Prestack k) : IsProduct (prod.fst X Y) (prod.snd X Y) := by
  have := animatedAlgebras.quasicategory k
  have := (SSet.leftFibrations.fst_comp_pullback X.2 Y.2).innerFibration
  have : Quasicategory (pullback X.proj Y.proj) :=
    quasicategory_of_innerFibration (pullback.fst X.proj Y.proj ≫ X.proj)
  have e : pullback.lift (Hom.points (prod.fst X Y)) (Hom.points (prod.snd X Y))
      ((Hom.points_proj _).trans (Hom.points_proj _).symm) = 𝟙 (prod X Y).points :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
      ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)
  exact (congrArg IsEquivalence e).mpr (isEquivalence_of_isIso (𝟙 (pullback X.proj Y.proj)))

/-- Products of prestacks are symmetric. -/
theorem IsProduct.symm {p : Z ⟶ X} {q : Z ⟶ Y} (h : IsProduct p q) : IsProduct q p := by
  have := h.iso_comp_iso (Iso.refl _) (pullbackSymmetry X.proj Y.proj)
  refine (congrArg IsEquivalence ?_).mp this
  refine pullback.hom_ext ?_ ?_
  · simp [pullback.lift_fst, pullback.lift_snd]
  · simp [pullback.lift_fst, pullback.lift_snd]

/-- A product is unique up to equivalence, and everything equivalent to it is one. -/
theorem IsProduct.comp_iff {p : Z ⟶ X} {q : Z ⟶ Y} (h : IsProduct p q) (r : W ⟶ Z) :
    IsProduct (r ≫ p) (r ≫ q) ↔ IsEquivalence (Hom.points r) := by
  have e : pullback.lift (Hom.points (r ≫ p)) (Hom.points (r ≫ q))
      ((Hom.points_proj _).trans (Hom.points_proj _).symm) = Hom.points r ≫
        pullback.lift (Hom.points p) (Hom.points q)
          ((Hom.points_proj _).trans (Hom.points_proj _).symm) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      rfl
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      rfl
  refine (iff_of_eq (congrArg IsEquivalence e)).trans ⟨fun h' => ?_, fun h' => h'.comp h⟩
  exact IsEquivalence.of_comp_right h h'

end FurtherNotions
