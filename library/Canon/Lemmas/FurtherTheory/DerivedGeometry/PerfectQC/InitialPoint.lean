import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.Dualisable
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PointSheaves
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCohMonoidal
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Sheaves where an affine point is initial

If a prestack has an initial simplicial point its sheaves are the modules over the algebra of that
point, so they are compactly generated, with the dualisable objects as the compact ones, exactly
when those modules are; in particular this holds for the point and the modules over the ground ring.

## Main results

* `DerivedGeometry.FurtherTheory.exists_isEquivalence_qc_of_isStronglyInitial`.
* `DerivedGeometry.FurtherTheory.compactlyGenerated_qc_iff_of_isStronglyInitial`.
* `DerivedGeometry.FurtherTheory.compactlyGenerated_qc_point_iff`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.Operators
open scoped Cardinal

noncomputable section

namespace DerivedGeometry.FurtherTheory

variable {k : Type u} [CommRing k]

/-- Along an equivalence over pointed finite sets every object of the target has a counterpart in the
source that is as compact and as dualisable. -/
theorem exists_counterpart_of_isEquivalence {C D : SymmetricMonoidalInfinityCategory.{u + 1}}
    {E : C.total ⟶ D.total} (hE : InfinityCat.IsEquivalence E) (hp : E ≫ D.proj = C.proj)
    (z : (underlying D.proj : SSet.{u + 1}) _⦋0⦌) :
    ∃ x : (underlying C.proj : SSet.{u + 1}) _⦋0⦌,
      (∀ κ : Cardinal.{u}, SSet.IsCardinalCompact κ x ↔ SSet.IsCardinalCompact κ z) ∧
        (IsDualisable C.proj x ↔ IsDualisable D.proj z) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have hD := D.isSymmetricMonoidal.isCoCartesianFibration
  have := hC.1
  have := hD.1
  have hov : IsEquivalenceOver C.proj D.proj E := hE.isEquivalenceOver hC hD hp
  have hsm : IsSymMonFunctor C.proj D.proj E :=
    ⟨hp, (CatTransfer.exists_inverse_preserving hC hD hov).2.1⟩
  have hu := hov.isEquivalence_underlyingMap
  have := hu.2.1
  obtain ⟨G, -, h₂⟩ := hu.2.2
  obtain ⟨e, he⟩ := h₂.exists_edge z
  have := he.nonempty_invStruct.elim fun I => SSet.isIso_homMk_of_invStruct I
  let i := asIso (Truncated.HomotopyCategory.homMk e.toTruncated)
  refine ⟨G.app _ z, fun κ => (hu.isCardinalCompact_iff κ (G.app _ z)).symm.trans
    ⟨isCardinalCompact_of_retract (Retract.ofIso i.symm),
      isCardinalCompact_of_retract (Retract.ofIso i)⟩, fun h => ?_, fun h => ?_⟩
  · exact Operators.isDualisable_of_iso (C := D) i.symm (isDualisable_map (C := C) (D := D) hsm h)
  · exact IsEquivalence.isDualisable_of_app (C := C) (D := D) hsm hE
      (Operators.isDualisable_of_iso (C := D) i h)

/-- An equivalence over pointed finite sets preserves and reflects compact generation with the
dualisable objects as the compact ones. -/
theorem compactlyGenerated_iff_of_isEquivalence {C D : SymmetricMonoidalInfinityCategory.{u + 1}}
    {E : C.total ⟶ D.total} (hE : InfinityCat.IsEquivalence E) (hp : E ≫ D.proj = C.proj) :
    (InfinityCat.IsCompactlyGenerated.{u} (underlying C.proj : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable C.proj x) ↔
    (InfinityCat.IsCompactlyGenerated.{u} (underlying D.proj : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable D.proj x) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have hD := D.isSymmetricMonoidal.isCoCartesianFibration
  have := hC.1
  have := hD.1
  have hov : IsEquivalenceOver C.proj D.proj E := hE.isEquivalenceOver hC hD hp
  have hsm : IsSymMonFunctor C.proj D.proj E :=
    ⟨hp, (CatTransfer.exists_inverse_preserving hC hD hov).2.1⟩
  have hu := hov.isEquivalence_underlyingMap
  refine ⟨fun h => ⟨⟨hu.2.1, (hu.isPresentableRelativeTo_iff _).1 h.1.2⟩, fun z => ?_⟩,
    fun h => ⟨⟨hu.1, (hu.isPresentableRelativeTo_iff _).2 h.1.2⟩, fun x => ?_⟩⟩
  · obtain ⟨x, hx, hd⟩ := exists_counterpart_of_isEquivalence hE hp z
    rw [← hx, h.2, hd]
  · rw [← hu.isCardinalCompact_iff, h.2]
    exact ⟨IsEquivalence.isDualisable_of_app (C := C) (D := D) hsm hE,
      isDualisable_map (C := C) (D := D) hsm⟩

/-- If a simplicial point is initial, the sheaves are equivalent to the modules over the algebra of
the point, with their tensor products. -/
theorem exists_isEquivalence_qc_of_isStronglyInitial (Y : Prestack k)
    {v : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v) :
    ∃ e : (Prestack.QCTensor Y : SSet.{u + 1}) ⟶
        (fibre (simplicialModuleFamilyProj k ≫ fst _ NFin.{u + 1})
          ((Prestack.simplicialPointsOf.algebra Y).app _ v) : SSet.{u + 1}),
      InfinityCat.IsEquivalence e ∧ e ≫ familyFibreProj (simplicialModuleFamilyProj k)
        ((Prestack.simplicialPointsOf.algebra Y).app _ v) = Prestack.qcProj Y := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensor_NFin (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})
  let s := (Prestack.simplicialPointsOf.algebra Y).app (op ⦋0⦌) v
  let g := Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}
  have hg : lift (SSet.const v) (𝟙 _) ≫ g = lift (SSet.const s) (𝟙 _) := by
    rw [lift_whiskerRight, SSet.const_comp]
  obtain ⟨e, heπ, -, he⟩ := hq.1.exists_evaluation_trivialFibration_of_isStronglyInitial hv
    (g := g) (by rw [hg]; exact isPullback_familyFibre (simplicialModuleFamilyProj k) s)
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := Prestack.qcMonoidal hq Y
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have := (hq.2 s).isCoCartesianFibration.1
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  have := quasicategory_of_innerFibration (familyFibreProj (simplicialModuleFamilyProj k) s)
  have : Quasicategory (coCartesianSections (simplicialModuleFamilyProj k) g : SSet.{u + 1}) :=
    inferInstanceAs (Quasicategory C.total)
  exact ⟨e, isEquivalence_of_trivialFibration e fun n =>
    he _ (MorphismProperty.monomorphisms.infer_property _), heπ⟩

/-- If a simplicial point is initial, the sheaves are compactly generated with the dualisable ones
as the compact ones exactly when the modules over the algebra of the point are. -/
theorem compactlyGenerated_qc_iff_of_isStronglyInitial (Y : Prestack k)
    {v : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v) :
    (InfinityCat.IsCompactlyGenerated.{u} (Prestack.QC Y : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (Prestack.qcProj Y) x) ↔
    (InfinityCat.IsCompactlyGenerated.{u} (underlying (familyFibreProj
        (simplicialModuleFamilyProj k)
        ((Prestack.simplicialPointsOf.algebra Y).app _ v)) : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (familyFibreProj
        (simplicialModuleFamilyProj k)
        ((Prestack.simplicialPointsOf.algebra Y).app _ v)) x) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨e, he, hp⟩ := exists_isEquivalence_qc_of_isStronglyInitial Y hv
  exact compactlyGenerated_iff_of_isEquivalence (C := Prestack.qcMonoidal hq Y)
    (D := ⟨_, familyFibreProj (simplicialModuleFamilyProj k) _, hq.2 _⟩) he hp

/-- The point has an initial simplicial point, over the ground ring. -/
theorem exists_isStronglyInitial_point (k : Type u) [CommRing k] :
    ∃ v : (Prestack.simplicialPointsOf (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial v ∧ (Prestack.simplicialPointsOf.algebra (Prestack.point k)).app _ v =
        nerveEquiv.symm (Prestack.point.groundRing k) := by
  have := Prestack.point.isIso_algebra k
  obtain ⟨v, hv⟩ := ((isIso_iff_bijective ((Prestack.simplicialPointsOf.algebra
    (Prestack.point k)).app (op ⦋0⦌))).1 inferInstance).2
      (nerveEquiv.symm (Prestack.point.groundRing k))
  refine ⟨v, (isStronglyInitial_app_iff_of_isIso
    (Prestack.simplicialPointsOf.algebra (Prestack.point k)) v).1 ?_, hv⟩
  rw [hv]
  exact fun n σ hσ =>
    nerve_boundary_extension_of_isInitial (Prestack.point.isInitialGroundRing k) n σ hσ

/-- **The sheaves on the point are compactly generated, with the dualisable ones as the compact
ones, exactly when the modules over the ground ring are.** -/
theorem compactlyGenerated_qc_point_iff (k : Type u) [CommRing k] :
    (InfinityCat.IsCompactlyGenerated.{u} (Prestack.QC (Prestack.point k) : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
        IsDualisable (Prestack.qcProj (Prestack.point k)) x) ↔
    (InfinityCat.IsCompactlyGenerated.{u} (underlying (familyFibreProj
        (simplicialModuleFamilyProj k)
        (nerveEquiv.symm (Prestack.point.groundRing k))) : SSet.{u + 1}) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (familyFibreProj
        (simplicialModuleFamilyProj k)
        (nerveEquiv.symm (Prestack.point.groundRing k))) x) := by
  obtain ⟨v, hv, hv'⟩ := exists_isStronglyInitial_point k
  rw [← hv']
  exact compactlyGenerated_qc_iff_of_isStronglyInitial (Prestack.point k) hv

end DerivedGeometry.FurtherTheory

end
