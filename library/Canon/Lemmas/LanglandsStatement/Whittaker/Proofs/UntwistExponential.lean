import Canon.Lemmas.LanglandsStatement.InvertibleSheaf
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsDualisable

/-!
# Pullbacks of the exponential crystal are invertible

At every dg point a pullback of the exponential crystal has a frame, so its value is isomorphic to
that of the structure sheaf.  Being dualisable, it has an inverse for tensoring, as the untwisting
of the cohomology twisted by it needs.

## Main results

* `DerivedGeometry.Prestack.nonempty_iso_value_structureSheaf_of_isFrame`: values with frames.
* `LanglandsStatement.IsExponentialDModule.exists_isTensorWith_pullback`: the inverse.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry CommDGAlgCat

namespace DerivedGeometry.Prestack

open LanglandsStatement

/-- A sheaf with a frame at a dg point has there a value isomorphic to that of the structure
sheaf. -/
theorem nonempty_iso_value_structureSheaf_of_isFrame {k : Type u} [CommRing k] [Algebra ℚ k]
    {Y : Prestack k} {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hx : ∀ M (_ : tupleOf ((sectionMap Y x).app _ y) = M) (j : Fin M.index.card),
      ∃ v, IsFrame (levelModule M j) v) :
    Nonempty (hoObj ((InfinityCat.underlyingMap (evaluation Y y) (evaluation_proj Y y)).app _ x) ≅
      hoObj ((InfinityCat.underlyingMap (evaluation Y y) (evaluation_proj Y y)).app _
        (structureSheaf Y))) := by
  suffices key : ∀ (v : (DGAlgebra k) _⦋0⦌) (F : (QCohTensor Y : SSet.{u + 1}) ⟶ Mod v)
      (hF : F ≫ modProj v = qcohProj Y),
      (F ≫ (Mod v).ι).app _ (structureSheaf Y).1 = (unitSection k).app _ v →
      (F ≫ (Mod v).ι).app _ x.1 = (sectionMap Y x).app _ y →
        Nonempty (hoObj ((InfinityCat.underlyingMap F hF).app _ x) ≅
          hoObj ((InfinityCat.underlyingMap F hF).app _ (structureSheaf Y))) from
    key _ _ _ (evaluation_structureSheaf Y y) (evaluation_eq_section Y y x.1)
  intro v F hF hu hs
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  have := quasicategory_moduleCategory R
  obtain ⟨N, hN⟩ := exists_eq_moduleObject (R := R) ((InfinityCat.underlyingMap F hF).app _ x)
  have hO : (InfinityCat.underlyingMap F hF).app _ (structureSheaf Y) =
      moduleObject R (SemifreeModule.unit R.1.obj) :=
    Subtype.ext (Subtype.ext (hu.trans (unitSection_algebraVertex R)))
  have hT : tupleOf ((sectionMap Y x).app _ y) =
      (⟨R, FinPtd.of 1, fun _ => N⟩ : SemifreeTuple k) := by
    rw [← hs, show (F ≫ (Mod (algebraVertex R)).ι).app _ x.1 =
      (moduleCategoryIncl R).app _ (moduleObject R N) from congrArg
        ((moduleCategoryIncl R).app _) hN]
    rfl
  obtain ⟨w, hw⟩ := hx _ hT (0 : Fin 1)
  obtain ⟨g, hg⟩ := IsFrame.exists_quasiIso (N := N) hw
  have := SemifreePair.isIso_homMk_chainMapEdge_ofHom (R := R) hg
  exact ⟨eqToIso (congrArg SSet.hoObj hN) ≪≫
    (asIso (Truncated.HomotopyCategory.homMk
      (chainMapEdge (R := R) (DGModule.homCycleOfHom g)).toTruncated)).symm ≪≫
    eqToIso (congrArg SSet.hoObj hO.symm)⟩

end DerivedGeometry.Prestack

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- **Pullbacks of the exponential crystal have inverses for tensoring.** -/
theorem IsExponentialDModule.exists_isTensorWith_pullback [Algebra ℚ k]
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialDModule e) {Z : Prestack k}
    (c : Z ⟶ (ClassicalPrestack.affineLine k).deRham) :
    ∃ x', IsTensorWith x'
      (SSet.const ((Prestack.underlyingPullback c).app _ e) : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z)) := by
  have := quasicategory_dgAlgebra k
  refine exists_isTensorWith_structureSheaf_of_forall (isCoCartesianFamily_moduleFamilyProj k)
    (fun v => ?_) (he.isDualisable_pullback c) fun y =>
      Prestack.nonempty_iso_value_structureSheaf_of_isFrame y fun M hM j =>
        he.exists_isFrame_pullback c y M hM j
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  exact isSymmetricMonoidal_modProj R

end LanglandsStatement

end
