import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Proofs.ConstantTensor
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.SpreadCrystals
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SheafProducts
import Canon.Lemmas.SatakeTheory.DerivedFoundations.QuotientPrestacks

/-!
# Exterior products on the sections of the Grassmannian of a torus

On the section of `Gr_{T,X²}` through two points `a` and `b` of `Gr_T`, over the pairs of different
points of the curve, the exterior product of the D-modules of two objects `A` and `B` of the Satake
category of the torus is constant, of rank `dim A_a · dim B_b`.

## Main results

* `SatakeTheory.nonempty_hoPull_iso_biproduct_shift`: pullbacks of constant sheaves are constant.
* `LanglandsStatement.IsFusionSection.separatedSection_comp_separatedPart`: the parts of a section.
* `LanglandsStatement.IsFusionSection.nonempty_iso_of_isTensorOf`: the exterior product on it.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry CartesianMonoidalCategory SSet Limits
open DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack InfinityCat
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsSatake LanglandsSatake.Torus
open SatakeTheory SatakeTheory.CoarseFunctor

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

/-- Pullbacks of constant sheaves are constant. -/
theorem nonempty_hoPull_iso_biproduct_shift (f : Y ⟶ Z) {ι : Type} [Finite ι] {m : ℤ}
    {M : StableHomotopy (isStableCategory_qcoh Z)}
    (hM : Nonempty (M ≅ ⨁ fun _ : ι => (unitObject Z)⟦m⟧)) :
    Nonempty ((hoPull f).obj M ≅ ⨁ fun _ : ι => (unitObject Y)⟦m⟧) := by
  obtain ⟨e⟩ := hM
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Z)
    (hD := isStableCategory_qcoh Y) (preservesSmallColimits_underlyingPullback_field f)
  exact ⟨(hoPull f).mapIso e ≪≫ Functor.mapBiproduct _ _ ≪≫ biproduct.mapIso fun _ =>
    ((hoPull f).commShiftIso m).app (unitObject Z) ≪≫
      (shiftFunctor _ m).mapIso (eqToIso (hoPull_obj_unitObject f))⟩

end SatakeTheory

/-- Pullbacks of crystals along the two ways round a square agree. -/
theorem DerivedGeometry.ClassicalPrestack.dmodPullback_app_eq {k : Type u} [CommRing k]
    [Algebra ℚ k] {A B C D : ClassicalPrestack k} {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {G : B.toBasedCategory ⥤ᵇ D.toBasedCategory} {F' : A.toBasedCategory ⥤ᵇ C.toBasedCategory}
    {G' : C.toBasedCategory ⥤ᵇ D.toBasedCategory} (h : F.comp G = F'.comp G')
    (x : (QCoh D.deRham : SSet.{u + 1}) _⦋0⦌) :
    (dmodPullback F).app _ ((dmodPullback G).app _ x) =
      (dmodPullback F').app _ ((dmodPullback G').app _ x) := by
  have key {B : ClassicalPrestack k} (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
      (G : B.toBasedCategory ⥤ᵇ D.toBasedCategory) :
      (dmodPullback F).app _ ((dmodPullback G).app _ x) = (dmodPullback (F.comp G)).app _ x :=
    (congrArg (fun m => m.app _ x) (underlyingPullback_comp (ClassicalPrestack.deRhamMap F)
      (ClassicalPrestack.deRhamMap G))).symm
  rw [key, key, h]

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] {a b : TorusGrassmannianPoints k M}
  {s : TrivialisedTorsor.Class (torusScheme k M)
    (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))}

/-- **The parts of a fusion section**, over the pairs of different points of the curve, are the
sections over the curve through its points. -/
theorem IsFusionSection.separatedSection_comp_separatedPart (hs : IsFusionSection a b s)
    {c : separatedGrassmannian X (torusScheme k M) (id : ULift.{u} Bool → _) ≅
      blockProduct X (torusScheme k M) (id : ULift.{u} Bool → _)} (hc : IsFactorisation c)
    {i : ULift.{u} Bool} {t : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X {j : ULift.{u} Bool // id j = i}))))}
    (ht : ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X {j : ULift.{u} Bool // id j = i},
      ∃ r, TrivialisedTorsor.toClass r = fibreClass t z ∧
        HasLoopClassAt r (coord z ⟨i, rfl⟩) (if i.down then b else a)) :
    (separatedSection (fun _ => isBlockSeparated_iff_range_subset) s).comp (separatedPart c i) =
      (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map
        (openι (differentPairs X) ≫ powerMap X Subtype.val))).comp (powerSection t) := by
  refine @DerivedFoundations.basedFunctor_ext _ _ _ _
    (inferInstanceAs (CategoryOfElements.π _).Faithful) _ _ fun z => ?_
  let x := z.2 ≫ openι (differentPairs X)
  have h := hs.factorisation_apply ht hc (R := z.1) ⟨sectionPoint s x, (x_sectionPoint s x).symm ▸
    isBlockSeparated_comp_openι (fun _ => isBlockSeparated_iff_range_subset) z.2⟩
    (congrArg (sectionPoint s) (x_sectionPoint s x))
  refine congrArg (Sigma.mk z.1) (h.trans (congrArg (sectionPoint t) ?_))
  exact (congrArg (· ≫ powerMap X Subtype.val) (x_sectionPoint s x)).trans (Category.assoc _ _ _)

variable [CharZero k] {A B : TorusSatakeCat k M}

/-- On a fusion section, over the pairs of different points of the curve, the pullback along a part
of the D-module of an object is constant. -/
theorem IsFusionSection.nonempty_iso_separatedPart (hs : IsFusionSection a b s)
    {c : separatedGrassmannian X (torusScheme k M) (id : ULift.{u} Bool → _) ≅
      blockProduct X (torusScheme k M) (id : ULift.{u} Bool → _)} (hc : IsFactorisation c)
    {i : ULift.{u} Bool} {F : (QCoh (curvePrestack M X i).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : IsSpreadOverCurve A F) :
    Nonempty (stableObj (isStableCategory_qcoh _) ((dmodPullback (separatedSection
        (fun _ => isBlockSeparated_iff_range_subset) s)).app _
          ((dmodPullback (separatedPart c i)).app _ F)) ≅
      ⨁ fun _ : Fin (Module.finrank k ((stalks k M).obj A (if i.down then b else a))) =>
        (unitObject _)⟦(-1 : ℤ)⟧) := by
  have ht := forall_hasLoopClassAt_iff.2 (rfl : sectionThrough (X := X)
    (J := {j : ULift.{u} Bool // id j = i}) (fun _ => if i.down then b else a) = _)
  refine (nonempty_hoPull_iso_biproduct_shift (ClassicalPrestack.deRhamMap (ofFunctorMap
    ((Scheme.schemePoints (CommRingCat.of k)).map
      (openι (differentPairs X) ≫ powerMap X Subtype.val)))) (hF _ _ ht)).map fun f =>
        eqToIso (congrArg hoObj ?_) ≪≫ f
  exact dmodPullback_app_eq (hs.separatedSection_comp_separatedPart hc ht) F

/-- **The exterior product on a fusion section** through `a` and `b`, over the pairs of different
points of the curve, is the sum of `dim A_a · dim B_b` copies of `O[-2]`. -/
theorem IsFusionSection.nonempty_iso_of_isTensorOf (hs : IsFusionSection a b s)
    {c : separatedGrassmannian X (torusScheme k M) (id : ULift.{u} Bool → _) ≅
      blockProduct X (torusScheme k M) (id : ULift.{u} Bool → _)} (hc : IsFactorisation c)
    {F : (QCoh (curvePrestack M X ⟨false⟩).deRham : SSet.{u + 1}) _⦋0⦌}
    {G : (QCoh (curvePrestack M X ⟨true⟩).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : IsSpreadOverCurve A F) (hG : IsSpreadOverCurve B G)
    {T : (QCoh (differentPrestack M X).deRham : SSet.{u + 1}) _⦋0⦌}
    (hT : IsTensorOf (qcohProj _) ![((dmodPullback (separatedPart c ⟨false⟩)).app _ F).1,
      ((dmodPullback (separatedPart c ⟨true⟩)).app _ G).1] T.1) :
    Nonempty (stableObj (isStableCategory_qcoh _) ((dmodPullback (separatedSection
        (fun _ => isBlockSeparated_iff_range_subset) s)).app _ T) ≅
      ⨁ fun _ : Fin (Module.finrank k ((stalks k M).obj A a)) ×
        Fin (Module.finrank k ((stalks k M).obj B b)) => (unitObject _)⟦(-2 : ℤ)⟧) :=
  nonempty_iso_of_isTensorOf_shifts (hs.nonempty_iso_separatedPart hc hF)
    (hs.nonempty_iso_separatedPart hc hG) (isTensorOf_pullback (ClassicalPrestack.deRhamMap
      (separatedSection (fun _ => isBlockSeparated_iff_range_subset) s)) hT)

end LanglandsStatement

end
