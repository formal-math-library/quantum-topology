import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectSquares
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.DetectionGenerates
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Products
import Canon.Lemmas.InfinityCat.Proofs.TensorClosure
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.ProductTransform
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Rigid
import Canon.Models.FurtherTheorems.PerfectStacks.PerfectModule

/-!
# Exterior products of perfect complexes detect invertible maps

On a product of perfect stacks, exterior products of dualisable sheaves detect zero sheaves, and
dualisable sheaves are perfect complexes.  So the exterior products of perfect complexes detect
invertible maps of sheaves.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Proposition
3.24.

## Main results

* `FurtherTheorems.PerfectStacks.exists_detecting_exteriorProducts`
* `FurtherTheorems.PerfectStacks.detectsInvertible_exteriorProducts`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat DerivedGeometry Opposite
  DerivedGeometry.Prestack
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X X' : Prestack k}

/-- The colour of a dualisable sheaf comes from a perfect complex. -/
theorem exists_perfColour {Y : Prestack k}
    (hι : IsSymmetricMonoidalFunctor (perfMonoidal Y) (qcMonoidal Y) (perfTensor Y).ι)
    (m : Colours (isOperatorCategory_homotopyIndex (qcMonoidal Y)))
    (hm : ∃ d, Nonempty (ExactPairing m d)) :
    ∃ m' : Colours (isOperatorCategory_homotopyIndex (perfMonoidal Y)),
      (∃ d, Nonempty (ExactPairing m' d)) ∧ Nonempty ((colourMap hι).obj m' ≅ m) := by
  obtain ⟨v, hv⟩ := exists_fibreObj_eq (qcMonoidal Y) m.1 m.2
  obtain rfl : (underlyingToColours (qcMonoidal Y)).obj (Truncated.HomotopyCategory.mk v) = m :=
    Subtype.ext hv
  have hv' : v.1 ∈ (perfTensor Y).obj _ := (mem_perfTensor_iff (M := v)).2
    ((isDualisable_iff_exactPairing (C := qcMonoidal Y)).2 hm)
  let N : (underlying (perfProj Y) : SSet.{u + 1}) _⦋0⦌ := ⟨⟨v.1, hv'⟩, v.2⟩
  exact ⟨colourAt (perfMonoidal Y) N, (isDualisable_iff_exactPairing (C := perfMonoidal Y)).1
    (isDualisable_perfProj Y N), ⟨Iso.refl _⟩⟩

/-- **Exterior products of dualisable sheaves detect zero sheaves** on a product of perfect
stacks. -/
theorem exists_detecting_exteriorProducts
    (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k)) (hX : IsPerfectQC X)
    (hX' : IsPerfectQC X') :
    ∃ (ι κ : Type u)
      (m : ι → Colours (isOperatorCategory_homotopyIndex (Prestack.qcMonoidal hq X)))
      (n : κ → Colours (isOperatorCategory_homotopyIndex (Prestack.qcMonoidal hq X'))),
      (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) ∧ (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) ∧
      ∀ Z, (∀ i j, Subsingleton
        ((colourMap (C := Prestack.qcMonoidal hq X)
            (D := Prestack.qcMonoidal hq (fibreProduct (toPoint X) (toPoint X')))
            (isSymmetricMonoidalFunctor_qcPullback hq
              (fibreProduct.fst (toPoint X) (toPoint X')))).obj (m i) ⊗
          (colourMap (C := Prestack.qcMonoidal hq X')
            (D := Prestack.qcMonoidal hq (fibreProduct (toPoint X) (toPoint X')))
            (isSymmetricMonoidalFunctor_qcPullback hq
              (fibreProduct.snd (toPoint X) (toPoint X')))).obj (n j) ⟶ Z)) →
        Limits.IsZero Z := by
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  have hpt := point.isPerfectQC k hmod
  have hT := preservesColimitsInEachVariable_qc hq hmod
  obtain ⟨-, -, -, hdet⟩ := exists_qcPushforward_detection hq hX hpt (toPoint X) (toPoint X')
  obtain ⟨ι, m, hm, hmdet⟩ := qc_exists_dualisable_detecting hq hT hX.compact
  obtain ⟨κ, n, hn, hndet⟩ := qc_exists_dualisable_detecting hq hT
    (isPerfectQC_pathReplacement_of_perfect hX' hpt (toPoint X')).compact
  let I := colourMap (C := Prestack.qcMonoidal hq (pathReplacement (toPoint X')))
    (D := Prestack.qcMonoidal hq X')
    (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.incl (toPoint X')))
  let c := colourMapComp
    (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.incl (toPoint X')))
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.snd (toPoint X) (toPoint X')))
    (isSymmetricMonoidalFunctor_qcPullback hq
      (fibreProduct.toPathReplacement (toPoint X) (toPoint X')))
    ((qcPullback_comp _ _).symm.trans (congrArg qcPullback
      ((fibreProduct.lift_comp_toPathReplacement _ _ (hom_ext_point _ _)).symm.trans
        (by rw [IntegralTransforms.lift_fst_snd_toPoint, Category.id_comp]))))
  refine ⟨ι, κ, m, fun j => I.obj (n j), hm, fun j => ?_, fun Z hZ => ?_⟩
  · obtain ⟨d, ⟨_⟩⟩ := hn j
    exact ⟨_, ⟨Functor.Monoidal.mapExactPairing I (n j) d⟩⟩
  · exact qc_isZero_of_detection hq _ _ hdet m n hm hn hmdet hndet Z fun i j =>
      ((whiskerLeftIso _ (c.app (n j))).homFromEquiv).subsingleton_congr.1 (hZ i j)

/-- **The exterior products of perfect complexes detect invertible maps** of sheaves on a product
of perfect stacks. -/
theorem detectsInvertible_exteriorProducts (hX : IsPerfectQC X) (hX' : IsPerfectQC X') {P}
    (hP : IsExteriorProduct (associativeMonoidal (perfProj X)) (associativeMonoidal (perfProj X'))
      (associativeMonoidal (perfProj (fibreProduct (toPoint X) (toPoint X'))))
      (perfMonoidalPullback (toPoint X)) (perfMonoidalPullback (toPoint X'))
      (perfMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X')))
      (perfMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X')))
      (associativeMonoidal (perfProj (point k))) P) :
    DetectsInvertible (Set.range ((P ≫ InfinityCat.fibreMap (perfInclusion _)
      (perfInclusion_proj _) (NDelta.corolla 1)).app (op ⦋0⦌))) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  have hZ := isPerfectQC_fibreProduct hX (point.isPerfectQC k hmod) hX' (toPoint X) (toPoint X')
  obtain ⟨ι, κ, m, n, hm, hn, hdet⟩ := exists_detecting_exteriorProducts hq hX hX'
  have hι : ∀ Y : Prestack k,
      IsSymmetricMonoidalFunctor (perfMonoidal Y) (qcMonoidal Y) (perfTensor Y).ι := fun Y =>
    isSymMonFunctor_perfTensor_ι Y
  choose m' hm' em using fun i => exists_perfColour (hι X) (m i) (hm i)
  choose n' hn' en using fun j => exists_perfColour (hι X') (n j) (hn j)
  have := isSymmetricMonoidal_qcProj hq (fibreProduct (toPoint X) (toPoint X'))
  have hP' := FurtherTheory.ExteriorProduct.isExteriorProduct_comp (isDeltaMonoidal_perf _)
    (isDeltaMonoidal_associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X'))))
    (isMonoidalFunctor_perfInclusion _) hP
  have hcomp : ∀ {Y Z : Prestack k} (f : Z ⟶ Y), IsSymmetricMonoidalFunctor (perfMonoidal Y)
      (qcMonoidal Z) ((perfTensor Y).ι ≫ qcPullback f) := fun {Y Z} f =>
    ⟨by rw [Category.assoc, qcPullback_proj],
      fun e he => (isSymmetricMonoidalFunctor_qcPullback hq f).2 _ ((hι Y).2 e he)⟩
  have hfst : ∀ {Y Z : Prestack k} (f : Z ⟶ Y), (perfMonoidalPullback f ≫ perfInclusion Z) ≫
      Limits.pullback.fst (qcProj Z) (NDelta.cut 1) =
        Limits.pullback.fst (perfProj Y) (NDelta.cut 1) ≫ (perfTensor Y).ι ≫ qcPullback f :=
    fun {Y Z} f => by
      rw [Category.assoc, perfInclusion_fst, perfMonoidalPullback_fst]
  have hgen := hP'.generatesUnderColimits_values_of_detection (B := perfMonoidal X)
    (C := perfMonoidal X') (E := qcMonoidal (fibreProduct (toPoint X) (toPoint X')))
    (isDeltaMonoidal_perf _) (hfst _) (hfst _) (hcomp _) (hcomp _) hZ.compact.1
    (qc_stable_cocomplete hq _).1 (fun x hx => (hZ.compact.2 x).2 hx) m' n' hm' hn'
    fun Z hZ' => hdet Z fun i j => ?_
  · have := quasicategory_nDelta_one.{u + 1}
    have := (isDeltaMonoidal_associativeMonoidal
      (qcProj (fibreProduct (toPoint X) (toPoint X')))).isCoCartesianFibration.1
    have : Quasicategory (deltaUnderlying 1 (associativeMonoidal
        (qcProj (fibreProduct (toPoint X) (toPoint X')))) : SSet.{u + 1}) :=
      quasicategory_fibre _ _
    have h : GeneratesUnderColimits _ (Set.range ((P ≫ InfinityCat.fibreMap (perfInclusion _)
      (perfInclusion_proj _) (NDelta.corolla 1)).app (op ⦋0⦌))) :=
      hgen.of_invertible_edges fun s ⟨v, e, he⟩ => ⟨_, e, ⟨v, rfl⟩, he⟩
    exact DetectsInvertible.of_smallColimitClosure h.mem_smallColimitClosure
  · let a := fun (Y : Prestack k) (f : fibreProduct (toPoint X) (toPoint X') ⟶ Y) =>
      colourMapComp (hι Y) (isSymmetricMonoidalFunctor_qcPullback hq f) (hcomp f) rfl
    exact (((a X _).symm.app (m' i) ≪≫ (colourMap _).mapIso (em i).some) ⊗ᵢ
      ((a X' _).symm.app (n' j) ≪≫
        (colourMap _).mapIso (en j).some)).homFromEquiv.subsingleton_congr.1 (hZ' i j)

end FurtherTheorems.PerfectStacks
