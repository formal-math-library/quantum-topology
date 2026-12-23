/-
Isomorphisms of reduced singular homology in the proofs and officially.
-/
import Canon.Lemmas.SingularHomology.ReducedValues
import Canon.Published2.ReducedHomology

/-!
# Isomorphisms of reduced singular homology

The proofs on reduced singular homology use isomorphisms for homeomorphic spaces and compare the
reduced with the ordinary singular homology.  The first are those of the official functor, the
comparison is the official natural map, for every commutative ring of coefficients.

## Main results

* `Published2.Links.SingularHomology.reducedSingularHomologyIsoOfIso_eq`: homeomorphic spaces.
* `Published2.Links.SingularHomology.reducedSingularHomologySuccIso_hom`: singular homology in
  positive degree.
* `Published2.Links.SingularHomology.reducedSingularHomologyZeroIso_hom`: degree zero, where the
  reduced homology is a kernel.
* `reducedSingularHomologyLinearEquivOfHomeomorph_apply` and
  `reducedSingularHomologySuccLinearEquiv_apply`: the same as linear isomorphisms.
-/

universe u

open CategoryTheory AlgebraicTopology HomologicalComplex Limits

namespace Published2.Links.SingularHomology

/-- In positive degree the comparison of the homology of an augmented complex with that of the
complex comes from the identities of the three terms that compute them. -/
theorem homologyMapIso_eq_homologyTo {V : Type*} [Category V] [HasZeroMorphisms V]
    [CategoryWithHomology V] {K : ChainComplex V ℕ} {Z : V} {ε : K.X 0 ⟶ Z} (wε : K.d 1 0 ≫ ε = 0)
    (n : ℕ) :
    (ShortComplex.homologyMapIso ((ChainComplex.augment K ε wε).isoSc' (n + 3) (n + 2) (n + 1)
        (by simp) (by simp)) ≪≫
      (ShortComplex.homologyMapIso (K.isoSc' (n + 2) (n + 1) n (by simp) (by simp))).symm).hom =
      AugmentedComplex.homologyTo wε (n + 1) := by
  let φ := (ChainComplex.augment K ε wε).isoSc' (n + 3) (n + 2) (n + 1) (by simp) (by simp)
  let ψ := (K.isoSc' (n + 2) (n + 1) n (by simp) (by simp)).symm
  have hc : AugmentedComplex.cyclesTo wε (n + 1) =
      ShortComplex.cyclesMap φ.hom ≫ ShortComplex.cyclesMap ψ.hom := by
    refine (cancel_mono (K.iCycles (n + 1))).1
      ((AugmentedComplex.cyclesTo_iCycles wε (n + 1)).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (ShortComplex.cyclesMap φ.hom ≫ ·)
      (ShortComplex.cyclesMap_i ψ.hom)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ ψ.hom.τ₂) (ShortComplex.cyclesMap_i φ.hom)).symm
    exact ((Category.comp_id _).trans (Category.comp_id _)).symm
  refine (cancel_epi ((ChainComplex.augment K ε wε).homologyπ (n + 2))).1
    (Eq.trans ?_ (AugmentedComplex.homologyπ_homologyTo wε (n + 1)).symm)
  rw [hc]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (ShortComplex.cyclesMap φ.hom ≫ ·)
    (ShortComplex.homologyπ_naturality ψ.hom))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ShortComplex.homologyMap ψ.hom)
    (ShortComplex.homologyπ_naturality φ.hom))

variable (R : Type u) [CommRing R] {X Y : TopCat.{u}} (n : ℕ)

/-- The isomorphism of the proofs for homeomorphic spaces is that of the official functor. -/
theorem reducedSingularHomologyIsoOfIso_eq (e : X ≅ Y) :
    TopCat.reducedSingularHomologyIsoOfIso R e n = (ReducedHomology.functor R n).mapIso e :=
  Iso.ext rfl

variable (X) in
/-- In positive degree the isomorphism of the proofs from reduced to singular homology is the
official natural map. -/
theorem reducedSingularHomologySuccIso_hom :
    (TopCat.reducedSingularHomologySuccIso R X n).hom =
      (ReducedHomology.toHomology R (n + 1)).app X :=
  homologyMapIso_eq_homologyTo _ n

/-- A class of degree zero in the homology of a simplicial set is the class of its cycles. -/
theorem homologyπ_homology₀Iso_hom (S : SSet.{u}) (M : ModuleCat.{u} R) :
    (S.chainComplex M).homologyπ 0 ≫ (S.homology₀Iso M).hom =
      (S.chainComplex M).iCycles 0 ≫ SSet.π₀.fromChainComplexXZero S M := by
  let φ := ((S.chainComplex M).isoSc' 1 0 0 (by simp) (by simp)).hom
  let D := (S.homologyData₀ M).left
  have hi : D.cyclesIso.hom = ((S.chainComplex M).sc' 1 0 0).iCycles :=
    (Category.comp_id _).symm.trans D.cyclesIso_hom_comp_i
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ D.homologyIso.hom) (ShortComplex.homologyπ_naturality φ)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (ShortComplex.cyclesMap φ ≫ ·) D.homologyπ_comp_homologyIso_hom).trans ?_
  rw [hi]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ SSet.π₀.fromChainComplexXZero S M) ?_)
  exact (ShortComplex.cyclesMap_i φ).trans (Category.comp_id _)

variable (X) in
/-- In degree zero the isomorphism of the proofs from reduced singular homology to the kernel of the
map that adds the coefficients of the path components is the official natural map to singular
homology, whose group of degree zero is the sum of the coefficients over the path components. -/
theorem reducedSingularHomologyZeroIso_hom :
    (TopCat.reducedSingularHomologyZeroIso R X).hom ≫ kernel.ι _ =
      (ReducedHomology.toHomology R 0).app X ≫
        (SSet.homology₀Iso (TopCat.toSSet.obj X) (ModuleCat.of R R)).hom := by
  let K := TopCat.augmentedSingularChainComplex R X
  let φ := (K.isoSc' 2 1 0 (by simp) (by simp)).hom
  let D := TopCat.augmentedRightHomologyData R X
  let p := SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj X) (ModuleCat.of R R)
  refine (cancel_epi (K.homologyπ 1)).1 (Eq.trans (b := K.iCycles 1 ≫ p) ?_ ?_)
  · refine (congrArg (K.homologyπ 1 ≫ ·) (Category.assoc _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ D.homologyIso.hom ≫ D.ι) (ShortComplex.homologyπ_naturality φ)).trans ?_
    rw [D.homologyIso_hom_comp_ι]
    refine (Category.assoc _ _ _).trans ?_
    rw [ShortComplex.homology_π_ι_assoc, D.pOpcycles_comp_opcyclesIso_hom]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) ?_)
    exact (ShortComplex.cyclesMap_i φ).trans (Category.comp_id _)
  · refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ (SSet.homology₀Iso (TopCat.toSSet.obj X)
      (ModuleCat.of R R)).hom) (AugmentedComplex.homologyπ_homologyTo _ 0)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (AugmentedComplex.cyclesTo _ 0 ≫ ·)
      (homologyπ_homology₀Iso_hom R (TopCat.toSSet.obj X) (ModuleCat.of R R))).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (congrArg (· ≫ p) (AugmentedComplex.cyclesTo_iCycles _ 0)).symm

variable {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]

/-- The linear isomorphism of the proofs for two homeomorphic spaces is that of the official
functor. -/
theorem reducedSingularHomologyLinearEquivOfHomeomorph_apply (e : Z ≃ₜ W)
    (a : TopCat.reducedSingularHomology R (TopCat.of Z) n) :
    TopCat.reducedSingularHomologyLinearEquivOfHomeomorph R e n a =
      ((ReducedHomology.functor R n).map (TopCat.isoOfHomeo e).hom).hom a :=
  rfl

/-- In positive degree the linear isomorphism of the proofs from reduced to singular homology is the
official natural map. -/
theorem reducedSingularHomologySuccLinearEquiv_apply
    (a : TopCat.reducedSingularHomology R (TopCat.of Z) (n + 1)) :
    TopCat.reducedSingularHomologySuccLinearEquiv R Z n a =
      ((ReducedHomology.toHomology R (n + 1)).app (TopCat.of Z)).hom a :=
  congrArg (fun f => f.hom a) (reducedSingularHomologySuccIso_hom R (TopCat.of Z) n)

end Published2.Links.SingularHomology
