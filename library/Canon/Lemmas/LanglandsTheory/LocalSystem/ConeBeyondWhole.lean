import Canon.Lemmas.DerivedGeometry.BaseChange.PointSelfIntersectionHomology
import Canon.Lemmas.LanglandsTheory.LocalSystem.NonExtension
import Canon.Lemmas.LanglandsTheory.LocalSystem.ParabolicFiniteGroup
import Canon.Lemmas.LanglandsTheory.LocalSystem.PointValue
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpotentZeroSection

/-!
# A point of the cone with no reduction to the whole group

For the group of order two, mapped to the de Rham prestack of its trivial torsors, no map out of
a classifying stack of the whole group is induced, and the reduction to the trivial parabolic
subgroup still gives the cone a point over local systems on the empty scheme.

## Main results

* `LanglandsTheory.exists_mem_nilpotentSupport_not_whole`.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable (k : Type u) [Field k] [CharZero k]

omit [CharZero k] in
/-- A point of the zero section of the singularities of the ground algebra. -/
theorem exists_mem_zeroSectionLocus_ground :
    (DG.zeroSectionLocus (groundSemifree k).1).Nonempty := by
  have : Nontrivial (groundSemifree k).1.zeroHomology :=
    ⟨⟨1, 0, one_ne_zero_zeroHomology_groundSemifree⟩⟩
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (groundSemifree k).1.zeroHomology) := inferInstance
  refine ⟨PrimeSpectrum.comap
    (SymmetricAlgebra.algebraMapInv : DG.SingularityRing _ →ₐ[_] _).toRingHom q, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  change SymmetricAlgebra.algebraMapInv (SymmetricAlgebra.ι _ _ ξ) ∈ q.asIdeal
  rw [SymmetricAlgebra.algebraMapInv_ι]
  exact zero_mem _

/-- Where local systems form the point, a point over the ground algebra is smooth. -/
theorem exists_smoothPoint_ground (Y : Prestack k) (hY : IsIso Y.proj) :
    ∃ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      (dgPoints.algebra Y).app _ y.1 = algebraVertex (groundSemifree k) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.InnerFibration Y.proj := Y.property.innerFibration
  have : SSet.Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  let z := (inv Y.proj).app _ (groundAnimated k)
  have hz : Y.proj.app _ z = groundAnimated k :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id Y.proj) (op ⦋0⦌)) _
  have he : InfinityCat.IsEquivalence (inv Y.proj) := InfinityCat.isEquivalence_of_isIso _
  exact ⟨⟨⟨(z, algebraVertex (groundSemifree k)), hz⟩, mem_smoothPoints_of_isSmoothPoint
    (isSmoothPoint_of_isHomInitial Y
      (he.isStronglyInitial_app (isStronglyInitial_toAnimated_ground k)).isHomInitial)⟩, rfl⟩

variable [IsAlgClosed k]

/-- **A point of the cone that no reduction to the whole group gives.**  There are a scheme, a
group, a map `η` of its classifying prestack and a point of the cone of `η` such that no map from
a classifying stack of an isomorphic group is induced for `η`. -/
theorem exists_mem_nilpotentSupport_not_whole
    (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    ∃ (X : Over (Spec (CommRingCat.of k))) (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H)
      (Z : Prestack k) (η : classifyingPoints k H ⟶ Z.obj)
      (y : (smoothPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌)
      (p : PrimeSpectrum
        (DG.SingularityRing (algebraOf ((smoothPoints.algebra (localSystems X Z)).app _ y)).1)),
      (∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') (Z' : Prestack k)
        (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z),
        Function.Bijective π → IsClassifyingStack k H' η' →
          ¬ IsInducedClassifyingMap π η' η f) ∧
      p ∈ nilpotentSupport X H η y := by
  have := animatedAlgebras.quasicategory k
  let H := AddMonoidAlgebra k (ZMod 2)
  let X : Over (Spec (CommRingCat.of k)) := Over.mk (Scheme.emptyTo _)
  let Z := reducedClassifying (k := k) H
  obtain ⟨Ψ, θ, hθ, h⟩ := exists_reductionFunctor k
  let η := reductionMap H Ψ θ h
  obtain ⟨y', hy'⟩ := exists_smoothPoint_ground k (localSystems X (Prestack.point k))
    (isIso_localSystems_point_proj X)
  obtain ⟨y, hy⟩ := exists_smoothPoint_ground k (localSystems X Z)
    (isIso_localSystems_empty_proj H)
  obtain ⟨η', hη'⟩ := exists_isClassifyingStack_trivial (k := k)
  let F := localSystemsMap X (reducedSection (k := k) H)
  have hF : (dgPointsMap F).app _ y'.1 = y.1 := by
    have hv : ((dgPointsMap F).app _ y'.1).1.2 = y.1.1.2 := hy'.trans hy.symm
    refine Subtype.ext (Prod.ext ?_ hv)
    have hinj := (isIso_iff_bijective ((localSystems X Z).proj.app (op ⦋0⦌))).1
      (haveI := isIso_localSystems_empty_proj (k := k) H; inferInstance)
    exact hinj.1 (((dgPointsMap F).app _ y'.1).2.trans
      ((congrArg ((toAnimated k).app _) hv).trans y.1.2.symm))
  let R := algebraOf ((smoothPoints.algebra (localSystems X Z)).app _ y)
  have hR : algebraOf ((smoothPoints.algebra (localSystems X (Prestack.point k))).app _ y') = R :=
    congrArg algebraOf (hy'.trans hy.symm)
  obtain ⟨p, hp⟩ : (DG.zeroSectionLocus R.1).Nonempty := by
    have hR₀ : R = groundSemifree k := (congrArg algebraOf hy).trans rfl
    rw [hR₀]
    exact exists_mem_zeroSectionLocus_ground k
  refine ⟨X, H, inferInstance, inferInstance, Z, η, y, p, ?_, ?_⟩
  · intro H' _ _ π Z' η'' f hπ hη'' hf
    have : SSet.InnerFibration Z.proj := Z.property.innerFibration
    let e := BialgEquiv.ofBijective π hπ
    refine not_areNaturallyEquivalentOver_reductionMap hT Ψ θ hθ h hη''.2.1
      (classifyingPointsMap (e.symm : H' →ₐc[k] H) ≫ η'') f.hom ?_
    have h₁ := InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left
      (classifyingPointsMap (e.symm : H' →ₐc[k] H)).left hf
    have hid : (e.symm : H' →ₐc[k] H).comp π = BialgHom.id k H :=
      BialgHom.ext fun x => e.symm_apply_apply x
    have hid' : (classifyingPointsMap (e.symm : H' →ₐc[k] H)).left ≫
        (classifyingPointsMap π).left = 𝟙 _ := by
      rw [← Over.comp_left, ← classifyingPointsMap_comp, hid, classifyingPointsMap_id]
      rfl
    refine (congrArg₂ (InfinityCat.AreNaturallyEquivalentOver Z.proj) ?_ ?_).mp h₁
    · exact (Category.assoc _ _ _).symm
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ η.left) hid').trans (Category.id_comp _))
  · have key : ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}), S = R →
        ∃ (φ : R.1 ⟶ S.1) (x : PrimeSpectrum (DG.SingularityRingAlong φ)),
          (algebraEdge φ).edge = (SSet.Edge.id (algebraVertex R)).edge ∧
            DG.AnnihilatesImage φ x ∧ PrimeSpectrum.comap (DG.singularityProjection φ) x = p := by
      rintro _ rfl
      obtain ⟨x, hx⟩ := DG.exists_annihilatesImage_of_mem_zeroSectionLocus (𝟙 R.1) hp
        (q := PrimeSpectrum.comap (algebraMap _ _) p) (by rw [CommDGAlgCat.zeroHomologyMap_id]; rfl)
      exact ⟨𝟙 _, x, algebraEdge_id_edge R, hx⟩
    obtain ⟨φ, x, hφ, hx⟩ := key _ hR
    refine nilpotentPoints_subset ⟨k, inferInstance, inferInstance,
      Bialgebra.counitBialgHom k H, Prestack.point k, η', reducedSection H,
      isParabolic_counit_zmodTwo k two_ne_zero, hη',
      isInducedClassifyingMap_reducedSection H Ψ θ h η', y',
      (SSet.Edge.id y.1).ofEq rfl hF.symm, φ, x, ?_, hx⟩
    have hv : algebraVertex R = (dgPoints.algebra (localSystems X Z)).app _ y.1 :=
      (CoherentNerve.eq_vertexOf_obj ((dgPoints.algebra (localSystems X Z)).app _ y.1)).symm
    rw [hφ, SSet.Edge.id_edge, hv]
    refine (SSet.σ_naturality_apply (dgPoints.algebra (localSystems X Z)) (n := 0) 0 y.1).trans ?_
    exact congrArg ((dgPoints.algebra (localSystems X Z)).app _) (SSet.Edge.id_edge _).symm

end LanglandsTheory

end
