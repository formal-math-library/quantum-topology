import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZariskiCover
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroups
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassifyingTorsors
import Canon.MainEquivalence.LinePrestack

/-!
# The classifying stack of the multiplicative group is the stack of lines

The trivial torsors of the multiplicative group are the free lines: the classifying prestack is a
full part of the prestack of lines.  Every line is free over an étale covering.  So derived stacks
do not distinguish the two prestacks, and the classifying stack is the stack of lines.

## Main definitions

* `LanglandsStatement.classifyingToLines`: the free line of a trivial torsor.

## Main results

* `LanglandsStatement.exists_hom_classifyingToLines`: every line is free over an étale covering.
* `LanglandsStatement.exists_linesMap`: the classifying stack is the stack of lines.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement

open SatakeTheory.DerivedFoundations

section Character

variable {k : Type u} [CommRing k]

/-- The unit of an algebra that is a point of the multiplicative group. -/
abbrev pointUnit {R : CommAlgCat.{u} k} (g : (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj R) :
    Rˣ :=
  (affineGroupFunctorTorusIso k).hom.app R g

/-- The unit of a product of points. -/
theorem pointUnit_mul {R : CommAlgCat.{u} k}
    (g h : (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj R) :
    pointUnit (g * h) = pointUnit g * pointUnit h :=
  map_mul ((affineGroupFunctorTorusIso k).hom.app R).hom g h

/-- The unit of the unit point. -/
theorem pointUnit_one {R : CommAlgCat.{u} k} :
    pointUnit (1 : (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj R) = 1 :=
  map_one ((affineGroupFunctorTorusIso k).hom.app R).hom

/-- The units of points are natural in the algebra. -/
theorem pointUnit_map {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj R) :
    (pointUnit ((affineGroupFunctor k (AddMonoidAlgebra k ℤ)).map f g) : S) =
      f.hom (pointUnit g : R) :=
  rfl

/-- The points of the multiplicative group are the units. -/
theorem bijective_pointUnit (R : CommAlgCat.{u} k) :
    Function.Bijective (pointUnit (R := R)) :=
  ((affineGroupFunctorTorusIso k).app R).groupIsoToMulEquiv.bijective

open ActedFunctor (QuotientPoint)

/-- A map of algebras and a unit as a morphism of free modules of rank one. -/
def freeHom {R S : CommAlgCat.{u} k} (f : R ⟶ S) (r : Sˣ) :
    (⟨R, ModuleCat.of R R, inferInstanceAs (Module.Invertible R R)⟩ : LinePoint k) ⟶
      ⟨S, ModuleCat.of S S, inferInstanceAs (Module.Invertible S S)⟩ :=
  show LinePoint.Hom _ _ from
  { base := f
    map :=
      { toFun := fun x : R => (r : S) * f.hom x
        map_add' := fun x y : R => by rw [map_add, mul_add]
        map_smul' := fun s x : R => by rw [smul_eq_mul, map_mul, mul_left_comm]; rfl }
    span_range := top_unique fun (x : S) _ => by
      have h : x = (x * (r⁻¹ : Sˣ)) • ((r : S) * f.hom 1) := by
        rw [map_one, mul_one, smul_eq_mul, Units.inv_mul_cancel_right]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : R), rfl⟩) }

variable (k) in
/-- **Trivial torsors of the multiplicative group as lines**: the free module of rank one, on which
the points of the group act as units. -/
def classifyingToLines : (ClassicalPrestack.classifying
    (affineGroupFunctor k (AddMonoidAlgebra k ℤ))).toBasedCategory ⥤ᵇ
      (linePrestack k).toBasedCategory where
  obj a := (⟨QuotientPoint.base a, ModuleCat.of _ (QuotientPoint.base a),
    inferInstanceAs (Module.Invertible _ (QuotientPoint.base a))⟩ : LinePoint k)
  map φ := freeHom (QuotientPoint.Hom.base φ) (pointUnit (QuotientPoint.Hom.elem φ))
  map_id a := LinePoint.Hom.ext_apply rfl fun (x : QuotientPoint.base a) =>
    (congrArg (fun r : (QuotientPoint.base a)ˣ => (r : QuotientPoint.base a) * x)
      (pointUnit_one (R := QuotientPoint.base a))).trans (one_mul x)
  map_comp {a b c} φ ψ := LinePoint.Hom.ext_apply rfl fun (x : QuotientPoint.base a) => by
    change (pointUnit (QuotientPoint.Hom.elem ψ * (affineGroupFunctor k _).map
      (QuotientPoint.Hom.base ψ) (QuotientPoint.Hom.elem φ)) : QuotientPoint.base c) *
        (QuotientPoint.Hom.base ψ).hom ((QuotientPoint.Hom.base φ).hom x) =
      pointUnit (QuotientPoint.Hom.elem ψ) * (QuotientPoint.Hom.base ψ).hom
        (pointUnit (QuotientPoint.Hom.elem φ) * (QuotientPoint.Hom.base φ).hom x)
    rw [pointUnit_mul, Units.val_mul, pointUnit_map, map_mul, mul_assoc]
  w := rfl

instance : (classifyingToLines k).toFunctor.Faithful where
  map_injective {a b} φ ψ h := by
    refine QuotientPoint.Hom.ext (congrArg LinePoint.Hom.base h)
      ((bijective_pointUnit _).1 (Units.ext ?_))
    have h₁ : (pointUnit (QuotientPoint.Hom.elem φ) : QuotientPoint.base b) *
          (QuotientPoint.Hom.base φ).hom 1 =
        pointUnit (QuotientPoint.Hom.elem ψ) * (QuotientPoint.Hom.base ψ).hom 1 :=
      congrArg (fun g : LinePoint.Hom _ _ => g.map (1 : QuotientPoint.base a)) h
    rwa [map_one, map_one, mul_one, mul_one] at h₁

instance : (classifyingToLines k).toFunctor.Full where
  map_surjective {a b} (g : LinePoint.Hom _ _) := by
    let f : QuotientPoint.base a ⟶ QuotientPoint.base b := g.base
    let m : QuotientPoint.base a → QuotientPoint.base b := g.map
    have hm (x : QuotientPoint.base a) : m x = m 1 * f.hom x := by
      have h : m (x • 1) = f.hom x * m 1 := g.map.map_smulₛₗ x (1 : QuotientPoint.base a)
      rw [smul_eq_mul, mul_one] at h
      rw [h, mul_comm]
    have hu : IsUnit (m 1) := by
      have h₁ : Submodule.span (QuotientPoint.base b) (Set.range m) ≤ Ideal.span {m 1} :=
        Submodule.span_le.2 (by
          rintro _ ⟨x, rfl⟩
          exact Ideal.mem_span_singleton'.2 ⟨f.hom x, (mul_comm _ _).trans (hm x).symm⟩)
      exact Ideal.span_singleton_eq_top.1 (top_unique (g.span_range.ge.trans h₁))
    obtain ⟨e, he⟩ := (bijective_pointUnit (QuotientPoint.base b)).2 hu.unit
    refine ⟨⟨f, e, rfl⟩, LinePoint.Hom.ext_apply rfl fun x : QuotientPoint.base a => ?_⟩
    refine Eq.trans ?_ (hm x).symm
    exact congrArg (fun r : (QuotientPoint.base b)ˣ => (r : QuotientPoint.base b) * f.hom x) he

/-- Every line is free over an étale covering. -/
theorem exists_hom_classifyingToLines (M : LinePoint k) :
    ∃ (x : (ClassicalPrestack.classifying (affineGroupFunctor k (AddMonoidAlgebra k ℤ))).obj)
      (m : M ⟶ (classifyingToLines k).obj x), ((linePrestack k).p.map m).hom.toRingHom.Etale ∧
        ((linePrestack k).p.map m).hom.toRingHom.FaithfullyFlat := by
  classical
  obtain ⟨s, hs, hfree⟩ := Module.Invertible.exists_finset_free_localization M.base M.module
  let e (t : s) : LocalizedModule.Away (t : M.base) M.module ≃ₗ[
      Localization.Away (t : M.base)] Localization.Away (t : M.base) :=
    (Module.Invertible.free_iff_linearEquiv.1 (hfree t t.2)).some
  let T : CommAlgCat.{u} k := CommAlgCat.of k (∀ t : s, Localization.Away (t : M.base))
  let σ : M.base ⟶ T := CommAlgCat.ofHom (IsScalarTower.toAlgHom k M.base T)
  have hff : σ.hom.toRingHom.FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.2 (Module.FaithfullyFlat.pi_away _
      (by rwa [Subtype.range_coe]))
  have het : σ.hom.toRingHom.Etale := RingHom.etale_algebraMap.2 inferInstance
  let m : M ⟶ (⟨T, ModuleCat.of T T, inferInstanceAs (Module.Invertible T T)⟩ : LinePoint k) :=
    show LinePoint.Hom _ _ from
    { base := σ
      map :=
        { toFun := fun x =>
            (fun t => e t (LocalizedModule.mkLinearMap (.powers (t : M.base)) _ x) : T)
          map_add' := fun x y => funext fun t => by
            rw [map_add, map_add]
            rfl
          map_smul' := fun r x => funext fun t => by
            rw [map_smul, ← algebraMap_smul (Localization.Away (t : M.base)) r, map_smul]
            rfl }
      span_range := top_unique fun (y : T) _ => by
        have h (t : s) (z : LocalizedModule.Away (t : M.base) M.module) :
            (Pi.single t (e t z) : T) ∈ Submodule.span T (Set.range fun x =>
              (fun t => e t (LocalizedModule.mkLinearMap (.powers (t : M.base)) _ x) : T)) := by
          induction z using LocalizedModule.induction_on with
          | h x r =>
            have h : LocalizedModule.mk x r = Localization.mk (1 : M.base) r •
                LocalizedModule.mkLinearMap (.powers (t : M.base)) M.module x := by
              rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_smul_mk, one_smul, mul_one]
            have h' : (Pi.single t (e t (LocalizedModule.mk x r)) : T) =
                (Pi.single t (Localization.mk (1 : M.base) r) : T) •
                  (fun t => e t (LocalizedModule.mkLinearMap (.powers (t : M.base)) _ x) : T) := by
              rw [h, map_smul, smul_eq_mul, smul_eq_mul]
              exact Pi.single_mul_left (f := fun t : s =>
                e t (LocalizedModule.mkLinearMap (.powers (t : M.base)) _ x)) _
            rw [h']
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
        have hy : y = ∑ t, (Pi.single t (e t ((e t).symm (y t))) : T) := by
          simp_rw [LinearEquiv.apply_symm_apply]
          exact (Finset.univ_sum_single y).symm
        rw [hy]
        exact Submodule.sum_mem _ fun t _ => h t _ }
  refine ⟨(⟨T, PUnit.unit⟩ : QuotientPoint _), m, ?_, ?_⟩
  · exact het
  · exact hff

end Character

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The classifying stack of the multiplicative group is the stack of lines**: the prestack of
lines has a universal map to it among the maps to derived stacks.  The map takes the free lines to
the trivial torsors. -/
theorem exists_linesMap {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) :
    ∃ j : (linePrestack k).toPrestack ⟶ Z, SSet.IsUniversalMapTo IsDerivedStack j.hom ∧
      AreNaturallyEquivalentOver Z.obj.hom (ClassicalPrestack.animatedPointsMap
        (classifyingToLines k) ≫ (linePrestack k).toPrestackUnit ≫ j.hom).left η.left := by
  have := animatedAlgebras.quasicategory k
  have hloc {Y : Over (animatedAlgebras k : SSet.{u + 1})} (hY : IsDerivedStack Y) :
      IsLocalAlong (ClassicalPrestack.animatedPointsMap (classifyingToLines k) ≫
        (linePrestack k).toPrestackUnit) Y :=
    (ClassicalPrestack.isLocalAlong_animatedPointsMap exists_isAugmentedCechConerve_conerveDiagram
      (classifyingToLines k) exists_hom_classifyingToLines hY).comp
        ((linePrestack k).isLocalAlong_toPrestackUnit hY.1)
  obtain ⟨ψ, hψ⟩ := (hloc hη.2.1).exists_comp_areNaturallyEquivalentOver hη.2.1.1 η
  refine ⟨ObjectProperty.homMk ψ, ⟨hη.1, hη.2.1, fun Y hY hY' => ?_⟩, ?_⟩
  · exact IsLocalAlong.of_comp_left (hloc hY') (IsLocalAlong.of_areNaturallyEquivalentOver hY
      (CatTransfer.areNaturallyEquivalentOver_symm hη.1.isCoCartesianFibration hψ)
        (hη.2.2 Y hY hY'))
  · exact hψ

end LanglandsStatement

end
