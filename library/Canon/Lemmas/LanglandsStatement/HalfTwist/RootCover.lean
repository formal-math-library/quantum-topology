import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.LanglandsTheory.CurveLine.AffineDeRham
import Canon.Lemmas.LanglandsSpectral.SL.EtaleNilLift
import Canon.Lemmas.LanglandsSpectral.TORI.RootFrames
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# The roots of a trivialised line, as a cover of its gerbe of square roots

Over the rooted points of the gerbe of square roots of a trivialised line the roots form a torsor
for the square roots of one.  So on de Rham prestacks they are affine over the rooted points.

## Main results

* `LanglandsStatement.HalfTwist.isAffineMorphism_toPoint_unitRoots`: the square roots of one;
* `LanglandsStatement.HalfTwist.isPullback_dgPointsMap_rootPairs`: the pairs of roots;
* `LanglandsStatement.HalfTwist.isAffineMorphism_rootProj`: the roots are **affine over the rooted
  points**.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet Polynomial
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat ReducedPoints
open LanglandsSpectral (unitRoots elementsFibre rootedGerbe rootBundle rootProj rootPairs
  rootPairsFst rootPairsSnd rootsIso existsUnique_etaleLift_of_ker_le_nilradical)
open LanglandsTheory (pointElements)

namespace LanglandsStatement.HalfTwist

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The polynomial `x² - 1` is separable where two is invertible. -/
def signPair (R : Type u) [CommRing R] [Algebra k R] : StandardEtalePair R where
  f := X ^ 2 - 1
  monic_f := monic_X_pow_sub_C 1 two_ne_zero
  g := 1
  cond := by
    let c : R := algebraMap k R (algebraMap ℚ k 2⁻¹)
    have hc : c * 2 = 1 := by
      rw [show (2 : R) = algebraMap k R (algebraMap ℚ k 2) by simp only [map_ofNat],
        ← map_mul, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, map_one]
    have hC : (C c : R[X]) * 2 = 1 := by
      rw [← C_ofNat, ← C_mul, hc, C_1]
    have hd : derivative (X ^ 2 - 1 : R[X]) = X + X := by
      simp [pow_two]
    refine ⟨C c * X, -1, 0, ?_⟩
    rw [hd]
    linear_combination X ^ 2 * hC

/-- Its roots are the elements that square to one. -/
theorem hasMap_signPair_iff (R : Type u) [CommRing R] [Algebra k R] {S : Type u} [CommRing S]
    [Algebra R S] {x : S} : (signPair (k := k) R).HasMap x ↔ x * x = 1 := by
  simp [signPair, StandardEtalePair.HasMap, sub_eq_zero, pow_two]

/-- **The square roots of one in reductions** are the maps out of an étale algebra. -/
theorem exists_isInitial_elementsFibre_unitRoots {K : CommAlgCat.{u} k ⥤ Type u}
    (hK : ∀ R, Subsingleton (K.obj R)) (α : unitRoots k ⟶ K) (a : CommAlgCat.{u} k)
    (ξ : K.obj ((CommAlgCat.nilradicalReduction k).obj a)) :
    ∃ p : (elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι α) (pointElements ξ)).Elements,
      Nonempty (IsInitial p) ∧ p.1.hom.hom.toRingHom.Etale := by
  let P := signPair (k := k) a
  let _ : Algebra k P.Ring := ((algebraMap a P.Ring).comp (algebraMap k a)).toAlgebra
  let f : a ⟶ CommAlgCat.of k P.Ring := CommAlgCat.ofHom
    { algebraMap a P.Ring with commutes' := fun _ => rfl }
  let F := elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι α) (pointElements ξ)
  have hε : Ideal.Quotient.mk (nilradical P.Ring) P.X * Ideal.Quotient.mk _ P.X = 1 := by
    rw [← map_mul, (hasMap_signPair_iff a).1 P.hasMap_X, map_one]
  let p : F.Elements := Functor.elementsMk F (Under.mk f)
    ⟨(⟨_, hε⟩ : {r : P.Ring ⧸ nilradical P.Ring // r * r = 1}), (hK _).elim _ _⟩
  refine ⟨p, ⟨@IsInitial.ofUnique _ _ _ fun q => Classical.choice ?_⟩, ?_⟩
  · obtain ⟨Y, w, hw⟩ := q
    let B := Y.right
    let _ : Algebra a B := Y.hom.hom.toRingHom.toAlgebra
    let w' : B ⧸ nilradical B := w.1
    have hw' : P.HasMap w' := (hasMap_signPair_iff a).2 w.2
    obtain ⟨h, hh, hu⟩ := existsUnique_etaleLift_of_ker_le_nilradical
      (Ideal.Quotient.mkₐ a (nilradical B)) Ideal.Quotient.mk_surjective
      (fun y hy => Ideal.Quotient.eq_zero_iff_mem.1 hy) (P.lift w' hw')
    let g : CommAlgCat.of k P.Ring ⟶ B := CommAlgCat.ofHom { h.toRingHom with
      commutes' := fun c => (h.commutes (algebraMap k a c)).trans (Y.hom.hom.commutes c) }
    refine ⟨⟨⟨CategoryOfElements.homMk _ _ (Under.homMk g
      (CommAlgCat.hom_ext (AlgHom.ext fun r => h.commutes r))) ?_⟩, fun m => ?_⟩⟩
    · exact Subtype.ext (Subtype.ext ((DFunLike.congr_fun hh P.X).trans (P.lift_X w' hw')))
    · refine CategoryOfElements.ext _ _ _ (Under.UnderMorphism.ext (CommAlgCat.hom_ext
        (AlgHom.ext fun z => ?_)))
      let m' : P.Ring →ₐ[a] B := { m.1.right.hom.toRingHom with
        commutes' := fun r => ConcreteCategory.congr_hom (Under.w m.1) r }
      refine DFunLike.congr_fun (hu m' (P.hom_ext ?_)) z
      exact (congrArg (fun r => r.1.1) m.2).trans (P.lift_X w' hw').symm
  · change (algebraMap a P.Ring).Etale
    exact RingHom.etale_algebraMap.2 inferInstance

/-- **The de Rham prestack of the square roots of one is affine over the point.** -/
theorem isAffineMorphism_toPoint_unitRoots : IsAffineMorphism
    (Prestack.dgPointsMap (Prestack.toPoint (ofFunctor (unitRoots k)).deRham)) := by
  have := Prestack.quasicategory_dgPoints (Prestack.point k)
  let K : CommAlgCat.{u} k ⥤ Type u := (Functor.const _).obj PUnit.{u + 1}
  let α : unitRoots k ⟶ K := { app _ := ↾fun _ => PUnit.unit }
  let Y := (functorDeRham k).obj K
  have := Prestack.quasicategory_dgPoints Y
  have : IsIso (nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ K))) :=
    ⟨nerveMap ({ obj R := ⟨R, PUnit.unit⟩, map f := ⟨f, rfl⟩ } :
      RedAlg k ⥤ ((reducedAlgebras k).ι ⋙ K).Elements), rfl, rfl⟩
  have : IsIso (Prestack.Hom.points (Prestack.toPoint Y)) :=
    (isPullback_functorDeRhamToReduced K).isIso_snd_of_isIso
  have := (Prestack.isPullback_dgPointsMap (Prestack.toPoint Y)).isIso_snd_of_isIso
  have h : Prestack.toPoint (ofFunctor (unitRoots k)).deRham =
      (functorDeRham k).map α ≫ Prestack.toPoint Y :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Prestack.Hom.points_proj _).symm)
  exact (congrArg IsAffineMorphism ((congrArg Prestack.dgPointsMap h).trans
    (Prestack.dgPointsMap_comp _ _))).mpr
      ((LanglandsTheory.isAffineMorphism_dgPointsMap_functorDeRham α
        (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
        (exists_isInitial_elementsFibre_unitRoots (fun _ => inferInstanceAs (Subsingleton PUnit))
          α)).comp (isAffineMorphism_of_iso (asIso (Prestack.dgPointsMap (Prestack.toPoint Y)))))

omit [Algebra ℚ k] in
/-- Morphisms of prestacks in groupoids with equal functors have equal maps of de Rham prestacks. -/
theorem deRhamMap_congr {S T : ClassicalPrestack k} {f g : S.toBasedCategory ⥤ᵇ T.toBasedCategory}
    (h : f.toFunctor = g.toFunctor) : deRhamMap f = deRhamMap g := by
  cases f; cases g; cases h; rfl

variable {X : ClassicalPrestack k} {L : StackLine X} (e : StackLine.Iso (StackLine.trivial X) L)

omit [Algebra ℚ k] in
/-- The two roots of a pair lie over one point. -/
theorem deRhamMap_rootPairsSnd_comp : deRhamMap (rootPairsSnd e) ≫ deRhamMap (rootProj e) =
    deRhamMap (rootPairsFst e) ≫ deRhamMap (rootProj e) :=
  deRhamMap_congr (f := (rootPairsSnd e).comp (rootProj e))
    (g := (rootPairsFst e).comp (rootProj e)) rfl

omit [Algebra ℚ k] in
/-- The pairs of roots over the roots, on dg points of de Rham prestacks. -/
theorem isPullback_dgPointsMap_rootPairs :
    IsPullback (Prestack.dgPointsMap (deRhamMap (rootPairsSnd e)))
      (Prestack.dgPointsMap (deRhamMap (rootPairsFst e)))
      (Prestack.dgPointsMap (deRhamMap (rootProj e)))
      (Prestack.dgPointsMap (deRhamMap (rootProj e))) :=
  Prestack.isPullback_dgPointsMap_of_points
    (isPullback_points_deRhamMap (isPullback_nerveMap_elementsMap (rootsIso e))
      (deRhamMap_rootPairsSnd_comp e)) (deRhamMap_rootPairsSnd_comp e)

omit [Algebra ℚ k] in
/-- The roots are a left fibration over the rooted points. -/
theorem leftFibrations_dgPointsMap_rootProj :
    SSet.leftFibrations (Prestack.dgPointsMap (deRhamMap (rootProj e))) :=
  Prestack.leftFibrations_dgPointsMap _
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _))

/-- **The roots of a trivialisation are affine over the rooted points.** -/
theorem isAffineMorphism_rootProj :
    IsAffineMorphism (Prestack.dgPointsMap (deRhamMap (rootProj e))) := by
  have := Prestack.quasicategory_dgPoints (rootedGerbe e).deRham
  have := Prestack.quasicategory_dgPoints (rootBundle e).deRham
  have := Prestack.quasicategory_dgPoints (Prestack.point k)
  let c : (rootPairs e).toBasedCategory ⥤ᵇ (ofFunctor (unitRoots k)).toBasedCategory :=
    { toFunctor := CategoryOfElements.map (𝟙 _) ⋙ InfinityCat.elementsBaseMap _ _
      w := rfl }
  have hc : IsPullback (pointsMap c) (pointsMap (rootPairsFst e))
      (ofFunctor (unitRoots k)).pointsProjection (rootBundle e).pointsProjection :=
    isPullback_nerveMap_elementsMap (Iso.refl ((rootBundle e).p ⋙ unitRoots k))
  have h : IsAffineMorphism (Prestack.dgPointsMap (deRhamMap (rootPairsFst e))) :=
    isAffineMorphism_toPoint_unitRoots.of_isPullback
      (Prestack.isPullback_dgPointsMap_of_points (isPullback_points_deRhamMap_toPoint hc)
        (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
          ((isPullback_points_deRhamMap_toPoint hc).w))))
      (Prestack.leftFibrations_dgPointsMap _ (rootBundle e).deRham.property)
  refine isAffineMorphism_of_forall_lift fun y => ?_
  obtain ⟨z, hz⟩ : ∃ z, (Prestack.dgPointsMap (deRhamMap (rootProj e))).app _ z = y := by
    obtain ⟨φ⟩ := (nerveEquiv ((deRhamPoints (rootedGerbe e)).app _ y.1.1) :
      (LanglandsSpectral.hasTrivialisingRoot e).FullSubcategory).property
    obtain ⟨p, -, hp⟩ := Types.exists_of_isPullback
      ((isPullback_deRhamPoints (rootProj e)).map ((evaluation _ _).obj (op ⦋0⦌)))
      (show (rootBundle e).points _⦋0⦌ from nerveEquiv.symm (⟨_, φ⟩ : (rootBundle e).obj))
      y.1.1 (ComposableArrows.ext₀ rfl)
    obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback
      ((Prestack.isPullback_dgPointsMap (deRhamMap (rootProj e))).map
        ((evaluation _ _).obj (op ⦋0⦌))) p y hp
    exact ⟨z, hz⟩
  exact ⟨_, _, inferInstance, _, _, _, isPullback_dgPointsMap_rootPairs e,
    leftFibrations_dgPointsMap_rootProj e, z, hz, isAffineMorphism_iff_forall_underObjects.1 h z⟩

end LanglandsStatement.HalfTwist

end
