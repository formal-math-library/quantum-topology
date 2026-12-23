import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LoopsSpec
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ProjectiveLineCharts
import Canon.Lemmas.LanglandsStatement.RankOne.DerivedHalf.CylinderRetract
import Canon.Lemmas.LanglandsStatement.RankOne.DerivedHalf.Proofs.CurveFamilyClass
import Canon.Lemmas.LanglandsStatement.RankOne.DerivedHalf.TwoLoops

/-!
# Two loops of rigidified local systems on a curve over `k ⊕ k[2]`

Points of an affine prestack over `k ⊕ k[2] → k` that end at the value of a section are values of
it, as families on the line with such an end are.  So the families on a smooth projective curve
that end at a constant one and are not constant have the value of the section at a rational point,
and the rigidified families have two loops at the constant one over `k ⊕ k[2]`.

## Main results

* `LanglandsStatement.π₀_mk_eq_sectionCylinderPoint_spec`
* `RankOne.not_subsingleton_π₀_loops_rigidified_curve`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.LeftLocalization
open InfinityCat.mappingFibration
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open SSet (leftFibrations pullbackFibreMap)

noncomputable section

namespace LanglandsStatement

open ProjectiveLine (chartLine chartLineOne isReducedCoordinate_chartLine)

variable {k : Type u} [Field k] [CharZero k]
  {H : Type u} [CommRing H] [Algebra k H] [Algebra.Smooth k H]

/-- **Points of an affine prestack over a shifted extension that end at the value of a section are
values of it.** -/
theorem π₀_mk_eq_sectionCylinderPoint_spec (hT : InfinityCat.IsEquivalence (toAnimated k))
    (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj)
    (C N : Type u) [CommRing C] [Algebra k C] [AddCommGroup N] [Module k N] [Module C N]
    [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N] {j : ℤ} (hj : 2 ≤ j)
    (x : (mapOver (modelsCylinder (squareZeroShiftFst k C N j))
      (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj.hom) _⦋0⦌)
    (hx : SSet.π₀.mk ((mapOver.precomp SSet.ι₁ (ι₁_modelsCylinder (squareZeroShiftFst k C N j))
        (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj.hom).app _ x) =
      SSet.π₀.mk (sectionCylinderPoint σ
        (SSet.const (X := Δ[0]) (resolvedPoint (CommDGAlgCat.ofAlgebra k C))))) :
    SSet.π₀.mk x =
      SSet.π₀.mk (sectionCylinderPoint σ (modelsCylinder (squareZeroShiftFst k C N j))) := by
  have := animatedAlgebras.quasicategory k
  have : LocallyOfFiniteType (chartLine k).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      ((RingHom.finiteType_algebraMap (A := k) (B := MvPolynomial (Fin 1) k)).2 inferInstance)
  have : IsSeparated (chartLine k).hom := inferInstanceAs (IsSeparated (Spec.map _))
  have := subsingleton_π₀_fibre_constants_of_smooth hT (isReducedCoordinate_chartLine k)
    isChartPoint_taut σ C N hj
  exact π₀_mk_eq_sectionCylinderPoint_of_end (Prestack.Spec _).2
    (pointSection (chartLineOne k)) σ (ι₁_modelsCylinder _) x hx

end LanglandsStatement

namespace RankOne

open LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] {Z : Prestack k}

/-- **Two loops of rigidified local systems on a curve over `k ⊕ k[2]`.** -/
theorem not_subsingleton_π₀_loops_rigidified_curve (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hH : ∀ ε : H →ₐ[k] k, Nontrivial (RingHom.ker ε).Cotangent)
    (η : classifyingPoints k H ⟶ Z.obj)
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η))
        (InfinityCat.arrowTarget Z.obj.left) ≫ InfinityCat.arrowSource Z.obj.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k)))))
    (τ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom))
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ¬Subsingleton (SSet.π₀ (HigherCat.hoPullback
      (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
        (resolvedPoint (squareZeroShift k k k 2)))
      (sectionFibrePoint (constantsRigidSection (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj) τ (pointSection p))
        (resolvedPoint (squareZeroShift k k k 2))))) := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have : SSet.Quasicategory Z.obj.left := SSet.quasicategory_of_innerFibration Z.obj.hom
  have hk := isStronglyInitial_ofAlgebraFunctor_ground k
  have hTl : leftFibrations (Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom)).hom :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ (leftFibrations_sliceEnd _) Z.property
  let π : Over.mk (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) ⟶ Z.obj :=
    Over.homMk (sliceEnd (torsorVertex H η)) rfl
  obtain ⟨u, hu⟩ := exists_map_spec_loops_torsorVertex η Z.property hk τ hloop
  let σ := reflLoopsSection (τ ≫ π) ≫ u
  let W := (Prestack.Spec (resolvedPoint (CommDGAlgCat.ofAlgebra k H))).obj
  let M := mappingFibration (schemeDeRham X).obj W
  have hW : leftFibrations W.hom := (Prestack.Spec _).2
  have hM : leftFibrations M.hom := mappingFibration.leftFibrations_hom hW
  let K := modelsCylinder (squareZeroShiftFst k k k 2)
  let s := resolvedPoint (squareZeroShift k k k 2)
  let cM := constantsSection (schemeDeRham X).obj σ
  let ev := evalSection (pointSection p) W
  have := hM.kanComplex_mapOver K
  have := hM.kanComplex_mapOver (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)
  obtain ⟨x, hx, hne⟩ := (nontrivial_π₀_fibre_constants_curve X hT hH σ).exists_ne
    (SSet.π₀.mk (sectionCylinderPoint cM K))
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective x
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
  -- the end of the family is constant
  have hend : ∀ t (h : SSet.ι₁ ≫ K = t),
      SSet.π₀.mk ((mapOver.precomp SSet.ι₁ h M.hom).app _ w) =
        SSet.π₀.mk (sectionCylinderPoint cM t) := by
    rintro _ rfl
    rw [← SSet.mapπ₀_mk, hx, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (precomp_sectionCylinderPoint cM SSet.ι₁ rfl)
  -- so its value at the point is constant
  let E {L : SSet.{u + 1}} (q : L ⟶ animatedAlgebras k) := mapOver.postcomp q ev.left (Over.w ev)
  have hEc : ∀ {L : SSet.{u + 1}} (q : L ⟶ animatedAlgebras k),
      (E q).app _ (sectionCylinderPoint cM q) = sectionCylinderPoint σ q := fun q => by
    refine (postcomp_sectionCylinderPoint cM ev q).trans ?_
    rw [constantsSection_evalSection]
  have hval : SSet.π₀.mk ((E K).app _ w) = SSet.π₀.mk (sectionCylinderPoint σ K) := by
    refine π₀_mk_eq_sectionCylinderPoint_spec hT σ k k le_rfl _ ?_
    have h := congrArg (SSet.mapπ₀ (E _)) (hend _ (ι₁_modelsCylinder (squareZeroShiftFst k k k 2)))
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hEc] at h
    refine Eq.trans (congrArg SSet.π₀.mk ?_) h
    exact congrArg (fun m => m.app (op ⦋0⦌) w)
      (mapOver.postcomp_precomp SSet.ι₁ _ ev.left (Over.w ev))
  -- the start
  let r := mapOver.precomp SSet.ι₀ (ι₀_modelsCylinder (squareZeroShiftFst k k k 2)) M.hom ≫
    (mapOver.pointIso M.hom s).hom
  have hr : Function.Injective (SSet.mapπ₀ r) :=
    (((SSet.isEquivalence_iff_isWeakEquivalence _).1
      (isEquivalence_precomp_cylinder_zero hM K (ι₀_modelsCylinder _))).comp
        (HigherCat.isWeakEquivalence_of_isIso _)).bijective_mapπ₀.1
  have hrc : r.app _ (sectionCylinderPoint cM K) = SSet.yonedaEquiv (sectionFibrePoint cM s) :=
    (congrArg ((mapOver.pointIso M.hom s).hom.app _)
      (precomp_sectionCylinderPoint cM SSet.ι₀ _)).trans (pointIso_hom_sectionCylinderPoint cM s)
  have hsq : E K ≫ mapOver.precomp SSet.ι₀ (ι₀_modelsCylinder _) W.hom ≫
      (mapOver.pointIso W.hom s).hom = r ≫ pullbackFibreMap ev.left (Over.w ev) _ := by
    rw [Category.assoc]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [mapOver.postcomp_precomp, Category.assoc, mapOver.pointIso_hom_naturality]
  have hval' : ∀ w, SSet.π₀.mk ((E K).app _ w) = SSet.π₀.mk (sectionCylinderPoint σ K) →
      SSet.mapπ₀ (pullbackFibreMap ev.left (Over.w ev) _) (SSet.π₀.mk (r.app _ w)) =
        SSet.π₀.mk (SSet.yonedaEquiv (sectionFibrePoint σ s)) := fun w h => by
    rw [← SSet.mapπ₀_mk r, ← SSet.mapπ₀_comp_apply, ← hsq, SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk,
      h, SSet.mapπ₀_mk, NatTrans.comp_app]
    exact congrArg SSet.π₀.mk ((congrArg ((mapOver.pointIso W.hom s).hom.app _)
      (precomp_sectionCylinderPoint σ SSet.ι₀ _)).trans (pointIso_hom_sectionCylinderPoint σ s))
  have hT₀ := (HigherCat.isWeakEquivalence_of_rlp_monomorphisms
    (MorphismProperty.pullback_snd (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (sliceEnd (torsorVertex H η) ≫ Z.obj.hom) (SSet.const (X := Δ[0]) s)
      (rlp_slice_torsorVertex H η Z.property hk))).comp
    HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero
  refine not_subsingleton_π₀_loops_rigidified Z.property hTl hW π τ (pointSection p) u hu
    ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr hT₀) (hval' w hval)
    (hval' _ (congrArg SSet.π₀.mk (hEc K))) fun h => hne (hr ?_)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact h

end RankOne

end
