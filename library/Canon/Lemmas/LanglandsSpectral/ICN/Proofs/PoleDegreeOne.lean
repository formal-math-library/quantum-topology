import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ClassicalSquare
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.LiftedRestriction
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PoleDegreeHigh
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PoleDegreeOnePointwise
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PresentationData
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SliceBundlePoints
import Canon.Lemmas.LanglandsSpectral.LS.LiftingAtPoint
import Canon.Lemmas.LanglandsSpectral.LS.LiftingComposites

/-!
# Connected deformations of connections with poles over a chart

When a chart of bundles lifts deformations and the scaled Čech map of the adjoint rows of its
family is surjective, the base change of the connections with poles to it has connected
deformations in all positive degrees: it has no obstructions beyond those of the chart.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.PoleChart.injectiveOnShift_chartBaseChange_poleBundleHom`
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
open HopfAlgebra (PointDerivation adjointCoact antipode)
open SSet (leftFibrations overFibreMap)
open scoped TensorProduct

noncomputable section

namespace LanglandsSpectral.PoleChart

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X) {BG : DerivedGeometry.Prestack k}

omit [CharZero k] in
/-- The bundle of a connection with poles is that of its part on the lifted vertices. -/
theorem restrict_liftedBundle :
    diagramRestrict (F := P.poleDiagram) BG IsLiftedVertex.ι rfl ≫ P.liftedBundle BG =
      (P.poleBundleHom (Z := BG)).hom := by
  change _ = P.polarPart BG ≫ P.forgetPolar BG
  refine (diagramRestrict_comp (F := P.poleDiagram) BG IsLiftedVertex.ι rfl bundleToLifted
    rfl).trans (Eq.trans ?_ (diagramRestrict_comp (F := P.poleDiagram) BG IsPolarVertex.ι rfl
      bundleToPolar
      P.bundleToPolar_polarDiagram).symm)
  exact diagramRestrict_congr BG
    (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp) _

variable {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
      ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
  (hl : IsPostnikovLocal BG.obj) (hi : ∀ n : ℕ, InjectiveOnShift BG.obj n)
  {fX : (chartFamilies H P.C).animatedPoints ⟶ (P.bundleStack BG).obj}
  (hfX : IsDiagramFamily P.bundleDiagram (ChartFamily.algebra H P.C) ψ (bundleTorsors H P) fX)
  (hwX : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map (chartFamilies H P.C).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) (P.bundleStack BG).obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
      fX.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w fX).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
  {n : ℕ} {d : Fin n → Fin n → H} {e : Module.Basis (Fin n) k (PointDerivation k H)}
  (he : ∀ j, adjointCoact k H (e j) = ∑ i, e i ⊗ₜ d i j)
  (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))

include hψ hl hi hfX hwX he hc in
/-- **Deformations of connections with poles over a chart are connected in degree one.** -/
theorem injectiveOnShift_chartBaseChange_poleBundleHom_one (c₀ : ChartFamily H P.C)
    [Algebra.Smooth k c₀.base]
    (hsurj : Function.Surjective (c₀.family.scaledCech (fun i l ↦ antipode k (d l i)) P.F.g))
    (hlift : LiftsDeformations (pointSliceMap (classicalPoint fX c₀)) 0) :
    InjectiveOnShift (chartBaseChange (classicalPoint fX c₀) (P.poleBundleHom (Z := BG))) 1 := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory (P.bundleStack BG).points :=
    quasicategory_of_leftFibrations (P.bundleStack BG).property
  let x := classicalPoint fX c₀
  have : Algebra.Smooth k x.R := ‹Algebra.Smooth k c₀.base›
  let σ := pointSliceMap x
  have hS : leftFibrations (pointSlice x).hom :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (altSlice.leftFibrations_forget _) (P.bundleStack BG).property
  have hL := (diagramStack (IsLiftedVertex.ι ⋙ P.poleDiagram) BG).property
  have hW := (P.bundleStack BG).property
  refine injectiveOnShift_chartBaseChange x _ ?_
  refine InjectiveOnShift.of_connected_pieceFibre_end (n := 0)
    (F := pathFibreProduct σ (P.poleBundleHom (Z := BG)).hom)
    (pathFibreProduct.leftFibrations_hom _ _ hS (P.poleStack BG).property hW)
    fun T _ _ N _ _ _ _ _ _ w => ?_
  have hlift' : LiftsDeformations σ ((0 : ℕ) : ℤ) := by simpa using hlift
  refine subsingleton_pieceFibre_end_pathFibreProduct T N σ (P.poleBundleHom (Z := BG)).hom hS
    (P.poleStack BG).property hW 0 (isPostnikovLocal_pointSlice x)
    (isPostnikovLocal_diagramStack _ hl) w
    ((injectiveOnShift_pointSlice x 0).connected_pieceFibre_end T N hS _).1
    (P.subsingleton_pieceFibre_poleStack hl hi T N _ ?_) (hlift' T N _)
  -- the composite to the common vertices lifts deformations
  let M := pathFibreProduct σ (P.liftedBundle BG)
  let φ : pathFibreProduct σ (P.poleBundleHom (Z := BG)).hom ⟶ M :=
    pathFibreProduct.mapTerms (𝟙 _) (diagramRestrict (F := P.poleDiagram) BG IsLiftedVertex.ι rfl)
      (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans P.restrict_liftedBundle.symm)
  have hcomp : LiftsDeformations
      (pathFibreProduct.snd σ (P.liftedBundle BG) ≫ P.secondRestriction BG) 0 := by
    refine liftsDeformations_zero_of_discrete (pathFibreProduct.leftFibrations_hom _ _ hS hL hW)
      (diagramStack _ BG).property _ fun T _ _ N _ _ _ _ _ _ m => ?_
    obtain ⟨b, hb, u₀, hbm⟩ := P.exists_hom_fibreFamilyPoint_eq c₀ (P.liftedBundle BG) _ m
    refine surjective_relFibre_map_comp (surjective_relFibre_snd _ hS hL hW
      ((surjectiveOnRelFibres_split_iff hS hW σ T N).1 (hlift T N) _)) ?_
    exact P.surjective_relFibre_map_secondToLifted hψ hfX hwX he hc T N u₀ hsurj hb _
      (hbm.trans (congrArg (fun p => SSet.π₀.mk (SSet.yonedaEquiv p)) (Category.assoc _ _ _).symm))
  have hcomp' : LiftsDeformations
      (pathFibreProduct.snd σ (P.liftedBundle BG) ≫ P.secondRestriction BG) ((0 : ℕ) : ℤ) := by
    simpa using hcomp
  have hr := surjective_relFibre_map_of_comp (hcomp' T N (w ≫ overFibreMap φ _))
  have e : (w ≫ overFibreMap φ _) ≫ overFibreMap (pathFibreProduct.snd σ (P.liftedBundle BG)) _ =
      (w ≫ overFibreMap (pathFibreProduct.snd σ (P.poleBundleHom (Z := BG)).hom)
        (resolvedPoint (CommDGAlgCat.ofAlgebra k T))) ≫
        overFibreMap (diagramRestrict (F := P.poleDiagram) BG IsLiftedVertex.ι rfl) _ := by
    rw [Category.assoc, Category.assoc, ← pathFibreProduct.overFibreMap_comp_eq,
      ← pathFibreProduct.overFibreMap_comp_eq, pathFibreProduct.mapTerms_snd]
  rw [e] at hr
  exact hr

include hψ hl hi hfX hwX in
/-- **Deformations of connections with poles over a chart of bundles are connected in positive
degrees** when the chart lifts deformations and the scaled Čech map of the adjoint rows of its
family is surjective. -/
theorem injectiveOnShift_chartBaseChange_poleBundleHom (c₀ : ChartFamily H P.C)
    [Algebra.Smooth k c₀.base]
    (hlift : LiftsDeformations (pointSliceMap (classicalPoint fX c₀)) 0)
    (hsurj : Function.Surjective (c₀.family.scaledCech (adjointRowMatrix k H) P.F.g)) (m : ℕ) :
    InjectiveOnShift (chartBaseChange (classicalPoint fX c₀) (P.poleBundleHom (Z := BG)))
      (m + 1 : ℕ) :=
  have : Algebra.Smooth k (classicalPoint fX c₀).R := ‹Algebra.Smooth k c₀.base›
  P.injectiveOnShift_chartBaseChange_of_degree_one hl hi (classicalPoint fX c₀)
    (P.injectiveOnShift_chartBaseChange_poleBundleHom_one hψ hl hi hfX hwX
      (e := adjointBasis k H)
      (FDComod.coact_basis (HopfAlgebra.adjointComodule k H) (adjointBasis k H))
      (FDComod.isComatrix_coeff (HopfAlgebra.adjointComodule k H)
        (adjointBasis k H)).transpose_antipode c₀ hsurj hlift) m

end LanglandsSpectral.PoleChart

end
