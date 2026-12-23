import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers
import Canon.Lemmas.LanglandsSpectral.ICN.CoordinateDual
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ChartDisplacementPoints
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.FirstChart
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenParts
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SpanComparison
import Canon.Lemmas.LanglandsSpectral.LS.Chart.Proofs.ChartConnectivity
import Canon.Lemmas.LanglandsStatement.RankOne.DerivedHalf.ConstantsChart

/-!
# Local systems are the zero locus of the polar part of connections with poles

For adapted charts with poles on a scheme and the classifying stack of an affine group of finite
type, local systems are the connections with poles whose polar part is zero: on the second chart
and on the overlap both are the sections over the diagram of a field dual to an étale coordinate,
and on the first chart the field of the poles is the multiple of such a field by a regular
equation.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Corollary 10.5.11.

## Main results

* `LanglandsSpectral.injectiveOnShift_localSystems_of_etale`
* `LanglandsSpectral.isWeakEquivalence_fibre_span_of_isClassifyingStack`
* `LanglandsSpectral.PoleChart.isEquivalence_toZeroLocus`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open LanglandsStatement
open SSet (overFibreMap)
open HigherCat (IsWeakEquivalence)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {BG : DerivedGeometry.Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
  {A : Type u} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
  (φ : Polynomial k →ₐ[k] A) (hφ : φ.toRingHom.Etale)

include hη hφ in
/-- **Deformations of local systems on an affine curve with an étale coordinate are connected.** -/
theorem injectiveOnShift_localSystems_of_etale {n : ℤ} (hn : 1 ≤ n) :
    InjectiveOnShift (localSystems ((Spec (.of A)).asOver (Spec (.of k))) BG).obj n := by
  let R : CommAlgCat.{u} k := CommAlgCat.of k A
  let _ : Algebra (Polynomial k) A := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) A := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Algebra.Etale (Polynomial k) A := hφ
  let _ : Algebra (Polynomial k) R := inferInstanceAs (Algebra (Polynomial k) A)
  have : IsScalarTower k (Polynomial k) R := ‹IsScalarTower k (Polynomial k) A›
  have : Algebra.FormallyEtale (Polynomial k) R :=
    inferInstanceAs (Algebra.FormallyEtale (Polynomial k) A)
  have : IsDomain R := ‹IsDomain A›
  have : Algebra.FiniteType k R := ‹Algebra.FiniteType k A›
  obtain ⟨c, hmap, t, ht, -⟩ := hasConstantsChart_of_formallyEtale R
    (V := (Spec (.of A)).asOver (Spec (.of k))) (Iso.refl _)
  have : LocallyOfFiniteType ((Spec (.of A)).asOver (Spec (.of k))).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 ‹Algebra.FiniteType k A›)
  have : IsSeparated ((Spec (.of A)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k A))))
  exact injectiveOnShift_localSystems_chart hmap ht hη hn

include hη hφ in
/-- **Local systems on an affine curve with an étale coordinate are maps out of the diagram of the
dual field.** -/
theorem isWeakEquivalence_fibre_span_of_isClassifyingStack (D : Derivation k A A)
    (hD : D (φ Polynomial.X) = 1) (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X)
    [IsOpenImmersion j.left]
    {θ : diagramSupport (spanDiagram j D) ⟶
      (schemeDeRham ((Spec (.of A)).asOver (Spec (.of k)))).obj}
    (hθ : θ ≫ chartDeRhamMap j = diagramToDeRham (spanDiagram j D))
    (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsWeakEquivalence (overFibreMap (mappingFibration.precomp θ BG.obj) s) := by
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  obtain ⟨-, hP, ψ, hψ⟩ := exists_classifyingData hη
  exact isWeakEquivalence_fibre_span j D hP
    (fun n => injectiveOnShift_classifyingStack hη (Int.natCast_nonneg n))
    (fun n => injectiveOnShift_localSystems_of_etale hη φ hφ (by omega))
    (fun B hB => isWeakEquivalence_fibre_span_of_discrete φ hφ D hD j ψ hψ hθ B hB) s

namespace PoleChart

attribute [local instance] ClassicalLanglands.Picard.TwoChartCurve.finiteType₀
  ClassicalLanglands.Picard.TwoChartCurve.finiteType₁
  ClassicalLanglands.Picard.TwoChartCurve.finiteType

open ClassicalLanglands.Picard (TwoChartCurve)

variable {P : PoleChart X}

omit [CharZero k] [IsAlgClosed k] in
/-- The field of the first chart is the multiple by the equation of the field dual to its
coordinate, and the equation is regular. -/
theorem IsAdapted.exists_frame (hP : P.IsAdapted) :
    IsSMulRegular P.C.A₀ P.h ∧ ∃ (φ : Polynomial k →ₐ[k] P.C.A₀)
      (D' : Derivation k P.C.A₀ P.C.A₀), φ.toRingHom.Etale ∧ D' (φ Polynomial.X) = 1 ∧
        ∀ a, P.F.D₀ a = P.h * D' a := by
  obtain ⟨φ, hφ, hD₀⟩ := hP.exists_coordinate₀
  obtain ⟨c, hc⟩ := exists_coordinateLine φ hφ
  refine ⟨.of_ne_zero fun h => hP.isUnit_overlap.ne_zero (by rw [h, map_zero]),
    φ, c.deriv 0, hφ, by rw [← hc, c.deriv_coord, if_pos rfl], fun a => ?_⟩
  rw [c.derivation_eq_sum P.F.D₀, Fin.sum_univ_one, hc, hD₀]
  rfl

omit [CharZero k] [IsAlgClosed k] in
/-- The coordinate of the second chart is one of the overlap, dual to its field. -/
theorem IsAdapted.exists_coordinate (hP : P.IsAdapted) :
    ∃ φ : Polynomial k →ₐ[k] P.C.A, φ.toRingHom.Etale ∧ P.F.D (φ Polynomial.X) = 1 := by
  obtain ⟨φ, hφ, hD₁⟩ := hP.exists_coordinate₁
  refine ⟨P.C.i₁.comp φ, ?_, (P.F.map₁ _).trans ((congrArg P.C.i₁ hD₁).trans (map_one _))⟩
  let _ : Algebra P.C.A₁ P.C.A := P.C.i₁.toRingHom.toAlgebra
  have := isLocalization_overlap (t := P.C.s) P.C.injective₁
    (.of_mul_eq_one_right _ P.C.mul_eq_one) P.C.exists_pow₁
  exact RingHom.Etale.stableUnderComposition _ _ hφ (RingHom.etale_algebraMap.2
    (Algebra.Etale.of_isLocalizationAway (A := P.C.A) P.C.s))

include hη in
/-- **Local systems are the zero locus of the polar part of connections with poles.** -/
theorem isEquivalence_toZeroLocus (hP : P.IsAdapted) :
    InfinityCat.IsEquivalence (P.toZeroLocus BG).left := by
  have := animatedAlgebras.quasicategory k
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have := hP.isOpenImmersion₀
  have := hP.isOpenImmersion₁
  have : IsOpenImmersion (algHomEquivSpec P.C.i₀ ≫ P.ι₀).left := by
    have : IsOpenImmersion (algHomEquivSpec P.C.i₀).left :=
      MorphismProperty.of_isPullback (hP.isPullback.map (Over.forget _)).flip ‹_›
    exact inferInstanceAs (IsOpenImmersion ((algHomEquivSpec P.C.i₀).left ≫ P.ι₀.left))
  obtain ⟨hBG, hZ, ψ, hψ⟩ := exists_classifyingData hη
  obtain ⟨hh, φ₀, D', hφ₀, hD', hD⟩ := hP.exists_frame
  obtain ⟨φ₁, hφ₁, hD₁⟩ := hP.exists_coordinate₁
  obtain ⟨φ, hφ, hDφ⟩ := hP.exists_coordinate
  have := quasicategory_of_leftFibrations (localSystems X BG).property
  have := quasicategory_of_leftFibrations (pathFibreProduct.leftFibrations_hom (P.zeroPolar BG)
    (P.polarPart BG) (P.bundleStack BG).property (P.poleStack BG).property
    (P.polarStack BG).property)
  exact (P.isEquivalenceOver_toZeroLocus_of_charts BG hP
    (fun s n f hf => restricts_unitArrows_of_isDerivedStack (isEquivalence_toAnimated k) hBG
      s n f hf)
    (fun θ hθ s => P.isWeakEquivalence_fibre_secondDiagram (fun θ hθ s =>
      isWeakEquivalence_fibre_span_of_isClassifyingStack hη φ₁ hφ₁ _ hD₁ P.ι₁ hθ s) θ hθ s)
    (fun θ hθ s => P.isWeakEquivalence_fibre_overlapDiagram (fun θ hθ s =>
      isWeakEquivalence_fibre_span_of_isClassifyingStack hη φ hφ _ hDφ _ hθ s) θ hθ s)
    (fun θ hθ s => P.isHomotopyPullback_fibre_firstDiagram hD ψ hψ hZ
      (fun n => injectiveOnShift_classifyingStack hη (Int.natCast_nonneg n)) hh (fun θ hθ s =>
      isWeakEquivalence_fibre_span_of_isClassifyingStack hη φ₀ hφ₀ D' hD' P.ι₀ hθ s)
      θ hθ s)).isEquivalence

end PoleChart

end LanglandsSpectral

end
