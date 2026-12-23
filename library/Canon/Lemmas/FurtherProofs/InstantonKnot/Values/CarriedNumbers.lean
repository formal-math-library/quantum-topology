/-
The numbers of isometric closed four-manifolds with isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.NoEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.CoherentSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.UniversalForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Value
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProperIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ClosedSums

/-!
# Numbers under isometries

Let two closed four-manifolds be isometric, by an isometry which an isomorphism of the bundles
covers.  Then the anti-self-dual connections correspond, and so do the integrals of the forms of
points and surfaces.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasNumbers.of_isEquivalence`: **isometric
  four-manifolds have the same numbers**.
-/

open scoped Manifold ContDiff Quaternion Real
open Set Function Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem carried_symm_carried {X Y X' Y' U W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] (a : X ≃L[ℝ] X') (b : Y ≃L[ℝ] Y')
    (S : X × U →L[ℝ] Y × W) : carried a.symm b.symm (carried a b S) = S := by
  ext x <;> simp [carried]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

/-- Parametrisations of the regular solutions over a closed manifold. -/
private theorem exists_chart {P : Perturbation F} {k : ℕ}
    (hreg : ∀ z : P.problem.SolutionSpace univ, P.IsRegularPoint k z.field)
    (z : P.problem.SolutionSpace univ) : ∃ (V : Set (EuclideanSpace ℝ (Fin k)))
      (γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace univ),
        IsOrbitChart F.boundedGaugeGroup edist (Problem.coordinates k) V γ ∧ ∃ s ∈ V, γ s = z := by
  obtain ⟨C, hC⟩ := F.noEnds.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hC
  have hc : F.theory.IsCondition fun (_ : Unit) (_ : M → FormSpace) => () :=
    F.theory.isCondition_of_subsingleton _
  refine Perturbation.exists_isOrbitChart_coordinates hreg hC (W := F.sliceSpaces
    (P.family Unit).isSmoothFamily_metric (P.family Unit).isCompact_core
      fun l _ hx => (P.family Unit).metric_eq_one l hx)
    ⟨Subtype.range_val, Problem.SolutionSpace.exists_smul_eq_iff, fun z => ?_⟩ z
  obtain ⟨D, hD⟩ := (hreg z).exists_hasGap z.isSolution.isField hC
  obtain ⟨Ψ, hΨ, hΨ'⟩ := (P.family Unit).exists_isSliceMap hc z.isSolution.isField (by
    rw [z.isSolution.equation_eq_zero]
    exact .zero) hC
  exact ⟨Ψ, Family.exists_isSlice hc F.noEnds z hD (.of_forall fun _ _ _ _ => mem_univ _) hΨ'
    (hΨ.of_le one_le_two)⟩

namespace QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N] {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  (h : F'.IsEquivalence F j U K) (hj : T'.IsIsometry T j)

/-- Images of regular solutions are regular. -/
private theorem IsEquivalence.IsImage.isRegularPoint {h : F'.IsEquivalence F j U K}
    {P : Perturbation F} {P' : Perturbation F'} (hP : h.IsImage P.problem P'.problem)
    {A : M → FormSpace} {k : ℕ} (hA : P.problem.IsSolution ((), A)) (hr : P.IsRegularPoint k A) :
    P'.IsRegularPoint k (h.carry A) := by
  obtain ⟨L, hL, hF, hi, hs⟩ := hr
  let e := (hP.transfer (P.family Unit).continuous_metric
    (P'.family Unit).continuous_metric).isomorphism
  obtain ⟨L', hL', hF', hi'⟩ := (e.hasDimension_iff hA).2 ⟨L, hL, hF, hi⟩
  refine ⟨L', hL', hF', hi', ?_⟩
  have h1 : P'.problem.IsRegularTo {z | z = e.pairs ((), A)} k :=
    e.isRegularTo_iff.2 fun z hz L₁ hL₁ _ _ => by
      obtain rfl := e.pairs.injective hz.2
      rwa [hL₁.eq hL]
  exact h1 _ ⟨(e.isSolution_iff () A).2 hA, rfl⟩ L' hL' hF' hi'.le

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [I'.Boundaryless] [CompactSpace N] in
include hj in
/-- The equations of anti-self-duality correspond. -/
private theorem IsEquivalence.isImage_zero :
    h.IsImage (0 : Perturbation F).problem (0 : Perturbation F').problem where
  isIsometry _ := ⟨hj.contMDiffOn, hj.contMDiffOn_symm, fun x _ => ⟨_, h.derivMatrix_mem hj x,
    MetricFrame.mfderiv_stretch_eq_iff.2 ((one_mul _).trans (mul_one _).symm)⟩⟩
  term_eq _ _ _ _ := by
    simp only [Family.problem_term, Perturbation.family_term]
    exact (map_zero _).symm
  condition_eq _ _ := rfl

include hj in
/-- The integrals of forms which correspond. -/
private theorem IsEquivalence.exists_signs {k : ℕ} (hreg : ∀ A, F.IsSolution 0 A →
      (0 : Perturbation F).IsRegularPoint k A)
    {o : ((0 : Perturbation F).family Unit).Signs univ} (ho : o.IsInvariant) :
    ∃ o' : ((0 : Perturbation F').family Unit).Signs univ, o'.IsInvariant ∧
      ∀ (Ω : SectionForm M FormSpace k) (Ω' : SectionForm N FormSpace k),
        F.IsBasic F.irreducibles Ω → (∀ A ∈ F.irreducibles, ∀ a : Fin k → M → FormSpace,
          (∀ i, F.IsConnection (a i)) → (Ω' (h.carry A) fun i => h.carryTangent (a i)) = Ω A a) →
        (0 : Perturbation F').problem.integral univ o'.sgn (Ω'.onPairs Unit) =
          (0 : Perturbation F).problem.integral univ o.sgn (Ω.onPairs Unit) := by
  have hP := h.isImage_zero hj
  have hc := ((0 : Perturbation F).family Unit).continuous_metric
  have hc' := ((0 : Perturbation F').family Unit).continuous_metric
  have hm := hP.isMatching_symm (W := F.noEnds) (W' := F'.noEnds) (R := 0) (fun k => k.elim)
    (fun _ _ _ => rfl) ()
  obtain ⟨C, hC⟩ := F.noEnds.isEndSystem.exists_isSobolevPiece_univ
  have hr (z : (0 : Perturbation F).problem.SolutionSpace univ) :
      (0 : Perturbation F).IsRegularPoint k z.field :=
    hreg _ (Perturbation.isSolution_problem_iff.1 z.isSolution)
  refine ⟨hm.signsOn (mapsTo_univ _ _) o, hm.isInvariant_signsOn _ ho, fun Ω Ω' hΩ hΩ' => ?_⟩
  have := Family.lindelofSpace_orbitSpace (P := (0 : Perturbation F).family Unit) (K := univ)
  refine (hP.integral_eq_mul hc hc' (s := 1) (R := univ) (R' := univ) (S := univ) (S' := univ)
    (o := o) (o' := hm.signsOn (mapsTo_univ _ _) o) (fun _ => iff_of_true (mem_univ _) (mem_univ _))
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ho (fun z => ?_)
        (F.imaginaryForms.isEmbedded hC) hr (exists_chart hr) hΩ
          (fun z => (hr z).mem_irreducibles z.isSolution.isField.1) hΩ').trans ?_
  · have hm' := hP.isMatching (W := F.noEnds) (W' := F'.noEnds) (R := 0) (fun k => k.elim)
      (fun _ _ _ => rfl) ()
    have h1 : (⟨((), h.carry.symm (h.carry z.field)), mem_univ _⟩ :
        T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ univ}) = ⟨((), z.field), mem_univ _⟩ :=
      Subtype.ext (Prod.ext rfl (h.carry.symm_apply_apply z.field))
    exact ⟨hm'.fieldOperator_apply ((), z.field), fun {p q S} _ _ => (congrArg₂
      (fun z L => o.sign z L) h1 (carried_symm_carried _ _ S)).trans (one_mul _).symm⟩
  · exact (congrArg (· * _) Int.cast_one).trans (one_mul _)

include h hj in
/-- **Isometric four-manifolds have the same numbers**, if an isomorphism of the bundles covers the
isometry and this carries the surfaces to each other. -/
theorem HasNumbers.of_isEquivalence {β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    {β' : N → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} (hβ : IsClosedBivector T β)
    (hβ' : IsClosedBivector T' β') (hββ' : ∀ x k l, β (j x) k l =
      ∑ p, ∑ q, T'.derivMatrix T j x p k * T'.derivMatrix T j x q l * β' x p q)
    {p q : ℝ} (hF : F.HasNumbers β p q) : F'.HasNumbers β' p q where
  isRegularPoint {A} hA := by
    have hP := h.isImage_zero hj
    have h1 : (0 : Perturbation F').problem.IsSolution ((), A) :=
      Perturbation.isSolution_problem_iff.2 hA
    rw [← h.carry.apply_symm_apply A] at h1 ⊢
    have h2 := ((hP.transfer ((0 : Perturbation F).family Unit).continuous_metric
      ((0 : Perturbation F').family Unit).continuous_metric).isomorphism.isSolution_iff () _).1 h1
    exact hP.isRegularPoint h2 (hF.isRegularPoint (Perturbation.isSolution_problem_iff.1 h2))
  exists_signs := by
    obtain ⟨o, ho, hp, hq⟩ := hF.exists_signs
    obtain ⟨o', ho', h1⟩ := h.exists_signs hj (fun _ => hF.isRegularPoint) ho
    refine ⟨o', ho', ?_, ?_⟩
    · have h2 : T'.volume.real univ = T.volume.real univ := by
        simpa using h.integral_comp hj fun _ => (1 : ℝ)
      rw [h1 _ _ isBasic_pointClassForm fun A hA a ha => h.pointClassForm_carry hj hA ha, hp, h2]
    · rw [h1 _ _ ((isBasic_surfaceForm hβ).wedge (isBasic_surfaceForm hβ)) fun A hA a ha => ?_, hq]
      rw [SectionForm.wedge_apply, SectionForm.wedge_apply]
      exact congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ (congrArg₂ (· * ·)
        (h.surfaceForm_carry hj hA hβ hβ' hββ' fun i => ha _)
        (h.surfaceForm_carry hj hA hβ hβ' hββ' fun i => ha _)))

end QuaternionBundle

end FurtherProofs.InstantonKnot
