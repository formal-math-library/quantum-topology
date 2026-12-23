/-
Integrals over spaces of solutions under equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.TangentSpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OrbitVolume

/-!
# Integrals under equivalences

A problem and its image under an equivalence of bundles have spaces of solutions which correspond,
up to gauge equivalence.  The equivalence is an isometry for the metric of each parameter, so it
carries the volume of the one space to that of the other one, and the integrals agree.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.solutionEquiv`: the
  solutions which correspond.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.isOrbitEquiv`: **the spaces
  of solutions correspond**.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.volume_eq`: the volumes.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.integral_eq`: **the
  integrals**.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [I'.Boundaryless]
  [SigmaCompactSpace N] [T2Space N] {T : MetricFrame I M 4} {T' : MetricFrame I' N 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} {h : F'.IsEquivalence F j U K}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ Φ}
  (hP : h.IsImage P P') (hc : ∀ y, Continuous fun l => (P.metric l).toFun y)
  (hc' : ∀ x, Continuous fun l => (P'.metric l).toFun x) {S : Set (Λ × (M → FormSpace))}
  {S' : Set (Λ × (N → FormSpace))} (hS : ∀ z, (z.1, h.carry z.2) ∈ S' ↔ z ∈ S)

/-- **The solutions which correspond.** -/
def IsImage.solutionEquiv : P.SolutionSpace S ≃ P'.SolutionSpace S' :=
  ((Equiv.refl Λ).prodCongr h.carry).subtypeEquiv fun z =>
    and_congr ((hP.transfer hc hc').isomorphism.isSolution_iff z.1 z.2).symm (hS z).symm

variable [P.IsInvariant S] [P'.IsInvariant S']

/-- **The spaces of solutions correspond**, with their orbits and coordinates. -/
theorem IsImage.isOrbitEquiv (k : ℕ)
    (hG : ∀ l, ∃ L, IsCompact L ∧ ∀ x ∉ L, (P.metric l).toFun x = 1) :
    IsOrbitEquiv F.boundedGaugeGroup F'.boundedGaugeGroup (Problem.coordinates k)
      (Problem.coordinates k) (hP.solutionEquiv hc hc' hS) where
  exists_smul_eq_iff x y := Problem.SolutionSpace.exists_smul_eq_iff.trans
    ((and_congr (Iff.refl (x.parameter = y.parameter)) h.isGaugeEquivalent_carry).trans
      Problem.SolutionSpace.exists_smul_eq_iff.symm)
  exists_edist_le := by
    obtain ⟨C, hC⟩ := h.exists_eLpNorm_le
    refine ⟨max 1 C, fun z w => ?_⟩
    have h1 : (fun x => (hP.solutionEquiv hc hc' hS z).field x -
        (hP.solutionEquiv hc hc' hS w).field x) = fun x => formMap (T'.derivMatrix T j x)
          ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (z.field (j x) - w.field (j x)) := funext fun x => by
      rw [map_sub]
      exact add_sub_add_right_eq_sub _ _ _
    have h2 (a : ℝ≥0∞) : a ≤ (max 1 C : ℝ≥0) * a :=
      le_mul_of_one_le_left zero_le (ENNReal.coe_le_coe.2 (le_max_left _ _))
    have h3 {a b : ℝ≥0∞} (h : a ≤ C * b) : a ≤ (max 1 C : ℝ≥0) * b :=
      h.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 (le_max_right _ _)) _)
    obtain ⟨h4, h5⟩ := (hC fun y => z.field y - w.field y).1
      (z.isSolution.isField.1.sub w.isSolution.isField.1).1.stronglyMeasurable.aestronglyMeasurable
    obtain ⟨-, h6⟩ := (hC fun y => z.field y - w.field y).2 h4
    have h7 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
    rw [Problem.SolutionSpace.edist_eq, Problem.SolutionSpace.edist_eq, h1, mul_max, mul_max,
      mul_max, mul_max]
    exact ⟨max_le_max (h2 _) (max_le_max (h3 (h5 2 one_le_two)) (h3 (h5 4 h7))),
      max_le_max (h2 _) (max_le_max (h3 (h6 2 one_le_two)) (h3 (h6 4 h7)))⟩
  exists_isometry z := by
    obtain ⟨L, hL, hGL⟩ := hG z.parameter
    obtain ⟨e, R, he, hR⟩ := hP.exists_frameAt_eq hc hc' z.isSolution k hL hGL
    refine ⟨R.symm, fun w hw => ?_⟩
    have hwz := w.isSolution.isField.1.sub z.isSolution.isField.1
    have h1 : MemLp (w.field - z.field) 2 T.volume := by
      refine ⟨hwz.1.stronglyMeasurable.aestronglyMeasurable, lt_of_le_of_lt ?_ hw.lt_top⟩
      rw [edist_comm, Problem.SolutionSpace.edist_eq]
      exact (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨f, hf⟩ := P.exists_linearMap_product hL hGL
      (v := (w.parameter - z.parameter, w.field - z.field)) hwz h1
    have h2 : (hP.solutionEquiv hc hc' hS w).field - (hP.solutionEquiv hc hc' hS z).field =
        fun x => formMap (T'.derivMatrix T j x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
          ((w.field - z.field) (j x)) := funext fun x => by
      rw [Pi.sub_apply w.field, map_sub]
      exact add_sub_add_right_eq_sub _ _ _
    refine Eq.trans (congrArg (WithLp.toLp 2) (funext fun i => ?_))
      ((toLp_isometry_eq (f ∘ₗ e) R).trans
        (congrArg (fun c => R.symm (WithLp.toLp 2 c)) (funext fun i => ?_)))
    · refine (congrArg₂ (fun y a => P'.product z.parameter (Problem.direction y)
        (w.parameter - z.parameter, a)) (hR i).symm h2).trans ?_
      rw [direction_directions]
      exact (hP.product_eq z.parameter _ _ _ _).trans (hf _).symm
    · exact (hf _).trans (congrArg (fun y => P.product z.parameter (Problem.direction y) _) (he i))

variable {k : ℕ} (hG : ∀ l, ∃ L, IsCompact L ∧ ∀ x ∉ L, (P.metric l).toFun x = 1)
include hG

/-- **The volumes correspond**, if there are parametrisations near each solution. -/
theorem IsImage.volume_eq [LindelofSpace (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace S))]
    (hγ : ∀ z : P.SolutionSpace S, ∃ (V : Set (EuclideanSpace ℝ (Fin k)))
      (γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace S),
        IsOrbitChart F.boundedGaugeGroup edist (Problem.coordinates k) V γ ∧ ∃ s ∈ V, γ s = z) :
    P'.volume S' k = (P.volume S k).map (hP.isOrbitEquiv hc hc' hS k hG).orbits :=
  (hP.isOrbitEquiv hc hc' hS k hG).volume_eq hγ

variable {sgn : Λ × (M → FormSpace) → (Λ × F.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume × (Φ × EuclideanSpace ℝ (Fin k))) → ℤ}
  {sgn' : Λ × (N → FormSpace) → (Λ × F'.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T'.volume × (Φ × EuclideanSpace ℝ (Fin k))) → ℤ}
  {Ω : PairForm Λ M FormSpace k} {Ω' : PairForm Λ N FormSpace k} {c : ℝ}
include hP hc hc' hS

/-- **Integrals over the solutions correspond**, if the values of the forms do. -/
theorem IsImage.integral_eq [LindelofSpace (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace S))]
    (hγ : ∀ z : P.SolutionSpace S, ∃ (V : Set (EuclideanSpace ℝ (Fin k)))
      (γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace S),
        IsOrbitChart F.boundedGaugeGroup edist (Problem.coordinates k) V γ ∧ ∃ s ∈ V, γ s = z)
    (hΩ : ∀ z w : P.SolutionSpace S,
      (OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk w →
        P'.value sgn' Ω' (w.parameter, h.carry w.field) =
          c * P.value sgn Ω (z.parameter, z.field)) :
    P'.integral S' sgn' Ω' = c * P.integral S sgn Ω :=
  (hP.isOrbitEquiv hc hc' hS k hG).integral_eq hγ hΩ

end FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence
