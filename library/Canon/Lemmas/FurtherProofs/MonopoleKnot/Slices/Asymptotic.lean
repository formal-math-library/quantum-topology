/-
Slice maps at fields with limits on the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.OfSecondEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.LimitCentre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.OfDimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.SliceSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.BoundedZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.Regular

/-!
# Slice maps at fields with limits

A field on a four-manifold with cylindrical ends which tends to critical points at the ends is a
centre of slices.  If it solves the perturbed equations outside a compact set, the equations with
gauge fixing and the conditions are a map on the variations of class `L²_2`.  Its derivative is an
isomorphism if the linearised problem is one.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCentre.isInvertible_fderiv`: the derivative.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsAsymptotic.exists_isSecondSliceMap`: the slice map.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The part of an isomorphism is an isomorphism. -/
private theorem IsPart.isInvertible_of_isInvertible {X X₁ F F₁ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [CompleteSpace F₁] {i : X₁ →L[ℝ] X} {q : F₁ →L[ℝ] F} {L₁ : X₁ →L[ℝ] F₁} {L : X →L[ℝ] F}
    (h : IsPart i q L₁ L) (hL : L.IsInvertible) : L₁.IsInvertible := by
  refine ⟨.ofBijective L₁ (LinearMap.ker_eq_bot'.2 fun x hx => h.injective (hL.injective ?_))
    (LinearMap.range_eq_top.2 fun y => ?_), ContinuousLinearEquiv.coe_ofBijective L₁ _ _⟩
  · rw [← h.apply_eq, map_zero, map_zero]
    exact (congrArg q hx).trans (map_zero q)
  · obtain ⟨x, hx⟩ := hL.surjective (q y)
    exact (h.exists_apply_eq hx).imp fun _ => And.right

/-- The derivative of a slice map is an isomorphism if the linearised problem is one. -/
private theorem isInvertible_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
    {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {F' : MetricBundle T D}
    {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] [CompleteSpace Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] {P : Problem 𝒯 Λ Φ} {z : Λ × (M → V)}
    {S : Λ × 𝒯.bundle.secondJets → F'.jets × Φ} (hS : P.IsSecondSliceMap F' z S)
    (hS' : DifferentiableAt ℝ S 0) (hz : P.HasContinuousFixing z)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hL : P.IsLinearization z L)
    (hreg : ∀ (J : 𝒯.bundle.jets) (J' : F'.jets), (L (0, J)).1 = F'.jetValue J' →
      ∃ J'', 𝒯.bundle.toJet J'' = J) (hi : L.IsInvertible) : (fderiv ℝ S 0).IsInvertible :=
  (Problem.isPart_prodMap 𝒯.bundle.injective_toJet F'.injective_jetValue
    (hS.apply_fderiv hz hS'.hasFDerivAt hL) hreg).isInvertible_of_isInvertible hi

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The perturbations of a family are smooth. -/
private theorem Family.isSmooth_term (P : S.Family Λ) (l : Λ) {v : M → PairSpace}
    (hv : S.pairs.IsSmooth v) : S.targets.IsSmooth (P.term l v) :=
  (MetricBundle.IsSmoothFamily.isSmooth (F := S.targets) (P.contMDiffOn_form ·) (mem_univ l)).add
    (MetricBundle.isSmooth_sum _ fun m => ((P.neckTerm m).isSmooth_term hv).const_smul _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {κ : Type*} [Finite κ]
  [FiniteDimensional ℝ Λ] {P : S.Family Λ} {e : κ → S.End} {τ : M → ℝ} {u : M → PairSpace}
  {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {c : Λ → (M → PairSpace) → Φ} {l : Λ}
  (he : IsEndSystem τ fun k => (e k).toMetricEnd)
include he

/-- **The derivative of the slice map** is an isomorphism if the linearised problem is one. -/
theorem Family.IsCentre.isInvertible_fderiv [CompleteSpace Φ] (hu : P.IsCentre u)
    {F : Λ × S.pairs.secondJets → S.targets.jets × Φ}
    (hF : (P.problem c).IsSecondSliceMap S.targets (l, u) F) (hF' : DifferentiableAt ℝ F 0)
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (l, u) L) (hi : L.IsInvertible) :
    (fderiv ℝ F 0).IsInvertible := by
  have : CompleteSpace Λ := FiniteDimensional.complete ℝ Λ
  have h1 : (P.problem c).HasContinuousFixing (l, u) :=
    hasContinuousFixing (P := P.problem c) P.isSmoothFamily_metric hu.isSmooth
  have h2 (J : S.pairs.jets) (J' : S.targets.jets) (h : (L (0, J)).1 = S.targets.jetValue J') :
      ∃ J'', S.pairs.toJet J'' = J := hu.exists_toJet_eq he hL h
  exact InstantonKnot.isInvertible_fderiv (P := P.problem c) hF hF' h1 hL h2 hi

variable (hP : P.HasEnds e) {x : ∀ k, MonopoleFloer.Field (e k).datum.Slice}
  (hu : IsAsymptotic e u x) (hx : ∀ k, (e k).datum.IsGenerator (x k))
  (h0 : HasCompactSupport ((P.problem c).equation (l, u)))
include hP hu hx h0

omit [FiniteDimensional ℝ Λ] [NormedSpace ℝ Φ] in
/-- Zeros of the slice map are solutions. -/
private theorem IsAsymptotic.exists_isSolution {Ψ : Λ × S.pairs.secondJets → S.targets.jets}
    (hΨ : (P.problem c).IsSecondEquation S.targets (l, u) Ψ)
    {F : Λ × S.pairs.secondJets → S.targets.jets × Φ}
    (hF : (P.problem c).IsSecondSliceMap S.targets (l, u) F) {y : Λ × S.pairs.secondJets}
    (hy : F y = 0) : ∃ w, S.pairs.IsSecondJet y.2.1 w ∧ S.pairs.IsBounded w ∧
      (P.problem c).IsSolution ((l, u) + (y.1, w)) := by
  obtain ⟨w, hw, hwb, -⟩ := hP.isAdapted.exists_isSecondJet_isBounded he (fun k => (hx k).smooth) hu
    h0 hΨ ((hΨ.fst_eq hF y).symm.trans (congrArg Prod.fst hy))
  exact ⟨w, hw, hwb, (isSolution_of_eq_zero (P := P.problem c) (z := (l, u)) P.term_fst_zero
    (fun l _ => P.isSmooth_term l)
      ⟨hu.1, exists_norm_le_of_isAsymptotic he hu.1 (fun k => (hx k).smooth) hu.2⟩ hF hy hw
        (hwb.exists_bound.imp fun _ h x => (h x).1)).1⟩

/-- **The slice map at a field with limits** which solves the equations outside a compact set.  Its
zeros are solutions. -/
theorem IsAsymptotic.exists_isSecondSliceMap (hc : S.theory.IsCondition c) :
    ∃ F : Λ × S.pairs.secondJets → S.targets.jets × Φ,
      (P.problem c).IsSecondSliceMap S.targets (l, u) F ∧ ContDiff ℝ 2 F ∧ ∀ y, F y = 0 →
        ∃ w, S.pairs.IsSecondJet y.2.1 w ∧ S.pairs.IsBounded w ∧
          (P.problem c).IsSolution ((l, u) + (y.1, w)) := by
  have h1 : S.targets.IsSmooth ((P.problem c).equation (l, u)) :=
    ((isSmoothFamily_theory_equation P.isSmoothFamily_metric hu.1).isSmooth (mem_univ l)).add
      (P.isSmooth_term l hu.1)
  obtain ⟨C, hC⟩ := he.exists_isSobolevPiece_univ
  obtain ⟨K, hK⟩ := h1.exists_isJet h0
  obtain ⟨Ψ, hΨ⟩ := (hu.isCentre he hP hx).exists_isSecondEquation hC (c := c) hK.fst_ae_eq
  obtain ⟨F, hF, hF2⟩ := hΨ.exists_isSecondSliceMap hc
    ⟨hu.1, exists_norm_le_of_isAsymptotic he hu.1 (fun k => (hx k).smooth) hu.2⟩
  exact ⟨F, hF, hF2, fun y hy => hu.exists_isSolution he hP hx h0 hΨ hF hy⟩

end FurtherProofs.MonopoleKnot.SpincBundle
