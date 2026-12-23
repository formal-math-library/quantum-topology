/-
Parametrisations of solutions by small solutions with gauge fixing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RegularFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.EndSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularZeros

/-!
# Parametrisations with gauge fixing

The solutions near a given one are, up to gauge equivalence, its sums with the small solutions of
the equation with gauge fixing.

## Main definition

* `FurtherProofs.InstantonKnot.IsSliceChart`: parametrisations of this kind.

## Main results

* `FurtherProofs.InstantonKnot.IsSliceChart.exists_isRegularFamily`: the zeros of the equation.
* `FurtherProofs.InstantonKnot.IsSliceChart.exists_isJet`: the differences of the solutions.
-/

open scoped Manifold ContDiff NNReal ENNReal Topology
open Set Manifold MeasureTheory Function Module Filter Metric
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Parametrisations of the zeros of a map near a regular zero. -/
theorem IsZeroChart.isRegularFamily {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Φ : X → Y} {N : Set X} {r : ℝ} {k : ℕ}
    {j : EuclideanSpace ℝ (Fin k) → X} (h : IsZeroChart (fun x => Φ x = 0) N r j) (hr : 0 < r)
    {D : X →L[ℝ] Y} (hD : HasFDerivAt Φ D 0) (hs : Surjective D) [FiniteDimensional ℝ D.ker]
    (hk : finrank ℝ D.ker = k) :
    IsRegularFamily (fun v : Unit × X => (Φ v.2, ())) (fun s => ((), j s)) 0 := by
  have h0 : ContDiffAt ℝ 1 j 0 :=
    (h.contDiffOn.contDiffAt (ball_mem_nhds 0 hr)).of_le (by exact_mod_cast le_top)
  have hj := (h0.differentiableAt one_ne_zero).hasFDerivAt
  have hd : fderiv ℝ (fun s => ((), j s)) 0 = ContinuousLinearMap.prod 0 (fderiv ℝ j 0) :=
    ((hasFDerivAt_const () (0 : EuclideanSpace ℝ (Fin k))).prodMk hj).fderiv
  have hS : fderiv ℝ (fun v : Unit × X => (Φ v.2, ())) 0 = (D ∘L .snd ℝ Unit X).prod 0 :=
    ((HasFDerivAt.comp (0 : Unit × X) hD (ContinuousLinearMap.snd ℝ Unit X).hasFDerivAt).prodMk
      (hasFDerivAt_const () 0)).fderiv
  have hz : ∀ᶠ s in 𝓝 0, Φ (j s) = 0 := Filter.mem_of_superset (ball_mem_nhds 0 hr) fun s => h.apply
  refine ⟨contDiffAt_const.prodMk h0, Prod.ext rfl h.apply_zero,
    hz.mono fun s hs => Prod.ext hs rfl, fun v v' hv => ?_, fun y => ?_, fun v hv => ?_⟩
  · rw [hd] at hv
    exact h.injective_fderiv (mem_ball_self hr) (congrArg Prod.snd hv)
  · obtain ⟨v, hv⟩ := hs y.1
    exact ⟨((), v), by rw [hS]; exact Prod.ext hv rfl⟩
  · rw [hS] at hv
    have hD' : HasFDerivAt Φ D (j 0) := by rwa [h.apply_zero]
    let f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] D.ker :=
      (fderiv ℝ j 0).toLinearMap.codRestrict _ fun s => DFunLike.congr_fun
        ((hD'.comp 0 hj).unique ((hasFDerivAt_const 0 0).congr_of_eventuallyEq hz)) s
    have hf : Surjective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_euclideanSpace_fin, hk])).1 fun s t hst =>
        h.injective_fderiv (mem_ball_self hr) (congrArg Subtype.val hst)
    obtain ⟨s, hs⟩ := hf ⟨v.2, congrArg Prod.fst hv⟩
    exact ⟨s, by rw [hd]; exact Prod.ext rfl (congrArg Subtype.val hs)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F} {K : Set (Unit × (M → FormSpace))} {k : ℕ}

/-- The solutions `γ s` with parameters `s` in the ball of radius `r` are the sums of `γ 0` and of
the forms `j s`.  These are the small solutions of the equation with gauge fixing. -/
structure IsSliceChart (r : ℝ) (j : EuclideanSpace ℝ (Fin k) → F.imaginaryForms.jets)
    (γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace K) : Prop where
  exists_isZeroChart : ∃ (C : ℝ≥0) (hC : F.imaginaryForms.IsEmbedded C), IsZeroChart (fun J =>
    P.sliceMap (γ 0).isSolution.isField.1 (γ 0).isSolution.isField.2 hC J = 0) univ r j
  isTranslate : ∀ s ∈ ball 0 r, F.theory.IsTranslate ((γ 0).parameter, (γ 0).field) ((), j s)
    ((γ s).parameter, (γ s).field)

namespace IsSliceChart

variable {r : ℝ} {j : EuclideanSpace ℝ (Fin k) → F.imaginaryForms.jets}
  {γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace K} (h : IsSliceChart r j γ)
include h

omit [BoundarylessManifold I M] in
/-- Smaller balls. -/
theorem mono {r' : ℝ} (hr : r' ≤ r) : IsSliceChart r' j γ where
  exists_isZeroChart := h.exists_isZeroChart.imp fun _ => Exists.imp fun _ h => h.mono hr
  isTranslate s hs := h.isTranslate s (ball_subset_ball hr hs)

omit [BoundarylessManifold I M] in
theorem contDiffAt {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ ball 0 r) : ContDiffAt ℝ ∞ j s := by
  obtain ⟨_, _, h1⟩ := h.exists_isZeroChart
  exact h1.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hs)

variable [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
/-- **The differences of the solutions** satisfy the condition of gauge fixing. -/
theorem exists_isJet {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ ball 0 r) :
    ∃ w, F.imaginaryForms.IsJet (j s).1 w ∧ (γ s).field = (γ 0).field + (fun x => toForm (w x)) ∧
      F.theory.fixing 1 (γ 0).field (fun x => toForm (w x)) = 0 := by
  obtain ⟨C, hC, h1⟩ := h.exists_isZeroChart
  obtain ⟨w, hw, hγ⟩ := h.isTranslate s hs
  have hγ' : (γ s).field = (γ 0).field + (fun x => toForm (w x)) := congrArg Prod.snd hγ
  have hA := (γ 0).isSolution
  refine ⟨w, hw, hγ', QuaternionBundle.fixing_eq_zero_of_ae hA.isField.1
    (QuaternionBundle.isConnection_toForm hw.isSmooth) ?_⟩
  filter_upwards [((P.isSliceMap_sliceMap hA hC).apply_eq () hw).1,
    Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h2 h3
  have h4 : P.sliceMap hA.isField.1 hA.isField.2 hC (j s) = 0 := h1.apply hs
  have h5 := congrFun (γ s).isSolution.equation_eq_zero x
  rw [h4, h3, Pi.zero_apply, map_zero] at h2
  have h6 : P.problem.equation ((), (γ 0).field + fun x => toForm (w x)) x = 0 := by
    rw [← hγ']
    exact h5
  have h7 : P.problem.equation ((), (γ 0).field + fun x => toForm (w x)) x +
    F.theory.fixing 1 (γ 0).field (fun x => toForm (w x)) x = 0 := h2.symm
  rwa [h6, zero_add] at h7

/-- **The small solutions with gauge fixing** as a family of zeros. -/
theorem exists_isRegularFamily (hr : 0 < r) (hk : P.IsRegularPoint k (γ 0).field) :
    ∃ S : Unit × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Unit, ContDiff ℝ 2 S ∧
      P.problem.IsSliceMap ((), (γ 0).field) S ∧
        IsRegularFamily S (fun s => ((), j s)) 0 := by
  obtain ⟨C, hC, h1⟩ := h.exists_isZeroChart
  have hA := (γ 0).isSolution
  have hΨ := P.isSliceMap_sliceMap hA hC
  obtain ⟨Ψ, hΨ2, hΨ'⟩ := (P.family Unit).exists_isSliceMap
    (F.theory.isCondition_of_contDiff (contDiff_const (c := ()))) hA.isField (by
      rw [hA.equation_eq_zero]
      exact .zero) hC
  obtain rfl := hΨ.eq hΨ'
  obtain ⟨hF, hs, hker⟩ := hk.isFredholm_sliceDeriv hA.isField.1 hA.isField.2 hC
  have := hF.finite_ker
  exact ⟨_, hΨ2, hΨ, h1.isRegularFamily hr
    (Perturbation.hasFDerivAt_sliceMap hA.isField.1 hA.isField.2 hC 0) hs hker⟩

end IsSliceChart

end FurtherProofs.InstantonKnot
