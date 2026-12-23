/-
Unique continuation for equations whose terms are not local.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Jets
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Neck

/-!
# Unique continuation along leaves

The part of order zero of an equation of Dirac type is the sum of a smooth field and of an operator
whose value at the point `x` depends on the section on a set `S x`, for example on a slice of an end
or on a circle.  This operator commutes with the functions which are constant on these sets.  So a
solution which vanishes on an open set vanishes on the connected open sets which meet it and contain
no point of the sets `S x`.  And it vanishes across the levels of a function, if the sets `S x` lie
in the levels.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsSolutionAlong F F' γ S f g`: such solutions.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSolutionAlong.ae_eq_zero_of_isPreconnected`
* `FurtherProofs.InstantonKnot.MetricBundle.IsSolutionAlong.ae_eq_zero_of_levels`
* `FurtherProofs.InstantonKnot.MetricBundle.IsSolutionAlong.ae_eq_zero_of_isProduct`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The section `f` with the covariant derivatives `g` solves an equation with the symbol `γ`.  Its
part of order zero is the sum of a smooth field and an operator which at `x` sees the section on the
set `S x`: it does not see sections with support off these sets, and it is bounded in the mean, also
after multiplication by functions which are constant on these sets. -/
structure IsSolutionAlong (F : MetricBundle T V) (F' : MetricBundle T W) (γ : Fin n → V →L[ℝ] W)
    (S : M → Set M) (f : M → V) (g : M → PiLp 2 fun _ : Fin n => V) : Prop where
  isLocalJet : F.IsLocalJet f g
  exists_field : ∃ Y : M → V →L[ℝ] W, (∀ k p, ContMDiffOn I 𝓘(ℝ, W) ∞
      (fun x => F'.turn k x (Y x ((F.turn k x).symm p))) (T.source k)) ∧
    ∀ U, IsOpen U → (∀ x, Disjoint (S x) U) →
      ∀ᵐ x ∂T.volume, x ∈ U → ∑ i, γ i (g x i) + Y x (f x) = 0
  exists_integral_le : ∃ C : ℝ, ∀ θ, IsBoundedCutoff T.frame θ → (∀ x, ∀ y ∈ S x, θ y = θ x) →
    ∫ x, ‖θ x • ∑ i, γ i (g x i)‖ ^ 2 ∂T.volume ≤ C * ∫ x, ‖θ x • f x‖ ^ 2 ∂T.volume

namespace IsSolutionAlong

variable {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {S : M → Set M}
  {f : M → V} {g : M → PiLp 2 fun _ : Fin n => V} [NeZero n] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] (h : F.IsSolutionAlong F' γ S f g)
  (hF : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
include h hF hγ

/-- **Unique continuation off the leaves.** -/
theorem ae_eq_zero_of_isPreconnected {U O : Set M} (hU : IsOpen U) (hc : IsPreconnected U)
    (hS : ∀ x, Disjoint (S x) U) (hO : IsOpen O) (hne : (U ∩ O).Nonempty)
    (h0 : ∀ᵐ x ∂T.volume, x ∈ O → f x = 0) : ∀ᵐ x ∂T.volume, x ∈ U → f x = 0 := by
  obtain ⟨Y, hY, h1⟩ := h.exists_field
  exact h.isLocalJet.ae_eq_zero hγ hF hU hc (fun k p => (hY k p).mono inter_subset_left)
    (h1 U hU hS) hO hne h0

/-- **Unique continuation across levels** which contain the leaves. -/
theorem ae_eq_zero_of_levels {N : Set M} {t : M → ℝ} (hN : IsOpen N)
    (ht : ContMDiffOn I 𝓘(ℝ) ∞ t N) (hdt : ∀ x ∈ N, ∃ i, frameDeriv T.frame i t x ≠ 0) {J : Set ℝ}
    (hJ : IsOpen J) (hJc : J.OrdConnected) (hNJ : MapsTo t N J)
    (hψ : ∀ K ⊆ J, IsCompact K → ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ N ∧
      (∀ᵐ x ∂T.volume, x ∈ N → t x ∈ K → f x ≠ 0 → ψ =ᶠ[𝓝 x] fun _ => 1) ∧
        ∀ x, ∀ y ∈ S x, ψ y = ψ x ∧ (ψ x ≠ 0 → t y = t x)) {O : Set ℝ} (hO : IsOpen O)
    (hne : (J ∩ O).Nonempty) (h0 : ∀ᵐ x ∂T.volume, x ∈ N → t x ∈ O → f x = 0) :
    ∀ᵐ x ∂T.volume, x ∈ N → f x = 0 := by
  obtain ⟨C, hC⟩ := h.exists_integral_le
  refine h.isLocalJet.ae_eq_zero_of_levels hF hγ hN ht hdt hJ hJc hNJ (fun K hKJ hK => ?_) hO hne h0
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hψ K hKJ hK
  refine ⟨ψ, C, h1, h2, h3, h4, fun χ hχ _ => hC _ (isBoundedCutoff_of_hasCompactSupport T
    (contMDiff_mul_comp hN ht h1 h3 hχ) h2.mul_right) fun x y hy => ?_⟩
  obtain ⟨h6, h7⟩ := h5 x y hy
  by_cases h0 : ψ x = 0
  · rw [h6, h0, zero_mul, zero_mul]
  · rw [h6, h7 h0]

/-- **Unique continuation on a product** whose slices contain the leaves. -/
theorem ae_eq_zero_of_isProduct {N : Set M} {t : M → ℝ} {J : Set ℝ} (hN : T.IsProduct t N J)
    (hS : ∀ x, ∀ y ∈ S x, x ∈ N ∨ y ∈ N → x ∈ N ∧ y ∈ N ∧ t y = t x) {O : Set ℝ} (hO : IsOpen O)
    (hne : (J ∩ O).Nonempty) (h0 : ∀ᵐ x ∂T.volume, x ∈ N → t x ∈ O → f x = 0) :
    ∀ᵐ x ∂T.volume, x ∈ N → f x = 0 := by
  obtain ⟨C, hC⟩ := h.exists_integral_le
  refine h.isLocalJet.ae_eq_zero_of_isProduct hN hF hγ (fun K hKJ hK => ⟨C, fun χ hχ hχK => ?_⟩) hO
    hne h0
  obtain ⟨h1, h2, -⟩ := hN.contMDiff_indicator hχ
    (hK.of_isClosed_subset (isClosed_tsupport χ) hχK) (hχK.trans hKJ)
  have h3 := hC _ (isBoundedCutoff_of_hasCompactSupport T h1 h2) fun x y hy => by
    by_cases hxy : x ∈ N ∨ y ∈ N
    · obtain ⟨hx, hy, e⟩ := hS x y hy hxy
      rw [indicator_of_mem hx, indicator_of_mem hy, e]
    · rw [indicator_of_notMem fun h => hxy (.inl h), indicator_of_notMem fun h => hxy (.inr h)]
  rwa [T.integral_norm_indicator hN.isOpen.measurableSet,
    T.integral_norm_indicator hN.isOpen.measurableSet] at h3

end IsSolutionAlong

end FurtherProofs.InstantonKnot.MetricBundle
