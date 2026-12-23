/-
Unique continuation over orbifolds for equations whose terms are not local.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Neck

/-!
# Unique continuation along leaves

The part of order zero of an equation of Dirac type is the sum of a smooth field and of an operator
whose value at the point `x` depends on the section on a set `S x`, for example on a slice of an end
or on a circle.  This operator commutes with the functions which are constant on these sets.  So a
solution vanishes across the levels of a function, if the sets `S x` lie in the levels.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsSolutionAlong F F' γ S f g`: such solutions.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsSolutionAlong.ae_eq_zero_of_isProduct`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- The section `f` with the covariant derivatives `g` solves an equation with the symbol `γ`.  Its
part of order zero is the sum of a smooth field and an operator which at `x` sees the section on the
set `S x`: it does not see sections with support off these sets, and it is bounded in the mean, also
after multiplication by functions which are constant on these sets. -/
structure IsSolutionAlong (F : MetricBundle T V) (F' : MetricBundle T W) (γ : Fin n → V →L[ℝ] W)
    (S : X → Set X) (f : X → V) (g : X → PiLp 2 fun _ : Fin n => V) : Prop where
  isLocalJet : F.IsLocalJet f g
  exists_field : ∃ Y : X → V →L[ℝ] W, (∀ k p, ContMDiffOn I 𝓘(ℝ, W) ∞
      (fun y => F'.cover.turn k y (Y (proj y) ((F.cover.turn k y).symm p))) (T.cover.source k)) ∧
    ∀ U, IsOpen U → (∀ x, Disjoint (S x) U) →
      ∀ᵐ x ∂T.volume, x ∈ U → ∑ i, γ i (g x i) + Y x (f x) = 0
  exists_integral_le : ∃ C : ℝ, ∀ θ, T.IsBoundedCutoff θ → (∀ x, ∀ y ∈ S x, θ y = θ x) →
    ∫ x, ‖θ x • ∑ i, γ i (g x i)‖ ^ 2 ∂T.volume ≤ C * ∫ x, ‖θ x • f x‖ ^ 2 ∂T.volume

namespace IsSolutionAlong

variable {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {S : X → Set X}
  {f : X → V} {g : X → PiLp 2 fun _ : Fin n => V} [NeZero n] [I.Boundaryless] [T2Space X]
  (h : F.IsSolutionAlong F' γ S f g) (hF : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
include h hF hγ

/-- **Unique continuation on a product** whose slices contain the leaves. -/
theorem ae_eq_zero_of_isProduct {N : Set X} {t : X → ℝ} {J : Set ℝ} (hN : T.IsProduct t N J)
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

end FurtherProofs.Orbifold.MetricBundle
