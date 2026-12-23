/-
Signs of borders which are positive on the solutions, for operators with a small weight over the
cylinder of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeightedBasis
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SquareSpaces

/-!
# Positive borders and small weights over orbifolds

Let an operator over the cylinder of an orbifold be onto.  After a small exponential weight its
solutions are solutions of an operator near by.  A border of this operator which is positive on the
solutions has the sign of the operator without a weight.

## Main result

* `FurtherProofs.Orbifold.OrientsMoving.eventually_hasSign_of_isPositiveOn`: the sign.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory UniformSpace
open SingularInstanton (Border)
open MonopoleFloer (IsPositiveOn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (BorderFunction OrientsMoving corner)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **The sign of a border which is positive on the solutions** is that of the operator without a
weight, if the weight is small. -/
theorem OrientsMoving.eventually_hasSign_of_isPositiveOn {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {L : Icc 0 δ₀ → F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume}
    {𝒟 : Icc 0 δ₀ → Set (F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume)}
    {σ : Icc 0 δ₀ → BorderFunction F.cylinder.jets (Lp V 2 T.cylinder.volume)}
    (hσ : OrientsMoving L 𝒟 σ) {k : ℕ}
    {S : F.cylinder.jets × (Fin 0 → ℝ) →L[ℝ] Lp V 2 T.cylinder.volume × (Fin k → ℝ)}
    (hS : corner S = L ⟨0, left_mem_Icc.2 hδ₀.le⟩) (hS𝒟 : corner S ∈ 𝒟 ⟨0, left_mem_Icc.2 hδ₀.le⟩)
    (hS' : S.IsInvertible) {J : Fin k → F.cylinder.jets} (hJ : ∀ j, (S (J j, 0)).1 = 0)
    (hdet : 0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det) {v : Fin k → X}
    {p : Fin k → ℝ → SmoothSection F}
    (hp : ∀ j, F.sliceEquiv (F.cylinder.jetValue (J j)) =ᵐ[volume] fun t =>
      (p j t : Completion (SmoothSection F))) {D : X → X} :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : δ ∈ Icc 0 δ₀) {U : Submodule ℝ X}
      {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} (h : IsSquareSpace Φ fun t => δ * t)
      (hφ : ContDiff ℝ ∞ fun t => δ * t), (h.weakSpaces hφ).Realises D (L ⟨δ, hδ⟩) →
      (∀ j, ∃ w : U, w = v j ∧ Φ w = p j ∧ D w = 0) → ∀ {Q₀ : Set (X → ℝ)} {b : Border X X},
        b.IsFraming D U U Q₀ → b.m = 0 → IsPositiveOn b v →
          (h.weakSpaces hφ).HasSign (L ⟨δ, hδ⟩) (σ ⟨δ, hδ⟩) b (σ ⟨0, left_mem_Icc.2 hδ₀.le⟩ S) := by
  filter_upwards [hσ.eventually_exists_equations hδ₀ hS hS𝒟 hS' hJ hdet
    F.cylinder.injective_jetValue F.sliceEquiv] with δ h1 hδ U Φ h hφ hr hv Q₀ b hb hm hbv
  obtain ⟨S', h2, h3, h4, h5⟩ := h1 hδ
  choose w hw hwp hDw using hv
  choose x hx hx0 using fun j => hr.exists_weak (w j) 0 (hDw j)
  rw [← h2] at hr hx0 ⊢
  rw [← h4]
  refine MonopoleKnot.hasSign_of_isPositiveOn hr h3 hb hm (w := w) ?_ hx
    (fun j => (hx0 j).trans (map_zero _)) (h5 x fun j => ?_) _
  · rwa [show (fun j => (w j : X)) = v from funext hw]
  · filter_upwards [h.coeFn_sliceEquiv_value hφ (w j), hp j] with t h6 h7
    exact (congrArg (fun f => F.sliceEquiv f t) (hx j)).trans (h6.trans
      (congrArg (Real.exp (δ * t) • ·) ((congrArg _ (congrFun (hwp j) t)).trans h7.symm)))

end FurtherProofs.Orbifold
