/-
Solutions of evolution equations converge where their square means and right hand sides do.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.SupBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SolutionDifference
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Evolution equations which look alike

On a closed three-manifold let `T` be an operator of Dirac type.  Paths of fields solve equations
`x' = T x - K(t) x + f` with terms `K` of order zero.  If terms converge, after translations of the
time, then solutions converge at each point if their square means and the right hand sides do.

## Main definition

* `FurtherProofs.InstantonKnot.largestValue he P`: the largest value of a field.

## Main result

* `FurtherProofs.InstantonKnot.looksLike_of_solvesPath`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module Filter UniformSpace
open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]

section LargestValue

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {P : Type} [NormedAddCommGroup P]
  [InnerProductSpace ℝ P]

variable (he P) in
/-- The largest value of a field. -/
def largestValue : Seminorm ℝ (FrameFields he P) :=
  (normSeminorm ℝ C(Y, P)).comp ({
    toFun v := ⟨v, v.contMDiff.continuous⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl } : FrameFields he P →ₗ[ℝ] C(Y, P))

theorem largestValue_le_iff {v : FrameFields he P} {a : ℝ} (ha : 0 ≤ a) :
    largestValue he P v ≤ a ↔ ∀ y, ‖v y‖ ≤ a :=
  ContinuousMap.norm_le (⟨v, v.contMDiff.continuous⟩ : C(Y, P)) ha

end LargestValue

variable [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {e : OrientedFrame o} {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

variable [T2Space Y] [ConnectedSpace Y] [FiniteDimensional ℝ P] {σ : Fin 3 → P →L[ℝ] P}
  (hσ : IsCliffordSystem σ) {A : Y → P →L[ℝ] P} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ A)
  {T : End ℝ (FrameFields e.isFrame P)} (hT' : ∀ v, ⇑(T v) = systemApply σ A e.toFun ⇑v)
  (hT : SolvableOperator T) {X ι : Type*} [AddCommGroup X] [Module ℝ X] {U U₁ : Submodule ℝ X}
  {l : Filter ι} {Φ : U →ₗ[ℝ] ℝ → FrameFields e.isFrame P}
  (hΦ : ∀ u, IsSmoothFamily fun t => ⇑(Φ u t)) {K : ι → ℝ → End ℝ (FrameFields e.isFrame P)}
  {K₁ : ℝ → End ℝ (FrameFields e.isFrame P)} {M : ℝ} {c r : ι → ℝ} {D : ι → X → X} {D₁ : X → X}

include hσ hA hT' hT hΦ

/-- **Evolution equations look like their limit**: solutions converge at each point if their square
means and the right hand sides do. -/
theorem looksLike_of_solvesPath (hb : ∀ i s v, ‖K i s v‖ ≤ M * ‖v‖ ∧
      jetNorm e.toFun 1 ⇑(K i s v) ≤ M * jetNorm e.toFun 1 ⇑v)
    (hK : ∀ w : U, (w : X) ∈ U₁ →
      (∀ i, IsSmoothFamily fun t => ⇑(K i (t + c i) (Φ w t) - K₁ t (Φ w t))) ∧
        IsLocallySmall (largestValue e.isFrame P) l fun i t => K i (t + c i) (Φ w t) - K₁ t (Φ w t))
    (hD : ∀ i (u g : U), D i u = g → SolvesPath T (K i) (Φ g) (Φ u))
    (hD₁ : ∀ w w₁ : U, D₁ w = w₁ → SolvesPath T K₁ (Φ w₁) (Φ w)) :
    LooksLike Φ (largestValue e.isFrame P) l D c r U₁ D₁ := by
  intro w w₁ hw hw₁ u g hu hnorm hg t₀
  obtain ⟨C, hC⟩ := exists_norm_le_of_solvesPath hσ hA hT' hT M
  obtain ⟨hs, hK⟩ := hK w hw
  have hshift (v : U) (b : ℝ) : IsSmoothFamily fun t => ⇑(Φ v (t + b)) :=
    (hΦ v).comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  have hsmul (v : U) (a b : ℝ) : IsSmoothFamily fun t => ⇑(a • Φ v (t + b)) := by
    simpa only [map_smul] using! hshift (a • v) b
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hη : 0 < ε / (2 * (|C| + 1)) := by positivity
  filter_upwards [hu, hnorm.eventually_le (|t₀| + 1) hη,
    (hg.add hK.neg).eventually_le (|t₀| + 1) hη] with i hu h1 h2
  have h3 := hC _ _ _ t₀ (ε / (2 * (|C| + 1))) (fun s => hb i (s + c i))
    ((hsmul (u i) (r i) (c i)).sub (hΦ w)) (((hsmul (g i) (r i) (c i)).sub (hΦ w₁)).sub (hs i))
    ((hD i _ _ hu).smul_sub (hD₁ _ _ hw₁) (r i) (c i)) fun s hs => by
      have h4 : s ∈ Icc (-(|t₀| + 1)) (|t₀| + 1) := abs_le.1 (
        sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub s t₀).trans hs))
      exact ⟨h1 s h4, (largestValue_le_iff hη.le).1 (by
        simpa only [sub_eq_add_neg] using h2 s h4)⟩
  have h4 : 0 ≤ (|C| + 1) * (ε / (2 * (|C| + 1))) := by positivity
  rw [Real.dist_0_eq_abs, abs_of_nonneg (apply_nonneg _ _)]
  refine ((largestValue_le_iff h4).2 fun y => (h3 y).trans (mul_le_mul_of_nonneg_right
    (le_add_of_le_of_nonneg (le_abs_self C) zero_le_one) hη.le)).trans_lt ?_
  have h7 : (|C| + 1) * (ε / (2 * (|C| + 1))) = ε / 2 := by field_simp
  exact h7.trans_lt (half_lt_self hε)

end FurtherProofs.InstantonKnot
