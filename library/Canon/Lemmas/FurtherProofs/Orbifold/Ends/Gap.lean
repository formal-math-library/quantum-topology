/-
The gap of the extended Hessian at connections with small gradient.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Perturbed
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Solvable

/-!
# The gap of the Hessian

If all critical points of a perturbed Chern-Simons function are irreducible and non-degenerate, then
the extended Hessian is bounded below at all connections with small gradient, with one constant,
because such connections are near critical points up to gauge transformations.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.exists_norm_le_hessian`: the gap.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} (S : SliceTerm F)

/-- **The gap.**  The extended Hessian is bounded below at all connections with small gradient. -/
theorem exists_norm_le_hessian (hS : S.IsRegular) : ∃ δ > 0, ∃ c > 0,
    ∀ A (hA : F.IsConnection A), (∀ x, ‖S.gradient A x‖ ≤ δ) →
      ∀ u, c * ‖u‖ ≤ ‖S.hessian hA u‖ := by
  by_contra! hcon
  choose! A hA hA' u hu using fun k : ℕ => hcon (1 / (k + 1)) (by positivity) (1 / (k + 1))
    (by positivity)
  have hk (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k : ℕ in hyperfilter ℕ, 1 / ((k : ℝ) + 1) < ε :=
    Nat.hyperfilter_le_atTop
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
  obtain ⟨X, hX, hlim⟩ := S.exists_isCritical (l := hyperfilter ℕ) hA fun ε hε =>
    (hk ε hε).mono fun k hk x => (hA' k x).trans hk.le
  obtain ⟨-, c, hc, hgap⟩ := (solvableOperator_hessian (S := S) hX.1).exists_gap (hS X hX)
  obtain ⟨C, hC, hsub⟩ := S.exists_norm_hessian_sub_le
  obtain ⟨k, ⟨g, hg, h1⟩, h2⟩ := ((hlim (c / 2 / C) (by positivity)).and
    (hk (c / 2) (half_pos hc))).exists
  have h3 := hsub _ _ ((hA k).gaugeTransform hg) hX.1 _ h1 (QuaternionBundle.conjPair hg (u k))
  have h4 := hgap (QuaternionBundle.conjPair hg (u k))
  have h5 := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le h3)
  rw [S.hessian_gaugeTransform (hA k) hg, QuaternionBundle.norm_conjPair,
    QuaternionBundle.norm_conjPair, mul_div_cancel₀ _ hC.ne'] at h5
  rw [QuaternionBundle.norm_conjPair] at h4
  have h6 := (hu k).trans_le (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))
  linarith

end FurtherProofs.Orbifold.SliceTerm
