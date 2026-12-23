import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Two-level adapted Morse functions

The elementary pieces (disc, cap, cylinder, pair of pants) each carry an adapted Morse function.
`FurtherProofs.DInvariant.BordismB.IsGluing.exists_isMorseOn` glues two of these into one with a
critical point at level `1 / 4` and another at level `3 / 4`. This happens for:

* the sphere, as a disc followed by a cap, with a minimum below and a maximum above;
* the handle, as a reversed pair of pants followed by a pair of pants, with a saddle on each level;
* the cylinder over the circle, as a disc beside a cylinder followed by a pair of pants: the minimum
  below creates an extra circle, which the saddle above joins to the original one.

## Main results

* `FurtherProofs.DInvariant.Manifold.isLocalMin_comp_iff_of_isLocalDiffeomorphAt`: local minima
  correspond under a local diffeomorphism. -/

open scoped Topology ContDiff Manifold

open Filter Function Set

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

variable
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Type*} [TopologicalSpace A]
  {J : ModelWithCorners ℝ V A} {X : Type*} [TopologicalSpace X] [ChartedSpace A X]

variable
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {B : Type*} [TopologicalSpace B]
  {K : ModelWithCorners ℝ W B} {Y : Type*} [TopologicalSpace Y] [ChartedSpace B Y]
  {k : WithTop ℕ∞}

/-- **Local minima under local diffeomorphisms.**  If `ψ` is a local diffeomorphism at `p`, then
`p` is a local minimum of `g ∘ ψ` if and only if `ψ p` is a local minimum of `g`. -/
theorem isLocalMin_comp_iff_of_isLocalDiffeomorphAt
    {ψ : X → Y} {p : X} (hψ : IsLocalDiffeomorphAt J K k ψ p)
    {g : Y → ℝ} : IsLocalMin (g ∘ ψ) p ↔ IsLocalMin g (ψ p) := by
  constructor
  · intro hp
    have hfix : hψ.localInverse (ψ p) = p :=
      hψ.localInverse_left_inv hψ.localInverse_mem_target
    -- State the minimality of `p` at the point to which the local inverse converges.
    have hbound : ∀ᶠ q in 𝓝 (hψ.localInverse (ψ p)), g (ψ p) ≤ g (ψ q) := by
      rw [hfix]
      exact hp
    have hlim : Tendsto hψ.localInverse (𝓝 (ψ p)) (𝓝 (hψ.localInverse (ψ p))) :=
      hψ.localInverse_contMDiffAt.continuousAt
    filter_upwards [hlim.eventually hbound, hψ.localInverse_eventuallyEq_right] with q hq hsec
    calc
      g (ψ p) ≤ g (ψ (hψ.localInverse q)) := hq
      _ = g q := congrArg g hsec
  · intro hp
    exact hp.comp_continuous hψ.contMDiffAt.continuousAt

end FurtherProofs.DInvariant.Manifold
