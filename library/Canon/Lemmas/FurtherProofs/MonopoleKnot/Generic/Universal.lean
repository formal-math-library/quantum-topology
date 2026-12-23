/-
Self-dual forms as parameters of the Seiberg-Witten equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.AddForm

/-!
# Self-dual forms as parameters

To find regular perturbations, self-dual forms with support in a compact set become parameters of
the Seiberg-Witten equations.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.IsFormFamily K η`: the forms `η w` with support in `K`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.universal`: the problem with these forms as
  parameters.
-/

open scoped Manifold ContDiff NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {W : Type*}

/-- The problem of a family with the forms `η w` as further perturbations, with the coefficient `b`.
The parameters `w` of the forms are parameters of the problem. -/
@[simps]
def Family.universal {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : S.Family Λ)
    (b : Λ → ℝ) (η : W → M → PairSpace) (c : Λ → Φ) : Problem S.theory (W × Λ) Φ where
  metric p := P.metric p.2
  term p v x := P.term p.2 v x + b p.2 • η p.1 x
  condition p _ := c p.2

/-- The self-dual forms `η w` have support in the compact set `K`, they depend continuously on the
parameter `w` with all derivatives, and a pair orthogonal to them is orthogonal to all self-dual
forms with support in the interior of `K`. -/
structure IsFormFamily [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (S : SpincBundle T) (K : Set M)
    (η : W →ₗ[ℝ] M → PairSpace) : Prop where
  isCompact : IsCompact K
  isForm (w : W) : S.IsForm (η w)
  eq_zero (w : W) {x : M} : x ∉ K → η w x = 0
  exists_orderSize_le (m : ℕ) : ∃ C : ℝ≥0, ∀ w x, S.targets.orderSize m (η w) x ≤ C * ‖w‖ₑ
  integral_eq_zero {p : Lp PairSpace 2 T.volume} : (∀ w, ∫ x, ⟪p x, η w x⟫ ∂T.volume = 0) →
    ∀ b, S.IsForm b → tsupport b ⊆ interior K → ∫ x, ⟪p x, b x⟫ ∂T.volume = 0

end FurtherProofs.MonopoleKnot.SpincBundle
