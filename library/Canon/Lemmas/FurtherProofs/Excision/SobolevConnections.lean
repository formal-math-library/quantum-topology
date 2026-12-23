/-
Connections of a Sobolev class over a cobordism.
-/
import Canon.Lemmas.TopologicalTheories.Excision.CovariantNorm.Spaces

/-!
# Connections of a Sobolev class over a cobordism

Instantons are solutions of the equation `F⁺ + V = 0` in a space of connections `A₀ + L²_k`.  Here
`A₀` is a smooth connection with limits at the two ends.  The equation is given on the smooth
connections and is extended by continuity to those of class `L²_k`.

## Main definitions

* `FarTopology.Excision.CobordismData.TendsToInSobolev`: convergence in `L²_k`.
* `FarTopology.Excision.CobordismData.IsSobolevSolution`: the solutions in `A₀ + L²_k`.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace FarTopology.Excision

namespace CobordismData

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (X : CobordismData a b left right S₄ w₄ φ₄)
  (α : MarkedConnection a.atlas univ L.curve) (β : MarkedConnection b.atlas univ L'.curve)
  (c : MarkedConnection X.atlas univ w₄)

/-- The smooth 1-forms `ψ n` with compact support tend to the 1-form `u` in the space `L²_k` of
1-forms with values in the adjoint bundle of `c`. -/
def TendsToInSobolev (k : ℕ) (ψ : ℕ → FrameOneForm X.atlas) (u : FrameOneForm X.atlas) : Prop :=
  (∀ n, c.bundle.IsOneForm (ψ n) ∧ IsCompactlySupported (ψ n)) ∧
    TendsToIn X.leftEnd X.rightEnd 0 k ψ u

/-- The left hand side `F⁺ + V` of the equation at the form `B` of a smooth connection. -/
def leftSide (B : FrameOneForm X.atlas) : FrameTwoForm X.atlas :=
  selfDual X.metric (curvature B) + X.perturb α β c B

/-- The connection `A` lies in `c + L²_k` and solves the equation `F⁺ + V = 0`.  The left hand side
is extended by continuity from the smooth connections, as a map to `L²`: it is zero at `A` if its
values at smooth connections that tend to `A` tend to zero in `L²` over the compact parts of the
charts and the half cylinders on these. -/
structure IsSobolevSolution (k : ℕ) (A : FrameOneForm X.atlas) : Prop where
  exists_tendsToInSobolev : ∃ ψ, X.TendsToInSobolev c k ψ (A - c.form)
  tendsto_leftSide {ψ : ℕ → FrameOneForm X.atlas} : X.TendsToInSobolev c k ψ (A - c.form) →
    ∀ i D, CovariantNorm.IsPart X.leftEnd X.rightEnd i D →
      Tendsto (fun n => normSq 0 0 D (X.leftSide α β c (c.form + ψ n) i)) atTop (𝓝 0)

end CobordismData

end FarTopology.Excision
