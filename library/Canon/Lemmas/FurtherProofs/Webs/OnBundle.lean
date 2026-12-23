/-
The parts of the map of a cobordism of webs which belong to single marked bundles.
-/
import Canon.InstantonFloer.Webs.Cobordism

/-!
# Instantons on one marked bundle

The instantons on a cobordism live on many marked bundles.  The map of chains is the sum over the
isomorphism classes of these.

## Main definitions

* `InstantonWeb.CylinderCobordism.IsOn X c I`: the instanton lives on the marked bundle of `c`.
* `InstantonWeb.CylinderCobordism.chainMapOn X c`: the part of the map of chains which counts these
  instantons.
-/

open scoped Manifold
open Finsupp (single)

noncomputable section

namespace InstantonWeb.CylinderCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  (c : MarkedConnection X.atlas U₄ w₄)

/-- The first connection of the triple `T` lives on a marked bundle isomorphic to that of `c`. -/
def IsOn (T : X.Triple) : Prop :=
  ∃ τ, c.bundle.IsBundleIso T.1.bundle τ ∧ c.spin.IsCompatible T.1.spin (U₄ \ (S₄ ∪ w₄)) τ

/-- The part of the map of chains which counts the instantons on the marked bundle of `c`. -/
def chainMapOn : a.Chain →ₗ[ZMod 2] b.Chain :=
  Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, single y
    ((Nat.card {q : X.ModuliSpace x y // ∃ T, Quot.mk _ T = q ∧ X.IsOn c T.1} : ℕ) : ZMod 2)

end InstantonWeb.CylinderCobordism
