import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Links over a surface: fibre charts, cores, regular shadows

Let `p : M → F` be a map from an oriented three-manifold to a topological space which near every
interior point of `M` looks like the vertical projection of `ℝ³` to the plane.  This is the
situation of the thickened surface `F × ℝ` and of the `I`-bundles over a surface, and it is all
that is needed to speak of the shadow on `F` of a link in `M`, of its crossings, and of links
without crossings.

Framed links are followed through their cores only: the classes in the skein module of all the
framed links with given cores span a submodule, `FurtherProofs.DInvariant.Skein.Fibred.coreSpan`,
and the statements about moving links are statements about moving cores.

## Main definitions

* `Skein.Fibred.IsFibreChart o p e ψ`: the map `ψ : ℝ³ → M` is an oriented chart of `M` in which
  `p` is the vertical projection, read in the chart `e` of `F`.
* `Skein.Fibred.IsFibred o p`: every interior point of `M` lies in a fibre chart.
* `Skein.Fibred.IsCoreSystem I c`, `Skein.Fibred.IsCoreFamily I C`: systems of disjoint embedded
  closed curves in the interior of `M`, and smooth one-parameter families of them.
* `Skein.Fibred.coreSpan o R A c`: the span of the classes of the framed links with cores `c`.
* `Skein.Fibred.IsRegularOver o p c Q`: over the subset `Q` of `F` the shadows of the curves `c`
  are immersed and meet only in transversal double points.
* `Skein.Fibred.crossingSet p c`: the double points of the shadows.
* `Skein.Fibred.IsSimpleOver o p L`: the framed link `L` has cores whose shadows are disjoint
  embedded curves.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The curves `c i : ℝ → M` form a **core system**: they are smooth closed curves of period `1`
with nowhere vanishing velocity, lying in the interior of `M`, and two of their points coincide
only on the same curve at parameters differing by an integer.  These are the systems of core
curves of the families of bands. -/
def IsCoreSystem (I : ModelWithCorners ℝ E H) {n : ℕ} (c : Fin n → ℝ → M) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c i)) ∧
  (∀ i s, c i (s + 1) = c i s) ∧
  (∀ i s, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I (c i) s)) ∧
  (∀ i j s s', c i s = c j s' → i = j ∧ ∃ k : ℤ, s' = s + k) ∧
  ∀ i s, I.IsInteriorPoint (c i s)

end FurtherProofs.DInvariant.Skein.Fibred
