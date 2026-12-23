/-
Connections and gauge transformations of a group of matrices, read in a larger group.
-/
import Canon.Gauge.Connection
import Canon.Gauge.GaugeEquivalence
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Connections of a subgroup

Let `G ≤ G'` be submonoids of a real normed algebra.  The Lie algebra of `G` lies in that of
`G'`, so a connection on the trivial `G`-bundle is a connection on the trivial `G'`-bundle with
the same form, and a gauge transformation with values in `G` is one with values in `G'`.

## Main definitions

* `Gauge.Connection.ofLE h A`: the `G`-connection `A` as a `G'`-connection.
* `Gauge.GaugeTransformation.ofLE h g`: the gauge transformation `g` with values in `G` as one
  with values in `G'`.

## Main results

* `Gauge.Connection.isFlat_ofLE_iff`: the two connections are flat together.
* `Gauge.GaugeEquivalent.ofLE`: gauge equivalent `G`-connections are gauge equivalent as
  `G'`-connections.
* `Gauge.specialUnitaryGroup_le_mker_det`: `SU(n)` lies in the group `SL(n, ℂ)` of complex
  matrices of determinant one.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G G' : Submonoid 𝔸}

/-- The Lie algebra of a smaller group lies in the Lie algebra of a larger one. -/
theorem lieAlgebra_mono (h : G ≤ G') : lieAlgebra G ⊆ lieAlgebra G' :=
  fun _ hX t => h (hX t)

/-- A connection on the trivial `G`-bundle as a connection on the trivial `G'`-bundle, for
`G ≤ G'`: the same form. -/
def Connection.ofLE (h : G ≤ G') (A : Connection I M G) : Connection I M G' where
  toFun := A.toFun
  smooth' := A.smooth'
  mem_lieAlgebra' x v := lieAlgebra_mono h (A.mem_lieAlgebra' x v)

/-- The form of a connection read in a larger group is the form of the connection. -/
@[simp]
theorem Connection.ofLE_toFun (h : G ≤ G') (A : Connection I M G) :
    (A.ofLE h).toFun = A.toFun :=
  rfl

/-- A connection read in a larger group has the same curvature. -/
theorem Connection.curvature_ofLE (h : G ≤ G') (A : Connection I M G) :
    (A.ofLE h).curvature = A.curvature :=
  rfl

/-- A connection read in a larger group is flat exactly when it is flat. -/
theorem Connection.isFlat_ofLE_iff (h : G ≤ G') (A : Connection I M G) :
    (A.ofLE h).IsFlat ↔ A.IsFlat :=
  Iff.rfl

/-- The trivial connection read in a larger group is the trivial connection. -/
theorem Connection.ofLE_trivial (h : G ≤ G') :
    (Connection.trivial I M G).ofLE h = Connection.trivial I M G' :=
  rfl

/-- A gauge transformation with values in `G` as a gauge transformation with values in `G'`,
for `G ≤ G'`: the same map. -/
def GaugeTransformation.ofLE (h : G ≤ G') (g : GaugeTransformation I M G) :
    GaugeTransformation I M G' where
  toFun := g.toFun
  smooth' := g.smooth'
  mem' x := h (g.mem' x)
  isUnit' := g.isUnit'
  inverse_mem' x := h (g.inverse_mem' x)

/-- A gauge transformation which carries `A` to `A'` carries them to each other when all are
read in a larger group. -/
theorem GaugeTransformation.Carries.ofLE (h : G ≤ G') {g : GaugeTransformation I M G}
    {A A' : Connection I M G} (hg : g.Carries A A') :
    (g.ofLE h).Carries (A.ofLE h) (A'.ofLE h) :=
  hg

/-- Gauge equivalent connections are gauge equivalent when read in a larger group. -/
theorem GaugeEquivalent.ofLE (h : G ≤ G') {A A' : Connection I M G}
    (hA : GaugeEquivalent A A') : GaugeEquivalent (A.ofLE h) (A'.ofLE h) := by
  obtain ⟨g, hg⟩ := hA
  exact ⟨g.ofLE h, hg.ofLE h⟩

/-- The special unitary group lies in the group of complex matrices of determinant one. -/
theorem specialUnitaryGroup_le_mker_det {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix.specialUnitaryGroup n ℂ ≤
      MonoidHom.mker (Matrix.detMonoidHom : Matrix n n ℂ →* ℂ) :=
  fun _ hX => MonoidHom.mem_mker.2 (Matrix.mem_specialUnitaryGroup_iff.1 hX).2

end Gauge
