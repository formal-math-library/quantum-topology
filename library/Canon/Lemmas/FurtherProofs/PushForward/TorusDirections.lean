/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.TorusChart
import Canon.Lemmas.FurtherProofs.PushForward.TorusFrames

/-!
# The torus directions in tuples of the Lie algebra

The maximal torus fixes, in pairs of tuples of the Lie algebra, those with entries in its own Lie
algebra.

## Main definitions

* `LieStrata.IsCompactFrame.torusDirections`: these pairs, in the coordinates of the torus.
* `LieStrata.IsCompactFrame.torusInclusion`: the torus as a subgroup.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

namespace LieStrata.IsCompactFrame

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

/-- The pairs of tuples of the Lie algebra of the torus with given coordinates. -/
def torusDirections (κ : Type) (v : TorusPlane hF.torusGroup (κ × ι)) :
    (κ → AdjointSpace G) × (κ → AdjointSpace G) :=
  (fun i => adjointPoint (hF.torusLie fun q => v.out.1 (i, q)),
    fun i => adjointPoint (hF.torusLie fun q => v.out.2 (i, q)))

/-- The torus is commutative. -/
instance : IsMulCommutative hF.torusGroup :=
  ⟨⟨fun s t => Subtype.ext (hF.commute_of_mem_torusGroup s.2 t.2)⟩⟩

/-- The inclusion of the torus. -/
abbrev torusInclusion : hF.torusGroup →ₜ* G :=
  ⟨hF.torusGroup.subtype, continuous_subtype_val⟩

end LieStrata.IsCompactFrame
