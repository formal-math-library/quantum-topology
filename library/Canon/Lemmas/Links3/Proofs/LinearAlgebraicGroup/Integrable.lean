/-
Integrable modules and generic elements in the proofs are the official ones.
-/
import Canon.Lemmas.LinearAlgebraicGroup.TorusModule
import Canon.Published3.Lie.GenericElement
import Canon.Published3.LinearAlgebraicGroup.Integrable

/-!
# Integrable modules and generic elements

The proofs on the modules of a reductive group use integrable modules of its Lie algebra and generic
elements of the Lie algebra of a maximal torus.  Both are the official ones.

## Main results

* `Published3.Links.Integrable.isIntegrable_iff`: the integrable modules.
* `Published3.Links.Integrable.isGeneric_iff`: the generic elements.
-/

attribute [local instance] LieRing.ofAssociativeRing

namespace Published3.Links.Integrable

open _root_.LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

/-- **Integrable modules** in the proofs are the official ones. -/
theorem isIntegrable_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) :
    _root_.LinearAlgebraicGroup.IsIntegrable σ ↔
      Published3.LinearAlgebraicGroup.IsIntegrable G σ :=
  Iff.rfl

/-- **Generic elements** of the Lie algebra of a torus in the proofs are the official ones. -/
theorem isGeneric_iff (x : lieSubalgebra G T) :
    _root_.LinearAlgebraicGroup.IsGeneric x ↔
      Published3.LieSubalgebra.IsGeneric (lieSubalgebra G T) x := by
  constructor
  · rintro h α ⟨h0, A, -, hA, hα⟩
    exact h A hA α (mem_torusEigen.2 hα) h0
  · exact fun h A hA α hα h0 => h α ⟨h0, A, trivial, hA, mem_torusEigen.1 hα⟩

end Published3.Links.Integrable
