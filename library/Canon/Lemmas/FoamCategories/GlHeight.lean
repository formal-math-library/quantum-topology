/-
The height of a weight of gl_m.
-/
import Canon.QuantumGroup.GlDatum
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# The height of a weight of `gl_m`

* `FoamCat.glHeight`: the height `∑ (m - a) λ_a`.
* `FoamCat.glHeight_root`: the simple roots have height one.
-/

open QuantumGroup

noncomputable section

namespace FoamCat

variable {m : ℕ}

/-- The height of a weight of `gl_m`: it grows by one along each simple root. -/
def glHeight (m : ℕ) : (Fin m → ℤ) →+ ℤ :=
  ∑ a : Fin m, ((m : ℤ) - a) • Pi.evalAddMonoidHom (fun _ => ℤ) a

/-- A simple root has height one. -/
theorem glHeight_root (i : Fin (m - 1)) : glHeight m ((ReductiveDatum.gl m).root i) = 1 := by
  simp [glHeight, ReductiveDatum.gl, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]

end FoamCat

end
