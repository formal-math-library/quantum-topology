/-
The values of closed braids in the framed HOMFLY skein of the plane.
-/
import Canon.Lemmas.Links2.Proofs.HeckeAlgebra.SkeinCrossings
import Canon.Published2.HomflyClosure

/-!
# The value of a closed braid in the skein of the plane

The proofs compute the value of a closed braid in the framed HOMFLY skein of the plane through the
Hecke algebra with parameter `s²`.  The homomorphism to this algebra, the factor of a circle and the
value of a closure are the official ones, for all units `x`, `v`, `s` of a field.

## Main results

* `Published2.Links.Homfly.skeinToHecke_eq`: the homomorphisms to the Hecke algebra.
* `Published2.Links.Homfly.circleValue_eq`: the factors of a circle without crossings.
* `Published2.Links.Homfly.skeinTrace_eq`: the values of closures.
-/

namespace Published2.Links.Homfly

open HeckeAlgebraB Published2.HomflyClosure _root_.Homfly

variable {K : Type*} [Field K] (x v s : Kˣ)

/-- **The homomorphism from the skein algebra of braids to the Hecke algebra** that the proofs use
is the official one, for all units `x`, `s` and every number of strands. -/
theorem skeinToHecke_eq (n : ℕ) : skeinToHecke x s n = toHecke x s n :=
  SkeinAlgebra.algHom_ext _ _ fun i => by
    rw [skeinToHecke_ofBraid, HeckeAlgebra.skeinBraidHom_eq, toHecke, SkeinAlgebra.lift_ofBraid]
    rfl

/-- **The factor of a circle without crossings** is the official one, also for `s = s⁻¹`. -/
theorem circleValue_eq : _root_.Homfly.circleValue v s = Published2.HomflyClosure.circleValue v s :=
  rfl

/-- The parameter of the trace in the proofs is the value of a generator in the official trace. -/
theorem heckeParam_eq :
    heckeParam v s = s * (v : K)⁻¹ / Published2.HomflyClosure.circleValue v s := by
  have h : 1 - (v : K) ^ 2 = v * ((v : K)⁻¹ - v) := by
    rw [mul_sub, mul_inv_cancel₀ v.ne_zero, sq]
  rw [heckeParam, Published2.HomflyClosure.circleValue, div_div_eq_mul_div, h, div_mul_eq_div_div]
  ring

/-- **The value of the closure of an element of the skein algebra of braids** is the official one,
for all units `x`, `v`, `s` and every number of strands. -/
theorem skeinTrace_eq (n : ℕ) : skeinTrace x v s n = closureValue x v s n := by
  have h : ocneanuTrace ((s : K) ^ 2 - 1) ((s : K) ^ 2) (heckeParam v s) =
      Induced.family (heckeParam v s) :=
    (Classical.choose_spec (exists_isOcneanuTrace _ _ _)).eq
      ⟨Induced.family_one _, Induced.family_incl _, Induced.family_comm _, Induced.family_mid _⟩
  rw [skeinTrace, closureValue, ← heckeParam_eq, h, skeinToHecke_eq]
  rfl

end Published2.Links.Homfly
