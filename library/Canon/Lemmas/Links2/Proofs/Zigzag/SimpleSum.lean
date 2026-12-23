import Canon.Lemmas.Zigzag.Faithful.Anchors
import Canon.Published2.Zigzag.Semisimple

/-!
# The semisimple quotient of the zigzag algebra

The proofs take the coordinates on the idempotents as a ring homomorphism, and let the algebra act
on the sum of its simple modules through it.  These are the official quotient map, action and module
over a field.

## Main results

* `Published2.Links.Zigzag.idemRingHom_eq`
* `Published2.Links.Zigzag.simpleAction_eq`
* `Published2.Links.Zigzag.simpleSum_eq`
-/

universe u

namespace Published2.Links.Zigzag

variable (k : Type u) [Field k] (m : ℕ)

/-- The coordinates on the idempotents are the official quotient map. -/
theorem idemRingHom_eq :
    (ZigzagAlgebra.idemRingHom : ZigzagAlgebra k m →+* (Fin m → k)) =
      (Published2.Zigzag.augmentation k m).toRingHom :=
  rfl

/-- The action through the idempotents is the official one. -/
theorem simpleAction_eq :
    (ZigzagAlgebra.simpleAction : Module (ZigzagAlgebra k m) (Fin m → k)) =
      Published2.Zigzag.augmentationModule k m :=
  rfl

/-- The sum of the simple modules, in degree zero, is the official graded module. -/
theorem simpleSum_eq : ZigzagAlgebra.simpleSum k m = Published2.Zigzag.simpleSum k m :=
  rfl

end Published2.Links.Zigzag
