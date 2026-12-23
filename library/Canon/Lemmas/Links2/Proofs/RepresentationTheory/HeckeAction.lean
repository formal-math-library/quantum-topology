import Canon.Published2.HeckeAction
import Canon.RepresentationTheory.Smooth.Coefficient

/-!
# The action of the Hecke algebra

The convolution of a function on a group with an invariant vector is also defined for every function
and every vector, by values at representatives of the cosets.  For the functions in the Hecke
algebra and the invariant vectors it is the official action.

## Main result

* `Published2.Links.HeckeAction.heckeAct_eq`
-/

namespace Published2.Links.HeckeAction

variable {k G V : Type*} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V]

/-- **The action of the Hecke algebra** on the invariant vectors. -/
theorem heckeAct_eq (ρ : Representation k G V) (K : OpenSubgroup G)
    (f : (K : Subgroup G).sphericalHeckeAlgebra k)
    (v : Representation.invariants (ρ.comp (K : Subgroup G).subtype)) :
    ρ.heckeAct K f.1 v.1 = Published2.HeckeAction.action ρ K f v := by
  refine finsum_congr fun y => ?_
  induction y using QuotientGroup.induction_on with
  | H h =>
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (K : Subgroup G) h
    have hv : ρ a.1 v.1 = v.1 := v.2 a
    rw [ha, f.2.2.2 _ a.2, map_mul, Module.End.mul_apply, hv]
    rfl

end Published2.Links.HeckeAction
