import Canon.Lemmas.FusionFieldTheory.Pivotal.TwistedRegular
import Canon.Published2.GradedVect.PushforwardBimodule

/-!
# Change of group for graded vector spaces

A homomorphism of finite groups `f : H →* K` gives a monoidal functor `Vec_H ⥤ Vec_K` and a bimodule
category over `Vec_H` and `Vec_K`. The proofs about fusion categories and the official notions have
the same functor, with the same monoidal structure, and the same bimodule category.

## Main statements

* `Published2.Links.GradedVect.changeOfGroup_eq_pushforward`: the functors.
* `Published2.Links.GradedVect.homGraph_eq_pushforwardBimodule`: the bimodule categories.
-/

open FusionFieldTheory

namespace Published2.Links.GradedVect

variable {k : Type} [Field k] {H K : Type} [Group H] [Finite H] [Group K] [Finite K] (f : H →* K)

/-- The functors from `Vec_H` to `Vec_K` agree. -/
theorem changeOfGroup_eq_pushforward :
    changeOfGroup (k := k) f = Published2.GradedVect.pushforward k f :=
  rfl

/-- The monoidal structures of the functor from `Vec_H` to `Vec_K` agree. -/
theorem changeOfGroup_monoidal_eq :
    changeOfGroup_monoidal (k := k) f = Published2.GradedVect.monoidal k f :=
  rfl

/-- The bimodule categories over `Vec_H` and `Vec_K` agree. -/
theorem homGraph_eq_pushforwardBimodule :
    homGraph (k := k) f = Published2.GradedVect.pushforwardBimodule k f :=
  rfl

end Published2.Links.GradedVect
