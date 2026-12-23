import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingContext

/-!
# The delooping of super vector spaces

The delooping of `sVect`, with `sVect` acting through the unit, is a Morita context on one object:
the linear Gray monoid of free modules over `sVect` as a braided fusion category with Müger
centre `sVect`.

## Main definitions

* `HigherFusion.Delooping.superContext k`: the delooping as a Morita context on one object.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter TensorCat

namespace HigherFusion.Delooping

variable (k : Type 1) [Field k]

/-- The delooping of `sVect` is a Morita context on one object. -/
noncomputable def superContext : WittContext.{1, 1} k 0 :=
  wittContext (j := superWord k) (by
    ext z
    exact ⟨fun _ => mugerCenter_superWord k z,
      fun _ => Functor.EssSurj.mem_essImage (F := superWord k) z⟩)
    fun _ => mugerCenter_superWord k _

end HigherFusion.Delooping
