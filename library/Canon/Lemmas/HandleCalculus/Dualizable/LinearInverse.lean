/-
Generalised inverses of linear maps.
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Generalised inverses of linear maps

* `HandleCalculus.exists_linearMap_genInverse`: every linear map of vector spaces has one.
-/

universe u

namespace HandleCalculus

variable {k : Type u} [Field k]

/-- A linear map of vector spaces has a generalised inverse. -/
theorem exists_linearMap_genInverse {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) : ∃ g : W →ₗ[k] V, ∀ v, f (g (f v)) = f v := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  obtain ⟨h, hh⟩ := LinearMap.exists_extend g
  refine ⟨h, fun v => ?_⟩
  have h1 : h (f v) = g (f.rangeRestrict v) := LinearMap.congr_fun hh (f.rangeRestrict v)
  rw [h1]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict v))

end HandleCalculus
