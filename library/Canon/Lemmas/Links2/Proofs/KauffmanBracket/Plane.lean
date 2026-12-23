import Canon.Lemmas.Skein.ComplexPlaneBracket
import Canon.Published2.PlaneBracket

/-!
# The Kauffman bracket on the skein algebra of the complex plane

The proofs define the Kauffman bracket of a skein of the complex plane from diagrams; officially it
is the coordinate in the basis formed by the empty link.  The two agree, also as homomorphisms of
algebras and as representations of dimension one.

## Main results

* `Published2.Links.PlaneBracket.bracket_eq`
* `Published2.Links.PlaneBracket.bracketHom_toLinearMap`
* `Published2.Links.PlaneBracket.bracketRep_apply`
-/

open Skein Skein.ComplexPlane
open scoped Manifold

namespace Published2.Links.PlaneBracket

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The Kauffman bracket of `ℝ³` defined by diagrams is the coordinate in the basis formed by the
class of the empty link. -/
theorem skeinModule_bracket_eq : SkeinModule.bracket A = KauffmanBracket.spaceBracket A :=
  LinearMap.ext fun x => ((LinearEquiv.symm_apply_eq _).2 (eq_bracket_smul_mk_empty A x)).symm

/-- **The Kauffman bracket of the complex plane** is the official one of a planar surface, for the
embedding of the complex plane given by the real and the imaginary part. -/
theorem bracket_eq (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    bracket A o = Published2.PlaneBracket.bracket o A toPlane := by
  rw [bracket, skeinModule_bracket_eq]
  rfl

variable {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}

/-- The same for the homomorphism of algebras. -/
theorem bracketHom_toLinearMap
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace) :
    (bracketHom A ho).toLinearMap = Published2.PlaneBracket.bracket o A toPlane :=
  bracket_eq A o

/-- **The representation of dimension one** of the skein algebra of the complex plane: a skein acts
by multiplication with its official bracket. -/
theorem bracketRep_apply {A : ℂˣ}
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace)
    (x : SkeinAlgebra o ℂ A) (z : ℂ) :
    bracketRep A ho x z = Published2.PlaneBracket.bracket o A toPlane x * z :=
  congrArg (· * z) (LinearMap.congr_fun (bracket_eq A o) x)

end Published2.Links.PlaneBracket
