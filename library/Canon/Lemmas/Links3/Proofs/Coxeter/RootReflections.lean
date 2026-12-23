import Canon.Lemmas.GarsideBaxter.Artin.Root
import Canon.Published3.Coxeter.BilinearForm

/-!
# The bilinear form of a Coxeter group and the reflections of its roots, twice

The proofs on Artin groups use the form of the geometric Cartan matrix, which takes the value `2` on
each simple root with itself. It is twice the official form. The reflections of the roots are the
same group elements.

## Main results

* `Published3.Links.RootReflections.cartanForm_eq`
* `Published3.Links.RootReflections.reflectionOf_eq`
-/

namespace Published3.Links.RootReflections

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

/-- **The forms agree up to the factor two.** The form of the proofs is twice the official form. -/
theorem cartanForm_eq : GarsideBaxter.cartanForm M = (2 : ℝ) • Coxeter.bilinearForm M := by
  rw [GarsideBaxter.cartanForm, Coxeter.bilinearForm, map_smul, smul_smul]
  norm_num

/-- **The reflections agree.** The group element of a vector in the sense of the proofs is the
official reflection of this vector. -/
theorem reflectionOf_eq (f : B → ℝ) :
    GarsideBaxter.reflectionOf M f = Coxeter.reflection M f := by
  obtain rfl : ‹DecidableEq B› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rfl

end Published3.Links.RootReflections
