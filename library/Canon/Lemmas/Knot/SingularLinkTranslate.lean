/-
Translates of singular links in a normed space.
-/
import Canon.Lemmas.Knot.SingularLinkMap

/-!
# Translates of singular links

The translate of a singular link in a real normed space by a vector is a singular link with the
same preimages of the double points.

## Main definitions

* `Knot.MarkedSingularLink.translate K v`: the singular link `t ↦ K t + v`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace MarkedSingularLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n k : ℕ}

/-- The translate of a singular link in a real normed space by the vector `v`: each component is
moved by `v`, and the preimages of the double points are kept. -/
noncomputable def translate (K : MarkedSingularLink 𝓘(ℝ, F) F n k) (v : F) : MarkedSingularLink
    𝓘(ℝ, F) F n k :=
  K.map (fun x => x + v) (contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const))
    (add_left_injective v) fun x => by
      rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
      exact Function.injective_id

/-- The translate by `v` of a singular link `K` takes the value `K i t + v` at the parameter `t` of
the component `i`. -/
@[simp] theorem translate_apply (K : MarkedSingularLink 𝓘(ℝ, F) F n k) (v : F) (i : Fin n) (t : ℝ) :
    K.translate v i t = K i t + v := rfl

/-- A singular link and its translates have the same preimages of the double points. -/
@[simp] theorem translate_branch (K : MarkedSingularLink 𝓘(ℝ, F) F n k) (v : F) :
    (K.translate v).branch = K.branch := rfl

end MarkedSingularLink

end Knot
