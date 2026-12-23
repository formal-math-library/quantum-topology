/-
The dimension of a module over a ring with a trace, computed from a finite dual basis.
-/
import Canon.Lemmas.Links.Subfactor.DualBasis
import Canon.Published.Subfactor.ModuleDimension

/-!
# The dimension of a module from a dual basis

* `Published.Subfactor.moduleDimension_eq_sum`: every finite dual basis of a finitely generated
  projective module computes its dimension.
-/

namespace Published.Subfactor

/-- Every finite dual basis computes the dimension: if `v = ∑ i, φ i v • y i` for every `v` in `V`,
then the dimension of `V` is `∑ i, τ (φ i (y i))`. -/
theorem moduleDimension_eq_sum {N A V ι : Type*} [Ring N] [AddCommGroup A] (τ : N →+ A)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) [AddCommGroup V] [Module N V] [Module.Finite N V]
    [Module.Projective N V] [Fintype ι] (y : ι → V) (φ : ι → V →ₗ[N] N)
    (h : ∀ v, ∑ i, φ i v • y i = v) : moduleDimension τ hτ V = ∑ i, τ (φ i (y i)) :=
  sum_diagonal_eq_sum τ hτ h _ _
    (Module.Finite.exists_comp_eq_id_of_projective N V).choose_spec.choose_spec.choose_spec.2.2

end Published.Subfactor
