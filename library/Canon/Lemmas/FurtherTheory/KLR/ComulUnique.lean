/-
The comultiplication of the Grothendieck group of the KLR algebras exists and is unique.
-/
import Canon.Lemmas.KLR.RestrictionExists

/-!
# The comultiplication given by restriction is one map

Restriction of graded projective modules over the KLR algebras `R(ν)` induces a comultiplication
on `K₀(R) = ⨁_ν K₀(R(ν))`. The property `KLRAlgebra.K0.IsComul` says what this map does to the
classes of modules. It determines the map, and a map with this property exists.

## Main results

* `KLRAlgebra.IsRestriction.unique`: at most one map `K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))` is
  induced by restriction.
* `KLRAlgebra.K0.IsComul.unique`: at most one map `K₀(R) → K₀(R) ⊗ K₀(R)` is the comultiplication.
* `KLRAlgebra.K0.existsUnique_isComul_of_symm`: exactly one map is the comultiplication, for a
  symmetric form with `i · i > 0` and a symmetric matrix with nonzero entries off the diagonal.
-/

open KTheory
open scoped TensorProduct DirectSum

universe u v

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [Field k] {c : I → I → ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsHomogeneous c Q)]

/-- There is at most one linear map on `K₀(R(ν' + ν''))` that is induced by restriction. -/
theorem IsRestriction.unique {ν' ν'' : Multiset I}
    {f g : K₀ c Q (ν' + ν'') →ₗ[LaurentPolynomial ℤ] K₀ c Q ν' ⊗[LaurentPolynomial ℤ] K₀ c Q ν''}
    (hf : IsRestriction c Q ν' ν'' f) (hg : IsRestriction c Q ν' ν'' g) : f = g := by
  refine LinearMap.ext fun x => SplitK0.induction_on (p := fun x => f x = g x) x ?_ (fun X => ?_)
    (fun x hx => ?_) fun x y hx hy => ?_
  · exact (map_zero f).trans (map_zero g).symm
  · obtain ⟨n, M, N, hM, hN, h⟩ := hf.1 X.obj X.property
    exact (hf.2 _ X.property n M N hM hN h).trans (hg.2 _ X.property n M N hM hN h).symm
  · exact (map_neg f x).trans ((congrArg Neg.neg hx).trans (map_neg g x).symm)
  · exact (map_add f x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add g x y).symm)

variable [DecidableEq I]

/-- There is at most one comultiplication on `K₀(R)` that is induced by restriction. -/
theorem K0.IsComul.unique {Δ Δ' : (⨁ ν, K₀ c Q ν) →ₗ[LaurentPolynomial ℤ]
      (⨁ ν, K₀ c Q ν) ⊗[LaurentPolynomial ℤ] (⨁ ν, K₀ c Q ν)}
    (h : K0.IsComul c Q Δ) (h' : K0.IsComul c Q Δ') : Δ = Δ' := by
  obtain ⟨res, hres, hΔ⟩ := h
  obtain ⟨res', hres', hΔ'⟩ := h'
  obtain rfl : res = res' := funext₂ fun ν' ν'' => (hres ν' ν'').unique (hres' ν' ν'')
  exact DirectSum.linearMap_ext _ fun ν => LinearMap.ext fun x => (hΔ ν x).trans (hΔ' ν x).symm

/-- Restriction induces exactly one comultiplication `[Res]` on the Grothendieck group
`K₀(R) = ⨁_ν K₀(R(ν))`, for a symmetric form with `i · i > 0` and a symmetric matrix `Q` with
nonzero entries off the diagonal (Khovanov–Lauda I, §3.1). -/
theorem K0.existsUnique_isComul_of_symm (hc : ∀ i j, c i j = c j i) (hpos : ∀ i, 0 < c i i)
    (hQ : ∀ i j, i ≠ j → Q i j ≠ 0 ∧ Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j)) :
    ∃! Δ, K0.IsComul c Q Δ :=
  let ⟨Δ, h⟩ := K0.exists_isComul_of_symm c Q hc hpos hQ
  ⟨Δ, h, fun _ h' => h'.unique h⟩

end KLRAlgebra
