import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coordinates of a subspace chosen among the coordinates of the whole space

Let `W` be a vector space with a finite basis `β` and `ι : V → W` an injective linear map.  The
coordinate functionals of `β`, restricted to `V`, span the dual of `V`; a basis of the dual chosen
among them is dual to a basis `b` of `V`.  So the coordinates of `v` in the basis `b` are some
of the coordinates of `ι v` in the basis `β`, always at the same places.

* `Module.Basis.exists_basis_repr_eq_repr_comp`: the basis `b` and the places `σ`.
-/

namespace Module.Basis

/-- **Coordinates of a subspace among the coordinates of the whole space.** For a basis `β` of
`W` indexed by `Fin m` and an injective linear map `ι : V → W` there are a basis `b` of `V` and
places `σ j` such that the `j`-th coordinate of every `v` in the basis `b` is the coordinate of
`ι v` at the place `σ j` in the basis `β`. -/
theorem exists_basis_repr_eq_repr_comp {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {m : ℕ} (β : Basis (Fin m) K W) (ι : V →ₗ[K] W)
    (hι : Function.Injective ι) :
    ∃ (n : ℕ) (b : Basis (Fin n) K V) (σ : Fin n → Fin m),
      ∀ v j, b.repr v j = β.repr (ι v) (σ j) := by
  classical
  have : FiniteDimensional K W := Module.Finite.of_basis β
  have : FiniteDimensional K V := FiniteDimensional.of_injective ι hι
  -- the coordinate functionals of `β`, restricted to `V`, span the dual of `V`
  let f : Fin m → Dual K V := fun i => (β.coord i).comp ι
  have hspan : Submodule.span K (Set.range f) = ⊤ := by
    have h₁ : Submodule.span K (Set.range β.dualBasis) = ⊤ := β.dualBasis.span_eq
    have h₂ : Function.Surjective ι.dualMap := LinearMap.dualMap_surjective_of_injective hι
    have h₃ : Set.range f = ι.dualMap '' Set.range β.dualBasis := by
      rw [← Set.range_comp]
      congr 1
      funext i
      simp [f, LinearMap.dualMap_apply', Basis.coe_dualBasis]
    rw [h₃, Submodule.span_image, h₁, Submodule.map_top, LinearMap.range_eq_top.2 h₂]
  -- a basis of the dual among them
  obtain ⟨s, hs, hsspan, hli⟩ := exists_linearIndependent K (Set.range f)
  have : Fintype s := ((Set.finite_range f).subset hs).fintype
  let e₀ : Basis s K (Dual K V) := Basis.mk hli (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hsspan, hspan])
  let e : Basis (Fin (Fintype.card s)) K (Dual K V) := e₀.reindex (Fintype.equivFin s)
  have hσ : ∀ j : Fin (Fintype.card s), ∃ i : Fin m, f i = e j := fun j => by
    have h : e j = (((Fintype.equivFin s).symm j : s) : Dual K V) := by
      simp [e, e₀]
    rw [h]
    exact hs ((Fintype.equivFin s).symm j).2
  choose σ hσ using hσ
  -- the basis of `V` to which it is dual
  let b : Basis (Fin (Fintype.card s)) K V := e.dualBasis.map (Module.evalEquiv K V).symm
  refine ⟨Fintype.card s, b, σ, fun v j => ?_⟩
  have hb : ∀ j k, e j (b k) = if j = k then 1 else 0 := fun j k => by
    have h : Module.evalEquiv K V (b k) = e.dualBasis k := by
      simp [b]
    have h' := congrArg (fun φ => φ (e j)) h
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply] at h'
    rw [h', Basis.dualBasis_apply_self]
  have hv : e j v = b.repr v j := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    simp only [map_smul, hb, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [← hv, ← hσ j]
  rfl

end Module.Basis
