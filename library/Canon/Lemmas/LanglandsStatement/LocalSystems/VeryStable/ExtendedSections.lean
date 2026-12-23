/-
Sections of the bundles of a torsor over an extension of the ground field.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Rows

/-!
# Sections over extensions of the ground field

The sections of a bundle with values in the differentials on a curve over a field are, over every
algebra, the combinations of a basis.

## Main results

* `LinearMap.exists_basis_ker`: the same for the kernel of a linear map.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_basis_scaledCech`
-/

noncomputable section

open Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)

universe u v

/-- **A basis of a kernel** stays a basis over every algebra. -/
theorem LinearMap.exists_basis_ker {k M N P : Type*} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P] (f : M →ₗ[k] N) (ψ : P →ₗ[k] N)
    [Module.Finite k (ker (f.coprod ψ))] : ∃ (m : ℕ) (b : Fin m → M), (∀ j, f (b j) = 0) ∧
      ∀ {R M' N' : Type v} [CommRing R] [Algebra k R] [AddCommGroup M'] [Module R M']
        [AddCommGroup N'] [Module R N'] {f' : M' →ₗ[R] N'} (e : R ⊗[k] M ≃ₗ[R] M')
        (e' : R ⊗[k] N ≃ₗ[R] N') (_ : ∀ r y, f' (e (r ⊗ₜ y)) = e' (r ⊗ₜ f y)) {x},
        f' x = 0 → ∃! r : Fin m → R, ∑ j, e (r j ⊗ₜ b j) = x := by
  have : Module.Finite k (ker f) := .of_injective
    (((inl k M P) ∘ₗ (ker f).subtype).codRestrict (ker (f.coprod ψ)) fun x ↦ by simp)
    fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h)
  let b := finBasis k (ker f)
  refine ⟨_, fun j ↦ b j, fun j ↦ (b j).2, fun {R M' N'} _ _ _ _ _ _ f' e e' he x hx ↦ ?_⟩
  have h1 (z : R ⊗[k] M) : f' (e z) = e' (f.lTensor R z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul r y => exact he r y
  obtain ⟨y, hy⟩ := (Module.Flat.lTensor_exact R (exact_subtype_ker_map f) (e.symm x)).1
    (e'.map_eq_zero_iff.1 ((h1 _).symm.trans (by rw [e.apply_symm_apply, hx])))
  have h2 (r : Fin _ → R) : ∑ j, e (r j ⊗ₜ[k] (b j : M)) =
      e ((ker f).subtype.lTensor R ((b.baseChange R).equivFun.symm r)) := by
    rw [Basis.equivFun_symm_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg e ?_
    rw [Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one]
    rfl
  refine ⟨(b.baseChange R).equivFun y, ?_, fun r hr ↦ ?_⟩
  · beta_reduce
    rw [h2, LinearEquiv.symm_apply_apply, hy, e.apply_symm_apply]
  · beta_reduce at hr
    rw [h2, ← e.eq_symm_apply, ← hy] at hr
    exact ((b.baseChange R).equivFun.symm_apply_eq.1
      (Module.Flat.lTensor_preserves_injective_linearMap (M := R) _ (ker f).injective_subtype hr))

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H}

/-- **A basis of the sections** stays a basis over every algebra. -/
theorem exists_basis_scaledCech (T₀ : TwoChartTorsor H C k) (hc : FDComod.IsComatrix (k := k) c)
    (g : C.Aˣ) : ∃ (m : ℕ) (v : Fin m → T₀.P₀.rows c × T₀.P₁.rows c),
      (∀ j, T₀.scaledCech c g (v j) = 0) ∧ ∀ {R : Type u} [CommRing R] [Algebra k R]
        {T : TwoChartTorsor H C R} (h : Hom (Algebra.ofId k R) T₀ T) {x},
        T.scaledCech c g x = 0 →
          ∃! r : Fin m → R, ∑ j, T.baseSMul c (r j) (h.mapPair (v j)) = x := by
  obtain ⟨a, ψ, -, hfin, -⟩ := T₀.exists_scaledCech_model g hc
  obtain ⟨m, v, hv, H⟩ := (T₀.scaledCech c g).exists_basis_ker ψ
  refine ⟨m, v, hv, fun {R} _ _ T h x hx ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := AffineTorsor.Hom.exists_rowsEquiv (R := k) (R' := R) h.hom₀ hc
  obtain ⟨e₁, he₁⟩ := AffineTorsor.Hom.exists_rowsEquiv (R := k) (R' := R) h.hom₁ hc
  obtain ⟨e', he'⟩ := AffineTorsor.Hom.exists_rowsEquiv (R := k) (R' := R) h.homOverlap hc
  let e := TensorProduct.prodRight k R R (T₀.P₀.rows c) (T₀.P₁.rows c) ≪≫ₗ e₀.prodCongr e₁
  have he (r : R) (x) : e (r ⊗ₜ x) = T.baseSMul c r (h.mapPair x) :=
    Prod.ext (he₀ r x.1) (he₁ r x.2)
  have h1 := H (f' := T.scaledCech c g) e e' (fun r y ↦ (congrArg _ (he r y)).trans
    ((map_smul (T.scaledCech c g) r (h.mapPair y)).trans
      ((congrArg (r • ·) (h.scaledCech_mapPair y)).trans (he' r _).symm))) hx
  simpa only [he] using h1

end ClassicalLanglands.BunG.TwoChartTorsor
