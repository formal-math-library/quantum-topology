/-
Tensors of linear functionals as functionals on a tensor product, over a field.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Tensors of functionals over a field

For vector spaces `V` and `V'` over a field `K`, a tensor `∑ fᵢ ⊗ gᵢ` of linear functionals acts
on `V ⊗ V'` by `x ⊗ y ↦ ∑ fᵢ x * gᵢ y` (`TensorProduct.dualDistrib`).

* `TensorProduct.dualDistrib_map_subtype_injective`: a tensor of functionals taken from two
  subspaces of the duals is determined by this action.
* `TensorProduct.dualDistrib_map_injective`: the same for two injective linear maps into the
  duals.
* `TensorProduct.exists_dualDistrib_eq`: a bilinear form that vanishes on `U × V'` and on
  `V × U'`, where `U` has finite codimension, is the action of a tensor of functionals that
  vanish on `U` and of functionals that vanish on `U'`.

The maps `LinearMap.codRestrictOrZero` and `LinearMap.factorOrZero` restrict the values of a linear
map to a submodule, and factor a linear map through an injective one, without a proof obligation.
-/

open scoped TensorProduct

namespace TensorProduct

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- Over a field, a tensor of functionals from a subspace `W` of the dual of `V` and functionals
from a subspace `W'` of the dual of `V'` is determined by the functional on `V ⊗ V'` that it
gives. -/
theorem dualDistrib_map_subtype_injective (W : Submodule K (Module.Dual K V))
    (W' : Submodule K (Module.Dual K V')) :
    Function.Injective (dualDistrib K V V' ∘ₗ TensorProduct.map W.subtype W'.subtype) := by
  classical
  intro t t' ht
  let b := Module.Basis.ofVectorSpace K W
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b t
  obtain ⟨c', rfl⟩ := TensorProduct.eq_repr_basis_left b t'
  have hsum : ∀ (d : Module.Basis.ofVectorSpaceIndex K W →₀ W')
      (s : Finset (Module.Basis.ofVectorSpaceIndex K W)) (_ : d.support ⊆ s) (x : V) (y : V'),
      (dualDistrib K V V' ∘ₗ TensorProduct.map W.subtype W'.subtype)
        (d.sum fun i n => b i ⊗ₜ[K] n) (x ⊗ₜ[K] y)
        = ∑ j ∈ s, (b j : Module.Dual K V) x * (d j : Module.Dual K V') y := by
    intro d s hs x y
    rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
    have h0 : ∀ j, (dualDistrib K V V' ∘ₗ TensorProduct.map W.subtype W'.subtype)
        (b j ⊗ₜ[K] d j) (x ⊗ₜ[K] y)
          = (b j : Module.Dual K V) x * (d j : Module.Dual K V') y := fun j => by
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, dualDistrib_apply,
        Submodule.subtype_apply, Submodule.subtype_apply]
    simp only [h0]
    refine Finset.sum_subset hs fun j _ hj => ?_
    rw [Finsupp.notMem_support_iff.mp hj, Submodule.coe_zero, LinearMap.zero_apply, mul_zero]
  have key : ∀ i, c i = c' i := by
    intro i
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    have h1 : ∑ j ∈ c.support ∪ c'.support,
        ((c j : Module.Dual K V') y - (c' j : Module.Dual K V') y) • b j = 0 := by
      refine Subtype.ext (LinearMap.ext fun x => ?_)
      have h2 := LinearMap.congr_fun ht (x ⊗ₜ[K] y)
      rw [hsum c _ Finset.subset_union_left, hsum c' _ Finset.subset_union_right] at h2
      rw [Submodule.coe_sum, LinearMap.sum_apply, Submodule.coe_zero, LinearMap.zero_apply]
      simp only [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul, sub_mul]
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans
        (h2.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _))
    by_cases hi : i ∈ c.support ∪ c'.support
    · exact sub_eq_zero.mp (linearIndependent_iff'.mp b.linearIndependent _ _ h1 i hi)
    · rw [Finset.notMem_union] at hi
      rw [Finsupp.notMem_support_iff.mp hi.1, Finsupp.notMem_support_iff.mp hi.2]
  rw [Finsupp.ext key]

/-- Over a field, the tensor product of two injective linear maps into the duals of `V` and of
`V'`, followed by the action of the tensors of functionals on `V ⊗ V'`, is injective. -/
theorem dualDistrib_map_injective {P P' : Type*} [AddCommMonoid P] [Module K P]
    [AddCommMonoid P'] [Module K P'] {f : P →ₗ[K] Module.Dual K V}
    {g : P' →ₗ[K] Module.Dual K V'} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (dualDistrib K V V' ∘ₗ TensorProduct.map f g) := by
  have h : TensorProduct.map f g
      = TensorProduct.map (LinearMap.range f).subtype (LinearMap.range g).subtype ∘ₗ
        (TensorProduct.congr (LinearEquiv.ofInjective f hf)
          (LinearEquiv.ofInjective g hg)).toLinearMap :=
    TensorProduct.ext' fun x y => rfl
  rw [h, ← LinearMap.comp_assoc, LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact (dualDistrib_map_subtype_injective _ _).comp (LinearEquiv.injective _)

/-- Over a field, a bilinear form `B` on `V × V'` that vanishes when its first argument is in a
subspace `U` of finite codimension or its second argument is in a subspace `U'` is given by a
tensor of functionals that vanish on `U` and functionals that vanish on `U'`. -/
theorem exists_dualDistrib_eq (U : Submodule K V) (U' : Submodule K V')
    [Module.Finite K (V ⧸ U)] (B : V →ₗ[K] V' →ₗ[K] K) (hB : ∀ x ∈ U, B x = 0)
    (hB' : ∀ x, ∀ y ∈ U', B x y = 0) :
    ∃ t : U.dualAnnihilator ⊗[K] U'.dualAnnihilator, ∀ x y,
      dualDistrib K V V'
        (TensorProduct.map U.dualAnnihilator.subtype U'.dualAnnihilator.subtype t) (x ⊗ₜ[K] y)
          = B x y := by
  classical
  let b := Module.finBasis K (V ⧸ U)
  choose e he using fun i => U.mkQ_surjective (b i)
  let g : Fin (Module.finrank K (V ⧸ U)) → U.dualAnnihilator := fun i =>
    ⟨b.coord i ∘ₗ U.mkQ, (Submodule.mem_dualAnnihilator _).mpr fun x hx => by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hx,
        map_zero]⟩
  let h : Fin (Module.finrank K (V ⧸ U)) → U'.dualAnnihilator := fun i =>
    ⟨B (e i), (Submodule.mem_dualAnnihilator _).mpr fun y hy => hB' _ y hy⟩
  refine ⟨∑ i, g i ⊗ₜ[K] h i, fun x y => ?_⟩
  have hx : x - ∑ i, b.coord i (U.mkQ x) • e i ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, ← Submodule.mkQ_apply,
      ← Submodule.mkQ_apply, map_sum]
    simp only [map_smul, he]
    rw [sub_eq_zero]
    exact (b.sum_repr (U.mkQ x)).symm
  have h1 := LinearMap.congr_fun (hB _ hx) y
  rw [map_sub, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero, map_sum,
    LinearMap.sum_apply] at h1
  rw [h1, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.map_tmul, dualDistrib_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rfl

end TensorProduct

namespace LinearMap

variable {R M N P : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]

open Classical in
/-- The linear map into the submodule `p` given by a linear map `F` all of whose values lie in
`p`. When some value of `F` is not in `p`, this is the zero map. -/
noncomputable def codRestrictOrZero (p : Submodule R N) (F : M →ₗ[R] N) : M →ₗ[R] p :=
  if h : ∀ x, F x ∈ p then F.codRestrict p h else 0

/-- The values of the restricted map are those of `F`, when all the values of `F` lie in the
submodule. -/
theorem coe_codRestrictOrZero_apply {p : Submodule R N} {F : M →ₗ[R] N} (h : ∀ x, F x ∈ p)
    (x : M) : (codRestrictOrZero p F x : N) = F x := by
  unfold codRestrictOrZero
  rw [dif_pos h]
  rfl

/-- The restricted map is zero when some value of `F` is not in the submodule. -/
theorem codRestrictOrZero_of_not {p : Submodule R N} {F : M →ₗ[R] N} (h : ¬ ∀ x, F x ∈ p) :
    codRestrictOrZero p F = 0 := by
  unfold codRestrictOrZero
  rw [dif_neg h]

open Classical in
/-- The linear map `G` with `ι ∘ G = F`, for an injective linear map `ι` whose range contains
the values of the linear map `F`. When `ι` is not injective or some value of `F` is not in the
range of `ι`, this is the zero map. -/
noncomputable def factorOrZero (ι : P →ₗ[R] N) (F : M →ₗ[R] N) : M →ₗ[R] P :=
  if h : Function.Injective ι ∧ ∀ x, F x ∈ LinearMap.range ι then
    (LinearEquiv.ofInjective ι h.1).symm.toLinearMap ∘ₗ F.codRestrict (LinearMap.range ι) h.2
  else 0

/-- The factored map composed with `ι` gives `F` back, when `ι` is injective and its range
contains the values of `F`. -/
theorem apply_factorOrZero {ι : P →ₗ[R] N} {F : M →ₗ[R] N} (hι : Function.Injective ι)
    (hF : ∀ x, F x ∈ LinearMap.range ι) (x : M) : ι (factorOrZero ι F x) = F x := by
  unfold factorOrZero
  rw [dif_pos ⟨hι, hF⟩, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have h := (LinearEquiv.ofInjective ι hι).apply_symm_apply (F.codRestrict (LinearMap.range ι) hF x)
  exact congrArg Subtype.val h

/-- The factored map is the only map that composed with `ι` gives `F`. -/
theorem factorOrZero_eq {ι : P →ₗ[R] N} {F : M →ₗ[R] N} (hι : Function.Injective ι)
    {G : M →ₗ[R] P} (hG : ∀ x, ι (G x) = F x) : factorOrZero ι F = G :=
  LinearMap.ext fun x => hι ((apply_factorOrZero hι (fun x => ⟨G x, hG x⟩) x).trans (hG x).symm)

/-- The factored map is zero when `ι` is not injective or some value of `F` is not in the range
of `ι`. -/
theorem factorOrZero_of_not {ι : P →ₗ[R] N} {F : M →ₗ[R] N}
    (h : ¬ (Function.Injective ι ∧ ∀ x, F x ∈ LinearMap.range ι)) : factorOrZero ι F = 0 := by
  unfold factorOrZero
  rw [dif_neg h]

end LinearMap
