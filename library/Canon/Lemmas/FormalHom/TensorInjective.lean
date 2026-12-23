import Canon.Lemmas.FormalHom.SeriesAdic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Tensoring an injective map of formal vectors with a free module

For a formal series `f` of linear maps from `V` to `W` whose map `V[[ℏ]] → W[[ℏ]]` of formal
vectors is injective, and a free module `Z`, the maps `(V ⊗ Z)[[ℏ]] → (W ⊗ Z)[[ℏ]]` and
`(Z ⊗ V)[[ℏ]] → (Z ⊗ W)[[ℏ]]` of the series `f ⊗ id` and `id ⊗ f` are injective: a formal vector
of `V ⊗ Z` is given by its coordinates in a basis of `Z`, which are formal vectors of `V`, and
the map of `f ⊗ id` acts on each coordinate by the map of `f`.

The maps of `f ⊗ id` and `id ⊗ f` send a tensor `v ⊗ z` of formal vectors to `f v ⊗ z` and
`z ⊗ v` to `z ⊗ f v`.

## Main results

* `FormalHom.Series.ofHom_rTensor_tmul`, `FormalHom.Series.ofHom_lTensor_tmul`.
* `FormalHom.Series.ofHom_rTensor_injective`, `FormalHom.Series.ofHom_lTensor_injective`.
-/

open scoped TensorProduct

namespace FormalHom

variable {k : Type*} [CommRing k] {V W Z : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z] {ι : Type*}

/-- The coordinate of index `i` of a tensor of `V ⊗ Z` in a basis `b` of `Z`: the linear map to
`V` that sends `v ⊗ z` to the coordinate of index `i` of `z` times `v`. -/
noncomputable def tensorCoord (V : Type*) [AddCommGroup V] [Module k V] (b : Module.Basis ι k Z)
    (i : ι) : V ⊗[k] Z →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ LinearMap.lTensor V (b.coord i)

/-- The coordinate `tensorCoord V b i` of `v ⊗ z` is the coordinate of index `i` of `z` in the basis
`b`, times `v`. -/
theorem tensorCoord_tmul (b : Module.Basis ι k Z) (i : ι) (v : V) (z : Z) :
    tensorCoord V b i (v ⊗ₜ[k] z) = b.repr z i • v := by
  simp [tensorCoord]

/-- A tensor of `V ⊗ Z` all of whose coordinates in a basis of `Z` vanish is zero. -/
theorem eq_zero_of_tensorCoord_eq_zero (b : Module.Basis ι k Z) {t : V ⊗[k] Z}
    (h : ∀ i, tensorCoord V b i t = 0) : t = 0 := by
  classical
  set e : V ⊗[k] Z ≃ₗ[k] ι →₀ V :=
    (LinearEquiv.lTensor V b.repr).trans (TensorProduct.finsuppScalarRight k k V ι) with he
  have key : ∀ (s : V ⊗[k] Z) (i : ι), e s i = tensorCoord V b i s := by
    intro s i
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul v z =>
      rw [tensorCoord_tmul, he, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
        TensorProduct.finsuppScalarRight_apply_tmul_apply]
    | add s s' hs hs' => rw [map_add, Finsupp.add_apply, hs, hs', map_add]
  refine e.injective ?_
  rw [map_zero]
  exact Finsupp.ext fun i => (key t i).trans (h i)

/-- The coordinates are natural: the coordinate of `(f ⊗ id) t` is `f` of the coordinate of
`t`. -/
theorem tensorCoord_comp_rTensor (b : Module.Basis ι k Z) (i : ι) (f : V →ₗ[k] W) :
    tensorCoord W b i ∘ₗ f.rTensor Z = f ∘ₗ tensorCoord V b i := by
  refine TensorProduct.ext' fun v z => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, tensorCoord_tmul,
    tensorCoord_tmul, map_smul]

namespace Series

/-- The map of formal vectors of `f ⊗ id` sends the tensor `v ⊗ z` of two formal vectors to
`f v ⊗ z`. -/
theorem ofHom_rTensor_tmul (f : ℕ → (V →ₗ[k] W)) (v : Series V) (z : Series Z) :
    ofHom (rTensor Z f) (tmul k v z) = tmul k (ofHom f v) z := by
  rw [tmul_eq_ofHom_mk_flip, tmul_eq_ofHom_mk_flip, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← ofHom_comp, ← ofHom_comp]
  congr 2
  funext n
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => LinearMap.ext fun x => ?_
  simp [rTensor]

/-- The map of formal vectors of `id ⊗ f` sends the tensor `z ⊗ v` of two formal vectors to
`z ⊗ f v`. -/
theorem ofHom_lTensor_tmul (f : ℕ → (V →ₗ[k] W)) (z : Series Z) (v : Series V) :
    ofHom (lTensor Z f) (tmul k z v) = tmul k z (ofHom f v) := by
  rw [tmul_eq_ofHom_mk, tmul_eq_ofHom_mk, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← ofHom_comp, ← ofHom_comp]
  congr 2
  funext n
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => LinearMap.ext fun x => ?_
  simp [lTensor]

/-- Tensoring on the right with a free module keeps the map of formal vectors injective: if
the map `V[[ℏ]] → W[[ℏ]]` of a series `f` of linear maps is injective and `Z` is free, the map
`(V ⊗ Z)[[ℏ]] → (W ⊗ Z)[[ℏ]]` of the series `f ⊗ id` is injective. -/
theorem ofHom_rTensor_injective (Z : Type*) [AddCommGroup Z] [Module k Z] [Module.Free k Z]
    {f : ℕ → (V →ₗ[k] W)} (hf : Function.Injective (ofHom f)) :
    Function.Injective (ofHom (rTensor Z f)) := by
  let b := Module.Free.chooseBasis k Z
  refine (injective_iff_map_eq_zero (ofHom (rTensor Z f))).2 fun x hx => ?_
  have hc : ∀ i, ofHom (const (tensorCoord V b i)) x = 0 := by
    intro i
    apply hf
    have h1 : comp (const (tensorCoord W b i)) (rTensor Z f) =
        comp f (const (tensorCoord V b i)) :=
      const_comp_eq_comp_const fun n => tensorCoord_comp_rTensor b i (f n)
    have h2 := congrArg (fun F : ℕ → (V ⊗[k] Z →ₗ[k] W) => ofHom F x) h1
    simp only [ofHom_comp, LinearMap.comp_apply] at h2
    rw [← h2, hx, map_zero, map_zero]
  refine Series.ext (funext fun n => ?_)
  refine eq_zero_of_tensorCoord_eq_zero b fun i => ?_
  have h3 := congrArg (fun y : Series V => y.coeff n) (hc i)
  refine Eq.trans ?_ h3
  change _ = applySeries (const (tensorCoord V b i)) x.coeff n
  rw [applySeries_const]

/-- The map of formal vectors of the constant series of a linear equivalence is injective. -/
theorem ofHom_const_injective (e : V ≃ₗ[k] W) :
    Function.Injective (ofHom (const e.toLinearMap)) := by
  have h : ofHom (const e.symm.toLinearMap) ∘ₗ ofHom (const e.toLinearMap) = LinearMap.id := by
    rw [← ofHom_comp, const_comp_const, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, ofHom_const_id]
  exact Function.LeftInverse.injective (g := ofHom (const e.symm.toLinearMap))
    fun x => LinearMap.congr_fun h x

/-- Tensoring on the left with a free module keeps the map of formal vectors injective. -/
theorem ofHom_lTensor_injective (Z : Type*) [AddCommGroup Z] [Module k Z] [Module.Free k Z]
    {f : ℕ → (V →ₗ[k] W)} (hf : Function.Injective (ofHom f)) :
    Function.Injective (ofHom (lTensor Z f)) := by
  have h1 : lTensor Z f = comp (comp (const (TensorProduct.comm k W Z).toLinearMap)
      (rTensor Z f)) (const (TensorProduct.comm k V Z).symm.toLinearMap) := by
    rw [comm_rTensor, comp_assoc, const_comp_const, LinearEquiv.comp_coe,
      LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, comp_const_id]
  rw [h1, ofHom_comp, ofHom_comp]
  exact ((ofHom_const_injective (TensorProduct.comm k W Z)).comp
    (ofHom_rTensor_injective Z hf)).comp (ofHom_const_injective (TensorProduct.comm k V Z).symm)

end Series

end FormalHom
