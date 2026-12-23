/-
The counit laws of a topological bialgebra structure on `U(g)[[h]]`, on series over tensor powers.
-/
import Canon.Hadic.Bialgebra
import Canon.Hadic.Module
import Canon.Hadic.TensorSquare
import Canon.Lie.EnvelopingTensorPower
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Hadic.FormalSeries
import Canon.Lemmas.Lie.TensorPower

/-!
# The counit laws on series over the tensor square of `U(g)`

Let `Δ'` be a coproduct on the algebra `U(g)[[h]]` of formal series over the universal enveloping
algebra, with values in the completed tensor square, and let the counit `ε'` be the classical
counit of `U(g)` applied to every coefficient.  The completed tensor square is mapped to the
series over the tensor square `U(g) ⊗ U(g)` by `Hadic.FormalSeries.tensorSquare`.  This file
reads the two counit laws of a bialgebra structure `(Δ', ε')` there: applying the classical
counit in either tensor factor, coefficient by coefficient, to the coproduct of an element `x` of
`g` gives back the constant series `x`.

## Main results

* `UniversalEnvelopingAlgebra.map_counitAt_zero_tensorSquare`,
  `UniversalEnvelopingAlgebra.map_counitAt_one_tensorSquare`: the counit applied in one factor of
  the series of an element of the completed tensor square, through the completed tensor product
  of `ε'` and the identity.
* `UniversalEnvelopingAlgebra.map_counitAt_tensorSquare_comul`: the counit laws on `g`.
-/

open PowerSeries

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-- The counit of the tensor square applied in the factor `i` to an element `a` placed in the
factor `j`: it is the scalar `ε(a)` when `i = j`, and `a` in the only factor otherwise. -/
theorem counitAt_comp_singleAlgHom (i j : Fin 2) :
    (counitAt k g i).comp (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) j) =
      if i = j then (Algebra.ofId k (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g)).comp
          (counit k g)
        else PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0 := by
  refine hom_ext (R := k) (L := g) ?_
  ext x
  have h := tensorPowerMap_apply_legι k g (fun a : Fin 1 => some (i.succAbove a)) j x
  have hc : counit k g (ι k x) = 0 := by
    rw [counit, lift_ι_apply]
    rfl
  have key : ∀ i j : Fin 2, (Finset.univ.filter fun a : Fin 1 => some (i.succAbove a) = some j) =
      if i = j then ∅ else {0} := by decide
  rw [key] at h
  show counitAt k g i (legι k g 2 j x) = _
  rw [show counitAt k g i (legι k g 2 j x) = _ from h]
  split_ifs with hij
  · rw [Finset.sum_empty]
    show 0 = algebraMap k _ (counit k g (ι k x))
    rw [hc, map_zero]
  · rw [Finset.sum_singleton]
    rfl

open Hadic

section Series

variable {S T V : Type*} [Ring S] [Algebra k S] [Ring T] [Algebra k T] [Ring V] [Algebra k V]

/-- Applying two algebra maps to the coefficients of a series, one after the other, is applying
their composite. -/
private theorem formalSeries_map_map (f : T →ₐ[k] V) (e : S →ₐ[k] T) (a : FormalSeries S) :
    FormalSeries.map f (FormalSeries.map e a) = FormalSeries.map (f.comp e) a := by
  apply FormalSeries.toPowerSeries.injective
  rw [FormalSeries.toPowerSeries_map, FormalSeries.toPowerSeries_map,
    FormalSeries.toPowerSeries_map]
  ext n
  simp [coeff_map]

end Series

/-- The series of scalars obtained by applying the counit of `U(g)` to every coefficient acts on
the series over the first tensor power as the series of the counits of the coefficients. -/
private theorem formalSeries_map_counit
    (ε' : FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧)
    (hε : ∀ x, ε' x = PowerSeries.map (counit k g).toRingHom (FormalSeries.toPowerSeries x))
    (a : FormalSeries (UniversalEnvelopingAlgebra k g)) :
    FormalSeries.map ((Algebra.ofId k (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g)).comp
        (counit k g)) a =
      algebraMap k⟦X⟧ (FormalSeries (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g))
        (ε' a) := by
  apply FormalSeries.toPowerSeries.injective
  rw [FormalSeries.toPowerSeries_map, FormalSeries.algebraMap_apply, hε]
  ext n
  simp [coeff_map, Algebra.ofId_apply]

/-- **The counit in the first factor, on series.**  For every element `z` of the completed
tensor square of `U(g)[[h]]`, applying the counit of `U(g)` in the first tensor factor to every
coefficient of the series of `z` over `U(g) ⊗ U(g)` gives the image of `(ε' ⊗̂ id)(z)` under the
algebra map `r ⊗̂ a ↦ r • a` from `k⟦X⟧ ⊗̂ U(g)[[h]]` to the series over the first tensor power
of `U(g)`; here `ε'` is the counit of `U(g)` applied coefficient by coefficient. -/
theorem map_counitAt_zero_tensorSquare
    (ε' : FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧)
    (hε : ∀ x, ε' x = PowerSeries.map (counit k g).toRingHom (FormalSeries.toPowerSeries x))
    (z : completedTensor k (FormalSeries (UniversalEnvelopingAlgebra k g))
      (FormalSeries (UniversalEnvelopingAlgebra k g))) :
    FormalSeries.map (counitAt k g 0)
        (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) z) =
      completedTensorLift k
        (Algebra.ofId k⟦X⟧ (FormalSeries (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g)))
        (FormalSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0))
        (fun r _ => show Commute (Algebra.ofId k⟦X⟧ _ r) _ from Algebra.commutes r _)
        (completedTensorMap k ε' (AlgHom.id k⟦X⟧ (FormalSeries (UniversalEnvelopingAlgebra k g)))
          z) := by
  have e : (FormalSeries.map (counitAt k g 0)).comp
      (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)) =
      (completedTensorLift k
        (Algebra.ofId k⟦X⟧ (FormalSeries (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g)))
        (FormalSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0))
        (fun r _ => show Commute (Algebra.ofId k⟦X⟧ _ r) _ from Algebra.commutes r _)).comp
      (completedTensorMap k ε'
        (AlgHom.id k⟦X⟧ (FormalSeries (UniversalEnvelopingAlgebra k g)))) := by
    refine completedTensor_algHom_ext k (fun a => ?_) fun b => ?_
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, inl_apply, completedTensorMap_tmul,
        completedTensorLift_tmul, map_one, map_one, mul_one]
      show FormalSeries.map (counitAt k g 0) (FormalSeries.tensorLift _ _ _ (tmul k a 1)) = _
      rw [FormalSeries.tensorLift_tmul, map_one, mul_one, formalSeries_map_map,
        counitAt_comp_singleAlgHom, if_pos rfl, formalSeries_map_counit ε' hε]
      rfl
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, inr_apply, completedTensorMap_tmul,
        completedTensorLift_tmul, map_one, map_one, one_mul]
      show FormalSeries.map (counitAt k g 0) (FormalSeries.tensorLift _ _ _ (tmul k 1 b)) = _
      rw [FormalSeries.tensorLift_tmul, map_one, one_mul, formalSeries_map_map,
        counitAt_comp_singleAlgHom, if_neg (by decide)]
      rfl
  exact AlgHom.congr_fun e z

/-- **The counit in the second factor, on series.**  For every element `z` of the completed
tensor square of `U(g)[[h]]`, applying the counit of `U(g)` in the second tensor factor to every
coefficient of the series of `z` over `U(g) ⊗ U(g)` gives the image of `(id ⊗̂ ε')(z)` under the
algebra map `a ⊗̂ r ↦ r • a` from `U(g)[[h]] ⊗̂ k⟦X⟧` to the series over the first tensor power
of `U(g)`; here `ε'` is the counit of `U(g)` applied coefficient by coefficient. -/
theorem map_counitAt_one_tensorSquare
    (ε' : FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧)
    (hε : ∀ x, ε' x = PowerSeries.map (counit k g).toRingHom (FormalSeries.toPowerSeries x))
    (z : completedTensor k (FormalSeries (UniversalEnvelopingAlgebra k g))
      (FormalSeries (UniversalEnvelopingAlgebra k g))) :
    FormalSeries.map (counitAt k g 1)
        (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) z) =
      completedTensorLift k
        (FormalSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0))
        (Algebra.ofId k⟦X⟧ (FormalSeries (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g)))
        (fun _ r => show Commute _ (Algebra.ofId k⟦X⟧ _ r) from (Algebra.commutes r _).symm)
        (completedTensorMap k (AlgHom.id k⟦X⟧ (FormalSeries (UniversalEnvelopingAlgebra k g))) ε'
          z) := by
  have e : (FormalSeries.map (counitAt k g 1)).comp
      (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)) =
      (completedTensorLift k
        (FormalSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0))
        (Algebra.ofId k⟦X⟧ (FormalSeries (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g)))
        (fun _ r => show Commute _ (Algebra.ofId k⟦X⟧ _ r) from
          (Algebra.commutes r _).symm)).comp
      (completedTensorMap k (AlgHom.id k⟦X⟧ (FormalSeries (UniversalEnvelopingAlgebra k g)))
        ε') := by
    refine completedTensor_algHom_ext k (fun a => ?_) fun b => ?_
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, inl_apply, completedTensorMap_tmul,
        completedTensorLift_tmul, map_one, map_one, mul_one]
      show FormalSeries.map (counitAt k g 1) (FormalSeries.tensorLift _ _ _ (tmul k a 1)) = _
      rw [FormalSeries.tensorLift_tmul, map_one, mul_one, formalSeries_map_map,
        counitAt_comp_singleAlgHom, if_neg (by decide)]
      rfl
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, inr_apply, completedTensorMap_tmul,
        completedTensorLift_tmul, map_one, map_one, one_mul]
      show FormalSeries.map (counitAt k g 1) (FormalSeries.tensorLift _ _ _ (tmul k 1 b)) = _
      rw [FormalSeries.tensorLift_tmul, map_one, one_mul, formalSeries_map_map,
        counitAt_comp_singleAlgHom, if_pos rfl, formalSeries_map_counit ε' hε]
      rfl
  exact AlgHom.congr_fun e z

/-- The counit of `U(g)` applied in either factor of the tensor square sends the diagonal image
`x ⊗ 1 + 1 ⊗ x` of an element `x` of `g` to `x` in the first tensor power. -/
theorem counitAt_diag_two (i : Fin 2) (x : g) :
    counitAt k g i (diag k g 2 x) = PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0 (ι k x) := by
  have hc : counit k g (ι k x) = 0 := by
    rw [counit, lift_ι_apply]
    rfl
  have h0 := AlgHom.congr_fun (counitAt_comp_singleAlgHom (k := k) (g := g) i 0) (ι k x)
  have h1 := AlgHom.congr_fun (counitAt_comp_singleAlgHom (k := k) (g := g) i 1) (ι k x)
  rw [AlgHom.comp_apply] at h0 h1
  rw [diag, legSum_apply, Fin.sum_univ_two, legι_apply, legι_apply, map_add, h0, h1]
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · intro h0 h1
    rw [if_pos rfl, if_neg (by decide), AlgHom.comp_apply, hc, map_zero, zero_add]
  · intro h0 h1
    rw [if_neg (by decide), if_pos rfl, AlgHom.comp_apply, hc, map_zero, add_zero]

/-- **The counit laws on `g`, on series over the tensor square.**  Let `(Δ', ε')` be a
topological bialgebra structure on `U(g)[[h]]` whose counit `ε'` is the classical counit of
`U(g)` applied to every coefficient.  For `x` in `g`, applying the classical counit in the
factor `i` to every coefficient of the series of `Δ'(x)` over `U(g) ⊗ U(g)` gives the constant
series with the value of that counit on `x ⊗ 1 + 1 ⊗ x`, that is the constant series `x`. -/
theorem map_counitAt_tensorSquare_comul
    (Δ' : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
    (ε' : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧)
    (hε : ∀ x, ε' x = PowerSeries.map (counit k g).toRingHom (Hadic.FormalSeries.toPowerSeries x))
    (h : Hadic.IsBialgebra k Δ' ε') (i : Fin 2) (x : g) :
    PowerSeries.map (counitAt k g i).toRingHom
        (Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (Δ' (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x)))))) =
      PowerSeries.C (counitAt k g i (diag k g 2 x)) := by
  rw [counitAt_diag_two, ← FormalSeries.toPowerSeries_map]
  have hx : FormalSeries.toPowerSeries (FormalSeries.map (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0)
      (FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x)))) =
      PowerSeries.C (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0 (ι k x)) := by
    rw [FormalSeries.toPowerSeries_map, RingEquiv.apply_symm_apply, PowerSeries.map_C]
    rfl
  rw [← hx]
  refine congrArg FormalSeries.toPowerSeries ?_
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · rw [map_counitAt_zero_tensorSquare ε' hε, h.counit_comul, completedTensorLift_tmul,
      map_one, one_mul]
  · rw [map_counitAt_one_tensorSquare ε' hε, h.comul_counit, completedTensorLift_tmul,
      map_one, mul_one]

end UniversalEnvelopingAlgebra
