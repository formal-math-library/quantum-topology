/-
The group algebra with its coproduct, its counit and the conjugates of its antipode, for tests
on formal series.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Group
import Canon.Lemmas.Hadic.FormalSeriesMapLinear

/-!
# Formal series over a group algebra

An algebra map `e : S → k` gives the `k⟦X⟧`-linear map `Hadic.FormalSeries.mapScalar e` from
`S[[h]]` to `k⟦X⟧` that applies `e` to every coefficient.

The group algebra `k[G]` of a group `G` is a Hopf algebra with the coproduct `x ↦ x ⊗ x`, the
counit `x ↦ 1` and the antipode `x ↦ x⁻¹` for `x` in `G`; the conjugates `x ↦ c x⁻¹ c⁻¹` of the
antipode by the elements `c` of `G` reverse products too.  These maps are
`Hadic.FormalSeries.groupComul`, `Hadic.FormalSeries.groupCounit` and
`Hadic.FormalSeries.groupAntipode`; this file gives their values on the elements of `G`.
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic

namespace FormalSeries

section MapScalar

variable {k : Type*} [CommRing k] {S T : Type*} [Ring S] [Algebra k S] [Ring T] [Algebra k T]

/-- The `k⟦X⟧`-linear map `S[[h]] → k⟦X⟧` that applies an algebra map `e : S → k` to every
coefficient. -/
noncomputable def mapScalar (e : S →ₐ[k] k) : FormalSeries S →ₗ[k⟦X⟧] k⟦X⟧ where
  toFun x := PowerSeries.map e.toRingHom (toPowerSeries x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' r x := by
    rw [toPowerSeries_smul, map_mul, RingHom.id_apply, smul_eq_mul]
    congr 1
    ext n
    simp

/-- The map `mapScalar e` sends the constant series `s` to the constant `e(s)`. -/
theorem mapScalar_const (e : S →ₐ[k] k) (s : S) : mapScalar e (const s) = C (e s) := by
  change PowerSeries.map e.toRingHom (C s) = _
  rw [PowerSeries.map_C]
  rfl

end MapScalar

section Tensor

variable (k : Type*) [CommRing k] {U : Type*} [Ring U] [Algebra k U]

/-- The product of two constant pure tensors of the third tensor power. -/
theorem const_tprod_three_mul (a b c a' b' c' : U) :
    (const (PiTensorProduct.tprod k ![a, b, c]) : FormalSeries (⨂[k] (_ : Fin 3), U)) *
        const (PiTensorProduct.tprod k ![a', b', c']) =
      const (PiTensorProduct.tprod k ![a * a', b * b', c * c']) := by
  rw [← map_mul, PiTensorProduct.tprod_mul_tprod]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- The constant pure tensor `1 ⊗ 1 ⊗ 1` is the unit series. -/
theorem const_tprod_three_one :
    (const (PiTensorProduct.tprod k ![(1 : U), 1, 1]) : FormalSeries (⨂[k] (_ : Fin 3), U)) =
      1 := by
  rw [← map_one (const (S := ⨂[k] (_ : Fin 3), U)), PiTensorProduct.one_def]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- The constant pure tensor `1 ⊗ 1` is the unit series. -/
theorem const_tprod_two_one :
    (const (PiTensorProduct.tprod k ![(1 : U), 1]) : FormalSeries (⨂[k] (_ : Fin 2), U)) = 1 := by
  rw [← map_one (const (S := ⨂[k] (_ : Fin 2), U)), PiTensorProduct.one_def]
  congr 2
  funext i
  fin_cases i <;> rfl

omit [Algebra k U] in
/-- The series with the coefficients `∑_{m + j = N} [h^j] L(tₘ)`, for a map `L` with values in
series that vanishes at `0` and the constant series `t`, is `L(t)`. -/
theorem mk_sum_antidiagonal_coeff_C {T : Type*} [Ring T] (L : T → PowerSeries U) (h0 : L 0 = 0)
    (t : T) :
    (PowerSeries.mk fun N => ∑ p ∈ Finset.antidiagonal N,
      coeff p.2 (L (coeff p.1 (C t : PowerSeries T)))) = L t := by
  ext N
  rw [coeff_mk, Finset.sum_eq_single (0, N)]
  · rw [coeff_zero_C]
  · rintro ⟨i, j⟩ hij hne
    have hi : i ≠ 0 := by
      rintro rfl
      rw [Finset.mem_antidiagonal, zero_add] at hij
      exact hne (congrArg (Prod.mk 0) hij)
    rw [coeff_C, if_neg hi, h0, map_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (zero_add N)) h

end Tensor

section Augmentation

variable {k : Type*} [CommRing k] {U : Type*} [Ring U] [Algebra k U]

/-- The trivial coproduct `x ↦ e(x) 1 ⊗ 1` of an algebra `U` with an augmentation `e : U → k`:
an algebra map to the tensor square, not counital unless `e` is injective. -/
noncomputable def trivComul (e : U →ₐ[k] k) : U →ₐ[k] ⨂[k] (_ : Fin 2), U :=
  (Algebra.ofId k (⨂[k] (_ : Fin 2), U)).comp e

/-- The `k`-linear map `x ↦ e(x) 1` of an algebra `U` with an augmentation `e : U → k`. -/
noncomputable def scalarPart (e : U →ₐ[k] k) : U →ₗ[k] U :=
  Algebra.linearMap k U ∘ₗ e.toLinearMap

/-- The value of the trivial coproduct. -/
theorem trivComul_apply (e : U →ₐ[k] k) (x : U) :
    trivComul e x = e x • (1 : ⨂[k] (_ : Fin 2), U) := by
  rw [trivComul, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- The value of the map `x ↦ e(x) 1`. -/
theorem scalarPart_apply (e : U →ₐ[k] k) (x : U) : scalarPart e x = e x • (1 : U) := by
  rw [scalarPart, LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The map `x ↦ e(x) 1` fixes `1`. -/
theorem scalarPart_one (e : U →ₐ[k] k) : scalarPart e 1 = 1 := by
  rw [scalarPart_apply, map_one, one_smul]

/-- The map `x ↦ e(x) 1` reverses products. -/
theorem scalarPart_mul (e : U →ₐ[k] k) (a b : U) :
    scalarPart e (a * b) = scalarPart e b * scalarPart e a := by
  rw [scalarPart_apply, scalarPart_apply, scalarPart_apply, map_mul, smul_mul_smul_comm,
    mul_one, mul_comm]

/-- The map `x ↦ e(x) 1` is injective only if `e` is. -/
theorem injective_of_injective_scalarPart (e : U →ₐ[k] k)
    (h : Function.Injective (scalarPart e)) : Function.Injective e := fun a b hab =>
  h (by rw [scalarPart_apply, scalarPart_apply, hab])

/-- The trivial coproduct on series: the series `x` goes to `e(x)` times the unit series. -/
theorem map_trivComul (e : U →ₐ[k] k) (x : FormalSeries U) :
    toPowerSeries.symm (PowerSeries.map (trivComul e).toRingHom (toPowerSeries x)) =
      mapScalar e x • (1 : FormalSeries (⨂[k] (_ : Fin 2), U)) := by
  apply toPowerSeries.injective
  rw [toPowerSeries_smul, map_one, mul_one]
  ext n
  simp only [RingEquiv.apply_symm_apply, coeff_map]
  rfl

end Augmentation

section GroupAlgebra

variable (k : Type*) [CommRing k] (G : Type*) [Group G]

/-- The coproduct of the group algebra `k[G]`: the algebra map to the tensor square with
`x ↦ x ⊗ x` for the elements `x` of `G`. -/
noncomputable def groupComul : MonoidAlgebra k G →ₐ[k] ⨂[k] (_ : Fin 2), MonoidAlgebra k G :=
  MonoidAlgebra.lift k _ G
    ((PiTensorProduct.tprodMonoidHom (R := k) (A := fun _ : Fin 2 => MonoidAlgebra k G)).comp
      (MonoidHom.pi fun _ => MonoidAlgebra.of k G))

/-- The coproduct of `k[G]` sends `x` to `x ⊗ x`. -/
theorem groupComul_of (x : G) :
    groupComul k G (MonoidAlgebra.of k G x) =
      PiTensorProduct.tprod k ![MonoidAlgebra.of k G x, MonoidAlgebra.of k G x] := by
  rw [groupComul, MonoidAlgebra.lift_of]
  change PiTensorProduct.tprod k (fun _ : Fin 2 => MonoidAlgebra.of k G x) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The counit of the group algebra `k[G]`: the algebra map to `k` with `x ↦ 1` for the
elements `x` of `G`. -/
noncomputable def groupCounit : MonoidAlgebra k G →ₐ[k] k :=
  MonoidAlgebra.lift k k G 1

/-- The counit of `k[G]` sends `x` to `1`. -/
theorem groupCounit_of (x : G) : groupCounit k G (MonoidAlgebra.of k G x) = 1 := by
  rw [groupCounit, MonoidAlgebra.lift_of]
  rfl

variable {G}

/-- The conjugate by an element `c` of `G` of the antipode of the group algebra `k[G]`: the
`k`-linear map with `x ↦ c x⁻¹ c⁻¹` for the elements `x` of `G`.  For `c = 1` it is the
antipode `x ↦ x⁻¹`. -/
noncomputable def groupAntipode (c : G) : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
    (MonoidAlgebra.lift k (MonoidAlgebra k G)ᵐᵒᵖ G
      { toFun := fun x => MulOpposite.op (MonoidAlgebra.of k G (c * x⁻¹ * c⁻¹))
        map_one' := by rw [inv_one, mul_one, mul_inv_cancel, map_one, MulOpposite.op_one]
        map_mul' := fun x y => by
          rw [← MulOpposite.op_mul, ← map_mul]
          congr 2
          group }).toLinearMap

/-- The map `groupAntipode k c` sends `x` to `c x⁻¹ c⁻¹`. -/
theorem groupAntipode_of (c x : G) :
    groupAntipode k c (MonoidAlgebra.of k G x) = MonoidAlgebra.of k G (c * x⁻¹ * c⁻¹) := by
  rw [groupAntipode, LinearMap.comp_apply, AlgHom.toLinearMap_apply, MonoidAlgebra.lift_of]
  rfl

/-- The map `groupAntipode k c` fixes `1`. -/
theorem groupAntipode_one (c : G) : groupAntipode k c 1 = 1 := by
  rw [groupAntipode, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
  rfl

/-- The map `groupAntipode k c` reverses products. -/
theorem groupAntipode_mul (c : G) (a b : MonoidAlgebra k G) :
    groupAntipode k c (a * b) = groupAntipode k c b * groupAntipode k c a := by
  rw [groupAntipode, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  rfl

/-- The maps `groupAntipode k c` and `groupAntipode k c⁻¹` are inverse to each other. -/
theorem groupAntipode_inv_groupAntipode (c : G) (a : MonoidAlgebra k G) :
    groupAntipode k c⁻¹ (groupAntipode k c a) = a := by
  induction a using MonoidAlgebra.induction_on with
  | of x =>
    rw [groupAntipode_of, groupAntipode_of]
    congr 1
    group
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

/-- The constant series of two elements of `G` are equal only if the elements are. -/
theorem const_of_injective [Nontrivial k] :
    Function.Injective fun x : G => (const (MonoidAlgebra.of k G x) : FormalSeries _) :=
  fun _ _ h => MonoidAlgebra.of_injective (PowerSeries.C_injective h)

/-- The coproduct of `k[G][[h]]` on the constant series of an element of `G`. -/
theorem map_groupComul_const_of (x : G) :
    PowerSeries.map (groupComul k G).toRingHom (const (MonoidAlgebra.of k G x)) =
      const (PiTensorProduct.tprod k ![MonoidAlgebra.of k G x, MonoidAlgebra.of k G x]) :=
  (PowerSeries.map_C _ _).trans (congrArg C (groupComul_of k G x))

/-- The counit of `k[G][[h]]` on the constant series of an element of `G`. -/
theorem map_groupCounit_const_of (x : G) :
    PowerSeries.map (groupCounit k G).toRingHom (const (MonoidAlgebra.of k G x)) = 1 :=
  (PowerSeries.map_C _ _).trans ((congrArg C (groupCounit_of k G x)).trans (map_one C))

end GroupAlgebra

end FormalSeries

end Hadic
