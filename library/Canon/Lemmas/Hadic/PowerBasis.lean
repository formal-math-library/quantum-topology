/-
The topological basis of a completed tensor power.
-/
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hadic.PowerSlice
import Canon.Lemmas.Hadic.TensorBasis
import Canon.Lemmas.Hadic.TopologicalBasis
import Mathlib.RingTheory.PiTensorProduct

/-!
# The topological basis of a completed tensor power

Let `A` be a `k⟦X⟧`-algebra with a topological basis `e`.  The completed tensor power
`A^{⊗̂ n}` is the completion of the tensor power of `A` indexed by `Fin n`.  For every `n` the
images in `A^{⊗̂ n}` of the pure tensors `e(p₁) ⊗ ⋯ ⊗ e(pₙ)` form a topological basis,
indexed by the functions `p` from the `n` slots to the index set of `e`.  The coordinates in
this basis are the values of the forms `e*(p₁) ⊗̂ ⋯ ⊗̂ e*(pₙ)`, where `e*(i)` is the `i`-th
coordinate in the basis `e`.  For `n = 2` this is the topological basis `e(i) ⊗̂ e(j)` of the
completed tensor product.

## Main results

* `Hadic.IsTopologicalBasis.tprod`: the topological basis of `A^{⊗̂ n}`.
* `Hadic.IsTopologicalBasis.coord_tprod`: its coordinates are the forms `Hadic.powerCoord`.
* `Hadic.IsTopologicalBasis.eq_zero_of_forall_powerForm_eq_zero`: an element of `A^{⊗̂ n}` all
  of whose coordinate forms vanish is zero.
-/

open PowerSeries TensorProduct

namespace Hadic

variable {k : Type*} [CommRing k]

section Span

variable {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- The submodule of the elements of a `k⟦X⟧`-module that are, modulo `X`, finite combinations
of the family `b` with constant coefficients. -/
def constSpan (b : ι → V) : Submodule k⟦X⟧ V where
  carrier := {x | ∃ (c : ι →₀ k) (y : V),
    x = (c.sum fun i a => (C a : k⟦X⟧) • b i) + (X : k⟦X⟧) • y}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c, y, rfl⟩ ⟨c', y', rfl⟩
    refine ⟨c + c', y + y', ?_⟩
    rw [Finsupp.sum_add_index' (fun i => by simp) (fun i a a' => by rw [map_add, add_smul]),
      smul_add]
    abel
  smul_mem' := by
    rintro r _ ⟨c, y, rfl⟩
    refine ⟨constantCoeff r • c, (PowerSeries.mk fun p => coeff (p + 1) r) •
      (c.sum fun i a => (C a : k⟦X⟧) • b i) + r • y, ?_⟩
    have hr : r = C (constantCoeff r) + X * PowerSeries.mk fun p => coeff (p + 1) r := by
      rw [add_comm]
      exact PowerSeries.eq_X_mul_shift_add_const r
    have hS : ((constantCoeff r • c).sum fun i a => (C a : k⟦X⟧) • b i) =
        (C (constantCoeff r) : k⟦X⟧) • c.sum fun i a => (C a : k⟦X⟧) • b i := by
      rw [Finsupp.sum_smul_index' (fun i => by simp), Finsupp.smul_sum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [smul_eq_mul, map_mul, mul_smul]
    have hrS : ∀ S : V, r • S = (C (constantCoeff r) : k⟦X⟧) • S +
        (X : k⟦X⟧) • (PowerSeries.mk fun p => coeff (p + 1) r) • S := fun S => by
      conv_lhs => rw [hr]
      rw [add_smul, mul_smul]
    rw [hS, smul_add, smul_add, smul_comm r X y, hrS (c.sum _), add_assoc]

/-- Each member of a family is, modulo `X`, a combination of the family with constant
coefficients. -/
theorem mem_constSpan_self (b : ι → V) (i : ι) : b i ∈ constSpan (k := k) b :=
  ⟨Finsupp.single i 1, 0, by simp⟩

/-- Multiples of `X` are, modulo `X`, the empty combination. -/
theorem X_smul_mem_constSpan (b : ι → V) (y : V) : (X : k⟦X⟧) • y ∈ constSpan (k := k) b :=
  ⟨0, y, by simp⟩

/-- A submodule that contains a topological basis and all multiples of `X` is the whole
module. -/
theorem IsTopologicalBasis.mem_of_forall_mem {e : ι → V} (he : IsTopologicalBasis k e)
    (W : Submodule k⟦X⟧ V) (h1 : ∀ i, e i ∈ W) (h2 : ∀ y : V, (X : k⟦X⟧) • y ∈ W) (v : V) :
    v ∈ W := by
  obtain ⟨F, hF⟩ := he.hasSum_coord v 1
  obtain ⟨y, hy⟩ := hF F (Finset.Subset.refl F)
  have hv : v = ∑ i ∈ F, he.coord v i • e i + (X : k⟦X⟧) • y := by
    rw [pow_one] at hy
    rw [← hy]
    abel
  rw [hv]
  exact W.add_mem (W.sum_mem fun i _ => W.smul_mem _ (h1 i)) (h2 y)

end Span

section Power

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {ι : Type*} {e : ι → A} {n : ℕ}

/-- The images of the pure tensors are dense in a completed tensor power: two linear maps
into a separated module that agree on them are equal. -/
theorem completedPower_linearMap_ext_tprod {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N]
    {f g : completion k (⨂[k⟦X⟧] _ : Fin n, A) →ₗ[k⟦X⟧] N}
    (h : ∀ x : Fin n → A, f (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) =
      g (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x))) : f = g := by
  refine completion_linearMap_ext k fun s => ?_
  induction s using PiTensorProduct.induction_on with
  | smul_tprod r x => rw [map_smul, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The coordinate forms on the completed tensor power `A^{⊗̂ n}` attached to a topological
basis `e` of `A`: the form at `p` is the extension to the completion of the product form of
the coordinates of index `p₁, …, pₙ` in the basis `e`. -/
noncomputable def powerCoord (he : IsTopologicalBasis k e) (p : Fin n → ι) :
    completion k (⨂[k⟦X⟧] _ : Fin n, A) →ₗ[k⟦X⟧] k⟦X⟧ :=
  completionLinearLift k (powerForm fun i => (LinearMap.proj (p i)).comp he.coord)

/-- The coordinate form at `p` sends the image of `x₁ ⊗ ⋯ ⊗ xₙ` to the product of the
coordinates of index `pᵢ` of the `xᵢ`. -/
theorem powerCoord_tprod (he : IsTopologicalBasis k e) (p : Fin n → ι) (x : Fin n → A) :
    powerCoord he p (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) =
      ∏ i, he.coord (x i) (p i) := by
  rw [powerCoord, completionLinearLift_toCompletion, powerForm_tprod]
  rfl

/-- The coordinate form at `p` takes the value `1` at the image of `e(p₁) ⊗ ⋯ ⊗ e(pₙ)` and
`0` at the images of the other tensors of members of the basis. -/
theorem powerCoord_tprod_basis [DecidableEq ι] (he : IsTopologicalBasis k e)
    (p q : Fin n → ι) :
    powerCoord he p (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => e (q i))) =
      if q = p then 1 else 0 := by
  rw [powerCoord_tprod]
  simp only [he.coord_basis, Pi.single_apply]
  rw [Fintype.prod_ite_zero]
  simp only [Finset.prod_const_one]
  refine if_congr ⟨fun h => funext fun i => (h i).symm, fun h i => (congrFun h i).symm⟩ rfl rfl

/-- The image in the completed tensor power of a pure tensor is, modulo `X`, a combination
with constant coefficients of the images of the tensors of members of a topological basis. -/
theorem toCompletion_tprod_mem_constSpan (he : IsTopologicalBasis k e) (x : Fin n → A) :
    toCompletion k (⨂[k⟦X⟧] _ : Fin n, A) (PiTensorProduct.tprod k⟦X⟧ x) ∈
      constSpan (k := k) fun p : Fin n → ι =>
        toCompletion k (⨂[k⟦X⟧] _ : Fin n, A) (PiTensorProduct.tprod k⟦X⟧ fun i => e (p i)) := by
  classical
  set N := constSpan (k := k) fun p : Fin n → ι =>
    toCompletion k (⨂[k⟦X⟧] _ : Fin n, A) (PiTensorProduct.tprod k⟦X⟧ fun i => e (p i)) with hN
  have key : ∀ s : Finset (Fin n), ∀ x : Fin n → A, (∀ i, i ∉ s → x i ∈ Set.range e) →
      toCompletion k (⨂[k⟦X⟧] _ : Fin n, A) (PiTensorProduct.tprod k⟦X⟧ x) ∈ N := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      choose p hp using fun i => hx i (Finset.notMem_empty i)
      obtain rfl : (fun i => e (p i)) = x := funext hp
      exact mem_constSpan_self _ p
    | insert j s hj ih =>
      intro x hx
      set L : A →ₗ[k⟦X⟧] completion k (⨂[k⟦X⟧] _ : Fin n, A) :=
        (toCompletion k (⨂[k⟦X⟧] _ : Fin n, A)).toLinearMap ∘ₗ
          (PiTensorProduct.tprod k⟦X⟧).toLinearMap x j with hL
      have hLv : ∀ v : A, L v = toCompletion k (⨂[k⟦X⟧] _ : Fin n, A)
          (PiTensorProduct.tprod k⟦X⟧ (Function.update x j v)) := fun v => rfl
      have hmem : ∀ v : A, v ∈ N.comap L := by
        refine he.mem_of_forall_mem (N.comap L) (fun i => ?_) fun y => ?_
        · rw [Submodule.mem_comap, hLv]
          refine ih _ fun i' hi' => ?_
          by_cases hij : i' = j
          · subst hij
            rw [Function.update_self]
            exact Set.mem_range_self i
          · rw [Function.update_of_ne hij]
            exact hx i' fun h => (Finset.mem_insert.1 h).elim hij hi'
        · rw [Submodule.mem_comap, map_smul]
          exact X_smul_mem_constSpan _ _
      have h := hmem (x j)
      rwa [Submodule.mem_comap, hLv, Function.update_eq_self] at h
  exact key Finset.univ x fun i hi => (hi (Finset.mem_univ i)).elim

/-- **Topological basis of a completed tensor power.**  If `e` is a topological basis of the
`k⟦X⟧`-algebra `A`, then for every `n` the images of the pure tensors `e(p₁) ⊗ ⋯ ⊗ e(pₙ)` form
a topological basis of the completed tensor power `A^{⊗̂ n}`. -/
theorem IsTopologicalBasis.tprod (he : IsTopologicalBasis k e) (n : ℕ) :
    IsTopologicalBasis k fun p : Fin n → ι =>
      toCompletion k (⨂[k⟦X⟧] _ : Fin n, A) (PiTensorProduct.tprod k⟦X⟧ fun i => e (p i)) := by
  classical
  refine isTopologicalBasis_of_span_of_eq_zero _ inferInstance (fun x => ?_) fun a _ hs => ?_
  · obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k _ x 1
    have hs : toCompletion k (⨂[k⟦X⟧] _ : Fin n, A) s ∈ constSpan (k := k) fun p : Fin n → ι =>
        toCompletion k (⨂[k⟦X⟧] _ : Fin n, A)
          (PiTensorProduct.tprod k⟦X⟧ fun i => e (p i)) := by
      induction s using PiTensorProduct.induction_on with
      | smul_tprod r x =>
        rw [map_smul]
        exact Submodule.smul_mem _ _ (toCompletion_tprod_mem_constSpan he x)
      | add x y hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    rw [pow_one]
    exact Submodule.add_mem _ hs (X_smul_mem_constSpan _ y)
  · funext p
    have h1 := hs.map k (powerCoord he p)
    have h2 := hasSum_of_eq_zero k {p}
      (x := fun q => powerCoord he p (a q • toCompletion k (⨂[k⟦X⟧] _ : Fin n, A)
        (PiTensorProduct.tprod k⟦X⟧ fun i => e (q i))))
      fun q hq => by
        rw [map_smul, powerCoord_tprod_basis, if_neg (by simpa using hq), smul_zero]
    rw [Finset.sum_singleton, map_smul, powerCoord_tprod_basis, if_pos rfl, smul_eq_mul,
      mul_one] at h2
    rw [map_zero] at h1
    exact h2.unique k h1

/-- The coordinates in the topological basis of a completed tensor power are the values of
the coordinate forms `Hadic.powerCoord`. -/
theorem IsTopologicalBasis.coord_tprod (he : IsTopologicalBasis k e) (n : ℕ)
    (x : completion k (⨂[k⟦X⟧] _ : Fin n, A)) (p : Fin n → ι) :
    (he.tprod n).coord x p = powerCoord he p x := by
  classical
  have h1 := ((he.tprod n).hasSum_coord x).map k (powerCoord he p)
  have h2 := hasSum_of_eq_zero k {p}
    (x := fun q => powerCoord he p ((he.tprod n).coord x q •
      toCompletion k (⨂[k⟦X⟧] _ : Fin n, A) (PiTensorProduct.tprod k⟦X⟧ fun i => e (q i))))
    fun q hq => by
      rw [map_smul, powerCoord_tprod_basis, if_neg (by simpa using hq), smul_zero]
  rw [Finset.sum_singleton, map_smul, powerCoord_tprod_basis, if_pos rfl, smul_eq_mul,
    mul_one] at h2
  exact h2.unique k h1

/-- An element of a completed tensor power of an algebra with a topological basis is zero
when all its coordinate forms vanish. -/
theorem IsTopologicalBasis.eq_zero_of_powerCoord_eq_zero (he : IsTopologicalBasis k e)
    {x : completion k (⨂[k⟦X⟧] _ : Fin n, A)} (h : ∀ p, powerCoord he p x = 0) : x = 0 := by
  refine (he.tprod n).coord_injective ?_
  funext p
  rw [he.coord_tprod, h, map_zero, Pi.zero_apply]

/-- An element of a completed tensor power of an algebra with a topological basis `e` is zero
when all the forms `e*(p₁) ⊗̂ ⋯ ⊗̂ e*(pₙ)` vanish at it, where `e*(i)` is the `i`-th coordinate
in the basis `e`; the forms are written out as extensions to the completion of forms on the
tensor power. -/
theorem IsTopologicalBasis.eq_zero_of_forall_powerForm_eq_zero (he : IsTopologicalBasis k e)
    {x : completion k (⨂[k⟦X⟧] _ : Fin n, A)}
    (h : ∀ p : Fin n → ι, completionLinearLift k (PiTensorProduct.lift
      ((MultilinearMap.mkPiRing k⟦X⟧ (Fin n) (1 : k⟦X⟧)).compLinearMap
        fun m => (LinearMap.proj (p m)).comp he.coord)) x = 0) : x = 0 :=
  he.eq_zero_of_powerCoord_eq_zero h

end Power

end Hadic
