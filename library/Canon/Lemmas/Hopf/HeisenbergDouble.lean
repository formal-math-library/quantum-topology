/-
The product of the Heisenberg double of a Hopf algebra.
-/
import Canon.RingTheory.HopfAlgebra.BraidedDual

/-!
# The Heisenberg double is an algebra

The product `HopfAlgebra.heisenbergDoubleMul` of the Heisenberg double `H* # H` is associative and
has the unit `ε ⊗ 1`: the left coregular action makes `H*` a module algebra.

## Main results

* `HopfAlgebra.heisenbergDoubleMul_assoc`: the product is associative.
* `HopfAlgebra.one_heisenbergDoubleMul`, `HopfAlgebra.heisenbergDoubleMul_one`: its unit.
-/

namespace HopfAlgebra

open Coalgebra TensorProduct WithConv

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- The left coregular action `(h ▷ f)(x) = f(x h)`, linear in `h`. -/
private noncomputable def coregular (f : WithConv (Module.Dual k H)) :
    H →ₗ[k] WithConv (Module.Dual k H) where
  toFun h := toConv (f.ofConv ∘ₗ LinearMap.mulRight k h)
  map_add' a b := ofConv_injective (LinearMap.ext fun x => by simp [mul_add])
  map_smul' c a := ofConv_injective (LinearMap.ext fun x => by simp)

private theorem coregular_mul (g h : H) (f : WithConv (Module.Dual k H)) :
    coregular f (g * h) = coregular (coregular f h) g :=
  ofConv_injective (LinearMap.ext fun x => by simp [coregular, mul_assoc])

private theorem coregular_one (f : WithConv (Module.Dual k H)) : coregular f 1 = f :=
  ofConv_injective (LinearMap.ext fun x => by simp [coregular])

private theorem one_coregular (h : H) :
    coregular (1 : WithConv (Module.Dual k H)) h = counit (R := k) h • 1 := by
  refine ofConv_injective (LinearMap.ext fun y => ?_)
  change counit (R := k) (y * h) = counit (R := k) h • counit (R := k) y
  rw [Bialgebra.counit_mul, mul_comm, smul_eq_mul]

/-- `H*` is a module algebra: `h ▷ (f g) = ∑ (h₁ ▷ f) (h₂ ▷ g)`. -/
private theorem mul_coregular (f g : WithConv (Module.Dual k H)) {h : H} {ι : Type*} {s : Finset ι}
    {a b : ι → H} (r : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul h) :
    coregular (f * g) h = ∑ i ∈ s, coregular f (a i) * coregular g (b i) := by
  refine ofConv_injective (LinearMap.ext fun x => ?_)
  have key (p q : WithConv (Module.Dual k H)) (y : H) : (p * q).ofConv y =
      LinearMap.mul' k k (TensorProduct.map p.ofConv q.ofConv (comul y)) := rfl
  rw [WithConv.ofConv_sum, LinearMap.sum_apply]
  change (f * g).ofConv (x * h) = _
  rw [key, Bialgebra.comul_mul, ← r, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key]
  induction (comul x : H ⊗[k] H) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | tmul a b => simp [coregular]

/-- The product on pure tensors: `(f ⊗ u)(g ⊗ v) = ∑ f (u₁ ▷ g) ⊗ u₂ v`. -/
private theorem heisenbergDoubleMul_tmul_tmul (f g : WithConv (Module.Dual k H)) {u : H} (v : H)
    {ι : Type*} {s : Finset ι} {a b : ι → H} (r : ∑ i ∈ s, a i ⊗ₜ[k] b i = comul u) :
    heisenbergDoubleMul k H (f ⊗ₜ u) (g ⊗ₜ v) =
      ∑ i ∈ s, (f * coregular g (a i)) ⊗ₜ (b i * v) := by
  simp only [heisenbergDoubleMul, TensorProduct.curry_apply, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  conv_lhs => rw [← r]
  simp only [tmul_sum, sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  rfl

/-- The Heisenberg double is associative on pure tensors. -/
private theorem heisenbergDoubleMul_assoc_tmul (f g h : WithConv (Module.Dual k H)) (u v w : H) :
    heisenbergDoubleMul k H (heisenbergDoubleMul k H (f ⊗ₜ u) (g ⊗ₜ v)) (h ⊗ₜ w) =
      heisenbergDoubleMul k H (f ⊗ₜ u) (heisenbergDoubleMul k H (g ⊗ₜ v) (h ⊗ₜ w)) := by
  let ru := ℛ k u
  let rv := ℛ k v
  have hL (i) : heisenbergDoubleMul k H ((f * coregular g (ru.left i)) ⊗ₜ (ru.right i * v))
      (h ⊗ₜ w) = ∑ j ∈ (ℛ k (ru.right i)).index, ∑ l ∈ rv.index, (f * coregular g (ru.left i) *
        coregular h ((ℛ k (ru.right i)).left j * rv.left l)) ⊗ₜ
          ((ℛ k (ru.right i)).right j * rv.right l * w) := by
    have e : ∑ p ∈ (ℛ k (ru.right i)).index ×ˢ rv.index,
        ((ℛ k (ru.right i)).left p.1 * rv.left p.2) ⊗ₜ[k]
          ((ℛ k (ru.right i)).right p.1 * rv.right p.2) = comul (ru.right i * v) := by
      rw [Bialgebra.comul_mul, ← (ℛ k (ru.right i)).eq, ← rv.eq, Finset.sum_mul_sum,
        Finset.sum_product]
      simp
    rw [heisenbergDoubleMul_tmul_tmul _ h w e, Finset.sum_product]
  have hR (l) : heisenbergDoubleMul k H (f ⊗ₜ u) ((g * coregular h (rv.left l)) ⊗ₜ
      (rv.right l * w)) = ∑ i ∈ ru.index, ∑ j ∈ (ℛ k (ru.left i)).index,
        (f * (coregular g ((ℛ k (ru.left i)).left j) *
          coregular (coregular h (rv.left l)) ((ℛ k (ru.left i)).right j))) ⊗ₜ
            (ru.right i * (rv.right l * w)) := by
    rw [heisenbergDoubleMul_tmul_tmul f _ _ ru.eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_coregular g _ (ℛ k (ru.left i)).eq, Finset.mul_sum, sum_tmul]
  let T (c d : H) : H ⊗[k] (H ⊗[k] H) →ₗ[k] WithConv (Module.Dual k H) ⊗[k] H :=
    TensorProduct.map (LinearMap.mul' k _) (LinearMap.mulRight k (d * w)) ∘ₗ
      (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.mulLeft k f ∘ₗ coregular g)
          (TensorProduct.map (coregular (coregular h c)) LinearMap.id)
  have hT (c d a b e) : T c d (a ⊗ₜ (b ⊗ₜ e)) =
      (f * coregular g a * coregular (coregular h c) b) ⊗ₜ (e * (d * w)) := rfl
  rw [heisenbergDoubleMul_tmul_tmul f g v ru.eq, heisenbergDoubleMul_tmul_tmul g h w rv.eq]
  simp only [map_sum, LinearMap.sum_apply, hL, hR]
  calc _ = ∑ l ∈ rv.index, T (rv.left l) (rv.right l)
        (∑ i ∈ ru.index, ∑ j ∈ (ℛ k (ru.right i)).index,
          ru.left i ⊗ₜ[k] ((ℛ k (ru.right i)).left j ⊗ₜ[k] (ℛ k (ru.right i)).right j)) := by
        simp only [map_sum, hT]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        simp only [coregular_mul, mul_assoc]
    _ = _ := by
        rw [← sum_tmul_tmul_eq ru (fun i => ℛ k (ru.left i)) fun i => ℛ k (ru.right i)]
        simp only [map_sum, hT, mul_assoc]

/-- The product of the Heisenberg double is associative. -/
theorem heisenbergDoubleMul_assoc (x y z : WithConv (Module.Dual k H) ⊗[k] H) :
    heisenbergDoubleMul k H (heisenbergDoubleMul k H x y) z =
      heisenbergDoubleMul k H x (heisenbergDoubleMul k H y z) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul f u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul g v =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul h w => exact heisenbergDoubleMul_assoc_tmul f g h u v w

/-- `ε ⊗ 1` is a left unit of the Heisenberg double. -/
theorem one_heisenbergDoubleMul (x : WithConv (Module.Dual k H) ⊗[k] H) :
    heisenbergDoubleMul k H (1 ⊗ₜ 1) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul f u =>
    have e : ∑ _i ∈ ({()} : Finset Unit), (1 : H) ⊗ₜ[k] (1 : H) = comul 1 := by
      simp [Algebra.TensorProduct.one_def]
    rw [heisenbergDoubleMul_tmul_tmul 1 f u e]
    simp [coregular_one]

/-- `ε ⊗ 1` is a right unit of the Heisenberg double. -/
theorem heisenbergDoubleMul_one (x : WithConv (Module.Dual k H) ⊗[k] H) :
    heisenbergDoubleMul k H x (1 ⊗ₜ 1) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul f u =>
    rw [heisenbergDoubleMul_tmul_tmul f 1 1 (ℛ k u).eq]
    simp only [one_coregular, mul_smul_comm, mul_one, TensorProduct.smul_tmul]
    rw [← tmul_sum, sum_counit_smul]

end HopfAlgebra
