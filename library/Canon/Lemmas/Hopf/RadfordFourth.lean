/-
Radford's formula for the fourth power of the antipode of a finite-dimensional Hopf algebra over
a field, and the finiteness of the order of the antipode.
-/
import Canon.Lemmas.Hopf.FiniteOrderTrace
import Canon.Lemmas.Hopf.Radford
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Radford's formula for the fourth power of the antipode

Let `H` be a finite-dimensional Hopf algebra over a field `k`, with antipode `S`, distinguished
character `α` (`Λ * x = α x • Λ` for a nonzero left integral `Λ`) and a nonzero left integral `σ`
on `H`. There is a group-like `a` with `∑ σ x₁ • x₂ = σ x • a`. Comparing the Nakayama formula for
`σ` with the one for the right integral `x ↦ σ (x * a)` gives
`S⁴ x = S a * (∑ α⁻¹ x₁ • α x₃ • x₂) * a`. Since `α` and `a` have finite order, so has `S`.

* `Hopf.exists_isGroupLikeElem_lid_rTensor_comul`: the distinguished group-like element.
* `Hopf.antipode_fourth_of_leftIntegralOn`, `Hopf.antipode_fourth_of_rightIntegralOn`: Radford's
  formula, with the group-like element read off a left, or a right, integral on `H`.
* `Hopf.antipode_iterate_four_mul_eq_id`: the iterated formula.
* `Hopf.exists_antipode_iterate_eq_id`: the antipode has finite order.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

section Hit

variable {k H : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H] [Coalgebra k H]

/-- The right hit `x ↦ ∑ f x₂ • x₁` followed by the left hit `x ↦ ∑ g x₁ • x₂` is the same as the
two in the other order. -/
theorem lid_rTensor_comul_rid_lTensor_comul (f g : H →ₗ[k] k) (x : H) :
    TensorProduct.lid k H (g.rTensor H (comul (TensorProduct.rid k H (f.lTensor H (comul x))))) =
      TensorProduct.rid k H
        (f.lTensor H (comul (TensorProduct.lid k H (g.rTensor H (comul x))))) := by
  set Φ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H ∘ₗ
    (TensorProduct.lid k (H ⊗[k] H)).toLinearMap ∘ₗ g.rTensor (H ⊗[k] H) with hΦ
  have h := congrArg Φ (coassoc_apply (R := k) x)
  rw [← (ℛ k x).eq] at h ⊢
  simp only [map_sum, hΦ, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, TensorProduct.rid_tmul, map_smul] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← (ℛ k ((ℛ k x).left i)).eq]
  conv_lhs => rw [← (ℛ k ((ℛ k x).left i)).eq]
  simp [Finset.smul_sum, TensorProduct.sum_tmul, smul_smul, mul_comm]

/-- The left hit by `g` after the left hit by `f` is the left hit by the convolution `f * g`. -/
theorem lid_rTensor_comul_lid_rTensor_comul (f g : H →ₗ[k] k) (x : H) :
    TensorProduct.lid k H (g.rTensor H (comul (TensorProduct.lid k H (f.rTensor H (comul x))))) =
      TensorProduct.lid k H
        ((toConv f * toConv g : WithConv (H →ₗ[k] k)).ofConv.rTensor H (comul x)) := by
  set Φ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H := (TensorProduct.lid k H).toLinearMap ∘ₗ g.rTensor H ∘ₗ
    (TensorProduct.lid k (H ⊗[k] H)).toLinearMap ∘ₗ f.rTensor (H ⊗[k] H) with hΦ
  have h := congrArg Φ (coassoc_apply (R := k) x)
  rw [← (ℛ k x).eq] at h ⊢
  simp only [map_sum, hΦ, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← (ℛ k ((ℛ k x).left i)).eq]
  simp [(ℛ k ((ℛ k x).left i)).convMul_apply, Finset.sum_smul, TensorProduct.sum_tmul, smul_smul]

/-- The right hit by `f` after the right hit by `g` is the right hit by the convolution
`f * g`. -/
theorem rid_lTensor_comul_rid_lTensor_comul (f g : H →ₗ[k] k) (x : H) :
    TensorProduct.rid k H (f.lTensor H (comul (TensorProduct.rid k H (g.lTensor H (comul x))))) =
      TensorProduct.rid k H
        ((toConv f * toConv g : WithConv (H →ₗ[k] k)).ofConv.lTensor H (comul x)) := by
  set Φ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H ∘ₗ
    ((TensorProduct.rid k H).toLinearMap ∘ₗ g.lTensor H).lTensor H with hΦ
  have h := congrArg Φ (coassoc_apply (R := k) x)
  rw [← (ℛ k x).eq] at h ⊢
  simp only [map_sum, hΦ, LinearMap.lTensor_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_smul] at h ⊢
  have h' : ∀ i ∈ (ℛ k x).index, g ((ℛ k x).right i) •
      TensorProduct.rid k H (f.lTensor H (comul ((ℛ k x).left i))) =
      TensorProduct.rid k H (f.lTensor H (((TensorProduct.rid k H).toLinearMap ∘ₗ
        g.lTensor H).lTensor H (TensorProduct.assoc k H H H
          (comul ((ℛ k x).left i) ⊗ₜ[k] (ℛ k x).right i)))) := by
    intro i _
    rw [← (ℛ k ((ℛ k x).left i)).eq]
    simp [Finset.smul_sum, TensorProduct.sum_tmul, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl h']
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [(ℛ k ((ℛ k x).right i)).convMul_apply, ← (ℛ k ((ℛ k x).right i)).eq]
  simp [Finset.sum_smul, mul_comm]

end Hit

section Ring

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-- The antipode turns the right hit by a character `α` into the left hit by `α ∘ S`, the
convolution inverse of `α`. -/
theorem antipode_rid_lTensor_comul (α : H →ₐ[k] k) (x : H) :
    antipode k (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul x))) =
      TensorProduct.lid k H
        ((α.toLinearMap ∘ₗ antipode k).rTensor H (comul (antipode k x))) := by
  rw [comul_antipode_eq_sum _ _ _ (ℛ k x).eq.symm, ← (ℛ k x).eq]
  simp [algHom_antipode_antipode]

/-- `S (S a * x * a) = S a * S x * a` for a group-like `a`. -/
theorem antipode_conj_of_isGroupLikeElem {a : H} (ha : IsGroupLikeElem k a) (x : H) :
    antipode k (antipode k a * x * a) = antipode k a * antipode k x * a := by
  rw [antipode_mul_antidistrib, antipode_mul_antidistrib, ha.antipode_antipode, mul_assoc]

end Ring

section Field

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A nonzero left integral `σ` on a finite-dimensional Hopf algebra over a field determines a
group-like element `a` by `∑ σ x₁ • x₂ = σ x • a`. -/
theorem exists_isGroupLikeElem_lid_rTensor_comul {σ : Module.Dual k H} (hσ0 : σ ≠ 0)
    (hσ : ∀ z : H, TensorProduct.rid k H (σ.lTensor H (comul z)) = σ z • (1 : H)) :
    ∃ a : H, IsGroupLikeElem k a ∧
      ∀ x : H, TensorProduct.lid k H (σ.rTensor H (comul x)) = σ x • a := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, σ x₀ = 1 := by
    obtain ⟨y, hy⟩ : ∃ y, σ y ≠ 0 := by
      by_contra h
      exact hσ0 (LinearMap.ext fun y => not_not.1 fun hy => h ⟨y, hy⟩)
    exact ⟨(σ y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩
  set L : H →ₗ[k] H := (TensorProduct.lid k H).toLinearMap ∘ₗ σ.rTensor H ∘ₗ comul with hL
  set a : H := L x₀ with ha
  have happly : ∀ x : H, TensorProduct.lid k H (σ.rTensor H (comul x)) = σ x • a := by
    intro x
    refine Module.eval_apply_injective k (LinearMap.ext fun f => ?_)
    have hconv : f ∘ₗ L = (toConv σ * toConv f : WithConv (H →ₗ[k] k)).ofConv := by
      ext y
      rw [(ℛ k y).convMul_apply, hL]
      simp [← (ℛ k y).eq]
    have hint : ∀ z : H, TensorProduct.rid k H ((f ∘ₗ L).lTensor H (comul z)) =
        (f ∘ₗ L) z • (1 : H) := by
      intro z
      rw [hconv, ← rid_lTensor_comul_rid_lTensor_comul]
      conv_lhs => rw [← (ℛ k z).eq]
      simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, hσ,
        smul_smul, ← Finset.sum_smul, (ℛ k z).convMul_apply]
      simp [mul_comm]
    obtain ⟨c, hc⟩ := leftIntegralOn_eq_smul hσ0 hσ hint
    have h1 := LinearMap.congr_fun hc x₀
    have h2 := LinearMap.congr_fun hc x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, hx₀, mul_one,
      ← ha] at h1 h2
    simp only [Module.Dual.eval_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [mul_comm (σ x), h1]
    exact h2
  refine ⟨a, ⟨?_, ?_⟩, happly⟩
  · have h := congrArg (counit (R := k)) (happly x₀)
    rw [← (ℛ k x₀).eq] at h
    have h2 := congrArg σ (congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq (ℛ k x₀)))
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
      map_smul, smul_eq_mul, one_smul, hx₀] at h h2
    rw [← h, ← h2]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · set Φ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
      (TensorProduct.lid k (H ⊗[k] H)).toLinearMap ∘ₗ σ.rTensor (H ⊗[k] H) with hΦ
    have h := congrArg Φ (coassoc_apply (R := k) x₀)
    rw [← (ℛ k x₀).eq] at h
    simp only [map_sum, hΦ, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul] at h
    have hA : ∀ (t : H ⊗[k] H) (r : H), TensorProduct.lid k (H ⊗[k] H)
        (σ.rTensor (H ⊗[k] H) (TensorProduct.assoc k H H H (t ⊗ₜ[k] r))) =
        TensorProduct.lid k H (σ.rTensor H t) ⊗ₜ[k] r := by
      intro t r
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp [smul_tmul']
      | add u v hu hv => simp [add_tmul, hu, hv]
    simp only [hA, happly] at h
    have hL0 : a = ∑ i ∈ (ℛ k x₀).index, σ ((ℛ k x₀).left i) • (ℛ k x₀).right i := by
      rw [ha, hL]
      simp [← (ℛ k x₀).eq]
    conv_lhs => rw [hL0]
    rw [map_sum]
    simp only [map_smul]
    rw [← h]
    conv_rhs => rw [hL0, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hL0, smul_tmul]

omit [FiniteDimensional k H] in
/-- For a left integral `σ` on `H` with distinguished group-like element `a`, the form
`x ↦ σ (x * a)` is a right integral on `H`. -/
theorem rightIntegralOn_comp_mulRight {σ : Module.Dual k H} {a : H} (ha : IsGroupLikeElem k a)
    (hσa : ∀ x : H, TensorProduct.lid k H (σ.rTensor H (comul x)) = σ x • a) (x : H) :
    TensorProduct.lid k H ((σ ∘ₗ LinearMap.mulRight k a).rTensor H (comul x)) =
      (σ ∘ₗ LinearMap.mulRight k a) x • (1 : H) := by
  have h := hσa (x * a)
  rw [Bialgebra.comul_mul, ha.comul_eq_tmul_self, ← (ℛ k x).eq] at h
  rw [← (ℛ k x).eq]
  simp only [map_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h ⊢
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
  refine ha.isUnit.mul_left_injective ?_
  simpa only [Finset.sum_mul, smul_mul_assoc, one_mul] using h

/-- The mirror image of Radford's formula for the Nakayama automorphism: for a right integral `φ`
on `H`, `φ (v * (∑ α⁻¹ u₁ • u₂)) = φ (S² u * v)`. -/
theorem rightIntegralOn_mul_comm {φ : Module.Dual k H}
    (hφ : ∀ z : H, TensorProduct.lid k H (φ.rTensor H (comul z)) = φ z • (1 : H)) {Λ : H}
    (hΛ0 : Λ ≠ 0) (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) {α : H →ₐ[k] k}
    (hα : ∀ x : H, Λ * x = α x • Λ) (u v : H) :
    φ (v * TensorProduct.lid k H ((α.toLinearMap ∘ₗ antipode k).rTensor H (comul u))) =
      φ (antipode k (antipode k u) * v) := by
  obtain ⟨u, rfl⟩ := (antipode_bijective k H).2 u
  obtain ⟨v, rfl⟩ := (antipode_bijective k H).2 v
  have h := leftIntegralOn_mul_comm (leftIntegralOn_comp_antipode hφ) hΛ0 hΛ hα u v
  simpa [antipode_mul_antidistrib, antipode_rid_lTensor_comul] using h

/-- A nonzero right integral `φ` on a finite-dimensional Hopf algebra over a field determines a
group-like element `g` by `∑ φ x₂ • x₁ = φ x • g`. -/
theorem exists_isGroupLikeElem_rid_lTensor_comul {φ : Module.Dual k H} (hφ0 : φ ≠ 0)
    (hφ : ∀ z : H, TensorProduct.lid k H (φ.rTensor H (comul z)) = φ z • (1 : H)) :
    ∃ g : H, IsGroupLikeElem k g ∧
      ∀ x : H, TensorProduct.rid k H (φ.lTensor H (comul x)) = φ x • g := by
  obtain ⟨a, ha, hσa⟩ := exists_isGroupLikeElem_lid_rTensor_comul
    (σ := φ ∘ₗ antipode k) (fun h => hφ0 (comp_antipode_injective (by simpa using h)))
    (leftIntegralOn_comp_antipode hφ)
  refine ⟨antipode k a, ha.antipode, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := (antipode_bijective k H).2 x
  have h := congrArg (antipode k) (hσa z)
  rw [← (ℛ k z).eq] at h
  rw [comul_antipode_eq_sum _ _ _ (ℛ k z).eq.symm]
  simpa using h

/-- **Radford's formula for the fourth power of the antipode.** With `α` the distinguished
character and `a` the group-like element determined by a nonzero left integral `σ` on `H` through
`∑ σ x₁ • x₂ = σ x • a`: `S⁴ x = S a * (∑ α⁻¹ y₁ • y₂) * a` for `y = ∑ α x₂ • x₁`. -/
theorem antipode_fourth_of_leftIntegralOn {σ : Module.Dual k H} (hσ0 : σ ≠ 0)
    (hσ : ∀ z : H, TensorProduct.rid k H (σ.lTensor H (comul z)) = σ z • (1 : H)) {a : H}
    (ha : IsGroupLikeElem k a)
    (hσa : ∀ x : H, TensorProduct.lid k H (σ.rTensor H (comul x)) = σ x • a) {Λ : H}
    (hΛ0 : Λ ≠ 0) (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) {α : H →ₐ[k] k}
    (hα : ∀ x : H, Λ * x = α x • Λ) (x : H) :
    antipode k (antipode k (antipode k (antipode k x))) =
      antipode k a * TensorProduct.lid k H ((α.toLinearMap ∘ₗ antipode k).rTensor H
        (comul (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul x))))) * a := by
  apply (leftIntegralOn_mulRight_bijective hσ0 hσ).1
  ext w
  simp only [LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.mul_apply_apply]
  have h1 := leftIntegralOn_mul_comm hσ hΛ0 hΛ hα (antipode k (antipode k x)) w
  have h2 := rightIntegralOn_mul_comm (rightIntegralOn_comp_mulRight ha hσa) hΛ0 hΛ hα
    (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul x))) (w * antipode k a)
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc,
    ha.antipode_mul_cancel, mul_one] at h2
  rw [rid_lTensor_comul_antipode_antipode] at h1
  rw [← h1, ← h2, mul_assoc]

/-- **Radford's formula**, with the group-like element `g` determined by a nonzero right
integral `φ` on `H` through `∑ φ x₂ • x₁ = φ x • g`. -/
theorem antipode_fourth_of_rightIntegralOn {φ : Module.Dual k H} (hφ0 : φ ≠ 0)
    (hφ : ∀ z : H, TensorProduct.lid k H (φ.rTensor H (comul z)) = φ z • (1 : H)) {g : H}
    (hg : IsGroupLikeElem k g)
    (hφg : ∀ x : H, TensorProduct.rid k H (φ.lTensor H (comul x)) = φ x • g) {Λ : H}
    (hΛ0 : Λ ≠ 0) (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ) {α : H →ₐ[k] k}
    (hα : ∀ x : H, Λ * x = α x • Λ) (x : H) :
    antipode k (antipode k (antipode k (antipode k x))) =
      g * TensorProduct.lid k H ((α.toLinearMap ∘ₗ antipode k).rTensor H
        (comul (TensorProduct.rid k H (α.toLinearMap.lTensor H (comul x))))) * antipode k g := by
  have h0 : φ ∘ₗ antipode k ≠ 0 := fun h => hφ0 (comp_antipode_injective (by simpa using h))
  have hσa : ∀ z : H, TensorProduct.lid k H ((φ ∘ₗ antipode k).rTensor H (comul z)) =
      (φ ∘ₗ antipode k) z • antipode k g := by
    intro z
    apply antipode_injective k H
    have h := hφg (antipode k z)
    rw [comul_antipode_eq_sum _ _ _ (ℛ k z).eq.symm] at h
    rw [← (ℛ k z).eq]
    simpa [hg.antipode_antipode] using h
  rw [antipode_fourth_of_leftIntegralOn h0 (leftIntegralOn_comp_antipode hφ) hg.antipode hσa
    hΛ0 hΛ hα, hg.antipode_antipode]

/-- An algebra homomorphism from a finite-dimensional Hopf algebra to the ground field has finite
order for the convolution product. -/
theorem exists_convPow_eq_one (α : H →ₐ[k] k) :
    ∃ n : ℕ, 0 < n ∧ (toConv α.toLinearMap : WithConv (H →ₗ[k] k)) ^ n = 1 := by
  have hu : IsUnit (toConv α.toLinearMap : WithConv (H →ₗ[k] k)) :=
    ⟨⟨_, _, toConv_mul_comp_antipode α, toConv_comp_antipode_mul α⟩, rfl⟩
  have : Finite (WithConv (H →ₐ[k] k)) := Finite.of_injective _ WithConv.ofConv_injective
  obtain ⟨m, n, hne, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun i : ℕ => (toConv α : WithConv (H →ₐ[k] k)) ^ i
  wlog hlt : m < n generalizing m n
  · exact this n m hne.symm he.symm (by omega)
  refine ⟨n - m, by omega, (hu.pow m).mul_left_cancel ?_⟩
  have h := congrArg (fun f : WithConv (H →ₐ[k] k) => toConv f.ofConv.toLinearMap) he
  simp only [AlgHom.toLinearMap_convPow] at h
  rw [mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le, ← h]

/-- Radford's formula iterated: if `σ` is a nonzero left integral on `H` with distinguished
group-like element `a`, `α` the distinguished character of a nonzero left integral in `H`, and
`a ^ n = 1`, `α ^ n = 1` for the convolution product, then `S ^ (4 * n) = id`. -/
theorem antipode_iterate_four_mul_eq_id {σ : Module.Dual k H} {a Λ : H} {α : H →ₐ[k] k}
    (hσ0 : σ ≠ 0) (hσ : ∀ z : H, TensorProduct.rid k H (σ.lTensor H (comul z)) = σ z • (1 : H))
    (ha : IsGroupLikeElem k a)
    (hσa : ∀ x : H, TensorProduct.lid k H (σ.rTensor H (comul x)) = σ x • a)
    (hΛ0 : Λ ≠ 0) (hΛ : ∀ x : H, x * Λ = counit (R := k) x • Λ)
    (hα : ∀ x : H, Λ * x = α x • Λ) {n : ℕ} (han : a ^ n = 1)
    (hαn : (toConv α.toLinearMap : WithConv (H →ₗ[k] k)) ^ n = 1) :
    (antipode k : H → H)^[4 * n] = id := by
  set β : H →ₗ[k] k := α.toLinearMap ∘ₗ antipode k with hβ
  set L : WithConv (H →ₗ[k] k) → H → H :=
    fun f y => TensorProduct.lid k H (f.ofConv.rTensor H (comul y)) with hL
  set R : WithConv (H →ₗ[k] k) → H → H :=
    fun f y => TensorProduct.rid k H (f.ofConv.lTensor H (comul y)) with hR
  set F : H → H := fun y => antipode k (antipode k (antipode k (antipode k y))) with hF
  have hstep : ∀ y, F y = antipode k a * L (toConv β) (R (toConv α.toLinearMap) y) * a :=
    antipode_fourth_of_leftIntegralOn hσ0 hσ ha hσa hΛ0 hΛ hα
  have hconj : ∀ (b y : H), IsGroupLikeElem k b →
      F (antipode k b * y * b) = antipode k b * F y * b := by
    intro b y hb
    simp only [hF, antipode_conj_of_isGroupLikeElem hb]
  have hiter : ∀ (n : ℕ) (y : H), F^[n] y = antipode k (a ^ n) *
      L (toConv β ^ n) (R (toConv α.toLinearMap ^ n) y) * a ^ n := by
    intro n
    induction n with
    | zero =>
      intro y
      have hL1 : ∀ z : H, L 1 z = z := fun z => by
        simp [hL, LinearMap.convOne_def]
      have hR1 : ∀ z : H, R 1 z = z := fun z => by
        simp [hR, LinearMap.convOne_def]
      simp [hL1, hR1]
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', ih, hconj _ _ ha.pow, hstep, pow_succ' a,
        antipode_mul_antidistrib]
      have hcomm : R (toConv α.toLinearMap) (L (toConv β ^ n) (R (toConv α.toLinearMap ^ n) y)) =
          L (toConv β ^ n) (R (toConv α.toLinearMap ^ (n + 1)) y) := by
        simp only [hR, hL]
        rw [← lid_rTensor_comul_rid_lTensor_comul, rid_lTensor_comul_rid_lTensor_comul,
          pow_succ']
      have hLL : ∀ z : H, L (toConv β) (L (toConv β ^ n) z) = L (toConv β ^ (n + 1)) z := by
        intro z
        simp only [hL]
        rw [lid_rTensor_comul_lid_rTensor_comul, pow_succ]
      rw [hcomm, hLL]
      simp only [mul_assoc]
  have hβn : (toConv β : WithConv (H →ₗ[k] k)) ^ n = 1 := by
    have hc : Commute (toConv α.toLinearMap) (toConv β) :=
      (toConv_mul_comp_antipode α).trans (toConv_comp_antipode_mul α).symm
    have h := hc.mul_pow n
    rw [toConv_mul_comp_antipode α, one_pow, hαn, one_mul] at h
    exact h.symm
  refine funext fun y => ?_
  rw [Function.iterate_mul]
  have hF4 : ((antipode k : H → H)^[4]) = F := funext fun z => rfl
  rw [hF4, hiter, hβn, hαn, han]
  have h0 := hiter 0 y
  simpa using h0.symm

/-- The antipode of a finite-dimensional Hopf algebra over a field has finite order. -/
theorem exists_antipode_iterate_eq_id (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : ∃ n : ℕ, 0 < n ∧ (antipode k : H → H)^[n] = id := by
  obtain ⟨σ, hσ0, hσ⟩ := exists_leftIntegralOn_ne_zero (k := k) (H := H)
  obtain ⟨a, ha, hσa⟩ := exists_isGroupLikeElem_lid_rTensor_comul hσ0 hσ
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_leftIntegral_ne_zero (k := k) (H := H)
  obtain ⟨α, hα⟩ := exists_algHom_leftIntegral_mul hΛ0 hΛ
  obtain ⟨m, hm, hma⟩ := exists_convPow_eq_one α
  obtain ⟨l, hl, hla⟩ := exists_pow_eq_one_of_isGroupLikeElem ha
  exact ⟨4 * (l * m), by positivity, antipode_iterate_four_mul_eq_id hσ0 hσ ha hσa hΛ0 hΛ hα
    (by rw [pow_mul, hla, one_pow]) (by rw [mul_comm, pow_mul, hma, one_pow])⟩

end Field

end Hopf
