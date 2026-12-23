/-
A criterion for a subspace of an enveloping algebra to vanish.
-/
import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Detecting elements of an enveloping algebra by contractions of the coproduct

Let `p : U(g) → g` be a linear map with `p 1 = 0` and `p x = x` for `x` in `g`, over a field of
characteristic zero.  A subspace of `U(g)` that meets the scalars in `0` and is stable under the
contractions `u ↦ (φ ∘ p ⊗ id) Δ u`, `φ` a linear form on `g`, is zero: on products of `n + 1`
elements of `g`, multiplying `(p ⊗ id) Δ u` out gives `(n + 1) u` up to shorter products.  A
representation of `g` by traceless faithful operators gives such a map `p`, so that its tensor
powers separate the elements of `U(g)`.

* `UniversalEnvelopingAlgebra.eq_bot_of_contraction_mem`: the criterion.
-/

noncomputable section

open TensorProduct Pointwise

namespace UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k g : Type*} [Field k] [LieRing g] [LieAlgebra k g]

variable (k g) in
/-- The enveloping algebra `U(g)`, abbreviated. -/
abbrev Env := UniversalEnvelopingAlgebra k g

/-- The span of `1` and the elements of the Lie algebra. -/
def shortSpan : Submodule k (Env k g) :=
  1 ⊔ LinearMap.range (ι k : g →ₗ⁅k⁆ (Env k g)).toLinearMap

/-- The contraction of the coproduct by a linear form on `U(g)`. -/
def contraction (ψ : (Env k g) →ₗ[k] k) : (Env k g) →ₗ[k] (Env k g) :=
  (TensorProduct.lid k (Env k g)).toLinearMap ∘ₗ ψ.rTensor (Env k g) ∘ₗ (hopfAlgebra.comul k
      g).toLinearMap

/-- The product of the two legs of `(p ⊗ id) Δ`. -/
def eulerMap (p : (Env k g) →ₗ[k] g) : (Env k g) →ₗ[k] (Env k g) :=
  LinearMap.mul' k (Env k g) ∘ₗ ((ι k : g →ₗ⁅k⁆ (Env k g)).toLinearMap ∘ₗ p).rTensor (Env k g) ∘ₗ
    (hopfAlgebra.comul k g).toLinearMap

/-- The tensors with second leg in a subspace. -/
def secondLeg (P : Submodule k (Env k g)) : Submodule k ((Env k g) ⊗[k] (Env k g)) :=
  LinearMap.range (P.subtype.lTensor (Env k g))

/-- Tensors with second leg in `P` are mapped into `Q` by a linear map that does so on pure
tensors. -/
theorem map_mem_of_mem_secondLeg {P : Submodule k (Env k g)} {M : Type*} [AddCommGroup M] [Module k
    M]
    {Q : Submodule k M} (f : (Env k g) ⊗[k] (Env k g) →ₗ[k] M) (hf : ∀ a, ∀ b ∈ P, f (a ⊗ₜ b) ∈ Q)
    {t : (Env k g) ⊗[k] (Env k g)} (ht : t ∈ secondLeg P) : f t ∈ Q := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact hf a b b.2
  | add x y hx hy => rw [map_add, map_add]; exact Q.add_mem hx hy

/-- A pure tensor with second leg in `P`. -/
theorem tmul_mem_secondLeg {P : Submodule k (Env k g)} (a : Env k g) {b : (Env k g)} (hb : b ∈ P) :
    a ⊗ₜ[k] b ∈ secondLeg P :=
  ⟨a ⊗ₜ ⟨b, hb⟩, rfl⟩

/-- A larger subspace gives more tensors. -/
theorem secondLeg_mono {P Q : Submodule k (Env k g)} (h : P ≤ Q) : secondLeg P ≤ secondLeg Q :=
  fun _ ht => map_mem_of_mem_secondLeg LinearMap.id (fun a _ hb => tmul_mem_secondLeg a (h hb)) ht

variable (p : UniversalEnvelopingAlgebra k g →ₗ[k] g) (hp1 : p 1 = 0)
  (hpι : ∀ x : g, p (ι k x) = x)
include hp1 hpι

/-- On products of at most `n + 1` elements the coproduct is `1 ⊗ u` up to tensors whose second
leg is shorter, and the multiplied contraction is `(n + 1) u` up to shorter products. -/
theorem comul_sub_mem_and_eulerMap_sub_mem :
    ∀ (n : ℕ) (u : Env k g), u ∈ (shortSpan : Submodule k (Env k g)) ^ (n + 1) →
      hopfAlgebra.comul k g u - 1 ⊗ₜ u ∈ secondLeg ((shortSpan : Submodule k (Env k g)) ^ n) ∧
        eulerMap p u - (n + 1 : k) • u ∈ (shortSpan : Submodule k (Env k g)) ^ n := by
  intro n
  induction n with
  | zero =>
    intro u hu
    rw [pow_one] at hu
    obtain ⟨a, ha, b, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 ha
    simp only [LieHom.coe_toLinearMap] at hu ⊢
    rw [pow_zero]
    refine ⟨?_, Submodule.mem_one.2 ⟨-c, ?_⟩⟩
    · have e : hopfAlgebra.comul k g (algebraMap k (Env k g) c + ι k x) -
          1 ⊗ₜ (algebraMap k (Env k g) c + ι k x) = ι k x ⊗ₜ 1 := by
        rw [map_add, AlgHom.commutes, hopfAlgebra.comul_ι, tmul_add,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, tmul_smul,
          Algebra.TensorProduct.one_def]
        abel
      exact e ▸ tmul_mem_secondLeg _ (Submodule.one_le.1 le_rfl)
    · have hc : eulerMap p (algebraMap k (Env k g) c + ι k x) = ι k x := by
        simp only [eulerMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_add,
          hopfAlgebra.comul_ι, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
          Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, hp1, hpι, map_zero,
          LieHom.coe_toLinearMap, zero_tmul, smul_zero, zero_add, add_zero, LinearMap.mul'_apply,
          mul_one]
      rw [hc, map_neg, Nat.cast_zero, zero_add, one_smul]
      abel
  | succ n ih =>
    intro u hu
    rw [pow_succ'] at hu
    refine Submodule.mul_induction_on hu (fun t ht r hr => ?_) fun a b ha hb => ?_
    · obtain ⟨a, ha, b, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 ht
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 ha
      simp only [LieHom.coe_toLinearMap]
      obtain ⟨h1, h2⟩ := ih r hr
      have hle : (shortSpan : Submodule k (Env k g)) ^ n ≤ shortSpan ^ (n + 1) :=
        pow_le_pow_right' le_sup_left n.le_succ
      have hx : ∀ {m : ℕ} {v : (Env k g)}, v ∈ (shortSpan : Submodule k (Env k g)) ^ m →
          ∀ y : g, ι k y * v ∈ (shortSpan : Submodule k (Env k g)) ^ (m + 1) := fun {m v} hv y => by
        rw [pow_succ']
        exact Submodule.mul_mem_mul (Submodule.mem_sup_right ⟨y, rfl⟩) hv
      set D := hopfAlgebra.comul k g r - 1 ⊗ₜ r with hD
      have hcx : hopfAlgebra.comul k g (ι k x * r) - 1 ⊗ₜ (ι k x * r) =
          ι k x ⊗ₜ r + ((ι k x ⊗ₜ 1) * D + (1 ⊗ₜ ι k x) * D) := by
        rw [map_mul, hopfAlgebra.comul_ι, hD, add_mul, mul_sub, mul_sub,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, one_mul]
        abel
      have hE : ∀ v : (Env k g), eulerMap p v = LinearMap.mul' k (Env k g)
          (((ι k : g →ₗ⁅k⁆ (Env k g)).toLinearMap ∘ₗ p).rTensor (Env k g) (hopfAlgebra.comul k g
              v)) :=
        fun v => rfl
      refine ⟨?_, ?_⟩
      · rw [add_mul, map_add, tmul_add, ← Algebra.smul_def, map_smul, tmul_smul, add_sub_add_comm,
          ← smul_sub, hcx]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (secondLeg_mono hle h1))
          (Submodule.add_mem _ (tmul_mem_secondLeg _ hr) (Submodule.add_mem _ ?_ ?_))
        · exact map_mem_of_mem_secondLeg (LinearMap.mulLeft k _)
            (fun a' b' hb' => by
              rw [LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
              exact tmul_mem_secondLeg _ (hle hb')) h1
        · exact map_mem_of_mem_secondLeg (LinearMap.mulLeft k _)
            (fun a' b' hb' => by
              rw [LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul]
              exact tmul_mem_secondLeg _ (hx hb' x)) h1
      · have key : ∀ s ∈ secondLeg ((shortSpan : Submodule k (Env k g)) ^ n),
            (LinearMap.mul' k (Env k g) ∘ₗ ((ι k : g →ₗ⁅k⁆ (Env k g)).toLinearMap ∘ₗ p).rTensor
                (Env k g) ∘ₗ
              LinearMap.mulLeft k (ι k x ⊗ₜ (1 : Env k g) + 1 ⊗ₜ ι k x) -
              LinearMap.mulLeft k (ι k x) ∘ₗ LinearMap.mul' k (Env k g) ∘ₗ
                ((ι k : g →ₗ⁅k⁆ (Env k g)).toLinearMap ∘ₗ p).rTensor (Env k g)) s ∈
              (shortSpan : Submodule k (Env k g)) ^ (n + 1) := by
          refine fun s => map_mem_of_mem_secondLeg _ fun a' b' hb' => ?_
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, add_mul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add, LinearMap.rTensor_tmul,
            LinearMap.mul'_apply]
          have e : ι k (p a') * (ι k x * b') - ι k x * (ι k (p a') * b') =
              ι k ⁅p a', x⁆ * b' := by
            rw [LieHom.map_lie, Ring.lie_def, sub_mul, mul_assoc, mul_assoc]
          rw [add_sub_assoc]
          exact Submodule.add_mem _ (hx hb' _) (e ▸ hx hb' _)
        have hone : ∀ v : (Env k g), LinearMap.mul' k (Env k g) (((ι k : g →ₗ⁅k⁆ (Env k
            g)).toLinearMap ∘ₗ p).rTensor (Env k g)
            ((1 : Env k g) ⊗ₜ v)) = 0 := fun v => by simp [hp1]
        have hxr : eulerMap p (ι k x * r) - (n + 1 + 1 : k) • (ι k x * r) ∈
            (shortSpan : Submodule k (Env k g)) ^ (n + 1) := by
          have h3 := key D h1
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply] at h3
          have e1 : eulerMap p (ι k x * r) = ι k x * r + LinearMap.mul' k (Env k g)
              (((ι k : g →ₗ⁅k⁆ (Env k g)).toLinearMap ∘ₗ p).rTensor (Env k g)
                ((ι k x ⊗ₜ (1 : Env k g) + 1 ⊗ₜ ι k x) * D)) := by
            rw [hE, ← sub_add_cancel (hopfAlgebra.comul k g (ι k x * r)) (1 ⊗ₜ (ι k x * r)), hcx,
              add_mul, map_add, map_add, map_add, map_add, hone, add_zero]
            simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mul'_apply, hpι,
              LieHom.coe_toLinearMap]
          have e2 : eulerMap p r = LinearMap.mul' k (Env k g)
              (((ι k : g →ₗ⁅k⁆ (Env k g)).toLinearMap ∘ₗ p).rTensor (Env k g) D) := by
            rw [hE, hD, map_sub, map_sub, hone, sub_zero]
          rw [← e2] at h3
          have h4 := Submodule.add_mem _ h3 (hx h2 x)
          rw [mul_sub (ι k x) (eulerMap p r), mul_smul_comm] at h4
          rw [e1, add_smul, one_smul]
          convert h4 using 1
          abel
        rw [add_mul, ← Algebra.smul_def, map_add, map_smul, smul_add, Nat.cast_succ,
          add_sub_add_comm, smul_comm (n + 1 + 1 : k) c, ← smul_sub]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) hxr
        rw [add_smul _ (1 : k), one_smul, ← sub_sub]
        exact Submodule.sub_mem _ (hle h2) hr
    · exact ⟨by rw [map_add, tmul_add, add_sub_add_comm]; exact Submodule.add_mem _ ha.1 hb.1,
        by rw [map_add, smul_add, add_sub_add_comm]; exact Submodule.add_mem _ ha.2 hb.2⟩

omit hp1 hpι in
/-- Every element of the enveloping algebra lies in a power of the span of `1` and `g`. -/
theorem exists_mem_shortSpan_pow (u : Env k g) :
    ∃ n, u ∈ (shortSpan : Submodule k (Env k g)) ^ n := by
  induction u using hopfAlgebra.induction k g with
  | hr r => exact ⟨0, by rw [pow_zero]; exact Submodule.mem_one.2 ⟨r, rfl⟩⟩
  | hι x => exact ⟨1, by rw [pow_one]; exact Submodule.mem_sup_right ⟨x, rfl⟩⟩
  | hmul a b ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨n + m, by rw [pow_add]; exact Submodule.mul_mem_mul hn hm⟩
  | hadd a b ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    have h1 : (1 : Submodule k (Env k g)) ≤ shortSpan := le_sup_left
    exact ⟨max n m, Submodule.add_mem _
      (SetLike.le_def.1 (pow_le_pow_right' h1 (le_max_left n m)) hn)
      (SetLike.le_def.1 (pow_le_pow_right' h1 (le_max_right n m)) hm)⟩

/-- In characteristic zero a subspace of `U(g)` that meets the scalars only in `0` and is stable
under the contractions by `φ ∘ p` is zero. -/
theorem eq_bot_of_contraction_mem [CharZero k] (D : Submodule k (Env k g))
    (hD1 : ∀ c : k, algebraMap k (Env k g) c ∈ D → c = 0)
    (hD : ∀ u ∈ D, ∀ φ : g →ₗ[k] k, contraction (φ ∘ₗ p) u ∈ D) : D = ⊥ := by
  have key : ∀ (n : ℕ) (u : Env k g), u ∈ (shortSpan : Submodule k (Env k g)) ^ n → u ∈ D → u = 0
      := by
    intro n
    induction n with
    | zero =>
      intro u hu hD'
      rw [pow_zero] at hu
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hu
      rw [hD1 c hD', map_zero]
    | succ n ih =>
      intro u hu hD'
      obtain ⟨h1, h2⟩ := comul_sub_mem_and_eulerMap_sub_mem p hp1 hpι n u hu
      set y := p.rTensor (Env k g) (hopfAlgebra.comul k g u)
      have hφ : ∀ φ : g →ₗ[k] k,
          TensorProduct.lid k (Env k g) (φ.rTensor (Env k g) y) = contraction (φ ∘ₗ p) u := fun φ
              => by
        simp [y, contraction, LinearMap.rTensor_comp]
      have hy : y = 0 := by
        let b := Module.Free.chooseBasis k g
        refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
        rw [TensorProduct.equivFinsuppOfBasisLeft_apply, map_zero, Finsupp.zero_apply, hφ]
        refine ih _ ?_ (hD u hD' _)
        have h3 : TensorProduct.lid k (Env k g) ((b.coord i ∘ₗ p).rTensor (Env k g)
            (hopfAlgebra.comul k g u - 1 ⊗ₜ u)) ∈ (shortSpan : Submodule k (Env k g)) ^ n :=
          map_mem_of_mem_secondLeg
            ((TensorProduct.lid k (Env k g)).toLinearMap ∘ₗ (b.coord i ∘ₗ p).rTensor (Env k g))
            (fun a c hc => by simpa using Submodule.smul_mem _ _ hc) h1
        simpa [contraction, hp1] using h3
      have hE : eulerMap p u = 0 := by
        have e : eulerMap p u = LinearMap.mul' k (Env k g) ((ι k : g →ₗ⁅k⁆ (Env k
            g)).toLinearMap.rTensor (Env k g) y) := by
          simp [eulerMap, y, LinearMap.rTensor_comp]
        rw [e, hy, map_zero, map_zero]
      rw [hE, zero_sub] at h2
      have hne : (n + 1 : k) ≠ 0 := Nat.cast_add_one_ne_zero n
      have hu' : u ∈ (shortSpan : Submodule k (Env k g)) ^ n := by
        rw [← inv_smul_smul₀ hne u]
        exact Submodule.smul_mem _ _ (neg_mem_iff.1 h2)
      exact ih u hu' hD'
  refine (Submodule.eq_bot_iff D).2 fun u hu => ?_
  obtain ⟨n, hn⟩ := exists_mem_shortSpan_pow u
  exact key n u hn hu

end UniversalEnvelopingAlgebra

end
