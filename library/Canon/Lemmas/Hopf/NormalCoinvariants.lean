/-
The coinvariants of a quotient by the augmentation ideal of a finite-dimensional Hopf subalgebra.
-/
import Canon.RingTheory.HopfAlgebra.HopfSubalgebra
import Canon.Lemmas.Hopf.SubalgebraHopf
import Canon.Lemmas.Hopf.LarsonSweedler

/-!
# Coinvariants of the quotient by a finite-dimensional Hopf subalgebra

Let `K` be a finite-dimensional Hopf subalgebra of a Hopf algebra `H` over a field and `f` a
linear map out of `H`, surjective, with `f y = ε y • f 1` on `K` and with kernel inside the span
of the `y a`, `y` in the augmentation ideal of `K`.  Then `∑ x₁ ⊗ f x₂ = x ⊗ f 1` holds exactly
for the `x` in `K`.

The Frobenius form of an integral of `K` gives a retraction `p : H → K` that is linear for the
left multiplications by `K`.  The map `a ↦ ∑ S a₁ * p a₂` vanishes on the kernel of `f`, so it
factors through `f`, and applied to the second factor of `∑ x₁ ⊗ f x₂` it gives back `p x`.

* `HopfAlgebra.IsHopfSubalgebra.exists_linearMap_mul_left`: the retraction.
* `HopfAlgebra.IsHopfSubalgebra.lTensor_comul_eq_tmul_iff_mem`: the coinvariants.
-/

open Coalgebra
open scoped TensorProduct

namespace HopfAlgebra

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {K : Subalgebra k H}

/-- A finite-dimensional Hopf subalgebra `K` has a linear map `p : H → H` with values in `K`
that fixes `1` and commutes with the left multiplications by elements of `K`. -/
theorem IsHopfSubalgebra.exists_linearMap_mul_left (hK : IsHopfSubalgebra K)
    [FiniteDimensional k K] :
    ∃ p : H →ₗ[k] H, (∀ a, p a ∈ K) ∧ p 1 = 1 ∧ ∀ y ∈ K, ∀ a, p (y * a) = y * p a := by
  have hΔ : ∀ x : K, comul (R := k) (x : H) ∈ (K.tensorVal (K := k)).range := fun x => by
    obtain ⟨y, hy⟩ := hK.comul_mem x x.2
    refine ⟨y, ?_⟩
    rw [← hy]
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have hε : ∀ x : K, counit (R := k) (x : H) ∈ (algebraMap k k).range := fun x => ⟨_, rfl⟩
  have hS : ∀ x : K, antipode k (x : H) ∈ K := fun x => hK.antipode_mem x x.2
  let := K.hopfAlgebraOfFractionRing hΔ hε hS
  obtain ⟨φ, hφ0, hφ⟩ := Hopf.exists_rightIntegralOn_ne_zero (k := k) (H := K)
  set e := LinearEquiv.ofBijective _ (Hopf.mulRight_apply_bijective hφ0 hφ) with he
  have he' : ∀ u z : K, e u z = φ (z * u) := fun _ _ => rfl
  obtain ⟨π, hπ⟩ := K.val.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  let T : H →ₗ[k] Module.Dual k K :=
    K.val.toLinearMap.dualMap ∘ₗ ((LinearMap.mul k H).compr₂ (φ ∘ₗ π)).flip
  have hT : ∀ (a : H) (z : K), T a z = φ (π ((z : H) * a)) := fun _ _ => rfl
  refine ⟨K.val.toLinearMap ∘ₗ e.symm.toLinearMap ∘ₗ T, fun a => (e.symm (T a)).2, ?_,
    fun y hy a => ?_⟩
  · suffices e.symm (T 1) = 1 from congrArg Subtype.val this
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun z => ?_
    rw [hT, he', mul_one, mul_one]
    exact congrArg φ (LinearMap.congr_fun hπ z)
  · suffices e.symm (T (y * a)) = ⟨y, hy⟩ * e.symm (T a) from congrArg Subtype.val this
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun z => ?_
    rw [hT, he', ← mul_assoc (z : H) y a, ← mul_assoc z ⟨y, hy⟩ (e.symm (T a)), ← he',
      LinearEquiv.apply_symm_apply, hT]
    rfl

/-- For a finite-dimensional Hopf subalgebra `K` and a surjective linear map `f` that is the
counit on `K` and whose kernel is spanned by the `y * a`, `y ∈ K` with `ε y = 0`, the elements
`x` with `∑ x₁ ⊗ f x₂ = x ⊗ f 1` are the elements of `K`. -/
theorem IsHopfSubalgebra.lTensor_comul_eq_tmul_iff_mem (hK : IsHopfSubalgebra K)
    [FiniteDimensional k K] {B : Type*} [AddCommGroup B] [Module k B] (f : H →ₗ[k] B)
    (hf : Function.Surjective f) (hfK : ∀ y ∈ K, f y = counit (R := k) y • f 1)
    (hker : ∀ a, f a = 0 → a ∈ Submodule.span k
      {w | ∃ y ∈ {y | y ∈ K ∧ counit (R := k) y = 0}, ∃ b, w = y * b}) (x : H) :
    f.lTensor H (comul x) = x ⊗ₜ[k] f 1 ↔ x ∈ K := by
  constructor
  · intro hx
    obtain ⟨p, hp, hp1, hpK⟩ := hK.exists_linearMap_mul_left
    set q : H →ₗ[k] H :=
      LinearMap.mul' k H ∘ₗ TensorProduct.map (antipode k) p ∘ₗ comul with hq
    have hq0 : ∀ y ∈ K, ∀ a, q (y * a) = counit (R := k) y • q a := by
      intro y hy a
      obtain ⟨u, hu⟩ := hK.comul_mem y hy
      have h1 : ∀ c d : H, LinearMap.mul' k H (TensorProduct.map (antipode k) p
          (comul y * (c ⊗ₜ[k] d))) =
            antipode k c * LinearMap.mul' k H ((antipode k).rTensor H (comul y)) * p d := by
        intro c d
        rw [← hu]
        clear hu
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, add_mul, mul_add, hu, hv]
        | tmul b b' => simp [antipode_mul_antidistrib, hpK _ b'.2, mul_assoc]
      simp only [hq, LinearMap.comp_apply, Bialgebra.comul_mul]
      induction (comul (R := k) a) using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [mul_add, map_add, smul_add, hs, ht]
      | tmul c d =>
        rw [h1, mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one]
        simp
    have hqker : ∀ a, f a = 0 → q a = 0 := by
      intro a ha
      have hmem := hker a ha
      clear ha
      induction hmem using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨y, ⟨hy, hy0⟩, b, rfl⟩ := hw
        rw [hq0 y hy, hy0, zero_smul]
      | zero => exact map_zero q
      | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
      | smul c w _ hw => rw [map_smul, hw, smul_zero]
    obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
    have hqs : (q ∘ₗ s) ∘ₗ f = q := LinearMap.ext fun a => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
      refine hqker _ ?_
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs (f a)
    have hq1 : q 1 = 1 := by simp [hq, Algebra.TensorProduct.one_def, hp1]
    have h2 : LinearMap.mul' k H ((q ∘ₗ s).lTensor H (f.lTensor H (comul x))) = p x := by
      rw [← LinearMap.lTensor_comp_apply, hqs]
      have h3 : LinearMap.mul' k H ∘ₗ q.lTensor H =
          (LinearMap.mul' k H ∘ₗ (LinearMap.mul' k H ∘ₗ
            TensorProduct.map (antipode k) p).lTensor H) ∘ₗ comul.lTensor H := by
        rw [LinearMap.comp_assoc, ← LinearMap.lTensor_comp, LinearMap.comp_assoc]
      have h4 : (LinearMap.mul' k H ∘ₗ (LinearMap.mul' k H ∘ₗ
            TensorProduct.map (antipode k) p).lTensor H) ∘ₗ
            (TensorProduct.assoc k H H H).toLinearMap =
          LinearMap.mul' k H ∘ₗ
            TensorProduct.map (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H) p := by
        ext a b c
        simp [mul_assoc]
      rw [← LinearMap.comp_apply, h3, LinearMap.comp_apply, ← coassoc_apply]
      refine (LinearMap.congr_fun h4 _).trans ?_
      have h5 : LinearMap.mul' k H ∘ₗ
            TensorProduct.map (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H) p ∘ₗ
            comul.rTensor H =
          p ∘ₗ (TensorProduct.lid k H).toLinearMap ∘ₗ counit.rTensor H := by
        ext a b
        simp [mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one]
      refine (LinearMap.congr_fun h5 (comul x)).trans ?_
      simp
    rw [hx] at h2
    have h6 : q (s (f 1)) = q 1 := LinearMap.congr_fun hqs 1
    simp [h6, hq1] at h2
    exact h2 ▸ hp x
  · intro hx
    obtain ⟨u, hu⟩ := hK.comul_mem x hx
    have h : f.lTensor H (comul x) =
        TensorProduct.rid k H (counit.lTensor H (comul x)) ⊗ₜ[k] f 1 := by
      rw [← hu]
      clear hu
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
      | tmul b b' => simp [hfK _ b'.2, TensorProduct.smul_tmul]
    rw [h]
    simp

end HopfAlgebra
