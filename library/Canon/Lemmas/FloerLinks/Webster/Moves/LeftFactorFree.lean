/-
Freeness over the first of two tensor factors.
-/
import Canon.Lemmas.FloerLinks.Webster.CornerFreeness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Freeness over the first of two tensor factors

An idempotent `f₂` of an algebra `A'` over a field puts `A` in `A ⊗ A'`. Elements that are free on
the left over `A ⊗ A'` on pieces `p ⊗ q` and fixed by `f₂` are free on the left over `A` on the
pieces `p`, with one generator for each vector of a basis of `f₂ A' q`.

The intended case has for `A` the algebra of a box and for `f₂` one sequence of appended strands.

## Main definitions

* `FloerLinks.Webster.boxFactor`: the map `a ↦ a ⊗ f₂`.

## Main results

* `FloerLinks.Webster.IsLeftFree.exists_boxFactor`: the freeness.
-/

noncomputable section

universe u v w

open scoped TensorProduct

namespace FloerLinks.Webster

variable {k : Type v} [Field k] {A A' R : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
  [Ring R]

/-- An algebra as the first factor, with an idempotent in the second. -/
def boxFactor {f₂ : A'} (hf₂ : IsIdempotentElem f₂) : A →ₙ+* A ⊗[k] A' where
  toFun a := a ⊗ₜ f₂
  map_zero' := TensorProduct.zero_tmul _ _
  map_add' a b := TensorProduct.add_tmul a b f₂
  map_mul' a b := by rw [Algebra.TensorProduct.tmul_mul_tmul, hf₂.eq]

theorem boxFactor_apply {f₂ : A'} (hf₂ : IsIdempotentElem f₂) (a : A) :
    boxFactor (k := k) hf₂ a = a ⊗ₜ f₂ :=
  rfl

/-- **Freeness over the first factor.** -/
theorem IsLeftFree.exists_boxFactor {j : A ⊗[k] A' →ₙ+* R} {g : R} {ι : Type w} {p : ι → A}
    {q : ι → A'} {x : ι → R} (h : IsLeftFree j g (fun m => p m ⊗ₜ[k] q m) x)
    (hp : ∀ m, IsIdempotentElem (p m)) (hq : ∀ m, IsIdempotentElem (q m)) {f₂ : A'}
    (hf₂ : IsIdempotentElem f₂) :
    ∃ (κ : Type (max u w)) (σ : κ → ι) (y : κ → R),
      IsLeftFree (j.comp (boxFactor hf₂)) g (p ∘ σ) y := by
  classical
  let pr : ι → A' →ₗ[k] A' := fun m =>
    (LinearMap.mulLeft k f₂).comp (LinearMap.mulRight k (q m))
  let V : ι → Submodule k A' := fun m => LinearMap.range (pr m)
  let b := fun m => Module.Basis.ofVectorSpace k (V m)
  let T := fun m => TensorProduct.equivFinsuppOfBasisRight (M := A) (b m)
  let inc : ∀ m, A ⊗[k] V m →ₗ[k] A ⊗[k] A' := fun m => LinearMap.lTensor A (V m).subtype
  have hinj : ∀ m, Function.Injective (inc m) := fun m =>
    Module.Flat.lTensor_preserves_injective_linearMap (V m).subtype (V m).injective_subtype
  have hV : ∀ m (z : V m), f₂ * z.1 = z.1 ∧ z.1 * q m = z.1 := by
    rintro m ⟨_, a, rfl⟩
    refine ⟨?_, ?_⟩
    · show f₂ * (f₂ * (a * q m)) = f₂ * (a * q m)
      rw [← mul_assoc, hf₂.eq]
    · show f₂ * (a * q m) * q m = f₂ * (a * q m)
      rw [mul_assoc, mul_assoc, (hq m).eq]
  let cut : ∀ m, A ⊗[k] A' →ₗ[k] A ⊗[k] V m := fun m =>
    TensorProduct.map (LinearMap.mulRight k (p m)) (pr m).rangeRestrict
  have hcut : ∀ m z, inc m (cut m z) = (1 ⊗ₜ f₂) * z * (p m ⊗ₜ q m) := fun m z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a r =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_assoc f₂]
      rfl
    | add z z' hz hz' => rw [map_add, map_add, hz, hz', mul_add, add_mul]
  have hfix : ∀ m z i, T m (cut m z) i * p m = T m (cut m z) i := fun m z i => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a r =>
      show T m ((a * p m) ⊗ₜ (pr m).rangeRestrict r) i * p m =
        T m ((a * p m) ⊗ₜ (pr m).rangeRestrict r) i
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, smul_mul_assoc, mul_assoc,
        (hp m).eq]
    | add z z' hz hz' => rw [map_add, map_add, Finsupp.add_apply, add_mul, hz, hz']
  let y : (Σ m, Module.Basis.ofVectorSpaceIndex k (V m)) → R := fun mi =>
    j (p mi.1 ⊗ₜ[k] ((b mi.1) mi.2).1) * x mi.1
  have hterm : ∀ m i a, a * p m = a →
      j.comp (boxFactor hf₂) a * y ⟨m, i⟩ = j (a ⊗ₜ[k] ((b m) i).1) * x m := fun m i a ha => by
    show j (a ⊗ₜ[k] f₂) * (j (p m ⊗ₜ[k] ((b m) i).1) * x m) = _
    rw [← mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ha, (hV m _).1]
  have hsum : ∀ m (d : Module.Basis.ofVectorSpaceIndex k (V m) →₀ A), (∀ i, d i * p m = d i) →
      (d.sum fun i a => j.comp (boxFactor hf₂) a * y ⟨m, i⟩) =
        j (inc m ((T m).symm d)) * x m := fun m d hd => by
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, map_finsuppSum, map_finsuppSum,
      Finsupp.sum_mul]
    exact Finsupp.sum_congr fun i _ => hterm m i _ (hd i)
  refine ⟨_, Sigma.fst, y, ⟨fun mi => hp mi.1, fun mi => ?_, fun mi => ?_, fun z h₁ h₂ => ?_,
    fun c hc hs => ?_⟩⟩
  · show j _ * x mi.1 * g = _
    rw [mul_assoc, h.mul_right]
  · exact (hterm mi.1 mi.2 _ (hp mi.1).eq)
  · have h₁' : j (1 ⊗ₜ[k] f₂) * z = z := h₁
    have hz : j 1 * z = z := by rw [← h₁', ← mul_assoc, ← map_mul, one_mul]
    let S := (h.coeff z).support
    let d : (Σ m, Module.Basis.ofVectorSpaceIndex k (V m)) →₀ A :=
      ∑ m ∈ S, (T m (cut m (h.coeff z m))).mapDomain
        (Sigma.mk (β := fun m => Module.Basis.ofVectorSpaceIndex k (V m)) m)
    have hd : ∀ mi, d mi = T mi.1 (cut mi.1 (h.coeff z mi.1)) mi.2 := by
      rintro ⟨m, i⟩
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m]
      · exact Finsupp.mapDomain_apply sigma_mk_injective _ _
      · intro m' _ hne
        exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i', e⟩ => hne (congrArg Sigma.fst e)
      · intro hm
        simp [Finsupp.notMem_support_iff.1 hm]
    refine ⟨d, fun mi => by rw [hd]; exact hfix _ _ _, ?_⟩
    rw [← Finsupp.sum_finsetSum_index (fun mi => by simp) (fun mi a a' => by rw [map_add, add_mul])]
    refine (Finset.sum_congr rfl fun m _ => ?_).trans (h.sum_coeff hz h₂)
    rw [Finsupp.sum_mapDomain_index (fun mi => by simp) (fun mi a a' => by rw [map_add, add_mul]),
      hsum m _ (hfix m _), LinearEquiv.symm_apply_apply, hcut, mul_assoc _ _ (p m ⊗ₜ q m),
      h.coeff_fix, ← h.coeff_mul hz h₂, h₁']
  · let e : ι →₀ A ⊗[k] A' := Finsupp.onFinset c.splitSupport
      (fun m => inc m ((T m).symm (c.split m))) fun m hm => by
        by_contra h0
        exact hm (by simp [show c.split m = 0 from by_contra fun hne => h0
          ((Finsupp.mem_splitSupport_iff_nonzero c m).2 hne)])
    have hfixe : ∀ m, e m * (p m ⊗ₜ q m) = e m := fun m => by
      show inc m ((T m).symm (c.split m)) * _ = inc m _
      rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, map_finsuppSum, Finsupp.sum_mul]
      refine Finsupp.sum_congr fun i _ => ?_
      show ((c.split m i) ⊗ₜ[k] ((b m) i).1) * (p m ⊗ₜ q m) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, (hV m _).2, Finsupp.split_apply,
        show c ⟨m, i⟩ * p m = c ⟨m, i⟩ from hc ⟨m, i⟩]
      rfl
    have he : e = 0 := by
      refine h.eq_zero e hfixe ?_
      rw [Finsupp.sum_of_support_subset e Finsupp.support_onFinset_subset _ fun m _ => by simp]
      rw [← hs, Finsupp.sigma_sum]
      exact Finset.sum_congr rfl fun m _ => (hsum m (c.split m) fun i => by
        rw [Finsupp.split_apply]; exact hc ⟨m, i⟩).symm
    refine Finsupp.ext fun ⟨m, i⟩ => ?_
    have h0 : inc m ((T m).symm (c.split m)) = 0 := DFunLike.congr_fun he m
    have h1 : c.split m = 0 := (T m).symm.injective
      ((hinj m (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
    simpa [Finsupp.split_apply] using DFunLike.congr_fun h1 i

end FloerLinks.Webster

end
