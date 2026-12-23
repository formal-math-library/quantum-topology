/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConfigurationSection
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Exponents
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Scaling
import Canon.OblomkovRozansky.Convolution
import Mathlib.Algebra.Polynomial.Reverse

/-!
# The weights in a convolution are bounded above

The scaling of the matrices of a configuration has weights that are bounded above in the convolution
of two factorizations with finite-dimensional representations: it acts on the values of the forms on
a fibre, and on their coefficients by polynomials in the inverse of the parameter.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_lowest_convolutionObj`: the bound.
* `FurtherNotions.OblomkovRozansky.lowest_trivialise_eq_bot`: it remains if `GL n` is made to act
  trivially.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherNotions.OblomkovRozansky

/-- A polynomial in the inverse of the variable is no product of a positive power of it and a nonzero
polynomial. -/
theorem eq_zero_of_zpow_mul {p q : ℂ → ℂ} (hp : p ∈ polyRing) (hq : q ∈ polyRing) {a b : ℤ}
    (hab : b < a) (h : ∀ s : ℂˣ, (s : ℂ) ^ a * p s = (s : ℂ) ^ b * q (s : ℂ)⁻¹) : p 1 = 0 := by
  obtain ⟨P, hP⟩ := exists_polynomial hp
  obtain ⟨Q, hQ⟩ := exists_polynomial hq
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  have key : Polynomial.X ^ (Q.natDegree + (k + 1)) * P = Q.reverse := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun j : ℕ => ((j + 1 : ℕ) : ℂ)) (fun a b hab => by simpa using hab) fun j => ?_)
    have hj : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.succ_ne_zero
    generalize ((j + 1 : ℕ) : ℂ) = s at hj
    have h₁ := h (Units.mk0 s hj)
    rw [Units.val_mk0, hP, hQ, zpow_add₀ hj, zpow_add_one₀ hj, mul_assoc, mul_assoc] at h₁
    let := invertibleOfNonzero (inv_ne_zero hj)
    have h₂ := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) s⁻¹ Q
    rw [invOf_eq_inv, inv_inv, Polynomial.eval₂_id, Polynomial.eval₂_id,
      ← mul_left_cancel₀ (zpow_ne_zero b hj) h₁, inv_pow,
      mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hj)] at h₂
    show Polynomial.eval s _ = Polynomial.eval s _
    rw [h₂, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zpow_natCast]
    ring
  have hP0 : P = 0 := by
    by_contra hne
    have h₁ := congrArg Polynomial.natDegree key
    have h₂ := Q.reverse_natDegree_le
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hne,
      Polynomial.natDegree_X_pow] at h₁
    omega
  rw [hP, hP0, Polynomial.eval_zero]

variable {n ℓ : ℕ}

/-- Along the scaling of the matrices a regular function on the group is a power of the parameter
times a polynomial in its inverse. -/
theorem exists_zpow_mul_inv {R₀ : Subalgebra ℂ (GL (Fin n) ℂ → ℂ)}
    {f : EquivGroup (GL (Fin n) ℂ) n ℓ → ℂ} (hf : f ∈ equivGroupRing R₀ n ℓ) :
    ∃ (k : ℕ), ∃ p ∈ polyRing, ∀ s : ℂˣ,
      f (strongIncl _ n ℓ (scaling n ℓ s)) = (s : ℂ) ^ k * p (s : ℂ)⁻¹ := by
  have key : ∀ g ∈ laurentSpan 1, ∃ (k : ℕ), ∃ p ∈ polyRing, ∀ s : ℂˣ,
      g (fun _ => s) = (s : ℂ) ^ k * p (s : ℂ)⁻¹ := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ν, rfl⟩ := hx
      refine ⟨(ν 0).toNat, _, polyRing.pow_mem id_mem_polyRing (-ν 0).toNat, fun s => ?_⟩
      have h : (s : ℂ) ^ ν 0 = s ^ (ν 0).toNat * (s : ℂ)⁻¹ ^ (-ν 0).toNat := by
        rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← div_eq_mul_inv, ← zpow_sub₀ s.ne_zero,
          Int.toNat_sub_toNat_neg]
      simpa using h
    | zero => exact ⟨0, 0, polyRing.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, p, hp, ep⟩ := hx
      obtain ⟨l, q, hq, eq⟩ := hy
      refine ⟨k + l, _, polyRing.add_mem (polyRing.mul_mem (polyRing.pow_mem id_mem_polyRing l) hp)
        (polyRing.mul_mem (polyRing.pow_mem id_mem_polyRing k) hq), fun s => ?_⟩
      have h₁ := mul_inv_cancel₀ (pow_ne_zero k s.ne_zero)
      have h₂ := mul_inv_cancel₀ (pow_ne_zero l s.ne_zero)
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ep, eq, inv_pow, pow_add]
      linear_combination (-(s : ℂ) ^ k * p (s : ℂ)⁻¹) * h₂ - (s : ℂ) ^ l * q (s : ℂ)⁻¹ * h₁
    | smul c x _ hx =>
      obtain ⟨k, p, hp, ep⟩ := hx
      exact ⟨k, c • p, polyRing.smul_mem hp c, fun s => by simp [ep]; ring⟩
  have e (s : ℂˣ) : cocharacter (GL (Fin n) ℂ) 0 (-1) 2 s = scaling n ℓ s := by
    simp [cocharacter, scaling]
    rfl
  simpa only [e] using key _ (comp_cocharacter_mem hf 0 (-1) 2)

/-- The same for regular maps to a vector space. -/
theorem exists_zpow_smul_inv {R₀ : Subalgebra ℂ (GL (Fin n) ℂ → ℂ)} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {f : EquivGroup (GL (Fin n) ℂ) n ℓ → W}
    (hf : f ∈ regularMaps (equivGroupRing R₀ n ℓ) W) :
    ∃ (k : ℕ), ∃ p ∈ regularMaps polyRing W, ∀ s : ℂˣ,
      f (strongIncl _ n ℓ (scaling n ℓ s)) = (s : ℂ) ^ k • p (s : ℂ)⁻¹ := by
  refine regularMaps_induction (P := fun f : EquivGroup (GL (Fin n) ℂ) n ℓ → W =>
    ∃ (k : ℕ), ∃ p ∈ regularMaps polyRing W, ∀ s : ℂˣ,
      f (strongIncl _ n ℓ (scaling n ℓ s)) = (s : ℂ) ^ k • p (s : ℂ)⁻¹) hf (fun a ha v => ?_)
    fun f g ⟨k, p, hp, ep⟩ ⟨l, q, hq, eq⟩ => ?_
  · obtain ⟨k, p, hp, e⟩ := exists_zpow_mul_inv ha
    exact ⟨k, _, smul_vec_mem_regularMaps hp v, fun s => by
      show a _ • v = _
      rw [e, smul_smul]⟩
  · refine ⟨k + l, _, add_mem (smul_mem_regularMaps (polyRing.pow_mem id_mem_polyRing l) hp)
      (smul_mem_regularMaps (polyRing.pow_mem id_mem_polyRing k) hq), fun s => ?_⟩
    have h₁ := mul_inv_cancel₀ (pow_ne_zero k s.ne_zero)
    have h₂ := mul_inv_cancel₀ (pow_ne_zero l s.ne_zero)
    simp only [Pi.add_apply, Pi.pow_apply, ep, eq, inv_pow, pow_add, smul_add, smul_smul]
    rw [mul_assoc, h₂, mul_one, mul_comm ((s : ℂ) ^ k), mul_assoc, h₁, mul_one]

/-- On the invariant forms on a fibre with values in a finite-dimensional representation the weights
of the scaling are bounded above. -/
theorem exists_lowest_fibreRep (k : Fin (ℓ + 1)) {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) W}
    (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) :
    ∃ E, lowest ((forgetCopy n ℓ k).fibreRep ρ) E = ⊥ := by
  have hρ' : (fun h => ρ h) ∈ regularMaps (equivGroupRing (regularFunctions (Fin n) ℂ) n (ℓ + 1))
      (W →ₗ[ℂ] W) := by
    let b := Module.finBasis ℂ W
    have e : (fun h => ρ h) = ∑ i, fun h => LinearMap.smulRightₗ (b.coord i) (ρ h (b i)) :=
      funext fun h => b.ext fun j => by simp [Finset.sum_apply, Finsupp.single_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => linearMap_comp_mem_regularMaps _ (hρ (b i))
  obtain ⟨B, p, hp, ep⟩ := exists_zpow_smul_inv hρ'
  refine ⟨B + 1, (Submodule.eq_bot_iff _).2 fun w ⟨r, hr, er⟩ => Subtype.ext (funext fun V =>
    funext fun y => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)⟩
  -- the values at the scaled points are a polynomial in the inverse of the parameter
  let g (t : ℂ) : W := w.1 V ⟨scale (t ^ 2) y.1, by
    show t ^ 2 • y.1.X = 0
    rw [y.2, smul_zero]⟩
  have hg : g ∈ regularMaps polyRing W :=
    comp_mem_regularMaps (R' := polyRing) _ (by
      rintro _ ⟨b, hb, rfl⟩
      exact regularMaps_complex.1 (scale_vec_mem_polyRing (regularMaps_complex.2 hb) y.1)) (w.2.1 V)
  have hy (s : ℂˣ) : w.1 V ((strongIncl _ n (ℓ + 1) (scaling n (ℓ + 1) s))⁻¹ • y) =
      g (s : ℂ)⁻¹ := by
    refine congrArg (w.1 V) (Subtype.ext ?_)
    have h := scaling_smul s⁻¹ y.1
    rw [map_inv, map_inv, Units.val_inv_eq_inv_val] at h
    exact h
  have h₁ (s : ℂˣ) : (s : ℂ) ^ (B + 1 : ℤ) * φ ((r s).1 V y) =
      (s : ℂ) ^ (B : ℤ) * ((s : ℂ)⁻¹ ^ (2 * V.card) * φ (p (s : ℂ)⁻¹ (g (s : ℂ)⁻¹))) := by
    have e : extendHom (GL (Fin n) ℂ) n k (strongIncl _ n ℓ (scaling n ℓ s)) =
        strongIncl _ n (ℓ + 1) (scaling n (ℓ + 1) s) :=
      (extendHom_strongIncl k _).trans (congrArg _ (Prod.ext rfl (Prod.ext (funext fun j => by
        cases j using Fin.succAboveCases k <;> simp [extendStrong, scaling]) rfl)))
    have h : φ ((((s ^ 2 : ℂˣ) : ℂ)⁻¹ ^ V.card) • ρ (extendHom _ n k (strongIncl _ n ℓ
        (scaling n ℓ s))) (w.1 V ((extendHom _ n k (strongIncl _ n ℓ (scaling n ℓ s)))⁻¹ • y))) =
          φ ((s : ℂ) ^ (B + 1 : ℤ) • (r s).1 V y) := congrArg (fun u => φ (u.1 V y)) (er s)
    rw [e, hy, ep, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul] at h
    rw [← h, zpow_natCast, pow_mul, Units.val_pow_eq_pow_val, inv_pow]
    ring
  have h₂ := eq_zero_of_zpow_mul (regularMaps_complex.1 (linearMap_comp_mem_regularMaps (φ ∘ₗ
    LinearMap.proj y ∘ₗ LinearMap.proj V ∘ₗ Submodule.subtype _) hr)) (polyRing.mul_mem
      (polyRing.pow_mem id_mem_polyRing (2 * V.card)) (regularMaps_complex.1
        (linearMap_comp_mem_regularMaps φ (apply_mem_polyMaps (fun v =>
          linearMap_comp_mem_regularMaps (LinearMap.applyₗ v) hp) hg)))) (by omega) h₁
  have h₃ : w = r 1 := by simpa using er 1
  exact h₃ ▸ h₂

theorem exists_lowest_pushObj (k : Fin (ℓ + 1)) {F : (configurationSpace n ℓ).Point → ℂ}
    (X : MixedFactorization (configurationSpace n (ℓ + 1)) fun z =>
      F ((forgetCopy n ℓ k).toMorphism.toFun z)) [FiniteDimensional ℂ X.carrier] :
    ∃ E, lowest ((forgetCopy n ℓ k).pushObj X).rep E = ⊥ :=
  exists_lowest_fibreRep k X.rational

/-- The weights of the scaling of the matrices are bounded above on the convolution of two
factorizations with finite-dimensional representations. -/
theorem exists_lowest_convolutionObj
    (F K : MixedFactorization (configurationSpace n 2) (potential n))
    [FiniteDimensional ℂ F.carrier] [FiniteDimensional ℂ K.carrier] :
    ∃ E, lowest (convolutionObj F K).rep E = ⊥ := by
  have : FiniteDimensional ℂ (convolutionKernel F K).carrier :=
    inferInstanceAs (FiniteDimensional ℂ (TensorProduct ℂ F.carrier K.carrier))
  exact exists_lowest_pushObj (F := potential n) 1 (convolutionKernel F K)

/-- The weights of the scaling do not change if `GL n` is made to act trivially. -/
theorem lowest_trivialise_eq_bot {F : (configurationSpace n ℓ).Point → ℂ} (k : Fin ℓ)
    {X : MixedFactorization (configurationSpace n ℓ) F} {E : ℤ} (hE : lowest X.rep E = ⊥) :
    lowest ((coordinateSection k).trivialise X).rep E = ⊥ := by
  have h (s : ℂˣ) : (coordinateSection k).forget (strongIncl _ n ℓ (scaling n ℓ s)) =
      strongIncl _ n ℓ (scaling n ℓ s) :=
    Prod.ext (map_one ((coordinateSection (n := n) k).right.comp borelDiag)) rfl
  refine (Submodule.eq_bot_iff _).2 fun w ⟨p, hp, ep⟩ => (Submodule.eq_bot_iff _).1 hE w
    ⟨p, hp, fun s => ?_⟩
  exact (congrArg (fun g => X.rep g w) (h s).symm).trans (ep s)

end FurtherNotions.OblomkovRozansky

end
