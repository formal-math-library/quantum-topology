import Canon.Lemmas.InvariantTheory.Restriction.PolynomialFunctions
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Fixed vectors of a semilinear action of a Galois group

The Galois group of `Ω` over `K` acts semilinearly on a vector space `V` over `Ω`, and each vector
has an open stabiliser. Then the fixed vectors span `V`, by the independence of characters, so over
an infinite field they are dense: a polynomial function that vanishes at all of them is zero.

## Main results

* `CurveTorsor.span_fixed_eq_top`
* `CurveTorsor.exists_fixed_apply_ne_zero`
-/

open Module

namespace CurveTorsor

variable {K Ω V : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [AddCommGroup V]
  [Module Ω V] (s : (Ω ≃ₐ[K] Ω) → V →+ V) (hsmul : ∀ σ (c : Ω) v, s σ (c • v) = σ c • s σ v)
  (hmul : ∀ σ τ v, s (σ * τ) v = s σ (s τ v))
  (hs : ∀ v, ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧
    ∀ σ ∈ F.fixingSubgroup, s σ v = v)

include hsmul hmul hs

/-- **The fixed vectors of a semilinear action with open stabilisers span the space.** -/
theorem span_fixed_eq_top : Submodule.span Ω {v | ∀ σ, s σ v = v} = ⊤ := by
  classical
  by_contra h
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  refine hf (LinearMap.ext fun v => ?_)
  obtain ⟨F₀, hF₀, hv₀⟩ := hs v
  let F : IntermediateField K Ω := IntermediateField.normalClosure K F₀ Ω
  let r : (Ω ≃ₐ[K] Ω) →* (F ≃ₐ[K] F) := AlgEquiv.restrictNormalHom F
  have hr (σ : Ω ≃ₐ[K] Ω) (c : F) : σ c = r σ c := (AlgEquiv.restrictNormalHom_apply F σ c).symm
  have hv {σ τ : Ω ≃ₐ[K] Ω} (h : r σ = r τ) : s σ v = s τ v := by
    have hστ : τ⁻¹ * σ ∈ F.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker]
      simp [r, h]
    have := hv₀ _ (F₀.fixingSubgroup_antitone F₀.le_normalClosure hστ)
    rw [← mul_inv_cancel_left τ σ, hmul, this]
  choose L hL using AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F) (E := Ω)
  have hsum (c : F) : f (∑ τ, s (L τ) ((c : Ω) • v)) = 0 :=
    hle (Submodule.subset_span fun σ => by
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft (r σ)) _ _ fun τ => ?_
      have e : r (σ * L τ) = r (L (r σ * τ)) := by rw [map_mul, hL, hL]
      rw [← hmul, hsmul, hsmul, hv e, hr, hr, e]
      rfl)
  have hind := (linearIndependent_monoidHom F Ω).comp
    (fun τ : F ≃ₐ[K] F => (algebraMap F Ω : F →* Ω).comp (τ : F →* F)) fun τ τ' h =>
      AlgEquiv.ext fun c => (algebraMap F Ω).injective (DFunLike.congr_fun h c)
  have := Fintype.linearIndependent_iff.1 hind (fun τ => f (s (L τ) v)) (funext fun c => by
    refine Eq.trans ?_ (hsum c)
    simp [hsmul, hr, r, hL, mul_comm]) 1
  rwa [hv (show r (L 1) = r 1 by rw [hL, map_one]), hv₀ 1 (one_mem _)] at this

/-- **The fixed vectors are dense**: a polynomial function that is not zero has a value that is not
zero at a fixed vector. -/
theorem exists_fixed_apply_ne_zero [Infinite K] [FiniteDimensional Ω V] {δ : V → Ω}
    (hδ : δ ∈ polynomialFunctions Ω V) (h0 : δ ≠ 0) : ∃ v, (∀ σ, s σ v = v) ∧ δ v ≠ 0 := by
  by_contra! h
  have hspan := span_fixed_eq_top s hsmul hmul hs
  let b := Basis.ofSpan hspan.ge
  have hb (i) (σ : Ω ≃ₐ[K] Ω) : s σ (b i) = b i := Basis.ofSpan_subset hspan.ge ⟨i, rfl⟩ σ
  let := FiniteDimensional.fintypeBasisIndex b
  obtain ⟨p, rfl⟩ := b.exists_polynomialFunctionHom_eq hδ
  refine h0 ?_
  rw [MvPolynomial.funext_set (p := p) (q := 0) (fun _ => Set.range (algebraMap K Ω))
    (fun _ => Set.infinite_range_of_injective (algebraMap K Ω).injective) fun x hx => ?_, map_zero]
  choose a ha using fun i => hx i trivial
  have hv := h (∑ i, x i • b i) fun σ => by simp [hsmul, hb, ← ha]
  rwa [b.polynomialFunctionHom_apply, ← b.equivFun_symm_apply, LinearEquiv.apply_symm_apply] at hv

end CurveTorsor
