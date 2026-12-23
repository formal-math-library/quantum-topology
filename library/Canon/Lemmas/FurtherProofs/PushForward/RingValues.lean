/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PointFrames
import Canon.Lemmas.FurtherProofs.PushForward.RepUnits
import Canon.Lemmas.FurtherProofs.PushForward.SignedOrientation

/-!
# Values of the Verlinde ring and of characters

The values of the Verlinde ring at the weights of its level separate these weights.  A map of
tensors whose values are those of characters on pure tensors has this property for all tensors.

## Main results

* `FurtherProofs.PushForward.exists_ringValue_ne`: the ring separates the weights.
* `FurtherProofs.PushForward.exists_character_of_tprod`: values of tensors as characters.
-/

noncomputable section

open KTheory QuantumGroup
open scoped TensorProduct

namespace FurtherProofs.PushForward

open PushPull

/-- The Verlinde ring of one factor, as a group of functions of the families with one member. -/
theorem exists_unitRing_addEquiv {N : ℕ} (C : CartanDatum (Fin N)) (h : ℕ) :
    ∃ u : Verlinde.ring C h ≃+ Verlinde.productRing (fun _ : Unit => C) (fun _ => h),
      ∀ a σ, ringValue C h σ a = (u a).1 fun _ => σ := by
  refine ⟨AddEquiv.ofBijective
    (((Verlinde.familyFunction C h).toAddMonoidHom.comp (Verlinde.ring C h).subtype.toAddMonoidHom
      ).codRestrict _ fun a => (Verlinde.mem_ring_iff_mem_productRing a.1).1 a.2)
    ⟨fun a a' ha => Subtype.ext (funext fun σ => congrFun (congrArg Subtype.val ha) fun _ => σ),
      fun g => ⟨⟨fun σ => g.1 fun _ => σ, (Verlinde.mem_ring_iff_mem_productRing _).2 g.2⟩,
        Subtype.ext rfl⟩⟩, fun _ _ => rfl⟩

/-- The Verlinde ring separates the weights of its level. -/
theorem exists_ringValue_ne {N : ℕ} {C : CartanDatum (Fin N)} (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) {h : ℕ} {σ τ : Point C h} (hne : σ ≠ τ) :
    ∃ v, ringValue C h σ v ≠ ringValue C h τ v := by
  obtain ⟨C', m, hm, hs⟩ := CartanDatum.exists_isMultiple_isSimple hC hI
  obtain ⟨Ψ, hΨ⟩ := hm.exists_ringEquiv h
  by_contra! H
  have hx (x : Point C' h) : Verlinde.simpleClass C' h x (hm.pointEquiv h τ) =
      Verlinde.simpleClass C' h x (hm.pointEquiv h σ) := by
    have h1 := H (Ψ.symm ⟨_, Subring.subset_closure ⟨x, x.2, rfl⟩⟩)
    rw [← hΨ, ← hΨ, Ψ.apply_symm_apply] at h1
    exact h1.symm
  have h2 := Verlinde.sum_conjClass_mul_simpleClass hs (hm.pointEquiv h σ) (hm.pointEquiv h τ)
  simp only [hx] at h2
  rw [Verlinde.sum_conjClass_mul_simpleClass hs, if_pos rfl,
    if_neg ((hm.pointEquiv h).injective.ne hne), inv_eq_zero, Complex.ofReal_eq_zero] at h2
  exact (Verlinde.LevelWeights.projectorTrace_pos C' h (hm.pointEquiv h σ).2).ne' h2

/-- **Values of tensors are characters**, if this holds for pure tensors. -/
theorem exists_character_of_tprod {A M R W : Type*} [AddCommGroup A] [AddCommGroup M]
    [AddCommGroup R] (f : W → A →+ ℂ) {k : ℕ} (Ψ : (⨂[ℤ]^k A) →+ M) (a : R →+ M)
    (χ : (Fin k → W) → R →+ ℂ)
    (h : ∀ x : Fin k → A, ∃ r, Ψ (PiTensorProduct.tprod ℤ x) = a r ∧
      ∀ σ, ∏ i, f (σ i) (x i) = χ σ r) (w : ⨂[ℤ]^k A) :
    ∃ r, Ψ w = a r ∧ ∀ σ, tensorValue f σ w = χ σ r := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    obtain ⟨r, hr, hv⟩ := h x
    exact ⟨c • r, by rw [map_zsmul, hr, map_zsmul],
      fun σ => by rw [map_smul, tensorValue_tprod, hv, map_zsmul]⟩
  | add w w' hw hw' =>
    obtain ⟨r, hr, hv⟩ := hw
    obtain ⟨r', hr', hv'⟩ := hw'
    exact ⟨r + r', by rw [map_add, hr, hr', map_add], fun σ => by rw [map_add, hv, hv', map_add]⟩

/-- Every element is a multiple by a unit. -/
theorem exists_eq_units_smul {A : Type*} [AddCommGroup A] (η : ℤˣ) (a : A) :
    ∃ a', a = (η : ℤ) • a' :=
  ⟨(η : ℤ) • a, by rw [smul_smul, Int.units_coe_mul_self, one_smul]⟩

/-- The character of a restriction is the character at the image. -/
theorem character_repPull {G K : Type*} [Group G] [Group K] [TopologicalSpace G]
    [TopologicalSpace K] (ψ : K →ₜ* G) (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (k : K) :
    equivariantK0.character k (repPull ψ r) = equivariantK0.character (ψ k) r := by
  obtain ⟨P, Q, rfl⟩ := exists_eq_of_sub_of r
  rw [map_sub, map_sub, map_sub, repPull, equivariantK0.restrict_of, equivariantK0.restrict_of]
  simp only [equivariantK0.character_of]
  rfl

/-- Two representations that act in the same way on a multiple. -/
theorem repAct_sub_eq_zero {G R : Type*} [Group G] [TopologicalSpace G] [Semiring R] [Algebra ℂ R]
    {σ : G →* (R →ₐ[ℂ] R)} {a b q : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))} {y z : equivariantK0 σ}
    (hy : y = repAct q z) (h : repAct a y = repAct b y) :
    repAct (repAct a q - repAct b q) z = 0 := by
  rw [map_sub, AddMonoidHom.sub_apply, ← repAct_repAct, ← repAct_repAct, ← hy, h, sub_self]

end FurtherProofs.PushForward
