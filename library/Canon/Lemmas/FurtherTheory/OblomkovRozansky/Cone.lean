/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.PointwiseRetract
import Mathlib.RepresentationTheory.Basic

/-!
# Cones of equivariant factorizations

An odd operator of degree `t` from one equivariant factorization to another that anticommutes with
the totals makes their sum one factorization, the cone.

## Main definitions

* `FurtherTheory.cone`: the cone of such an operator.
-/

noncomputable section

open MatrixFactorization

namespace FurtherTheory

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {X Y : MixedFactorization S F}

/-- The differentials of `X` and `Y` and the operator `f` from `X` to `Y`, on the sum. -/
def coneField (f : S.Field X.carrier Y.carrier) :
    S.Field (X.carrier × Y.carrier) (X.carrier × Y.carrier) := fun T z =>
  (X.diff T z ∘ₗ LinearMap.fst ℂ _ _).prod
    (f T z ∘ₗ LinearMap.fst ℂ _ _ + Y.diff T z ∘ₗ LinearMap.snd ℂ _ _)

theorem mk_mem_regularMaps {Z : Type*} {R : Subalgebra ℂ (Z → ℂ)} {V W : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] {φ : Z → V} {ψ : Z → W}
    (hφ : φ ∈ regularMaps R V) (hψ : ψ ∈ regularMaps R W) :
    (fun z => (φ z, ψ z)) ∈ regularMaps R (V × W) := by
  have h := add_mem (linearMap_comp_mem_regularMaps (LinearMap.inl ℂ V W) hφ)
    (linearMap_comp_mem_regularMaps (LinearMap.inr ℂ V W) hψ)
  refine (congrArg (· ∈ regularMaps R (V × W)) (funext fun z => ?_)).mp h
  simp

theorem isHomogeneous_coneField {f : S.Field X.carrier Y.carrier}
    (hf : S.IsHomogeneous X.rep X.sign Y.rep Y.sign 1 f) :
    S.IsHomogeneous (X.rep.prod Y.rep) (X.sign.prodMap Y.sign) (X.rep.prod Y.rep)
      (X.sign.prodMap Y.sign) 1 (coneField f) where
  regular T w := mk_mem_regularMaps (X.homogeneous.regular T w.1)
    (add_mem (hf.regular T w.1) (Y.homogeneous.regular T w.2))
  parity T z w := Prod.ext (X.homogeneous.parity T z w.1) ((map_add _ _ _).trans
    ((congrArg₂ _ (hf.parity T z w.1) (Y.homogeneous.parity T z w.2)).trans
      (smul_add _ _ _).symm))
  equivariant s T z w := Prod.ext (X.homogeneous.equivariant s T z w.1)
    ((congrArg₂ _ (hf.equivariant s T z w.1) (Y.homogeneous.equivariant s T z w.2)).trans
      ((smul_add _ _ _).symm.trans (congrArg _ (map_add _ _ _).symm)))

/-- The total on the sum. -/
theorem totalOp_coneField {f : S.Field X.carrier Y.carrier}
    (hf : S.IsHomogeneous X.rep X.sign Y.rep Y.sign 1 f)
    {m : Finset (Root n ℓ) → S.Point → X.carrier} {m' : Finset (Root n ℓ) → S.Point → Y.carrier}
    (hm : m ∈ S.cochains X.carrier) (hm' : m' ∈ S.cochains Y.carrier) :
    S.totalOp (X.rep.prod Y.rep) (X.sign.prodMap Y.sign) (coneField f)
        (fun T z => (m T z, m' T z)) =
      fun T z => (X.total m T z, (S.act X.sign Y.sign f m + Y.total m') T z) := by
  have hρ : IsRationalRep R₀ (X.rep.prod Y.rep) := fun v =>
    mk_mem_regularMaps (X.rational v.1) (Y.rational v.2)
  have h := isHomogeneous_coneField hf
  have hM : (fun T z => (m T z, m' T z)) ∈ S.cochains (X.carrier × Y.carrier) := fun T =>
    mk_mem_regularMaps (hm T) (hm' T)
  have c1 := BorelSpace.ceOn_pointwise hρ X.rational (L := fun _ => LinearMap.fst ℂ _ Y.carrier)
    (fun w => const_mem_regularMaps w.1) (fun _ _ _ _ => rfl) Finset.univ hM
  have c2 := BorelSpace.ceOn_pointwise hρ Y.rational (L := fun _ => LinearMap.snd ℂ X.carrier _)
    (fun w => const_mem_regularMaps w.2) (fun _ _ _ _ => rfl) Finset.univ hM
  have hσ : ∀ v, (X.sign.prodMap Y.sign) ((X.sign.prodMap Y.sign) v) = v := fun v =>
    Prod.ext (X.sign_sign v.1) (Y.sign_sign v.2)
  funext T z
  refine Prod.ext ?_ ?_
  · refine congrArg₂ (· + ·) (congrFun (congrFun c1 T) z).symm ?_
    simp only [BorelSpace.act, Forms.mul, LinearMap.id_apply, Prod.fst_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [BorelSpace.conjParity_pow_of_parity hσ h.parity,
      BorelSpace.conjParity_pow_of_parity X.sign_sign X.homogeneous.parity]
    rfl
  · refine (congrArg₂ (· + ·) (congrFun (congrFun c2 T) z).symm ?_).trans (add_left_comm _ _ _)
    simp only [BorelSpace.act, Forms.mul, LinearMap.id_apply, Prod.snd_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [BorelSpace.conjParity_pow_of_parity hσ h.parity,
      BorelSpace.conjParity_pow_of_parity X.sign_sign hf.parity,
      BorelSpace.conjParity_pow_of_parity Y.sign_sign Y.homogeneous.parity]
    simp [coneField]

/-- The cone of an odd operator `f` of degree `t` from `X` to `Y`: their sum, with `f` added to the
differentials. -/
def cone (f : S.Field X.carrier Y.carrier) (hf : S.IsHomogeneous X.rep X.sign Y.rep Y.sign 1 f)
    (hcomm : ∀ v : X.carrier, S.act X.sign Y.sign f (X.total (Forms.single ∅ fun _ => v)) +
      Y.total (S.act X.sign Y.sign f (Forms.single ∅ fun _ => v)) = 0) :
    MixedFactorization S F where
  carrier := X.carrier × Y.carrier
  rep := X.rep.prod Y.rep
  rational v := mk_mem_regularMaps (X.rational v.1) (Y.rational v.2)
  sign := X.sign.prodMap Y.sign
  sign_sign v := Prod.ext (X.sign_sign v.1) (Y.sign_sign v.2)
  sign_rep h v := Prod.ext (X.sign_rep h v.1) (Y.sign_rep h v.2)
  diff := coneField f
  homogeneous := isHomogeneous_coneField hf
  filtered := by
    obtain ⟨N, Φ, h0, hN, ha, hr, hs, hd⟩ := X.filtered
    obtain ⟨M, Ψ, h0', hM, ha', hr', hs', hd'⟩ := Y.filtered
    have hN' : ∀ k, N ≤ k → ∀ w ∈ Φ k, w = 0 := fun k hk w hw =>
      (Submodule.mem_bot ℂ).1 (hN ▸ ha hk hw)
    refine ⟨N + M, fun k => (Φ k).prod (Ψ (k - N)), ?_, ?_, fun i j hij => ?_, fun k h w hw => ?_,
      fun k w hw => ?_, fun T hT z k w hw => ?_⟩
    · simp [h0, h0']
    · refine eq_bot_iff.2 fun w hw => Prod.ext (hN' _ (Nat.le_add_right N M) _ hw.1) ?_
      have h := hw.2
      rw [Nat.add_sub_cancel_left, hM] at h
      exact h
    · exact Submodule.prod_mono (ha hij) (ha' (Nat.sub_le_sub_right hij N))
    · exact ⟨hr k h _ hw.1, hr' _ h _ hw.2⟩
    · exact ⟨hs k _ hw.1, hs' _ _ hw.2⟩
    · refine ⟨hd T hT z k _ hw.1, ?_⟩
      rcases lt_or_ge k N with hk | hk
      · rw [Nat.sub_eq_zero_of_le hk, h0']
        exact Submodule.mem_top
      · rw [Nat.sub_add_comm hk]
        refine add_mem ?_ (hd' T hT z _ _ hw.2)
        rw [LinearMap.comp_apply, LinearMap.fst_apply, hN' k hk _ hw.1, map_zero]
        exact Submodule.zero_mem _
  total_total := by
    have h := isHomogeneous_coneField hf
    refine EquivariantFactorization.total_total_of_const
      (fun v => mk_mem_regularMaps (X.rational v.1) (Y.rational v.2))
      (fun v => Prod.ext (X.sign_sign v.1) (Y.sign_sign v.2)) h.regular h.parity fun v => ?_
    have hX := BorelSpace.const_mem_cochains (S := S) v.1
    have hY := BorelSpace.const_mem_cochains (S := S) v.2
    have hfX := BorelSpace.act_mem_cochains (σ := X.sign) (σ' := Y.sign) hf.regular hX
    have hv : (Forms.single ∅ fun _ : S.Point => v : Finset (Root n ℓ) → S.Point → _) =
        fun T z => (Forms.single ∅ (fun _ : S.Point => v.1) T z,
          Forms.single ∅ (fun _ : S.Point => v.2) T z) := by
      funext T z
      by_cases hT : T = ∅
      · subst hT
        simp [Forms.single_apply_self]
      · simp only [Forms.single_apply_ne hT]
        rfl
    rw [hv, totalOp_coneField hf hX hY,
      totalOp_coneField hf (X.total_mem_cochains hX) (add_mem hfX (Y.total_mem_cochains hY)),
      Y.total_add hfX (Y.total_mem_cochains hY), ← add_assoc, hcomm, zero_add]
    funext T z
    exact Prod.ext (congrFun (congrFun (X.total_total _ hX) T) z)
      (congrFun (congrFun (Y.total_total _ hY) T) z)

end FurtherTheory
