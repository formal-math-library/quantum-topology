/-
Meyer's signature against a symplectic transvection.
-/
import Canon.Lemmas.LinearAlgebra.MeyerSignature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Data.Real.Sign

/-!
# Meyer's signature against a transvection

Let `ω` be an alternating form, `A` an isometry and `T x = x + s * ω x v • v`.  Meyer's form of
`(A, T)` is a multiple of the square of the linear form `(x, y) ↦ ω y v`.  So its signature is
zero if that linear form vanishes on the space of the pairs, and else one sign, which is computed
from any `w` with `A⁻¹ w - w = v`.

## Main results

* `LinearMap.BilinForm.meyerFormSig_transvection_eq_zero`: the value when some vector fixed by
  `A` pairs with `v`.
* `LinearMap.BilinForm.meyerFormSig_transvection_eq_sign`: the value when `A (c • v + w) = w`.
* `LinearMap.BilinForm.meyerFormSig_inv_inv`: the value at the inverses in the other order.
* `LinearMap.BilinForm.meyerFormSig_conj_transvection`: `τ (S T S⁻¹, S) = τ (S, T)`.
-/

open Module QuadraticMap

noncomputable section

namespace QuadraticForm

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- A multiple of the square of a nonzero linear form has as signature the sign of the
multiple. -/
theorem sigPos_sub_sigNeg_eq_sign_of_sq [FiniteDimensional ℝ M] (Q : QuadraticForm ℝ M)
    (l : M →ₗ[ℝ] ℝ) (c : ℝ) {p : M} (hp : l p = 1) (hQ : ∀ x, Q x = c * (l x * l x)) :
    ((sigPos Q : ℤ) - sigNeg Q) = (SignType.sign c : ℤ) := by
  have key : ∀ (Q : QuadraticForm ℝ M) (c : ℝ), (∀ x, Q x = c * (l x * l x)) →
      (sigPos Q : ℤ) = if 0 < c then 1 else 0 := by
    intro Q c hQ
    have hker : finrank ℝ (LinearMap.ker l) + 1 = finrank ℝ M := by
      have := l.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 fun r => ⟨r • p, by simp [hp]⟩, finrank_top, finrank_self]
        at this
      omega
    by_cases hc : 0 < c
    · rw [if_pos hc]
      have hle := sigPos_add_finrank_le_of_nonpos (Q := Q) (V := LinearMap.ker l) fun x hx => by
        rw [hQ, LinearMap.mem_ker.1 hx]; simp
      have hge : finrank ℝ (ℝ ∙ p) ≤ sigPos Q := le_sigPos_of_posDef Q fun x hx => by
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 x.2
        have hr0 : r ≠ 0 := fun h => hx (Subtype.ext (by rw [← hr, h, zero_smul]; rfl))
        rw [QuadraticMap.restrict_apply, hQ, ← hr, map_smul, hp, smul_eq_mul, mul_one]
        exact mul_pos hc (mul_self_pos.2 hr0)
      rw [finrank_span_singleton (fun h => by simp [h] at hp)] at hge
      have : sigPos Q = 1 := by omega
      exact_mod_cast this
    · rw [if_neg hc]
      have hle := sigPos_add_finrank_le_of_nonpos (Q := Q) (V := ⊤) fun x _ => by
        rw [hQ]; exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (mul_self_nonneg _)
      rw [finrank_top] at hle
      have : sigPos Q = 0 := by omega
      exact_mod_cast this
  rw [key Q c hQ, sigNeg, key (-Q) (-c) fun x => by simp [hQ]]
  rcases lt_trichotomy c 0 with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

end QuadraticForm

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {A B S T : V ≃ₗ[ℝ] V} {s : ℝ} {v : V}

/-- A map `x ↦ x + s * ω x v • v` is an isometry of the alternating form `ω`. -/
theorem apply_transvection (hω : ω.IsAlt) (hT : ∀ x, T x = x + (s * ω x v) • v) (a b : V) :
    ω (T a) (T b) = ω a b := by
  simp only [hT, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hω.self_eq_zero v, ← hω.neg_eq b v]
  ring

/-- The conjugate of a transvection by an isometry is the transvection along the image. -/
theorem conj_transvection_apply (hS : ∀ a b, ω (S a) (S b) = ω a b)
    (hT : ∀ x, T x = x + (s * ω x v) • v) (x : V) :
    (S * T * S⁻¹) x = x + (s * ω x (S v)) • S v := by
  have hx : S (S⁻¹ x) = x := S.apply_symm_apply x
  have e : ω x (S v) = ω (S⁻¹ x) v := by rw [← hS (S⁻¹ x) v, hx]
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hT, map_add, map_smul, hx, e]

/-- In a pair of Meyer's space of `(A, T)` the first vector moves by a multiple of `v`. -/
theorem symm_apply_of_mem_meyerSpace (hT : ∀ x, T x = x + (s * ω x v) • v) (p : meyerSpace A T) :
    A.symm (p : V × V).1 = (p : V × V).1 - (s * ω (p : V × V).2 v) • v := by
  rw [mem_meyerSpace.1 p.2, hT]
  abel

/-- Meyer's form of `(A, T)` on the diagonal. -/
theorem meyerForm_transvection_apply (hT : ∀ x, T x = x + (s * ω x v) • v) (p : meyerSpace A T) :
    meyerForm ω A T p p = -s * ω (p : V × V).2 v *
      (ω (p : V × V).1 v + ω (p : V × V).2 v) := by
  rw [meyerForm_apply, hT, sub_add_cancel_left, map_neg, map_smul, map_add, LinearMap.add_apply,
    smul_eq_mul]
  ring

/-- If some vector fixed by `A` pairs with `v`, then Meyer's signature of `(A, T)` is zero. -/
theorem meyerFormSig_transvection_eq_zero (hA : ∀ a b, ω (A a) (A b) = ω a b)
    (hT : ∀ x, T x = x + (s * ω x v) • v) (hs : s ≠ 0) {k : V} (hk : A k = k)
    (hkv : ω k v ≠ 0) : meyerFormSig ω A T = 0 := by
  have h0 : (meyerForm ω A T).toQuadraticMap = 0 := by
    ext p
    have h := symm_apply_of_mem_meyerSpace hT p
    have e : ω k (A.symm (p : V × V).1) = ω k (p : V × V).1 := by
      conv_lhs => rw [← hA, A.apply_symm_apply, hk]
    rw [h, map_sub, map_smul, sub_eq_self, smul_eq_mul, mul_eq_zero, mul_eq_zero] at e
    rw [LinearMap.BilinMap.toQuadraticMap_apply, meyerForm_transvection_apply hT,
      (e.resolve_right hkv).resolve_left hs]
    simp
  rw [meyerFormSig, h0, ← sigPos_neg, show -(0 : QuadraticForm ℝ (meyerSpace A T)) = 0 from
    QuadraticMap.ext fun _ => neg_zero, sub_self]

variable [FiniteDimensional ℝ V]

/-- If `A (c • v + w) = w` with `c > 0` and `s * s = 1`, then Meyer's signature of `(A, T)` is
the sign of `ω w v - c * s`. -/
theorem meyerFormSig_transvection_eq_sign (hA : ∀ a b, ω (A a) (A b) = ω a b)
    (hT : ∀ x, T x = x + (s * ω x v) • v) (hs : s * s = 1) {u : V} (hu : ω u v = 1) {c : ℝ}
    (hc : 0 < c) {w : V} (hw : A (c • v + w) = w) :
    meyerFormSig ω A T = (SignType.sign (ω w v - c * s) : ℤ) := by
  set z : V := c⁻¹ • w
  have hz : A.symm z = v + z := by
    rw [map_smul, (LinearEquiv.symm_apply_eq A).2 hw.symm, smul_add, inv_smul_smul₀ hc.ne']
  have hfix : ∀ x, A.symm x = x → ω x v = 0 := fun x hx => by
    have h := apply_symm_symm hA x z
    rw [hx, hz, map_add] at h
    simpa using h
  have hmem : (-(s • z), u) ∈ meyerSpace A T := by
    rw [mem_meyerSpace, map_neg, map_smul, hz, hT, hu]
    module
  have hQ : ∀ p : meyerSpace A T, (meyerForm ω A T).toQuadraticMap p =
      (ω z v - s) * (ω (p : V × V).2 v * ω (p : V × V).2 v) := fun p => by
    have h := symm_apply_of_mem_meyerSpace hT p
    have hx := hfix ((p : V × V).1 + (s * ω (p : V × V).2 v) • z) (by
      rw [map_add, map_smul, h, hz]; module)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hx
    rw [LinearMap.BilinMap.toQuadraticMap_apply, meyerForm_transvection_apply hT]
    linear_combination (-s * ω (p : V × V).2 v) * hx +
      (ω (p : V × V).2 v * ω (p : V × V).2 v * ω z v) * hs
  rw [meyerFormSig, QuadraticForm.sigPos_sub_sigNeg_eq_sign_of_sq _
    ((ω.flip v) ∘ₗ LinearMap.snd ℝ V V ∘ₗ (meyerSpace A T).subtype) (ω z v - s)
    (p := ⟨_, hmem⟩) hu hQ]
  rw [show ω z v - s = c⁻¹ * (ω w v - c * s) by
    simp only [z, map_smul, LinearMap.smul_apply, smul_eq_mul]; field_simp,
    sign_mul, sign_pos (inv_pos.2 hc), one_mul]

/-- Meyer's signature changes sign at the inverses in the other order. -/
theorem meyerFormSig_inv_inv (hω : ω.IsAlt) (hn : ω.Nondegenerate)
    (hA : ∀ a b, ω (A a) (A b) = ω a b) (hB : ∀ a b, ω (B a) (B b) = ω a b) :
    meyerFormSig ω B⁻¹ A⁻¹ = -meyerFormSig ω A B := by
  have hA' : ∀ a b, ω (A⁻¹ a) (A⁻¹ b) = ω a b := apply_symm_symm hA
  have hB' : ∀ a b, ω (B⁻¹ a) (B⁻¹ b) = ω a b := apply_symm_symm hB
  have hAB := apply_mul_mul hA hB
  have h1 := meyerFormSig_cocycle hω hn hA hB hB'
  rw [mul_inv_cancel, meyerFormSig_one_right hω hn hA, meyerFormSig_inv hω hn hB] at h1
  have h2 := meyerFormSig_cocycle hω hn hAB hB' hA'
  rw [show A * B * B⁻¹ = A by group, meyerFormSig_inv hω hn hA, show B⁻¹ * A⁻¹ = (A * B)⁻¹ by
    group, meyerFormSig_inv hω hn hAB] at h2
  omega

/-- A vector outside the image of `S⁻¹ - 1` pairs with a vector fixed by the isometry `S`. -/
theorem exists_fixed_pairing (hn : ω.Nondegenerate)
    (hS : ∀ a b, ω (S a) (S b) = ω a b) (hv : ¬∃ w, S.symm w - w = v) :
    ∃ k, S k = k ∧ ω k v ≠ 0 := by
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := LinearMap.range (S.symm.toLinearMap - LinearMap.id)) (x := v)
    (by simpa [LinearMap.mem_range] using hv) inferInstance
  have hk : ∀ x, ω ((ω.toDual hn).symm φ) x = φ x := fun x => apply_toDual_symm_apply φ x
  refine ⟨(ω.toDual hn).symm φ, ?_, by rwa [hk]⟩
  refine sub_eq_zero.1 (hn.1 _ fun y => ?_)
  have h0 : φ (S.symm y - y) = 0 :=
    (Submodule.mem_bot ℝ).1 (hker ▸ Submodule.mem_map_of_mem ⟨y, rfl⟩)
  rw [← hk, map_sub, sub_eq_zero] at h0
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, ← h0]
  conv_lhs => rw [← S.apply_symm_apply y, hS]

/-- For a transvection `T` and an isometry `S`, the signature of `(S T S⁻¹, S)` is that of
`(S, T)`. -/
theorem meyerFormSig_conj_transvection (hω : ω.IsAlt) (hn : ω.Nondegenerate)
    (hS : ∀ a b, ω (S a) (S b) = ω a b) (hT : ∀ x, T x = x + (s * ω x v) • v)
    (hs : s * s = 1) :
    meyerFormSig ω (S * T * S⁻¹) S = meyerFormSig ω S T := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hT' := conj_transvection_apply hS hT
  have hTi : ∀ x, (S * T * S⁻¹)⁻¹ x = x + (-s * ω x (S v)) • S v := fun x => by
    rw [show (S * T * S⁻¹)⁻¹ x = (S * T * S⁻¹).symm x from rfl, LinearEquiv.symm_apply_eq, hT']
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hω.self_eq_zero]
    module
  have hS' : ∀ a b, ω (S⁻¹ a) (S⁻¹ b) = ω a b := apply_symm_symm hS
  rw [← neg_eq_iff_eq_neg.2 (meyerFormSig_inv_inv hω hn (apply_transvection hω hT') hS)]
  rcases eq_or_ne v 0 with rfl | hv
  · have h1 : T = 1 := LinearEquiv.ext fun x => by simp [hT]
    simp [h1, meyerFormSig_one_right hω hn hS, meyerFormSig_one_right hω hn hS']
  by_cases hr : ∃ w, S.symm w - w = v
  · obtain ⟨w, hw⟩ := hr
    obtain ⟨u, hu⟩ : ∃ u, ω u v = 1 := by
      obtain ⟨u, hu⟩ : ∃ u, ω u v ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (hn.2 v h)
      exact ⟨(ω u v)⁻¹ • u, by simp [hu]⟩
    have hSw : S ((1 : ℝ) • v + w) = w := by rw [one_smul, ← hw, sub_add_cancel, S.apply_symm_apply]
    have hSv : S v + S w = w := by rwa [one_smul, map_add] at hSw
    have hiw : S⁻¹ ((1 : ℝ) • S v + -w) = -w := by
      rw [one_smul, ← sub_eq_add_neg,
        show S v - w = S (-w) by rw [map_neg, sub_eq_iff_eq_add, eq_comm, neg_add_eq_sub,
          sub_eq_iff_eq_add', add_comm, hSv]]
      exact S.symm_apply_apply _
    rw [meyerFormSig_transvection_eq_sign hS hT hs hu one_pos hSw,
      meyerFormSig_transvection_eq_sign hS' hTi (by simpa using hs) (u := S u) (by rw [hS, hu])
        one_pos hiw]
    have e : ω w (S v) = ω w v := by
      conv_lhs => rw [← hSv, map_add, LinearMap.add_apply, hS, hS, hω.self_eq_zero, zero_add]
    rw [map_neg, LinearMap.neg_apply, e, show -ω w v - 1 * -s = -(ω w v - 1 * s) by ring,
      Left.sign_neg, SignType.coe_neg, neg_neg]
  · obtain ⟨k, hk, hkv⟩ : ∃ k, S k = k ∧ ω k v ≠ 0 := exists_fixed_pairing hn hS hr
    rw [meyerFormSig_transvection_eq_zero hS hT hs0 hk hkv, neg_eq_zero]
    exact meyerFormSig_transvection_eq_zero hS' hTi (neg_ne_zero.2 hs0) (k := k)
      (S.symm_apply_eq.2 hk.symm) (by rw [← hk, hS]; exact hkv)

end LinearMap.BilinForm
