/-
Products of two vectors of the degree one adjoint module in an extremal weight.
-/
import Canon.Lemmas.GarsideBaxter.Borel.AdjointFinite
import Canon.Lemmas.GarsideBaxter.Loop.ProductWeights
import Canon.Lemmas.GarsideBaxter.Loop.ProductWitness

/-!
# Products in the extremal weights of the square of the adjoint module

In the product of the degree one adjoint module with itself a weight `α - δ`, `α` a longest root
and `δ` a root with `2 (α, δ) = -(α, α)`, comes only from the pair of weights `α`, `-δ`. If
vectors of these two weights commute up to a scalar, every weight of the orbit of `α - δ` has in
the product a space of dimension at most one.

## Main statements

* `GarsideBaxter.Adjoint.finrank_part_le_one`: the multiplicities of the roots.
* `GarsideBaxter.Adjoint.exists_mul_eq_smul_of_ne`: the parts of weights `α_a`, `-α_b` commute.
* `GarsideBaxter.Adjoint.finrank_orbit_mul_inf_weight_le_one`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Adjoint

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A]
  [Algebra ℂ A] {π : QuantumAffine C q →ₐ[ℂ] A} (hπ : π (cHalf C q 1) = 1)
  (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hπ hC hq

/-- **The nonzero weights of the module have multiplicity at most one.** -/
theorem finrank_part_le_one {β : I → ℤ} (hβ : β ≠ 0) : finrank ℂ (part π β) ≤ 1 := by
  by_cases hne : part π β = ⊥
  · rw [hne, finrank_bot]; omega
  refine C.roots_induction (P := fun β => finrank ℂ (part π β) ≤ 1) (fun a => ?_)
    (fun i β _ h => ?_) (mem_roots_of_part_ne_bot hπ hC hq hβ hne)
  · exact (Submodule.finrank_mono (part_single_le hπ hq a)).trans
      ((finrank_span_le_card _).trans (by simp))
  · rw [CartanDatum.rootReflection, finrank_part_reflect hπ hC hq]
    exact h

/-- A nonzero weight has a vector spanning its part. -/
theorem exists_part_le_span {β : I → ℤ} (hβ : β ≠ 0) : ∃ y ∈ part π β, part π β ≤ ℂ ∙ y := by
  have := finite_part (π := π) β
  obtain ⟨y, hy⟩ := finrank_le_one_iff.1 (finrank_part_le_one hπ hC hq hβ)
  refine ⟨y, y.2, fun z hz => ?_⟩
  obtain ⟨c, hc⟩ := hy ⟨z, hz⟩
  exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩

omit hC in
/-- **The parts of weights `α_a` and `-α_b` commute up to a scalar.** -/
theorem exists_mul_eq_smul_of_ne {a b : I} (hab : a ≠ b) {y z : A}
    (hy : y ∈ part π (Pi.single a 1)) (hz : z ∈ part π (-Pi.single b 1)) :
    ∃ c : ℂ, z * y = c • (y * z) := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (part_single_le hπ hq a hy)
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 (part_neg_single_le b hz)
  have hw := k_inv_mul_mul_k π (by simpa using map_x_mem_weight π (-1) b 1 :
    π (x C q (-1) b 1) ∈ weight π (-Pi.single b 1)) a
  set u := qPow C q a ^ (-C.toWeight (-Pi.single b 1) a)
  have hk : π (k C q (-1) a) * π (x C q (-1) b 1) =
      (u : ℂ) • (π (x C q (-1) b 1) * π (k C q (-1) a)) := by
    rw [← smul_mul_assoc, ← hw, mul_assoc _ (π (k C q 1 a)), ← map_mul, map_k_mul_k_neg,
      mul_one]
  have hcomm : π (x C q (-1) b 1) * (π (x C q 1 a 1) * π (k C q (-1) a)) =
      ((u⁻¹ : ℂˣ) : ℂ) • (π (x C q 1 a 1) * π (k C q (-1) a) * π (x C q (-1) b 1)) := by
    rw [mul_assoc (π (x C q 1 a 1)) (π (k C q (-1) a)), hk, mul_smul_comm, smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, ← mul_assoc, ← mul_assoc,
      ← map_mul π (x C q (-1) b 1), ← map_mul π (x C q 1 a 1) (x C q (-1) b 1), x_mul_x_of_ne hab]
  refine ⟨((u⁻¹ : ℂˣ) : ℂ), ?_⟩
  simp only [smul_mul_assoc, mul_smul_comm, hcomm]
  module

/-- The module is stable under conjugation by the `k_i`. -/
theorem conj_mem_orbit (i : I) {y : A} (hy : y ∈ orbit π) :
    π (k C q 1 i) * y * π (k C q (-1) i) ∈ orbit π ∧
      π (k C q (-1) i) * y * π (k C q 1 i) ∈ orbit π := by
  induction hy using Submodule.iSup_induction' with
  | mem β z hz =>
    have hw := part_le_weight hπ hC hq β hz
    refine ⟨?_, ?_⟩
    · rw [← kImage_val, mem_adWeight.1 hw i, smul_mul_assoc, ← kImage_inv_val,
        Units.mul_inv_cancel_right]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem β hz)
    · rw [k_inv_mul_mul_k π hw i]
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem β hz)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul, mul_add, add_mul]
    exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩

/-- A weight space of the square of the module is spanned by products of two parts. -/
theorem orbit_mul_inf_weight_le (μ : I → ℤ) : orbit π * orbit π ⊓ weight π μ ≤
    ⨆ (p : (I → ℤ) × (I → ℤ)) (_ : p.1 + p.2 = μ), part π p.1 * part π p.2 := by
  refine le_trans (inf_le_inf_right _ (le_of_eq ?_)) (iSup_inf_le_of_le
    (iSupIndep_weight π hC hq) (Q := fun p : (I → ℤ) × (I → ℤ) => part π p.1 * part π p.2)
    (fun p => p.1 + p.2) (fun p => Submodule.mul_le.2 fun y hy z hz => mul_mem_adWeight
      (part_le_weight hπ hC hq _ hy) (part_le_weight hπ hC hq _ hz)) μ)
  rw [orbit, Submodule.iSup_mul]
  simp only [Submodule.mul_iSup]
  rw [iSup_prod]

/-- **An extremal weight of the square has multiplicity at most one**: `α` is a longest root,
`2 (α, δ) = -(α, α)`, and the parts of weights `α`, `-δ` commute up to a scalar. -/
theorem finrank_orbit_mul_inf_weight_le_one {α δ : I → ℤ} (hα : α ∈ C.roots) (hδ : δ ≠ 0)
    (hang : 2 * C.form α (C.toWeight δ) = -C.rootNorm α)
    (hmax : ∀ x ∈ C.roots, C.rootNorm x ≤ C.rootNorm α)
    (hwit : ∀ y ∈ part π α, ∀ z ∈ part π (-δ), ∃ c : ℂ, z * y = c • (y * z)) (w : List I)
    {μ : I → ℤ} (hμ : w.foldr C.rootReflection μ = α - δ) :
    finrank ℂ ↥(orbit π * orbit π ⊓ weight π μ) ≤ 1 := by
  have := finite_orbit hπ hC hq
  have : FiniteDimensional ℂ ↥(orbit π * orbit π) :=
    Module.Finite.iff_fg.2 (Submodule.FG.mul (Module.Finite.iff_fg.1 ‹_›)
      (Module.Finite.iff_fg.1 ‹_›))
  rw [← finrank_inf_weight_foldr (iSupIndep_weight π hC hq) (fun i _ _ hy => adE_mem_weight i hy)
    (fun i _ _ hy => adF_mem_weight π i hy) (fun i _ _ hy => adE_adF_sub hq i hy) hq
    (orbit π * orbit π)
    (fun i y hy => adRaise_mem_mul _ _ (fun z hz => (adE_adF_mem_orbit hπ hC hq i hz).1)
      (fun z hz => (adE_adF_mem_orbit hπ hC hq i hz).1)
      (fun z hz => (conj_mem_orbit hπ hC hq i hz).1) hy)
    (fun i y hy => adLower_mem_mul _ _ (fun z hz => (adE_adF_mem_orbit hπ hC hq i hz).2)
      (fun z hz => (adE_adF_mem_orbit hπ hC hq i hz).2)
      (fun z hz => (conj_mem_orbit hπ hC hq i hz).2) hy) w μ, hμ]
  have hα0 := C.rootNorm_pos_of_mem_roots hα
  obtain ⟨y₀, hy₀, hy⟩ := exists_part_le_span hπ hC hq (β := α) fun h => by
    rw [h, C.rootNorm_zero] at hα0; omega
  obtain ⟨z₀, hz₀, hz⟩ := exists_part_le_span hπ hC hq (neg_ne_zero.2 hδ)
  obtain ⟨c, hc⟩ := hwit y₀ hy₀ z₀ hz₀
  suffices hle : orbit π * orbit π ⊓ weight π (α - δ) ≤ ℂ ∙ (y₀ * z₀) from
    (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by simp))
  refine (orbit_mul_inf_weight_le hπ hC hq _).trans (iSup₂_le fun p hp => ?_)
  -- only the pair of weights `α`, `-δ` occurs
  have hbound : ∀ x, part π x ≠ ⊥ → x ≠ α → 2 * C.form α (C.toWeight x) ≤ C.rootNorm α := by
    intro x hx hne
    rcases eq_or_ne x 0 with rfl | h0
    · simp [C.toWeight_zero, C.form_zero_right]; omega
    have hr := mem_roots_of_part_ne_bot hπ hC hq h0 hx
    have hd : 0 < C.rootNorm (α - x) := hC _ (sub_ne_zero.2 (Ne.symm hne))
    rw [C.rootNorm_sub] at hd
    have hp := C.corootPairing_mul_rootNorm hα (C.toWeight x)
    have := hmax x hr
    by_contra hgt
    have : 2 ≤ C.corootPairing α (C.toWeight x) := by
      by_contra h'
      exact hgt (hp ▸ mul_le_of_le_one_left hα0.le (by omega))
    have := mul_le_mul_of_nonneg_right this hα0.le
    omega
  by_cases h1 : part π p.1 = ⊥
  · rw [h1, Submodule.bot_mul]; exact bot_le
  by_cases h2 : part π p.2 = ⊥
  · rw [h2, Submodule.mul_bot]; exact bot_le
  have hprod : ∀ {P Q : Submodule ℂ A} {u v : A}, P ≤ ℂ ∙ u → Q ≤ ℂ ∙ v →
      P * Q ≤ ℂ ∙ (u * v) := fun hP hQ => (mul_le_mul' hP hQ).trans (by
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton])
  by_cases e1 : p.1 = α
  · have e2 : p.2 = -δ := by rw [e1] at hp; exact add_left_cancel (hp.trans (sub_eq_add_neg α δ))
    rw [e1, e2]
    exact hprod hy hz
  by_cases e2 : p.2 = α
  · have e1' : p.1 = -δ := by
      rw [e2] at hp; exact add_right_cancel (hp.trans (by rw [sub_eq_neg_add]))
    rw [e1', e2]
    refine (hprod hz hy).trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exfalso
  have g1 := hbound _ h1 e1
  have g2 := hbound _ h2 e2
  have hsum : C.form α (C.toWeight p.1) + C.form α (C.toWeight p.2) =
      C.rootNorm α - C.form α (C.toWeight δ) := by
    rw [← C.form_add_right, ← C.toWeight_add, hp, C.toWeight_sub, C.form_sub_right]
    rfl
  omega

end GarsideBaxter.Adjoint
