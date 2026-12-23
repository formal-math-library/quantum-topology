/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.CompactStrata.Normalizer
import Canon.Lemmas.RootSystem.RootSum

/-!
# The roots of a frame are the roots of its Cartan datum

For a frame of a simply connected compact form whose matrix is that of a Cartan datum, the
non-zero weights with non-zero weight spaces are the roots of the datum: both sets are stable
under the simple reflections and contain the simple roots, and a positive weight that a simple
reflection makes negative is a multiple of that simple root, of factor `1` as coroots are
integral.

## Main results

* `LieStrata.IsCompactFrame.mem_roots_iff`: the two sets agree.
* `LieStrata.IsCompactFrame.mem_rootForms_iff`: the roots on the coordinates of the torus.
-/

open Module LieAlgebra QuantumGroup
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {n : Type*} [Fintype n] [DecidableEq n] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {G : Submonoid (Matrix n n ℂ)} {τ : L →ₛₗ[starRingEnd ℂ] L} {C : CartanDatum ι}

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- A root on the coordinates of the torus by the weight of its coefficients. -/
theorem rootForm_apply_toWeight (hb : ∀ i j, b.A i j = C.cartan j i) (β : ι → ℤ) (x : ι → ℝ) :
    rootForm b β x = ∑ j, x j * (C.toWeight β j : ℝ) := by
  simp [rootForm_apply, CartanDatum.toWeight_apply, hb]

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ) (hb : ∀ i j, b.A i j = C.cartan j i)

include hF hb

/-- The simple reflections preserve the weights of the Lie algebra. -/
theorem weightSpace_rootReflection_ne_bot [DecidableEq ι] (i : ι) {β : ι → ℤ} (hβ : β ≠ 0)
    (hne : b.weightSpace β ≠ ⊥) :
    C.rootReflection i β ≠ 0 ∧ b.weightSpace (C.rootReflection i β) ≠ ⊥ := by
  let S := hF.alcoveSystem
  have hmem : rootForm b β ∈ S.roots := mem_rootForms.2 ⟨β, hβ, hne, rfl⟩
  obtain ⟨γ, hγ, hγne, hγeq⟩ :=
    mem_rootForms.1 (S.root_comp_mem _ (S.reflection_mem _ (S.simple_mem i)) _ hmem)
  suffices h : γ = C.rootReflection i β from h ▸ ⟨hγ, hγne⟩
  refine rootForm_injective (b := b) (hγeq.trans (LinearMap.ext fun x => ?_))
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.reflection_apply, S.coroot_simple,
    map_sub, map_smul, smul_eq_mul, show S.simple i = rootForm b (Pi.single i 1) from rfl,
    rootForm_single]
  simp only [rootForm_apply_toWeight hb, CartanDatum.rootReflection, CartanDatum.toWeight_sub,
    CartanDatum.toWeight_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
    Int.cast_mul, mul_sub, Finset.sum_sub_distrib]
  rw [show ∑ l, β l * b.A l i = C.toWeight β i by simp [CartanDatum.toWeight_apply, hb],
    Finset.sum_mul]
  simp [mul_comm, mul_left_comm]

omit hb in
/-- A positive multiple of a simple root that is a weight is the simple root. -/
theorem eq_one_of_weightSpace_single_ne_bot [DecidableEq ι] (i : ι) {m : ℤ} (hm : 0 < m)
    (hne : b.weightSpace (Pi.single i m) ≠ ⊥) : m = 1 := by
  let S := hF.alcoveSystem
  have hmem : rootForm b (Pi.single i m) ∈ S.roots :=
    mem_rootForms.2 ⟨_, by simp [hm.ne'], hne, rfl⟩
  have hsimple : ∀ x, rootForm b (Pi.single i m) x = (m : ℝ) * S.simple i x := fun x => by
    show _ = (m : ℝ) * rootForm b (Pi.single i 1) x
    simp [rootForm_apply, Pi.single_apply, Finset.mul_sum, mul_left_comm]
  set c := S.coroot (rootForm b (Pi.single i m))
  set a := S.form c c / 2 with ha
  set s := S.form (Pi.single i 1) (Pi.single i 1) / 2 with hs
  have hspos : 0 < s := by
    have := S.form_coroot_pos (S.simple_mem i)
    rw [S.coroot_simple] at this
    rw [hs]
    positivity
  -- the coroot is a multiple of the simple one
  have hc : c = (a * m / s) • Pi.single i 1 := by
    by_contra hne'
    have h0 : ∀ x, S.form x (c - (a * m / s) • Pi.single i 1) = 0 := fun x => by
      have h1 := S.form_coroot _ hmem x
      have h2 := S.form_coroot _ (S.simple_mem i) x
      rw [S.coroot_simple] at h2
      rw [map_sub, map_smul, smul_eq_mul, h1, h2, hsimple, ← hs]
      field_simp
      ring
    exact (S.form_pos _ (sub_ne_zero.2 hne')).ne' (h0 _)
  obtain ⟨k, hk⟩ := S.coroot_integral _ hmem i
  have htwo := S.apply_coroot _ hmem
  have h2 : S.simple i (Pi.single i 1) = 2 := by
    rw [← S.coroot_simple i]
    exact S.apply_coroot _ (S.simple_mem i)
  change rootForm b (Pi.single i m) c = 2 at htwo
  change c i = (k : ℝ) at hk
  rw [hsimple, hc, map_smul, h2, smul_eq_mul] at htwo
  rw [hc] at hk
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hk
  rw [hk] at htwo
  have h : m * k = 1 := by
    have : ((m * k : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact_mod_cast this
  exact Int.eq_one_of_mul_eq_one_right hm.le h

/-- The roots of the datum are weights of the Lie algebra. -/
theorem weightSpace_ne_bot_of_mem_roots {β : ι → ℤ} (hβ : β ∈ C.roots) :
    β ≠ 0 ∧ b.weightSpace β ≠ ⊥ := by
  classical
  exact C.roots_induction (P := fun β => β ≠ 0 ∧ b.weightSpace β ≠ ⊥)
    (fun i => ⟨by simp, (Submodule.ne_bot_iff _).2
      ⟨_, b.e_mem_weightSpace i, (b.sl2 i).e_ne_zero⟩⟩)
    (fun i β _ h => hF.weightSpace_rootReflection_ne_bot hb i h.1 h.2) hβ

/-- A positive weight of the Lie algebra is a root of the datum. -/
theorem mem_roots_of_nonneg {β : ι → ℤ} (hβ : β ≠ 0) (hne : b.weightSpace β ≠ ⊥) (h0 : 0 ≤ β) :
    β ∈ C.roots := by
  classical
  suffices key : ∀ (N : ℕ) (β : ι → ℤ), β ≠ 0 → b.weightSpace β ≠ ⊥ → 0 ≤ β →
      (∑ j, β j).toNat ≤ N → β ∈ C.roots from key _ β hβ hne h0 le_rfl
  intro N
  induction N with
  | zero =>
    intro β hβ _ h0 hN
    refine absurd (funext fun j => ?_) hβ
    have h1 : β j ≤ ∑ l, β l := Finset.single_le_sum (fun l _ => h0 l) (Finset.mem_univ j)
    have h2 := h0 j
    simp only [Pi.zero_apply] at h2 ⊢
    omega
  | succ N ih =>
    intro β hβ hne h0 hN
    obtain ⟨i, hiw⟩ : ∃ i, 0 < C.toWeight β i := by
      by_contra! h
      have hd : ∀ j, (0 : ℤ) ≤ C.d j := fun j => by positivity
      exact absurd (b.isFiniteType_of_field C hb β hβ)
        (not_lt.2 (Finset.sum_nonpos fun j _ =>
          mul_nonpos_of_nonneg_of_nonpos (h0 j) (mul_nonpos_of_nonneg_of_nonpos (hd j) (h j))))
    obtain ⟨hγ, hγne⟩ := hF.weightSpace_rootReflection_ne_bot hb i hβ hne
    rcases b.nonneg_or_nonpos_of_weightSpace_ne_bot hγne with h | h
    · have hsum : ∑ j, C.rootReflection i β j = ∑ j, β j - C.toWeight β i := by
        simp [CartanDatum.rootReflection, Finset.sum_sub_distrib, Pi.single_apply]
      have hmem := ih _ hγ hγne h (by rw [hsum]; omega)
      have h2 : C.rootReflection i (C.rootReflection i β) = β := by
        simp only [CartanDatum.rootReflection, CartanDatum.toWeight_sub, CartanDatum.toWeight_smul,
          CartanDatum.toWeight_single, CartanDatum.simpleRoot, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, C.cartan_diag]
        module
      exact h2 ▸ C.rootReflection_mem_roots i hmem
    · have hsingle : β = Pi.single i (β i) := funext fun j => by
        by_cases hj : j = i
        · subst hj; simp
        · have h1 := h0 j
          have h2 := h j
          simp only [CartanDatum.rootReflection, Pi.sub_apply, Pi.smul_apply,
            Pi.single_eq_of_ne hj, smul_zero, sub_zero, Pi.zero_apply] at h1 h2
          simp [Pi.single_eq_of_ne hj, le_antisymm h2 h1]
      have hi : 0 < β i := lt_of_le_of_ne (h0 i) fun h' => hβ (by
        rw [hsingle, ← show (0 : ℤ) = β i from h', Pi.single_zero])
      rw [hsingle] at hne ⊢
      rw [hF.eq_one_of_weightSpace_single_ne_bot i hi hne]
      exact C.single_mem_roots i

/-- **The roots of the datum are the non-zero weights of the Lie algebra.** -/
theorem mem_roots_iff {β : ι → ℤ} : β ∈ C.roots ↔ β ≠ 0 ∧ b.weightSpace β ≠ ⊥ := by
  classical
  refine ⟨hF.weightSpace_ne_bot_of_mem_roots hb, fun ⟨hβ, hne⟩ => ?_⟩
  rcases b.nonneg_or_nonpos_of_weightSpace_ne_bot hne with h | h
  · exact hF.mem_roots_of_nonneg hb hβ hne h
  · obtain ⟨e, he, he0⟩ := (Submodule.ne_bot_iff _).1 hne
    have hneg : b.weightSpace (-β) ≠ ⊥ := (Submodule.ne_bot_iff _).2
      ⟨τ e, b.conjugation_mem_weightSpace τ hF.conj_lie hF.conj_h he, fun h' => he0 (by
        rw [← hF.conj_conj e, h', map_zero])⟩
    simpa using C.neg_mem_roots (hF.mem_roots_of_nonneg hb (neg_ne_zero.2 hβ) hneg
      (neg_nonneg.2 h))

/-- The roots on the coordinates of the torus. -/
theorem mem_rootForms_iff {α : Dual ℝ (ι → ℝ)} :
    α ∈ rootForms b ↔ ∃ β ∈ C.roots, rootForm b β = α := by
  simp only [mem_rootForms, hF.mem_roots_iff hb, and_assoc]

end IsCompactFrame

end LieStrata
