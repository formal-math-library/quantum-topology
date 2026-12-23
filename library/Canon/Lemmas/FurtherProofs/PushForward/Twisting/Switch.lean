/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.SpectralFamily
import Canon.Lemmas.Topology.AngleCocycle.Basic

/-!
# Unitary operators that switch between the members of a family

Over a space with a finite open cover let a unitary operator be given for each member.  On the
tensor square of a Hilbert space of infinite dimension there is one operator that is, on parts that
depend continuously on the point, one of the given operators times the identity, for a member that
contains the point.  It is natural for multiplications on both sides.

## Main results

* `FurtherProofs.PushForward.exists_projections`: the projections on the parts.
* `FurtherProofs.PushForward.exists_switch`: the operators.
-/

open Set Filter KTheory
open scoped unitInterval Topology

noncomputable section

namespace FurtherProofs.PushForward

variable {K X κ : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [TopologicalSpace X] [NormalSpace X] [Fintype κ] {A : κ → Set X}

/-- **Orthogonal projections over a cover** with sum one, strongly continuous, each zero outside of
its member of the cover. -/
theorem exists_projections (hK : ¬ FiniteDimensional ℂ K) (hA : ∀ a, IsOpen (A a))
    (hcov : ∀ x, ∃ a, x ∈ A a) :
    ∃ E : κ → X → K →L[ℂ] K, (∀ a, ∀ x ∉ A a, E a x = 0) ∧
      (∀ a b x, a ≠ b → E a x * E b x = 0) ∧ (∀ a x, E a x * E a x = E a x) ∧
      (∀ x, ∑ a, E a x = 1) ∧ (∀ a x, star (E a x) = E a x) ∧
      ∀ a v, Continuous fun x => E a x v := by
  classical
  obtain ⟨P, hP0, hP1, hPm, hPs, hPc⟩ := exists_spectralFamily hK
  obtain ⟨ρ, hρ, hsum⟩ := AngleCocycle.exists_partition hA hcov
  let e := Fintype.equivFin κ
  let S : ℕ → X → ℝ := fun k x => ∑ a with (e a : ℕ) < k, ρ a x
  have hS : ∀ k x, S k x ∈ I := fun k x => ⟨Finset.sum_nonneg fun a _ => ρ.nonneg a x,
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun a _ _ => ρ.nonneg a x).trans (hsum x).le⟩
  let t : ℕ → X → I := fun k x => ⟨S k x, hS k x⟩
  have htm : ∀ x {k l}, k ≤ l → t k x ≤ t l x := fun x k l hkl =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ fun a _ h => lt_of_lt_of_le h hkl) fun a _ _ => ρ.nonneg a x
  have htc : ∀ k, Continuous (t k) := fun k =>
    (continuous_finsetSum _ fun a _ => (ρ a).continuous).subtype_mk _
  have ht0 : ∀ x, t 0 x = 0 := fun x => Subtype.ext (by simp [t, S])
  have ht1 : ∀ x, t (Fintype.card κ) x = 1 := fun x => Subtype.ext (by simp [t, S, hsum])
  have hts : ∀ a x, ρ a x = 0 → t (e a + 1) x = t (e a) x := fun a x h => Subtype.ext (by
    have hf : (Finset.univ.filter fun b => (e b : ℕ) < e a + 1) =
        insert a (Finset.univ.filter fun b => (e b : ℕ) < e a) := by
      ext b
      rw [Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_filter_univ, Nat.lt_succ_iff,
        le_iff_eq_or_lt, Fin.val_inj, e.injective.eq_iff]
    simp only [t, S]
    rw [hf, Finset.sum_insert (by simp), h, zero_add])
  let D : ℕ → X → K →L[ℂ] K := fun k x => P (t (k + 1) x) - P (t k x)
  have hD : ∀ x {k l : ℕ}, k < l → D k x * D l x = 0 ∧ D l x * D k x = 0 := fun x k l hkl => by
    have h₁ := hPm _ _ (htm x (show k ≤ l from hkl.le))
    have h₂ := hPm _ _ (htm x (show k ≤ l + 1 by omega))
    have h₃ := hPm _ _ (htm x (show k + 1 ≤ l from hkl))
    have h₄ := hPm _ _ (htm x (show k + 1 ≤ l + 1 by omega))
    simp only [D, sub_mul, mul_sub, h₁, h₂, h₃, h₄]
    exact ⟨by abel, by abel⟩
  refine ⟨fun a x => D (e a) x, fun a x hx => ?_, fun a b x hab => ?_, fun a x => ?_, fun x => ?_,
    fun a x => ?_, fun a v => ?_⟩
  · have h : ρ a x = 0 := by
      by_contra h
      exact hx (hρ a (subset_tsupport _ h))
    simp only [D, hts a x h, sub_self]
  · have hne : (e a : ℕ) ≠ e b := fun h => hab (e.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne with h | h
    exacts [(hD x h).1, (hD x h).2]
  · have h := hPm _ _ (htm x (Nat.le_succ (e a)))
    have h' : ∀ s, P s * P s = P s := fun s => (hPm s s le_rfl).1
    simp only [D, sub_mul, mul_sub, h, h']
    abel
  · rw [e.sum_comp fun i => D i x, Fin.sum_univ_eq_sum_range fun i => D i x]
    simp only [D]
    rw [Finset.sum_range_sub fun k => P (t k x), ht0, ht1, hP0, hP1, sub_zero]
  · have h : ∀ s, star (P s) = P s := fun s => by
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact ((ContinuousLinearMap.eq_adjoint_iff _ _).2 (hPs s)).symm
    rw [star_sub, h, h]
  · exact ((hPc v).comp (htc _)).sub ((hPc v).comp (htc _))

/-- **The switching operators.** -/
theorem exists_switch (hK : ¬ FiniteDimensional ℂ K) (hA : ∀ a, IsOpen (A a))
    (hcov : ∀ x, ∃ a, x ∈ A a) {T : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : K × K => T q.1 q.2)).topologicalClosure = ⊤)
    {θ : unitary (K →L[ℂ] K) × unitary (K →L[ℂ] K) →* unitary (K →L[ℂ] K)}
    (hθ : ∀ u v x y, (θ (u, v)).1 (T x y) = T (u.1 x) (v.1 y)) :
    ∃ S : X → (κ → unitary (K →L[ℂ] K)) → unitary (K →L[ℂ] K),
      (∀ x N N', (∀ a, x ∈ A a → N a = N' a) → S x N = S x N') ∧
      (∀ x N m m', S x (fun a => m * N a * m') = θ (m, 1) * S x N * θ (m', 1)) ∧
      ∀ {Z : Type} [TopologicalSpace Z] (p : Z → X) (N : κ → Z → unitary (K →L[ℂ] K)) (s : Set Z),
        ContinuousOn p s → (∀ a, IsStrongOn (N a) (s ∩ p ⁻¹' A a)) →
          IsStrongOn (fun z => S (p z) fun a => N a z) s := by
  obtain ⟨E, hE0, hEo, hEi, hE1, hEs, hEc⟩ := exists_projections hK hA hcov
  obtain ⟨L, R, hL, hR⟩ := exists_tensorOperators hT hd
  have hdense := Submodule.dense_iff_topologicalClosure_eq_top.2 hd
  have hext : ∀ {B C : K →L[ℂ] K}, (∀ x y, B (T x y) = C (T x y)) → B = C := fun h =>
    ContinuousLinearMap.ext_on hdense (forall_mem_range.2 fun q => h q.1 q.2)
  have hext' : ∀ {B C : K →L[ℂ] K}, (∀ x y x' y', inner ℂ (B (T x y)) (T x' y') =
      inner ℂ (C (T x y)) (T x' y')) → B = C := fun {B C} h => hext fun x y =>
    ext_inner_right ℂ fun z => congrFun (congrArg DFunLike.coe (ContinuousLinearMap.ext_on
      (f := innerSL ℂ (B (T x y))) (g := innerSL ℂ (C (T x y))) hdense
      (forall_mem_range.2 fun q => h x y q.1 q.2))) z
  have hRs : ∀ B, R (star B) = star (R B) := fun B => hext' fun x y x' y' => by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      hR, hT]
  have hθL : ∀ u, ((θ (u, 1)).1 : K →L[ℂ] K) = L u.1 := fun u => hext fun x y => by
    rw [hθ, hL]
    rfl
  have hcomm : ∀ B C, R B * L C = L C * R B := fun B C => hext fun x y => by
    simp only [mul_apply_eq_comp, hL, hR]
  let W : X → (κ → unitary (K →L[ℂ] K)) → K →L[ℂ] K := fun x N =>
    ∑ a, (θ (N a, 1)).1 * R (E a x)
  have hθR : ∀ u B, R B * (θ (u, 1)).1 = (θ (u, 1)).1 * R B := fun u B => by rw [hθL, hcomm]
  have hsum : ∀ x, ∑ a, R (E a x) = 1 := fun x => by rw [← map_sum, hE1, map_one]
  have hθm : ∀ u v : unitary (K →L[ℂ] K), (θ (u, 1)).1 * (θ (v, 1)).1 = (θ (u * v, 1)).1 :=
    fun u v => by rw [← Submonoid.coe_mul, ← map_mul, Prod.mk_mul_mk, one_mul]
  have h₁ : ∀ u v B C, R B * (θ (u, 1)).1 * ((θ (v, 1)).1 * R C) = (θ (u * v, 1)).1 * R (B * C) :=
    fun u v B C => by rw [hθR, mul_assoc, ← mul_assoc (R B), hθR, mul_assoc, ← map_mul, ← mul_assoc,
      hθm]
  have h₂ : ∀ u v B C, (θ (u, 1)).1 * R B * (R C * (θ (v, 1)).1) = (θ (u * v, 1)).1 * R (B * C) :=
    fun u v B C => by rw [mul_assoc, ← mul_assoc (R B), ← map_mul, hθR, ← mul_assoc, hθm]
  have hW : ∀ x N, W x N ∈ unitary (K →L[ℂ] K) := fun x N => by
    have hstar : star (W x N) = ∑ a, R (E a x) * (θ (star (N a), 1)).1 := by
      simp only [W, star_sum, star_mul, ← hRs, hEs]
      refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
      rw [← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv, Unitary.star_eq_inv, Prod.inv_mk,
        inv_one]
    rw [Unitary.mem_iff, hstar, ← hsum x]
    simp only [W, Finset.sum_mul_sum, h₁, h₂]
    constructor <;>
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [hEo a b x hb.symm, map_zero, mul_zero])
        (by simp), hEi]
      simp [← Prod.one_eq_mk]
  refine ⟨fun x N => ⟨W x N, hW x N⟩,
    fun x N N' h => Subtype.ext (Finset.sum_congr rfl fun a _ => ?_),
    fun x N m m' => Subtype.ext ?_, fun p N s hp hN => isStrongOn_of_dense hd
      (forall_mem_range.2 fun q => ?_)⟩
  · by_cases ha : x ∈ A a
    · rw [h a ha]
    · rw [hE0 a x ha, map_zero, mul_zero, mul_zero]
  · simp only [Submonoid.coe_mul, W, Finset.mul_sum, Finset.sum_mul, mul_assoc, hθR]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hθm, ← hθm, mul_assoc, mul_assoc]
  · simp only [W, sum_apply, mul_apply_eq_comp, hR, hθ, OneMemClass.coe_one, one_apply_eq_self]
    refine continuousOn_finsetSum _ fun a _ z₀ hz₀ => ?_
    have hE : ContinuousWithinAt (fun z => E a (p z) q.2) s z₀ :=
      (hEc a q.2).continuousAt.comp_continuousWithinAt (hp z₀ hz₀)
    by_cases ha : p z₀ ∈ A a
    · have hm : s ∩ p ⁻¹' A a ∈ 𝓝[s] z₀ := inter_mem self_mem_nhdsWithin
        ((hp z₀ hz₀).preimage_mem_nhdsWithin ((hA a).mem_nhds ha))
      exact ((T.mkContinuous₂ 1 fun x y => by
        rw [one_mul]
        exact (norm_tensor_eq hT x y).le).continuous₂.continuousAt.comp_continuousWithinAt
          (((hN a q.1 z₀ ⟨hz₀, ha⟩).mono_of_mem_nhdsWithin hm).prodMk hE))
    · rw [ContinuousWithinAt, hE0 a _ ha] at hE ⊢
      simp only [zero_apply, map_zero] at hE ⊢
      refine squeeze_zero_norm (fun z => (norm_tensor_eq hT _ _).le) ?_
      simp only [Unitary.norm_map]
      simpa using hE.norm.const_mul ‖q.1‖

end FurtherProofs.PushForward
