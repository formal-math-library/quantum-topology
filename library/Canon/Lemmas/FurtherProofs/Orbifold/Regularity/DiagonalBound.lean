/-
Higher derivatives are bounded by their values on the diagonal.
-/
import Canon.Lemmas.Geometry.Manifold.JetBundle.Symmetric
import Mathlib.Data.Nat.Choose.Sum

/-!
# Higher derivatives on the diagonal

A symmetric multilinear map is determined by its values on vectors with equal components.  So the
norm of a higher derivative is bounded by the derivatives along lines.

## Main results

* `FurtherProofs.factorial_smul_eq_sum`: polarisation.
* `FurtherProofs.norm_iteratedFDeriv_le_of_diagonal`: the bound.
-/

open Finset
open scoped ContDiff Nat

namespace FurtherProofs

variable {m : ℕ}

/-- **Polarisation.**  The values of a symmetric multilinear map are sums of its values on the
diagonal. -/
theorem factorial_smul_eq_sum {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G]
    [Module ℝ G] (f : MultilinearMap ℝ (fun _ : Fin m => E) G)
    (hf : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E), f (v ∘ σ) = f v) (w : Fin m → E) :
    m ! • f w = ∑ s : Finset (Fin m), (-1 : ℤ) ^ s.card • f fun _ => ∑ i ∈ sᶜ, w i := by
  have h1 (s : Finset (Fin m)) : (f fun _ => ∑ i ∈ sᶜ, w i) =
      ∑ r : Fin m → Fin m, if s ⊆ (univ.image r)ᶜ then f (w ∘ r) else 0 := by
    rw [f.map_sum_finset, ← sum_filter]
    refine sum_congr (Finset.ext fun r => ?_) fun r _ => rfl
    simp only [Fintype.mem_piFinset, mem_compl, mem_filter, mem_univ, true_and, subset_iff,
      mem_image, not_exists]
    exact ⟨fun h x hx i hi => h i (hi ▸ hx), fun h i hi => h hi i rfl⟩
  have h2 (r : Fin m → Fin m) : ∑ s : Finset (Fin m),
      (-1 : ℤ) ^ s.card • (if s ⊆ (univ.image r)ᶜ then f (w ∘ r) else 0) =
        if Function.Surjective r then f (w ∘ r) else 0 := by
    simp only [smul_ite, smul_zero, ← sum_filter]
    rw [← sum_smul, show ({s | s ⊆ (univ.image r)ᶜ} : Finset (Finset (Fin m))) =
      (univ.image r)ᶜ.powerset from Finset.ext fun s => by simp, sum_powerset_neg_one_pow_card]
    have h3 : (univ.image r)ᶜ = ∅ ↔ Function.Surjective r := by
      simp [compl_eq_empty_iff, Finset.eq_univ_iff_forall, Function.Surjective]
    simp only [h3]
    split_ifs <;> simp
  simp only [h1, smul_sum]
  rw [sum_comm]
  simp only [h2, ← sum_filter]
  have h3 : ∑ r : Fin m → Fin m with Function.Surjective r, f (w ∘ r) =
      ∑ σ : Equiv.Perm (Fin m), f (w ∘ σ) := by
    refine (sum_bij (fun (σ : Equiv.Perm (Fin m)) _ => ⇑σ) (fun σ _ => by simp [σ.surjective])
      (fun σ _ τ _ h => DFunLike.coe_injective h) (fun r hr => ?_) fun σ _ => rfl).symm
    exact ⟨Equiv.ofBijective r (Finite.surjective_iff_bijective.1 (mem_filter.1 hr).2), mem_univ _,
      rfl⟩
  simp only [h3, hf, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]

/-- **The norm of a higher derivative** is bounded by its values on the diagonal. -/
theorem norm_iteratedFDeriv_le_of_diagonal {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} {z : E} {C : ℝ} (hf : ContDiffAt ℝ m f z)
    (h : ∀ w, ‖w‖ ≤ 1 → ‖iteratedFDeriv ℝ m f z fun _ => w‖ ≤ C) :
    ‖iteratedFDeriv ℝ m f z‖ ≤ (2 * m) ^ m * C := by
  set D := iteratedFDeriv ℝ m f z
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0 (by simp))
  -- the values on the diagonal
  have h1 (u : E) (hu : ‖u‖ ≤ m) : ‖D fun _ => u‖ ≤ m ^ m * C := by
    rcases eq_or_ne m 0 with rfl | hm
    · simpa using h u (by simpa using hu.trans (by simp))
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
    have h2 := D.map_smul_univ (fun _ => (m : ℝ)) fun _ => (m : ℝ)⁻¹ • u
    simp only [smul_inv_smul₀ hm'.ne', Finset.prod_const, card_univ, Fintype.card_fin] at h2
    rw [h2, norm_smul, norm_pow, Real.norm_of_nonneg hm'.le]
    refine mul_le_mul_of_nonneg_left (h _ ?_) (by positivity)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hm'.le, inv_mul_le_iff₀ hm', mul_one]
    exact hu
  -- the values on vectors of length at most one
  have h2 (w : Fin m → E) (hw : ∀ i, ‖w i‖ ≤ 1) : ‖D w‖ ≤ (2 * m) ^ m * C := by
    have h3 := factorial_smul_eq_sum D.toMultilinearMap
      (Manifold.JetSpace.iteratedFDeriv_comp_perm hf) w
    have h4 : ‖m ! • D w‖ ≤ ∑ _s : Finset (Fin m), (m : ℝ) ^ m * C := by
      refine (congrArg norm h3).trans_le (norm_sum_le_of_le _ fun s _ => ?_)
      refine le_trans (le_of_eq ?_) (h1 (∑ i ∈ sᶜ, w i) ((norm_sum_le_of_le _ fun i _ =>
        hw i).trans ?_))
      · rcases neg_one_pow_eq_or ℤ s.card with h | h <;> simp [h]
      · simpa using sᶜ.card_le_univ
    rw [Finset.sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      Real.norm_natCast] at h4
    exact (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 m.factorial_pos)).trans h4
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
  by_cases hw : ∃ i, w i = 0
  · obtain ⟨i, hi⟩ := hw
    rw [D.map_coord_zero i hi, norm_zero]
    positivity
  · have hw' (i : Fin m) : w i ≠ 0 := fun h => hw ⟨i, h⟩
    have h3 := D.map_smul_univ (fun i => ‖w i‖) fun i => ‖w i‖⁻¹ • w i
    simp only [smul_inv_smul₀ (norm_ne_zero_iff.2 (hw' _))] at h3
    rw [h3, norm_smul, norm_prod, mul_comm]
    simp only [norm_norm]
    refine mul_le_mul_of_nonneg_right (h2 _ fun i => ?_) (by positivity)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw' i))]

end FurtherProofs
