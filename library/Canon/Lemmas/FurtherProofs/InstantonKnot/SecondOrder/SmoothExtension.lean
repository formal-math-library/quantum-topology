/-
Smooth maps which are defined on a dense set of vectors.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.LineDerivatives
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Smooth extensions

Let a linear map from a vector space without a topology have a dense range in a normed space.  A map
on the vector space which is smooth on families with finitely many parameters, and whose derivatives
along lines are bounded on bounded sets, comes from a smooth map on the normed space.

## Main results

* `FurtherProofs.InstantonKnot.norm_sub_le_of_lines`: the mean value inequality.
* `FurtherProofs.InstantonKnot.exists_contDiff_extension_of_denseRange`: the smooth map.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {U X Z : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {e : U →ₗ[ℝ] X} {f : U → Z}

section Lines

variable (hf : ∀ a b, ContDiff ℝ ∞ fun s : ℝ => f (a + s • b))
include hf

/-- The derivative along a line. -/
private theorem hasDerivAt_line (a b : U) (t : ℝ) : HasDerivAt (fun s : ℝ => f (a + s • b))
    (iteratedDeriv 1 (fun s : ℝ => f (a + t • b + s • b)) 0) t := by
  have h1 := ((hf a b).differentiable (by simp) t).hasDerivAt
  refine h1.congr_deriv ?_
  have h2 : (fun s : ℝ => f (a + t • b + s • b)) = fun s => (fun s => f (a + s • b)) (t + s) := by
    funext s
    simp only [add_smul, add_assoc]
  rw [iteratedDeriv_one, h2]
  exact ((deriv_comp_const_add (f := fun s : ℝ => f (a + s • b)) t 0).trans
    (by rw [add_zero])).symm

/-- **The mean value inequality** on a ball, with the derivatives along lines. -/
theorem norm_sub_le_of_lines {R C : ℝ} (hC : ∀ a b, ‖e a‖ ≤ R → ‖e b‖ ≤ R →
    ‖iteratedDeriv 1 (fun s : ℝ => f (a + s • b)) 0‖ ≤ C) {a : U} (ha : ‖e a‖ ≤ R) :
    ‖f a - f 0‖ ≤ C := by
  simpa using norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ => f (0 + s • a))
    (C := C) (fun t _ => (hasDerivAt_line hf 0 a t).hasDerivWithinAt) fun t ht => hC _ _ (by
      rw [zero_add, map_smul, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans ha) ha

variable (hb : ∀ R : ℝ, ∃ C, ∀ a b, ‖e a‖ ≤ R → ‖e b‖ ≤ R →
  ‖iteratedDeriv 1 (fun s : ℝ => f (a + s • b)) 0‖ ≤ C)
include hb

/-- The map depends on the image of the vector only. -/
private theorem eq_of_map_eq {a b : U} (h : e a = e b) : f a = f b := by
  obtain ⟨C, hC⟩ := hb ‖e a‖
  have h0 : e (b - a) = 0 := by rw [map_sub, h, sub_self]
  have h1 (t : ℝ) : iteratedDeriv 1 (fun s : ℝ => f (a + t • (b - a) + s • (b - a))) 0 = 0 := by
    set D := iteratedDeriv 1 (fun s : ℝ => f (a + t • (b - a) + s • (b - a))) 0 with hD
    have h2 (r : ℝ) : r * ‖D‖ ≤ C := by
      have h3 := hC (a + t • (b - a)) (r • (b - a)) (by simp [h0]) (by simp [h0])
      have h4 : HasDerivAt (fun s : ℝ => f (a + t • (b - a) + s • r • (b - a))) (r • D) 0 := by
        have h5 := hasDerivAt_line hf (a + t • (b - a)) (b - a) 0
        rw [zero_smul, add_zero] at h5
        have h6 := h5.scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const r) (by simp)
        simpa only [Function.comp_def, id, one_mul, smul_smul] using h6
      rw [iteratedDeriv_one, h4.deriv, norm_smul] at h3
      exact (mul_le_mul_of_nonneg_right (le_abs_self r) (norm_nonneg D)).trans h3
    by_contra hne
    have h5 := h2 ((C + 1) / ‖D‖)
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 hne)] at h5
    linarith
  have h2 := is_const_of_deriv_eq_zero (f := fun s : ℝ => f (a + s • (b - a)))
    ((hf a (b - a)).differentiable (by simp))
    (fun t => ((hasDerivAt_line hf a (b - a) t).deriv).trans (h1 t)) 0 1
  simpa using h2

/-- The map is bounded on bounded sets. -/
private theorem exists_norm_le (R : ℝ) : ∃ C, ∀ a, ‖e a‖ ≤ R → ‖f a‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb R
  exact ⟨‖f 0‖ + C, fun a ha => norm_le_norm_add_const_of_dist_le
    ((dist_eq_norm _ _).trans_le (norm_sub_le_of_lines hf hC ha))⟩

end Lines

/-- **Smooth extensions.** -/
theorem exists_contDiff_extension_of_denseRange [CompleteSpace Z] (he : DenseRange e)
    (hf : ∀ (n : ℕ) (a : U) (b : Fin n → U),
      ContDiff ℝ ∞ fun s : Fin n → ℝ => f (a + ∑ k, s k • b k))
    (hb : ∀ (m : ℕ) (R : ℝ), ∃ C, ∀ a b, ‖e a‖ ≤ R → ‖e b‖ ≤ R →
      ‖iteratedDeriv (m + 1) (fun s : ℝ => f (a + s • b)) 0‖ ≤ C) :
    ∃ g : X → Z, ContDiff ℝ ∞ g ∧ ∀ a, g (e a) = f a := by
  have hl (a b : U) : ContDiff ℝ ∞ fun s : ℝ => f (a + s • b) := by
    have h1 : ContDiff ℝ ∞ fun (s : ℝ) (_ : Fin 1) => s := contDiff_pi.2 fun _ => contDiff_id
    simpa [Function.comp_def] using (hf 1 a fun _ => b).comp h1
  have h0 (R : ℝ) : ∃ C, ∀ a b, ‖e a‖ ≤ R → ‖e b‖ ≤ R →
      ‖iteratedDeriv 1 (fun s : ℝ => f (a + s • b)) 0‖ ≤ C := hb 0 R
  choose σ hσ using fun v : LinearMap.range e => v.2
  have h1 (n : ℕ) (a : LinearMap.range e) (b : Fin n → LinearMap.range e) (s : Fin n → ℝ) :
      f (σ (a + ∑ k, s k • b k)) = f (σ a + ∑ k, s k • σ (b k)) :=
    eq_of_map_eq hl h0 (by simp [hσ])
  have h2 (a b : LinearMap.range e) (s : ℝ) : f (σ (a + s • b)) = f (σ a + s • σ b) :=
    eq_of_map_eq hl h0 (by simp [hσ])
  have h3 (n : ℕ) (R : ℝ) : ∃ C, ∀ a b : LinearMap.range e, ‖a‖ ≤ R → ‖b‖ ≤ 1 →
      ‖iteratedDeriv n (fun s : ℝ => f (σ (a + s • b))) 0‖ ≤ C := by
    simp only [h2]
    cases n with
    | zero =>
      obtain ⟨C, hC⟩ := exists_norm_le hl h0 R
      exact ⟨C, fun a b ha _ => by simpa using hC (σ a) (by rwa [hσ])⟩
    | succ m =>
      obtain ⟨C, hC⟩ := hb m (max R 1)
      exact ⟨C, fun a b ha hb => hC _ _ (by rw [hσ]; exact ha.trans (le_max_left _ _))
        (by rw [hσ]; exact hb.trans (le_max_right _ _))⟩
  obtain ⟨g, hg, hgf, -⟩ := FarTopology.InstantonClosed.exists_contDiff_extension_of_lines
    (V := LinearMap.range e) he (fun v => f (σ v))
    (fun n a b => by simpa only [h1] using hf n (σ a) fun k => σ (b k)) h3
  exact ⟨g, hg, fun a => (hgf ⟨e a, a, rfl⟩).trans (eq_of_map_eq hl h0 (hσ _))⟩

end FurtherProofs.InstantonKnot
