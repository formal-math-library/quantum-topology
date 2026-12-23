/-
The first derivatives of a function that do not vanish at a point.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Leading terms

When the derivatives of order less than `l` of a function vanish at a point, its derivative of order
`l` is its leading term there.  The leading term of a product with another function is that of the
function times the value of the other, and the leading term of a composite is the composite of the
leading term with the derivative.

## Main results

* `FurtherTheory.Faithful.iteratedFDeriv_bilinear`: leading terms of products;
* `FurtherTheory.Faithful.iteratedFDeriv_comp`: leading terms of composites.
-/

open Filter
open scoped ContDiff Topology

namespace FurtherTheory.Faithful

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V V' : Type u} [NormedAddCommGroup V]
  [NormedSpace 𝕜 V] [NormedAddCommGroup V'] [NormedSpace 𝕜 V']

/-- **Leading terms of products.** -/
theorem iteratedFDeriv_bilinear {W W' W'' : Type u} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup W'] [NormedSpace 𝕜 W'] [NormedAddCommGroup W''] [NormedSpace 𝕜 W'']
    (B : W →L[𝕜] W' →L[𝕜] W'') {G : V → W} {H : V → W'} {c : V} (hG : ContDiffAt 𝕜 ∞ G c)
    (hH : ContDiffAt 𝕜 ∞ H c) {l : ℕ} (h0 : ∀ j < l, iteratedFDeriv 𝕜 j G c = 0) :
    (∀ j < l, iteratedFDeriv 𝕜 j (fun y => B (G y) (H y)) c = 0) ∧
      ∀ w, iteratedFDeriv 𝕜 l (fun y => B (G y) (H y)) c w =
        B (iteratedFDeriv 𝕜 l G c w) (H c) := by
  induction l generalizing W W' W'' with
  | zero => exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun w => by simp⟩
  | succ l ih =>
    obtain ⟨h1, h2⟩ := ih B hG hH fun j hj => h0 j (hj.trans l.lt_succ_self)
    refine ⟨fun j hj => ?_, fun w => ?_⟩
    · obtain hj | rfl := Nat.lt_succ_iff_lt_or_eq.1 hj
      · exact h1 j hj
      · ext w
        rw [h2, h0 j j.lt_succ_self]
        simp
    · have hG' : ContDiffAt 𝕜 ∞ (fderiv 𝕜 G) c := hG.fderiv_right (by simp)
      have hH' : ContDiffAt 𝕜 ∞ (fderiv 𝕜 H) c := hH.fderiv_right (by simp)
      have hd : fderiv 𝕜 (fun y => B (G y) (H y)) =ᶠ[𝓝 c]
          (fun y => B.precompR V (G y) (fderiv 𝕜 H y)) +
            fun y => B.precompL V (fderiv 𝕜 G y) (H y) := by
        filter_upwards [(hG.of_le (m := 1) (by simp)).eventually (by simp),
          (hH.of_le (m := 1) (by simp)).eventually (by simp)] with y hy hy'
        exact B.fderiv_of_bilinear (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp))
      obtain ⟨-, h3⟩ := ih (B.precompR V) hG hH' fun j hj => h0 j (hj.trans l.lt_succ_self)
      obtain ⟨-, h4⟩ := ih (B.precompL V) hG' hH fun j hj => by
        ext w v
        have h := iteratedFDeriv_succ_apply_right (𝕜 := 𝕜) (f := G) (x := c)
          (Fin.snoc (α := fun _ => V) w v)
        rw [h0 _ (Nat.succ_lt_succ hj)] at h
        simpa using h.symm
      have h5 : ContDiffAt 𝕜 ∞ (fun y => B.precompR V (G y) (fderiv 𝕜 H y)) c :=
        (B.precompR V).isBoundedBilinearMap.contDiff.contDiffAt.comp₂ hG hH'
      have h6 : ContDiffAt 𝕜 ∞ (fun y => B.precompL V (fderiv 𝕜 G y) (H y)) c :=
        (B.precompL V).isBoundedBilinearMap.contDiff.contDiffAt.comp₂ hG' hH
      rw [iteratedFDeriv_succ_apply_right, (hd.iteratedFDeriv 𝕜 l).self_of_nhds,
        iteratedFDeriv_add_apply (h5.of_le (by exact_mod_cast le_top))
          (h6.of_le (by exact_mod_cast le_top)), add_apply, h3, h4,
        h0 l l.lt_succ_self, iteratedFDeriv_succ_apply_right]
      simp

/-- **Leading terms of composites.** -/
theorem iteratedFDeriv_comp {W : Type u} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {G : V' → W}
    {τ : V → V'} {c : V} (hG : ContDiffAt 𝕜 ∞ G (τ c)) (hτ : ContDiffAt 𝕜 ∞ τ c) {l : ℕ}
    (h0 : ∀ j < l, iteratedFDeriv 𝕜 j G (τ c) = 0) :
    (∀ j < l, iteratedFDeriv 𝕜 j (fun y => G (τ y)) c = 0) ∧
      ∀ w, iteratedFDeriv 𝕜 l (fun y => G (τ y)) c w =
        iteratedFDeriv 𝕜 l G (τ c) fun i => fderiv 𝕜 τ c (w i) := by
  induction l generalizing W with
  | zero => exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun w => by simp⟩
  | succ l ih =>
    obtain ⟨h1, h2⟩ := ih hG fun j hj => h0 j (hj.trans l.lt_succ_self)
    refine ⟨fun j hj => ?_, fun w => ?_⟩
    · obtain hj | rfl := Nat.lt_succ_iff_lt_or_eq.1 hj
      · exact h1 j hj
      · ext w
        rw [h2, h0 j j.lt_succ_self]
        simp
    · have hG' : ContDiffAt 𝕜 ∞ (fderiv 𝕜 G) (τ c) := hG.fderiv_right (by simp)
      have hτ' : ContDiffAt 𝕜 ∞ (fderiv 𝕜 τ) c := hτ.fderiv_right (by simp)
      have hd : fderiv 𝕜 (fun y => G (τ y)) =ᶠ[𝓝 c] fun y =>
          ContinuousLinearMap.compL 𝕜 V V' W (fderiv 𝕜 G (τ y)) (fderiv 𝕜 τ y) := by
        filter_upwards [hτ.continuousAt.eventually
          ((hG.of_le (m := 1) (by simp)).eventually (by simp)),
          (hτ.of_le (m := 1) (by simp)).eventually (by simp)] with y hy hy'
        exact fderiv_fun_comp y (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp))
      obtain ⟨h3, h4⟩ := ih hG' fun j hj => by
        ext w v
        have h := iteratedFDeriv_succ_apply_right (𝕜 := 𝕜) (f := G) (x := τ c)
          (Fin.snoc (α := fun _ => V') w v)
        rw [h0 _ (Nat.succ_lt_succ hj)] at h
        simpa using h.symm
      rw [iteratedFDeriv_succ_apply_right, (hd.iteratedFDeriv 𝕜 l).self_of_nhds,
        (iteratedFDeriv_bilinear _ (G := fun y => fderiv 𝕜 G (τ y)) (hG'.comp c hτ) hτ' h3).2, h4,
        iteratedFDeriv_succ_apply_right]
      rfl

end FurtherTheory.Faithful
