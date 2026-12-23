/-
Functions that rise from the edge of a tube to a surface about it through low critical points.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Germ

/-!
# Low heights between a tube and a surface

Between the edge `k = 0` of a tube `k ≤ 0` and the surface `h = 0` that bounds a side `0 ≤ h` about
it, a low height is a smooth function that rises across both edges and between them has only
non-degenerate low critical points: the side grows from the tube by handles of index at most one.
Only the directions in which it rises matter along the edges, not its values there.

## Main definitions

* `FurtherProofs.ContactClass.IsLowHeight k h f`: `f` is such a function.

## Main results

* `FurtherProofs.ContactClass.exists_join`: a function is continued by a higher one.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- Between the tube `k ≤ 0` and the surface `h = 0` the smooth function `f` has only
non-degenerate low critical points; it rises with `k` at the edge of the tube and against `h` at the
surface. -/
structure IsLowHeight (k h f : M → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f
  /-- At the edge of the tube it rises in a direction that leaves the tube. -/
  exists_inner : ∀ x, k x = 0 → ∃ v, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x v ∧
    0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x v
  /-- At the surface it rises in a direction that leaves the side. -/
  exists_outer : ∀ x, h x = 0 → ∃ v, differential (𝓡 3) 𝓘(ℝ, ℝ) h x v < 0 ∧
    0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x v
  /-- The critical points between are non-degenerate and low. -/
  isLow : ∀ x, 0 < k x → 0 < h x → IsCriticalPoint (𝓡 3) f x →
    IsNondegenerateCriticalPoint (𝓡 3) f x ∧ IsLowCritical f x

omit [IsManifold (𝓡 3) ∞ M] in
/-- Where `H` is between `α` and `β` a function is continued by a higher one; in each direction in
which both rise with `H` the new function rises. -/
theorem exists_join {H f g : M → ℝ} (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {α β : ℝ} (hαβ : α < β)
    (hfg : ∀ x, α ≤ H x → H x ≤ β → f x ≤ g x) :
    ∃ F : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F ∧ (∀ x, H x ≤ α → F x = f x) ∧
      (∀ x, β ≤ H x → F x = g x) ∧ ∀ x, α ≤ H x → H x ≤ β → f x ≤ F x ∧ F x ≤ g x ∧
        ∀ v, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) H x v → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x v →
          0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g x v → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) F x v := by
  have hβ : 0 < β - α := sub_pos.2 hαβ
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - α) / (β - α))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ' : ∀ t, 0 ≤ deriv χ t := fun t => Monotone.deriv_nonneg
    (Real.smoothTransition.monotone.comp fun a b hab =>
      div_le_div_of_nonneg_right (sub_le_sub_right hab α) hβ.le)
  refine ⟨fun x => f x + χ (H x) * (g x - f x), hf.add ((hχ.contMDiff.comp hH).mul (hg.sub hf)),
    fun x hx => ?_, fun x hx => ?_, fun x h1 h2 => ?_⟩
  · have : χ (H x) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) hβ.le)
    simp [this]
  · have : χ (H x) = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div hβ).2 (sub_le_sub_right hx α))
    simp [this]
  · have h0 : 0 ≤ χ (H x) := Real.smoothTransition.nonneg _
    have h1' : χ (H x) ≤ 1 := Real.smoothTransition.le_one _
    have hd := sub_nonneg.2 (hfg x h1 h2)
    refine ⟨le_add_of_nonneg_right (mul_nonneg h0 hd), ?_, fun v hHv hfv hgv => ?_⟩
    · exact le_sub_iff_add_le'.1 (mul_le_of_le_one_left hd h1')
    have dH := (hH.mdifferentiable (by simp) x).hasMFDerivAt
    have df := (hf.mdifferentiable (by simp) x).hasMFDerivAt
    have dg := (hg.mdifferentiable (by simp) x).hasMFDerivAt
    have dχ := ((hχ.differentiable (by simp) (H x)).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp x dH)
    have key := (df.add (dχ.mul (dg.sub df))).mfderiv
    have key' : differential (𝓡 3) 𝓘(ℝ, ℝ) (fun x => f x + χ (H x) * (g x - f x)) x v =
      differential (𝓡 3) 𝓘(ℝ, ℝ) f x v + (χ (H x) * (differential (𝓡 3) 𝓘(ℝ, ℝ) g x v -
        differential (𝓡 3) 𝓘(ℝ, ℝ) f x v) + (g x - f x) * (deriv χ (H x) *
          differential (𝓡 3) 𝓘(ℝ, ℝ) H x v)) := by
      refine (DFunLike.congr_fun key v).trans ?_
      change differential (𝓡 3) 𝓘(ℝ, ℝ) f x v + (χ (H x) * (differential (𝓡 3) 𝓘(ℝ, ℝ) g x v -
        differential (𝓡 3) 𝓘(ℝ, ℝ) f x v) + (g x - f x) * (differential (𝓡 3) 𝓘(ℝ, ℝ) H x v *
          deriv χ (H x))) = _
      ring
    rw [key']
    have := mul_nonneg hd (mul_nonneg (hχ' (H x)) hHv.le)
    rcases h0.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h hgv, mul_le_mul_of_nonneg_right h1' hfv.le]

end FurtherProofs.ContactClass

end
