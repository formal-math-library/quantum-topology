/-
The complement of a bounded convex set of the plane.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Complements of bounded convex sets

From a point outside a bounded convex set of the plane a ray leads away from the set.

* `FloerLinks.EventValues.isPreconnected_compl_of_convex`: bounded convex sets have connected
  complements.
-/

open Set Metric

namespace FloerLinks.EventValues

/-- The complement of a bounded convex set of the plane is preconnected. -/
theorem isPreconnected_compl_of_convex {U : Set (ℝ × ℝ)} (hU : Convex ℝ U)
    (hb : Bornology.IsBounded U) (hne : U.Nonempty) : IsPreconnected Uᶜ := by
  obtain ⟨c, hcU⟩ := hne
  obtain ⟨R, hR0, hR⟩ := hb.exists_pos_norm_le
  set W : Set (ℝ × ℝ) := {y | R < ‖y‖}
  have hWsub : W ⊆ Uᶜ := fun y hy hyU => (hR y hyU).not_gt hy
  have hrank : 1 < Module.rank ℝ (ℝ × ℝ) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp)
  have hW : IsPreconnected W := by
    have e : W = (fun q : (ℝ × ℝ) × ℝ => q.2 • q.1) '' (sphere 0 1 ×ˢ Ioi R) := by
      ext y
      constructor
      · intro hy
        have hy0 : ‖y‖ ≠ 0 := (hR0.trans hy).ne'
        exact ⟨(‖y‖⁻¹ • y, ‖y‖), ⟨by simp [norm_smul, hy0], hy⟩, by simp [smul_smul, hy0]⟩
      · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
        have hu1 : ‖u‖ = 1 := by simpa using hu
        show R < ‖s • u‖
        rw [norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_pos (hR0.trans hs)]
        exact hs
    rw [e]
    exact ((isPreconnected_sphere hrank 0 1).prod isPreconnected_Ioi).image _ (by fun_prop)
  obtain ⟨w, hw⟩ : ∃ w, w ∈ W := ⟨(R + 1, 0), by
    show R < ‖((R + 1, 0) : ℝ × ℝ)‖
    refine lt_of_lt_of_le ?_ (norm_fst_le _)
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith⟩
  refine isPreconnected_of_forall w fun x hx => ?_
  -- the ray through `x` from a point of the set
  set ray : Set (ℝ × ℝ) := (fun s : ℝ => c + s • (x - c)) '' Ici 1
  have hray : IsPreconnected ray := isPreconnected_Ici.image _ (by fun_prop)
  have hraysub : ray ⊆ Uᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hmem
    have hs' : (1 : ℝ) ≤ s := hs
    refine hx ?_
    have := hU.add_smul_sub_mem hcU hmem (t := s⁻¹)
      ⟨by positivity, inv_le_one_of_one_le₀ hs'⟩
    simpa [smul_smul, inv_mul_cancel₀ (show s ≠ 0 by positivity)] using this
  have hxc : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hx (e ▸ hcU))
  set s₀ : ℝ := max 1 ((R + ‖c‖ + 1) / ‖x - c‖)
  have hs₀ : c + s₀ • (x - c) ∈ W := by
    have h1 : R + ‖c‖ + 1 ≤ s₀ * ‖x - c‖ := (div_le_iff₀ hxc).1 (le_max_right _ _)
    have h2 : s₀ * ‖x - c‖ = ‖s₀ • (x - c)‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))]
    have h3 := norm_le_norm_add_norm_sub' (s₀ • (x - c)) (c + s₀ • (x - c))
    show R < ‖c + s₀ • (x - c)‖
    have h4 : ‖s₀ • (x - c) - (c + s₀ • (x - c))‖ = ‖c‖ := by
      rw [sub_add_cancel_right, norm_neg]
    linarith
  refine ⟨ray ∪ W, union_subset hraysub hWsub, Or.inr hw,
    Or.inl ⟨1, self_mem_Ici, by simp⟩,
    hray.union (c + s₀ • (x - c)) ⟨s₀, mem_Ici.2 (le_max_left _ _), rfl⟩ hs₀ hW⟩

end FloerLinks.EventValues
