/-
The height of a folded space as a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Fold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The height as a dual map

A space is made by gluing top to bottom.  The map to the circle that turns once while the height
rises from bottom to top is dual to the image of the top.

## Main result

* `InstantonKnot.IsFolding.exists_isDual`
-/

open Set Topology Filter Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S X Y Z : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {e : X → ℝ} {q : X → Y} {r : X → Z} {u : S × ℝ → Y} {v : S × ℝ → Z}
  {φ : S ≃ₜ S} {Ψ : Y ≃ Z}

/-- **The height of a folded space is dual to the image of the top.** -/
theorem IsFolding.exists_isDual [CompactSpace X] [T2Space Z] (he : Continuous e)
    (he1 : ∀ x, e x ∈ Icc (-1 : ℝ) 1) (hq : IsFolding e q) (hr : IsFolding e r)
    (h : IsReglued u v φ Ψ) (hΨ : ∀ x, e x ≠ -1 → Ψ (q x) = r x)
    (hu0 : range (fun p => u (p, 0)) = q '' {x | e x = 1})
    (hneg : ∀ p, ∀ᶠ w in 𝓝 (p, (0 : ℝ)), w.2 < 0 → ∃ x, q x = u w ∧ 0 < e x)
    (hpos : ∀ p, ∀ᶠ w in 𝓝 (p, (0 : ℝ)), 0 < w.2 → ∃ x, q x = u w ∧ e x < 0) :
    ∃ θ : C(Z, Circle), IsDual (fun z => (θ z : ℂ)) v ∧
      ∀ x, θ (r x) = Circle.exp (Real.pi * (1 + e x)) := by
  have hQ : IsQuotientMap (⟨r, hr.continuous⟩ : C(X, Z)) :=
    hr.continuous.isClosedMap.isQuotientMap hr.continuous hr.surjective
  let Θ : C(X, Circle) := ⟨fun x => Circle.exp (Real.pi * (1 + e x)), by fun_prop⟩
  have hend : ∀ x, e x = 1 ∨ e x = -1 → Θ x = 1 := fun x hx => by
    rcases hx with hx | hx
    · simp only [Θ, ContinuousMap.coe_mk, hx]
      rw [show Real.pi * (1 + 1) = 2 * Real.pi by ring, Circle.exp_two_pi]
    · simp [Θ, hx]
  have hΘ : FactorsThrough Θ (⟨r, hr.continuous⟩ : C(X, Z)) := fun x x' hx => by
    rcases hr.height x x' hx with h1 | h1 | h1
    · simp only [Θ, ContinuousMap.coe_mk, h1]
    · rw [hend x (.inl h1.1), hend x' (.inr h1.2)]
    · rw [hend x (.inr h1.1), hend x' (.inl h1.2)]
  have hθ : ∀ x, hQ.lift Θ hΘ (r x) = Θ x := DFunLike.congr_fun (hQ.lift_comp Θ hΘ)
  have him : ∀ x, (hQ.lift Θ hΘ (r x) : ℂ).im = Real.sin (Real.pi * (1 + e x)) := fun x => by
    rw [hθ]
    simp only [Θ, ContinuousMap.coe_mk, Circle.coe_exp]
    exact_mod_cast Complex.exp_ofReal_mul_I_im _
  -- off the middle there is neither top nor bottom
  have hne : ∀ x p t, q x = u (p, t) → t ≠ 0 → e x ≠ 1 ∧ e x ≠ -1 := fun x p t hx ht => by
    refine hq.ne_of_notMem fun h1 => ?_
    rw [← hu0, hx] at h1
    obtain ⟨p', hp⟩ := h1
    exact ht (congrArg Prod.snd (h.isOpenEmbedding_source.injective hp)).symm
  have hv0 : range (fun p => v (p, 0)) = r '' {x | e x = 1} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨x, hx, hxp⟩ := hu0.subset (mem_range_self p)
      refine ⟨x, hx, ?_⟩
      rw [← hΨ x (by rw [show e x = 1 from hx]; norm_num), hxp]
      exact h.apply_of_nonpos p 0 le_rfl
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp⟩ := hu0.superset ⟨x, hx, rfl⟩
      refine ⟨p, ?_⟩
      rw [← hΨ x (by rw [show e x = 1 from hx]; norm_num), ← hp]
      exact (h.apply_of_nonpos p 0 le_rfl).symm
  have hπ := Real.pi_pos
  refine ⟨hQ.lift Θ hΘ, ⟨by fun_prop, fun z => Circle.norm_coe _, fun z => ?_, fun p => ?_,
    fun p => ?_⟩, hθ⟩
  · obtain ⟨x, rfl⟩ := hr.surjective z
    rw [hv0, Circle.coe_eq_one, hθ]
    constructor
    · intro h1
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
      have h2 : 1 + e x = 2 * n := mul_left_cancel₀ hπ.ne' (by linarith)
      have h3 : (n : ℝ) ≤ 1 := by linarith [(he1 x).2]
      have h4 : (0 : ℝ) ≤ n := by linarith [(he1 x).1]
      have h5 : n ≤ 1 := by exact_mod_cast h3
      have h6 : 0 ≤ n := by exact_mod_cast h4
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · exact hr.top_eq_bottom.superset ⟨x, by norm_num at h2; exact (by linarith : e x = -1), rfl⟩
      · exact ⟨x, by norm_num at h2; exact (by linarith : e x = 1), rfl⟩
    · rintro ⟨x', hx', he'⟩
      rw [← hθ, ← he', hθ]
      exact hend x' (.inl hx')
  · have h1 : Tendsto (fun t : ℝ => (φ.symm p, t)) (𝓝[>] 0) (𝓝 (φ.symm p, 0)) :=
      ((Continuous.prodMk_right (φ.symm p)).tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually (hpos (φ.symm p)), self_mem_nhdsWithin] with t h2 ht
    obtain ⟨x, hx, hx0⟩ := h2 ht
    have h3 := (hne x _ t hx (ne_of_gt ht)).2
    have h4 : v (p, t) = r x := by
      rw [← hΨ x h3, hx]
      exact ((h.apply_of_pos _ t ht).trans (by rw [φ.apply_symm_apply])).symm
    rw [h4, him]
    have h5 := lt_of_le_of_ne (he1 x).1 h3.symm
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ (by linarith)) (by nlinarith)
  · have h1 : Tendsto (fun t : ℝ => (p, t)) (𝓝[<] 0) (𝓝 (p, 0)) :=
      ((Continuous.prodMk_right p).tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually (hneg p), self_mem_nhdsWithin] with t h2 ht
    obtain ⟨x, hx, hx0⟩ := h2 ht
    have h3 := hne x _ t hx (ne_of_lt ht)
    rw [show v (p, t) = r x by
      rw [← hΨ x h3.2, hx]
      exact (h.apply_of_nonpos p t (le_of_lt ht)).symm, him,
      show Real.pi * (1 + e x) = Real.pi * (e x - 1) + 2 * Real.pi by ring, Real.sin_add_two_pi]
    have h5 := lt_of_le_of_ne (he1 x).2 h3.1
    exact Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hπ (by linarith)) (by nlinarith)

end FurtherProofs.InstantonKnot
