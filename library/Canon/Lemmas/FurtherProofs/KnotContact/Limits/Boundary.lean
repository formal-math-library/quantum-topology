/-
Points of the boundary of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.HalfMaps
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The boundary of the half plane

The boundary of the half plane is the real line with a point at infinity.  Möbius transformations
act on the half plane with its boundary.

## Main definition

* `KnotContact.boundaryFilter`: the neighbourhoods of a point of the boundary of the half plane.

## Main results

* `KnotContact.tendsto_boundaryFilter_smul`: Möbius transformations are continuous up to the
  boundary.
* `KnotContact.tendsto_cocompact_of_ne`: places with different limits move apart.
-/

open Set Filter Topology UpperHalfPlane Bornology
open scoped MatrixGroups OnePoint

noncomputable section

namespace KnotContact

/-- The complex numbers near a point of the boundary of the half plane. -/
def boundaryFilter (x : OnePoint ℝ) : Filter ℂ :=
  x.elim (cobounded ℂ) fun t => 𝓝 (t : ℂ)

variable {α : Type*} {l : Filter α}

/-- Points that come nearer and nearer to a point of the boundary converge to it. -/
theorem tendsto_boundaryFilter {ε : α → ℝ} (hε : ∀ a, 0 < ε a) (hε' : Tendsto ε l (𝓝 0))
    {z : α → ℍ} {x : OnePoint ℝ} (h : ∀ a, IsNearBoundary (ε a) (z a) x) :
    Tendsto (fun a => (z a : ℂ)) l (boundaryFilter x) := by
  cases x with
  | infty =>
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun a => (h a).le) ?_)
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hε', .of_forall hε⟩)
  | coe t =>
    change Tendsto _ l (𝓝 (t : ℂ))
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun a => norm_nonneg _) (fun a => (h a).le) hε')

/-- Quotients converge on the line with a point at infinity. -/
theorem tendsto_boundaryFilter_div {P Q : α → ℂ} {p q : ℝ} (hP : Tendsto P l (𝓝 (p : ℂ)))
    (hQ : Tendsto Q l (𝓝 (q : ℂ))) (h : q = 0 → p ≠ 0) (hQ0 : ∀ a, Q a ≠ 0) {x : OnePoint ℝ}
    (hx : x = if q = 0 then (∞ : OnePoint ℝ) else ((p / q : ℝ) : OnePoint ℝ)) :
    Tendsto (fun a => P a / Q a) l (boundaryFilter x) := by
  rw [hx]
  split_ifs with hq
  · refine tendsto_norm_atTop_iff_cobounded.1 ?_
    simp only [div_eq_mul_inv, norm_mul, norm_inv]
    exact (hP.norm).pos_mul_atTop (by simpa using h hq) (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨by simpa [hq] using hQ.norm, .of_forall fun a =>
        norm_pos_iff.2 (hQ0 a)⟩))
  · change Tendsto _ l (𝓝 ((p / q : ℝ) : ℂ))
    rw [Complex.ofReal_div]
    exact hP.div hQ (by simpa using hq)

/-- Möbius transformations act on the half plane with its boundary. -/
theorem tendsto_boundaryFilter_smul {z : α → ℍ} {x : OnePoint ℝ}
    (hz : Tendsto (fun a => (z a : ℂ)) l (boundaryFilter x)) {g : α → SL(2, ℝ)} {g₀ : SL(2, ℝ)}
    (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun a => ((g a • z a : ℍ) : ℂ)) l (boundaryFilter ((g₀ : GL (Fin 2) ℝ) • x)) := by
  have he (i j : Fin 2) : Tendsto (fun a => (g a i j : ℂ)) l (𝓝 (g₀ i j : ℂ)) := by
    have h1 : Continuous fun h : SL(2, ℝ) => (h i j : ℂ) := by fun_prop
    exact (h1.tendsto g₀).comp hg
  have hdet : g₀ 0 0 * g₀ 1 1 - g₀ 0 1 * g₀ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g₀.2
  have hne (a : α) : (g a 1 0 : ℂ) * z a + g a 1 1 ≠ 0 := denom_ne_zero (g a : GL (Fin 2) ℝ) (z a)
  cases x with
  | infty =>
    have h1 : Tendsto (fun a => (z a : ℂ)⁻¹) l (𝓝 0) := tendsto_inv₀_cobounded.comp hz
    have h3 (a : α) : (g a 1 0 : ℂ) + g a 1 1 * (z a : ℂ)⁻¹ = (g a 1 0 * z a + g a 1 1) / z a := by
      rw [add_div, mul_div_cancel_right₀ _ (z a).ne_zero, div_eq_mul_inv]
    refine Tendsto.congr (fun a => ?_) (tendsto_boundaryFilter_div (p := g₀ 0 0) (q := g₀ 1 0)
      (by simpa using (he 0 0).add ((he 0 1).mul h1))
      (by simpa using (he 1 0).add ((he 1 1).mul h1))
      (fun h4 h5 => by simp [h4, h5] at hdet)
      (fun a => by rw [h3]; exact div_ne_zero (hne a) (z a).ne_zero)
      (by convert OnePoint.smul_infty_eq_ite (g₀ : GL (Fin 2) ℝ) <;> rfl))
    rw [coe_specialLinearGroup_apply, h3, div_div_eq_mul_div, add_mul,
      inv_mul_cancel_right₀ (z a).ne_zero]
    rfl
  | coe t =>
    refine Tendsto.congr (fun a => ?_) (tendsto_boundaryFilter_div (p := g₀ 0 0 * t + g₀ 0 1)
      (q := g₀ 1 0 * t + g₀ 1 1) (by simpa using ((he 0 0).mul hz).add (he 0 1))
      (by simpa using ((he 1 0).mul hz).add (he 1 1)) (fun h3 h4 => by
        have h5 : g₀ 0 0 * (g₀ 1 0 * t + g₀ 1 1) - g₀ 1 0 * (g₀ 0 0 * t + g₀ 0 1) = 1 := by
          linear_combination hdet
        simp [h3, h4] at h5) hne
      (by convert OnePoint.smul_some_eq_ite (g := (g₀ : GL (Fin 2) ℝ)) <;> rfl))
    rw [coe_specialLinearGroup_apply]
    rfl

/-- Points of the half plane at a bounded distance from each other converge to the same points of
the boundary. -/
theorem tendsto_boundaryFilter_of_dist_le {z w : α → ℍ} {x : OnePoint ℝ}
    (hz : Tendsto (fun a => (z a : ℂ)) l (boundaryFilter x)) {C : ℝ}
    (h : ∀ᶠ a in l, dist (z a) (w a) ≤ C) :
    Tendsto (fun a => (w a : ℂ)) l (boundaryFilter x) := by
  have h1 (a : α) (ha : dist (z a) (w a) ≤ C) :
      dist (w a : ℂ) (z a) ≤ (z a).im * (Real.exp C - 1) ∧
        dist (z a : ℂ) (w a) ≤ (w a).im * (Real.exp C - 1) := by
    have h2 := dist_coe_le (w a) (z a)
    have h3 := dist_coe_le (z a) (w a)
    rw [dist_comm (w a)] at h2
    exact ⟨h2.trans (by gcongr), h3.trans (by gcongr)⟩
  cases x with
  | infty =>
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono' l ?_
      ((tendsto_norm_atTop_iff_cobounded.2 hz).atTop_div_const (Real.exp_pos C)))
    filter_upwards [h] with a ha
    have h2 := (h1 a ha).2
    have h3 : 0 ≤ Real.exp C - 1 := by
      have := Real.add_one_le_exp C
      linarith [dist_nonneg.trans ha]
    have h4 : (w a).im ≤ ‖(w a : ℂ)‖ := Complex.im_le_norm _
    have h5 := norm_le_norm_add_norm_sub' (z a : ℂ) (w a)
    rw [dist_eq_norm] at h2
    rw [div_le_iff₀ (Real.exp_pos C)]
    nlinarith
  | coe t =>
    change Tendsto _ l (𝓝 (t : ℂ)) at hz ⊢
    have h2 : Tendsto (fun a => (z a).im * (Real.exp C - 1)) l (𝓝 0) := by
      simpa using ((Complex.continuous_im.tendsto _).comp hz).mul_const (Real.exp C - 1)
    have h3 : Tendsto (fun a => dist (w a : ℂ) (z a)) l (𝓝 0) :=
      squeeze_zero' (.of_forall fun _ => dist_nonneg) (h.mono fun a ha => (h1 a ha).1) h2
    exact (tendsto_iff_of_dist (by simpa [dist_comm] using h3)).1 hz

/-- Different points of the boundary have disjoint neighbourhoods. -/
theorem disjoint_boundaryFilter {x y : OnePoint ℝ} (h : x ≠ y) :
    Disjoint (boundaryFilter x) (boundaryFilter y) := by
  cases x <;> cases y
  · exact absurd rfl h
  · exact Metric.disjoint_cobounded_nhds _
  · exact Metric.disjoint_nhds_cobounded _
  · exact disjoint_nhds_nhds.2 fun h' => h (by exact_mod_cast h')

/-- Points that converge to a point of the boundary leave the compact sets of the half plane. -/
theorem tendsto_cocompact_of_boundaryFilter {z : α → ℍ} {x : OnePoint ℝ}
    (hz : Tendsto (fun a => (z a : ℂ)) l (boundaryFilter x)) : Tendsto z l (cocompact ℍ) := by
  cases x with
  | infty => exact Compactness.tendsto_cocompact_of_coe (.inr hz)
  | coe t => exact Compactness.tendsto_cocompact_of_coe (.inl ⟨t, hz⟩)

/-- Places with different limits on the boundary move apart. -/
theorem tendsto_cocompact_of_ne {g h : α → SL(2, ℝ)} {x y : OnePoint ℝ} (hxy : x ≠ y)
    (hg : Tendsto (fun a => ((g a • I : ℍ) : ℂ)) l (boundaryFilter x))
    (hh : Tendsto (fun a => ((h a • I : ℍ) : ℂ)) l (boundaryFilter y)) :
    Tendsto (fun a => (g a)⁻¹ * h a) l (cocompact SL(2, ℝ)) := by
  refine Compactness.tendsto_cocompact_iff_smul.2
    ((hasBasis_cocompact (X := ℍ)).tendsto_right_iff.2 fun K hK => ?_)
  by_contra hf
  rw [not_eventually] at hf
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall I
  have : (l ⊓ 𝓟 {a | ((g a)⁻¹ * h a) • I ∈ K}).NeBot :=
    frequently_iff_neBot.1 (hf.mono fun a ha => by simpa using ha)
  have h1 : ∀ᶠ a in l ⊓ 𝓟 {a | ((g a)⁻¹ * h a) • I ∈ K}, dist (g a • I) (h a • I) ≤ C := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with a ha
    have h2 := hC ha
    rw [Metric.mem_closedBall, dist_comm, mul_smul, ← dist_smul (g a), smul_inv_smul] at h2
    exact h2
  exact (tendsto_boundaryFilter_of_dist_le (hg.mono_left inf_le_left) h1).not_tendsto
    (disjoint_boundaryFilter hxy) (hh.mono_left inf_le_left)

end KnotContact
