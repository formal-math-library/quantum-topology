/-
A handle in a round position over a given band.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BandFeet
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualOfArc
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.RoundDuals

/-!
# A round handle over a band

Every band on a based surface, off the basepoint, is the band of two dual circles in a round
position: a handle is put on it, half a turn apart, and the two halves of the core are the arcs.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_dual_half`: the dual circle of half of the core;
* `FurtherProofs.FloerNaturality.Cut.exists_isRound`: the two dual circles;
* `FurtherProofs.FloerNaturality.exists_isRound_of_band`: the handle.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- **Half of the core of a band** is the arc of a dual circle, when the feet of the handle are on
the core, half a turn apart. -/
theorem Cut.exists_dual_half {F : BasedSurface} (K : Cut F) {B : ℝ × ℝ → K.base}
    (hB : IsAnnularBand (𝓡 2) B) (hw : K.base.point ∉ range B)
    (hK : ∀ b, ∀ᶠ v in 𝓝 0, K.disc b v = B (Cut.foot b 0 v)) {θ σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hθ : ∀ r, turnPolar (θ, r) = !₂[σ * r, 0]) :
    ∃ a : K.Dual, a.arc = (fun x => B (σ * x, 0)) '' Icc 0 (1 / 2) := by
  obtain ⟨φ, hφ, hφd, hφ0, hφ1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
    (t₀ := -1) (t₁ := 1) (by norm_num) (ψ₀ := fun t => t + 1) (ψ₁ := fun t => t - 1 / 2)
    (.of_forall fun t => by fun_prop) (.of_forall fun t => by fun_prop) (by norm_num) (by simp)
    (by simp)
  have hφ0' : φ (-1) = 0 := by simpa using hφ0.self_of_nhds
  have hφ1' : φ 1 = 1 / 2 := hφ1.self_of_nhds.trans (by norm_num)
  have hmono := strictMono_of_deriv_pos hφd
  have hφm : ∀ t ∈ Ioo (-1 : ℝ) 1, φ t ∈ Ioo (0 : ℝ) (1 / 2) := fun t ht =>
    ⟨hφ0' ▸ hmono ht.1, hφ1' ▸ hmono ht.2⟩
  have hhalf : ∀ x, B (1 / 2 - σ * x, 0) = B (σ * (1 / 2 - x), 0) := fun x => by
    rcases hσ with rfl | rfl
    · congr 2
      ring
    · rw [← hB.periodic (-1 * (1 / 2 - x))]
      congr 2
      ring
  have hcen : ∀ b, K.disc b 0 = B (if b then 0 else 1 / 2, 0) := fun b => by
    simpa [Cut.foot] using (hK b).self_of_nhds
  have hint : ∀ {x y : ℝ}, B (σ * x, 0) = B (σ * y, 0) → ∃ m : ℤ, y = x + m := fun {x y} h => by
    obtain ⟨-, m, hm⟩ := hB.injective_mod _ _ h
    rcases hσ with rfl | rfl
    · exact ⟨m, by simpa using hm⟩
    · exact ⟨-m, by push_cast; simp at hm; linarith⟩
  have hends : K.cap.disc₁ 0 = B (σ * 0, 0) ∧ K.cap.disc₂ 0 = B (σ * (1 / 2), 0) :=
    ⟨(hcen true).trans (by simp), (hcen false).trans (by simpa using hhalf 0)⟩
  have hray : ∀ b, ∀ᶠ r in 𝓝[>] 0, B (if b then σ * r else 1 / 2 - σ * r, 0) =
      K.disc b (turnPolar (θ, r)) := fun b => by
    filter_upwards [((tendsto_turnPolar θ).mono_left nhdsWithin_le_nhds).eventually (hK b)]
      with r hr
    rw [hr, hθ]
    cases b <;> simp [Cut.foot]
  have hinj : InjOn (fun t => B (σ * φ t, 0)) (Ioo (-1) 1) := fun t ht u hu h => by
    obtain ⟨m, hm⟩ := hint h
    have h1 := hφm t ht
    have h2 := hφm u hu
    have h3 : (m : ℝ) < 1 := by linarith [h1.1, h2.2]
    have h4 : (-1 : ℝ) < m := by linarith [h1.2, h2.1]
    norm_cast at h3 h4
    obtain rfl : m = 0 := by omega
    exact hmono.injective (by simpa using hm.symm)
  have hoff : ∀ t ∈ Ioo (-1 : ℝ) 1, B (σ * φ t, 0) ∉ insert K.base.point K.cap.centres := by
    rintro t ht (h | h | h)
    · exact hw ⟨_, h⟩
    · obtain ⟨m, hm⟩ := hint (hends.1.symm.trans h.symm)
      have h1 := hφm t ht
      rw [hm, zero_add] at h1
      have h2 : (0 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨h1.1, by linarith [h1.2]⟩
      norm_cast at h2
      omega
    · obtain ⟨m, hm⟩ := hint (hends.2.symm.trans h.symm)
      have h1 := hφm t ht
      rw [hm] at h1
      have h2 : (-1 : ℝ) < m ∧ (m : ℝ) < 0 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      norm_cast at h2
      omega
  have hc : ContDiff ℝ ∞ fun t => (σ * φ t, (0 : ℝ)) := by fun_prop
  obtain ⟨a, ha⟩ := K.exists_dual_of_arc (α := fun t => B (σ * φ t, 0)) (θ := θ)
    (fun t _ => (hB.contMDiff.comp hc.contMDiff).contMDiffAt.contMDiffWithinAt)
    (fun t _ => mfderiv_comp_ne_zero (hB.isLocalDiffeomorph _) (hc.differentiable (by simp) t) (by
      rw [((((hφ.differentiable (by simp) t).hasDerivAt).const_mul σ).prodMk
        (hasDerivAt_const t (0 : ℝ))).deriv]
      intro h
      rcases mul_eq_zero.1 (congrArg Prod.fst h) with h | h
      · rcases hσ with rfl | rfl <;> norm_num at h
      · exact (hφd t).ne' h)) hinj hoff (by
      filter_upwards [hray true, nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun r : ℝ => r - 1)
        (by fun_prop) 0 (-1) (by simp)).eventually hφ0)] with r h1 h2
      rw [h2, sub_add_cancel]
      exact h1) (by
      filter_upwards [hray false, nhdsWithin_le_nhds ((Continuous.tendsto'
        (f := fun r : ℝ => 1 - r) (by fun_prop) 0 1 (by simp)).eventually hφ1)] with r h1 h2
      rw [h2, show 1 - r - 1 / 2 = 1 / 2 - r by ring, ← hhalf]
      exact h1)
  refine ⟨a, ha.trans (Subset.antisymm ?_ ?_)⟩
  · rintro _ ((rfl | rfl) | ⟨t, ht, rfl⟩)
    · exact ⟨0, by norm_num, hends.1.symm⟩
    · exact ⟨1 / 2, by norm_num, hends.2.symm⟩
    · exact ⟨_, Ioo_subset_Icc_self (hφm t ht), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases hx.1.eq_or_lt with rfl | h0
    · exact .inl (.inl hends.1.symm)
    rcases hx.2.eq_or_lt with rfl | h1
    · exact .inl (.inr hends.2.symm)
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
      hφ.continuous.continuousOn (by rw [hφ0', hφ1']; exact ⟨h0, h1⟩ : x ∈ Ioo (φ (-1)) (φ 1))
    exact .inr ⟨t, ht, rfl⟩

/-- Dual circles along the halves of the core of a band are in a round position, when the feet of the
handle are on the core, half a turn apart. -/
theorem Cut.Dual.isRound_of_foot {F : BasedSurface} {K : Cut F} {a a' : K.Dual}
    {B : ℝ × ℝ → K.base} (hB : IsAnnularBand (𝓡 2) B) (hw : K.base.point ∉ range B)
    (hK : ∀ b, ∀ᶠ v in 𝓝 0, K.disc b v = B (Cut.foot b 0 v))
    (ha : a.arc = B '' (Icc 0 (1 / 2) ×ˢ {0})) (ha' : a'.arc = B '' (Icc (1 / 2) 1 ×ˢ {0})) :
    a.IsRound a' B :=
  ⟨hB, hw, (hK true).mono fun v hv => hv.trans (congrArg B (by simp [Cut.foot])),
    (hK false).mono fun v hv => hv.trans (congrArg B (by simp [Cut.foot])), ha, ha'⟩

/-- **Two dual circles in a round position**, when the feet of the handle are on the core of a band,
half a turn apart. -/
theorem Cut.exists_isRound {F : BasedSurface} (K : Cut F) {B : ℝ × ℝ → K.base}
    (hB : IsAnnularBand (𝓡 2) B) (hw : K.base.point ∉ range B)
    (hK : ∀ b, ∀ᶠ v in 𝓝 0, K.disc b v = B (Cut.foot b 0 v)) :
    ∃ a a' : K.Dual, a.IsRound a' B := by
  obtain ⟨a, ha⟩ := K.exists_dual_half hB hw hK (θ := 0) (σ := 1) (.inl rfl) fun r => by
    simp [turnPolar_eq_cos_sin]
  obtain ⟨a', ha'⟩ := K.exists_dual_half hB hw hK (θ := 1 / 2) (σ := -1) (.inr rfl) fun r => by
    rw [turnPolar_eq_cos_sin, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    simp
  refine ⟨a, a', Cut.Dual.isRound_of_foot hB hw hK ?_ ?_⟩
  · rw [ha]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x, 0), ⟨hx, rfl⟩, congrArg B (by simp)⟩
    · rintro _ ⟨⟨x, s⟩, ⟨hx, rfl⟩, rfl⟩
      exact ⟨x, hx, congrArg B (by simp)⟩
  · have hper : ∀ x : ℝ, B (1 - x, 0) = B (-1 * x, 0) := fun x => by
      rw [← hB.periodic (-1 * x), neg_one_mul, sub_eq_neg_add]
    rw [ha']
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(1 - x, 0), ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, rfl⟩, hper x⟩
    · rintro _ ⟨⟨x, s⟩, ⟨hx, rfl⟩, rfl⟩
      refine ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, (hper _).symm.trans ?_⟩
      exact congrArg (fun y => B (y, 0)) (sub_sub_cancel 1 x)

/-- **A round handle over a band.** -/
theorem exists_isRound_of_band {F F' : BasedSurface} (L : Cut F') {B : ℝ × ℝ → F}
    (hB : IsAnnularBand (𝓡 2) B) (hw : F.point ∉ range B) :
    ∃ (F₂ : BasedSurface) (K : Cut F₂) (k : Diffeo F K.base) (a a' : K.Dual),
      a.IsRound a' fun q => k (B q) := by
  obtain ⟨F₂, K, rfl, hK⟩ := Cut.exists_cut_of_feet L (Φ := B) (s := 0)
    (oB := F.surface.orientation.comap B (hB.contMDiff.of_le (by simp)) hB.bijective_mfderiv)
    (fun b => hB.isLocalDiffeomorph _)
    (fun b => F.surface.orientation.isOrientationPreserving_comap _ _ _ _) (fun h => by
      obtain ⟨-, m, hm⟩ := hB.injective_mod _ _ h
      have h2 : (2 * m : ℝ) = 1 := by
        simp [Cut.foot] at hm
        linarith
      norm_cast at h2
      omega) fun b h => hw ⟨_, h.symm⟩
  obtain ⟨a, a', h⟩ := K.exists_isRound hB hw hK
  exact ⟨F₂, K, .refl _, a, a', h⟩

end FurtherProofs.FloerNaturality

end
