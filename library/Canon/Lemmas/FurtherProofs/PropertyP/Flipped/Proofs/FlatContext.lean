/-
Contexts that are constant on a part of the side.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Balls

/-!
# Contexts that are constant in the side

The height and the map of a context can be changed in the side, so that they are constant next to
a given closed set inside it.

## Main results

* `FurtherProofs.PropertyP.IsContext.exists_flat`
-/

noncomputable section

open Set Filter Function Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {h : N → ℝ} {a b E : N → ℂ} {C : Set N}

/-- **A context is made constant** next to a closed set in its side.  Nothing changes outside the
side and next to its edge. -/
theorem IsContext.exists_flat (H : IsContext h a b E) (hC : IsClosed C) (h0 : ∀ x ∈ C, 0 < h x) :
    ∃ (h' : N → ℝ) (E' : N → ℂ), IsContext h' a b E' ∧ (∀ x, 0 < h' x ↔ 0 < h x) ∧
      (∀ x, h x ≤ 0 → ∀ᶠ y in 𝓝 x, h' y = h y ∧ E' y = E y) ∧
        ∀ x ∈ C, ∀ᶠ y in 𝓝 x, h' y = 1 ∧ E' y = -1 := by
  have hh := H.isCompactSide.contMDiff
  have hE := H.toTurnsOutside.contMDiff
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    (isClosed_le hh.continuous continuous_const : IsClosed {x | h x ≤ 0}) hC
    (disjoint_left.2 fun x hx hx' => (h0 x hx').not_ge hx)
  have hout : ∀ x, h x ≤ 0 → ∀ᶠ y in 𝓝 x, χ y = 0 := eventually_nhdsSet_iff_forall.1 hχ0
  let h' : N → ℝ := fun x => (1 - χ x) * h x + χ x
  let G : N → ℂ := fun x => (1 - χ x) • E x - (χ x : ℂ)
  have hGre : ∀ x, 0 ≤ h x → (G x).re < 0 := fun x hx => by
    have h1 := H.re_neg x hx
    have h2 : (G x).re = (1 - χ x) * (E x).re - χ x := by simp [G]
    obtain h3 | h3 := (hχ x).2.eq_or_lt
    · rw [h2, h3]
      norm_num
    · nlinarith [(hχ x).1]
  have hG : ∀ x, h x ≤ 0 → ∀ᶠ y in 𝓝 x, h' y = h y ∧ G y = E y := fun x hx =>
    (hout x hx).mono fun y hy => by simp [h', G, hy]
  have hG0 : ∀ x, G x ≠ 0 := fun x => by
    rcases le_total (h x) 0 with hx | hx
    · rw [(hG x hx).self_of_nhds.2]
      exact norm_ne_zero_iff.1 (by simp [H.toTurnsOutside.norm_eq_one])
    · exact fun h1 => (hGre x hx).ne (by rw [h1, Complex.zero_re])
  let E' : N → ℂ := fun x => ‖G x‖⁻¹ • G x
  have hE' : ∀ x, h x ≤ 0 → ∀ᶠ y in 𝓝 x, h' y = h y ∧ E' y = E y := fun x hx =>
    (hG x hx).mono fun y hy => ⟨hy.1, by simp [E', hy.2, H.toTurnsOutside.norm_eq_one]⟩
  have hpos : ∀ x, 0 < h' x ↔ 0 < h x := fun x => by
    rcases le_or_gt (h x) 0 with hx | hx
    · rw [(hG x hx).self_of_nhds.1]
    · refine iff_of_true ?_ hx
      obtain h3 | h3 := (hχ x).2.eq_or_lt
      · simp [h', h3]
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h3) hx) (hχ x).1
  have hneg : ∀ x, 0 ≤ h' x → 0 ≤ h x := fun x hx => by
    by_contra! h1
    rw [(hG x h1.le).self_of_nhds.1] at hx
    exact h1.not_ge hx
  have hre : ∀ x, 0 ≤ h x → (E' x).re < 0 := fun x hx => by
    rw [Complex.smul_re]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 (hG0 x))) (hGre x hx)
  have hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h' :=
    ((contMDiff_const.sub χ.contMDiff).mul hh).add χ.contMDiff
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G :=
    ((contMDiff_const.sub χ.contMDiff).smul hE).sub
      (Complex.ofRealCLM.contDiff.contMDiff.comp χ.contMDiff)
  have hE's : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E' := fun x =>
    (((contDiffAt_norm ℝ (hG0 x)).inv (norm_ne_zero_iff.2 (hG0 x))).smul
      contDiffAt_id).contMDiffAt.comp x (hGs x)
  refine ⟨h', E', H.congr ⟨⟨hh', fun x hx => ?_, (isClosed_le continuous_const
    hh'.continuous).isCompact⟩, hE's, fun x => ?_, fun x hx => hre x (hneg x hx), fun x hx => ?_⟩
      hneg (fun x hx => (hE' x hx).mono fun _ hy => hy.2) hre ?_, hpos, hE', fun x hx => ?_⟩
  · have h1 : h x ≤ 0 := not_lt.1 fun h1 => ((hpos x).2 h1).ne' hx
    have h2 : h' =ᶠ[𝓝 x] h := (hE' x h1).mono fun _ hy => hy.1
    rw [h2.mfderiv_eq]
    exact H.isCompactSide.regular x (h2.self_of_nhds ▸ hx)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hG0 x))]
  · have h1 := hE' x (not_lt.1 fun h1 => ((hpos x).2 h1).not_ge hx)
    have h2 : h' =ᶠ[𝓝 x] h := h1.mono fun _ hy => hy.1
    have h3 : E' =ᶠ[𝓝 x] E := h1.mono fun _ hy => hy.2
    obtain ⟨v, hv, hvh⟩ := H.exists_turn x (h2.self_of_nhds ▸ hx)
    refine ⟨v, by rwa [turnRate_congr h3], fun h4 => ?_⟩
    rw [rateAlong, h2.mfderiv_eq, h3.self_of_nhds]
    exact hvh (h2.self_of_nhds ▸ h4)
  · convert H.isPreconnected_level using 3 with x
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (hE' x (not_lt.1 fun h3 => ((hpos x).2 h3).not_gt h1)).self_of_nhds
      exact ⟨h3.1 ▸ h1, h3.2 ▸ h2⟩
    · rintro ⟨h1, h2⟩
      have h3 := (hE' x h1.le).self_of_nhds
      exact ⟨h3.1.symm ▸ h1, h3.2.trans h2⟩
  · refine (eventually_nhdsSet_iff_forall.1 hχ1 x hx).mono fun y hy => ⟨by simp [h', hy], ?_⟩
    simp [E', G, hy]

end FurtherProofs.PropertyP

end
