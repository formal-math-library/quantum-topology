/-
The targets of the discs on a link and of the discs of a cobordism are tame.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismGauge
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FrameExtension
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TameTarget

/-!
# The targets of discs are tame

The target of the discs on a link is invariant under the scaling of covectors.  That of the discs of
a cobordism agrees with it for short covectors, and for long ones the cotangent lift, which commutes
with the scaling, carries it to the target of the upper link.

## Main results

* `KnotContact.isTame_linkTarget`
* `KnotContact.Cobordism.isTame_target`
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- **The target of the discs on a link** is tame. -/
theorem isTame_linkTarget {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsCylindrical J) (hp : ∀ s, K 0 s ≠ p) :
    (linkTarget K p J).IsTame (conormalCone K ∪ fibreCone p) := by
  obtain ⟨N, hN, hNs, hNe⟩ := exists_linkFrame_extension hp
  exact ⟨isComplex_linkTarget hJ, N, hN, fun x hx => (hNe x hx).symm, 1, one_pos,
    fun c x hc hx _ => ⟨(isInvariant_linkTarget (K := K) (p := p) hJ c x hc hx).1,
      (isInvariant_linkTarget (K := K) (p := p) hJ c x hc hx).2, hNs c hc x⟩⟩

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)

/-- Joined smooth maps are smooth. -/
theorem contDiffOn_joined {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : Phase → V →L[ℝ] Phase} (hA : ContDiffOn ℝ ∞ A {x | x.2 ≠ 0})
    (hB : ContDiffOn ℝ ∞ B {x | x.2 ≠ 0}) :
    ContDiffOn ℝ ∞ (fun x => C.joined (A x) (B (cotangentLift C.map x)) x) {x | x.2 ≠ 0} :=
  ((contDiffOn_const.sub C.contDiffOn_height).smul hA).add (C.contDiffOn_height.smul
    ((contDiffOn_inverse ((contDiff_cotangentLift C.map).fderiv_right (by simp)).contDiffOn
      fun x _ => isInvertible_fderiv_cotangentLift C.map x).clm_comp
        (hB.comp (contDiff_cotangentLift C.map).contDiffOn
          fun _ hx => cotangentLift_snd_ne_zero C.map hx)))

/-- **The target of the discs of a cobordism** is tame. -/
theorem isTame_target (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
    (hp : ∀ s, K₀ 0 s ≠ p₀) : C.target.IsTame (conormalCone K₀ ∪ fibreCone p₀) := by
  obtain ⟨N₀, hN₀, hs₀, he₀⟩ := exists_linkFrame_extension hp
  obtain ⟨N₁, hN₁, hs₁, he₁⟩ := exists_linkFrame_extension (K := K₁) (p := p₁) fun s h =>
    hp s (C.map.injective ((C.map_knot s).trans (h.trans C.map_point.symm)))
  obtain ⟨m, hm, hmx⟩ := Compactness.exists_mul_norm_le C
  have hr := C.ratio_pos
  refine ⟨C.isComplex_target hC, fun x => C.joined (N₀ x) (N₁ (cotangentLift C.map x)) x,
    C.contDiffOn_joined hN₀ hN₁, fun x hx => ?_, min 1 (m / C.ratio), by positivity,
    fun c x hc hx h => ?_⟩
  · dsimp only
    rw [he₀ x hx, he₁ _ ((Set.ext_iff.1 C.preimage_union x).2 hx)]
    rfl
  have hcx : (scaleFibre c x).2 ≠ 0 := smul_ne_zero hc.ne' hx
  have hn : ‖(scaleFibre c x).2‖ = c * ‖x.2‖ := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hc.le]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- short covectors
    replace h1 : ‖x.2‖ ≤ 1 := (h1.trans_le (min_le_left _ _)).le
    replace h2 : ‖(scaleFibre c x).2‖ ≤ 1 := hn.trans_le (h2.trans_le (min_le_left _ _)).le
    obtain ⟨h3, h4⟩ := isInvariant_linkTarget (K := K₀) (p := p₀) hJ₀ c x hc hx
    refine ⟨fun v => ?_, fun ζ => ?_, fun e => ?_⟩
    · change C.acs _ _ = scaleFibre c (C.acs _ _)
      rw [C.lower _ hx h1, C.lower _ hcx h2]
      exact h3 v
    · rw [← C.complexFrame_of_norm_le hx h1, ← C.complexFrame_of_norm_le hcx h2]
      exact h4 ζ
    · simp [joined, C.height_eq_zero h1, C.height_eq_zero h2, hs₀ c hc x e]
  · -- long covectors
    have hL (y : Phase) (hy : (min 1 (m / C.ratio))⁻¹ < ‖y.2‖) :
        C.ratio ≤ ‖(cotangentLift C.map y).2‖ := by
      refine le_trans ?_ (hmx y)
      have h3 : (m / C.ratio)⁻¹ ≤ ‖y.2‖ :=
        (inv_anti₀ (by positivity) (min_le_right _ _)).trans hy.le
      rwa [inv_div, div_le_iff₀' hm] at h3
    replace h1 := hL x h1
    replace h2 := hL (scaleFibre c x) (hn ▸ h2)
    obtain ⟨h3, h4⟩ := isInvariant_linkTarget (K := K₁) (p := p₁) hJ₁ c (cotangentLift C.map x) hc
      (cotangentLift_snd_ne_zero C.map hx)
    have hi := (isInvertible_fderiv_cotangentLift C.map (scaleFibre c x)).bijective.injective
    refine ⟨fun v => hi ?_, fun ζ => hi ?_, fun e => hi ?_⟩
    · change fderiv ℝ _ _ (C.acs _ _) = fderiv ℝ _ _ (scaleFibre c (C.acs _ _))
      rw [← C.apply_fderiv_of_ratio_le h2, Compactness.fderiv_cotangentLift_scaleFibre,
        Compactness.fderiv_cotangentLift_scaleFibre, ← C.apply_fderiv_of_ratio_le h1,
        cotangentLift_scaleFibre]
      exact h3 _
    · rw [Compactness.fderiv_cotangentLift_scaleFibre, ← ContinuousLinearMap.comp_apply,
        ← C.complexFrame_of_ratio_le h2, ← ContinuousLinearMap.comp_apply (fderiv ℝ _ x),
        ← C.complexFrame_of_ratio_le h1, cotangentLift_scaleFibre]
      exact h4 ζ
    · have h5 {y : Phase} (hy : C.ratio ≤ ‖(cotangentLift C.map y).2‖) :
          fderiv ℝ (cotangentLift C.map) y (C.joined (N₀ y) (N₁ (cotangentLift C.map y)) y e) =
            N₁ (cotangentLift C.map y) e := by
        simp [joined, C.height_eq_one hy,
          (isInvertible_fderiv_cotangentLift C.map y).self_apply_inverse]
      rw [Compactness.fderiv_cotangentLift_scaleFibre, h5 h1, h5 h2, cotangentLift_scaleFibre]
      exact hs₁ c hc _ e

end Cobordism

end KnotContact

end
