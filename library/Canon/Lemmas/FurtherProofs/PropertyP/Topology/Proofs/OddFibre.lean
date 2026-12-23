/-
The fibre of a map of the double that turns.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Context
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.DoubleLevels
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.SeamCurves

/-!
# The fibre on the double

In a context the maps `a`, `b`, `E` have together odd degree.  On the double of `E` a map that turns
outside a side, and is a large odd power of the angle where `a` and `b` are `-1` and next to a seam,
has the same property.

## Main results

* `FurtherProofs.PropertyP.IsContext.exists_isOddFibre_double`
-/

noncomputable section

open Set Filter Function Topology Canon.Sutured Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h : N → ℝ} {a b E : N → ℂ}

/-- A map that turns outside a side has no critical point there. -/
theorem TurnsOutside.mfderiv_ne_zero (H : TurnsOutside h E) {x : N} (hx : h x ≤ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0 := fun h0 => by
  obtain ⟨v, hv, -⟩ := H.exists_turn x hx
  rw [turnRate_eq_im (H.contMDiff.mdifferentiableAt (by simp)), complexRate, h0] at hv
  exact hv.ne' ((congrArg im (mul_zero (conj (E x)))).trans zero_im)

/-- The points where the real part of the map is not negative are outside. -/
theorem TurnsOutside.nonpos_of_re (H : TurnsOutside h E) {x : N} (hx : 0 ≤ (E x).re) : h x ≤ 0 :=
  not_lt.1 fun h1 => (H.re_neg x h1.le).not_ge hx

/-- In a context the map turns along the level curves. -/
theorem IsContext.turnsAlongLevel (hc : IsContext h a b E) : TurnsAlongLevel a b E :=
  ⟨hc.contMDiff_left, hc.contMDiff_right, hc.toTurnsOutside.contMDiff, hc.norm_left, hc.norm_right,
    hc.toTurnsOutside.norm_eq_one, hc.surjective_turn⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {Φ : N → ℂ} {r ρ : ℝ}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [CompactSpace S]
  {J : S × ℝ → N}

/-- **The fibre on the double.** A map of the double that turns outside a side, is a large odd power
of the angle times a map of the manifold on the level curves, and a crossing map times that power
next to a seam, has again a regular fibre of odd degree and genus at least two. -/
theorem IsContext.exists_isOddFibre_double (hc : IsContext h a b E) (H : IsFold 3 E r)
    (hJ : IsCollar E J ρ) (hr : Real.pi - ρ < r)
    (hΦ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ {x | E x ≠ 1}) (hΦ1 : ∀ x, E x ≠ 1 → ‖Φ x‖ = 1)
    {g b' : S → ℂ} (hg : IsCrossing g b') :
    ∃ K : ℕ, ∀ k ≥ K, ∀ (h' : H.Double → ℝ) (G : H.Double → ℂ), TurnsOutside h' G →
      IsConnected {y | G y = 1} →
      (∀ y, a (H.proj y) = -1 → b (H.proj y) = -1 →
        G =ᶠ[𝓝 y] fun z => Φ (H.proj z) * H.angle z ^ (2 * k + 1)) →
      (∀ y s, ∀ t ∈ Ioo 0 ρ, H.proj y = J (s, t) → G y = g s * H.angle y ^ (2 * k + 1)) →
      IsOddFibre (a ∘ H.proj) (b ∘ H.proj) G := by
  have ht := hc.turnsAlongLevel
  have hne : ∀ y : H.Double, E (H.proj y) ≠ 1 := fun y => H.ne_one (H.abs_arg_le y)
  have hΦs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => Φ (H.proj y) :=
    contMDiffOn_univ.1 (hΦ.comp H.regularZero.contMDiff_proj.contMDiffOn fun y _ => hne y)
  obtain ⟨K₁, hK₁⟩ := (ht.double H).exists_mul_pow hΦs fun y => hΦ1 _ (hne y)
  obtain ⟨K₂, hK₂⟩ := hJ.exists_hasDualCurves H hr hg 3
  refine ⟨max K₁ K₂, fun k hk h' G hG hconn hGΦ hGg => ?_⟩
  have htG := hK₁ (2 * k + 1) (by have := le_max_left K₁ K₂; omega) G hG.contMDiff
    hG.norm_eq_one hGΦ
  have hcount := ht.ncard_double H htG (n := 2 * k + 1) (by omega) hΦs.continuous
    (fun y => hΦ1 _ (hne y)) fun y ha hb => (hGΦ y ha hb).self_of_nhds
  exact
    { contMDiff_left := htG.contMDiff_left
      contMDiff_right := htG.contMDiff_right
      contMDiff := hG.contMDiff
      norm_left := htG.norm_left
      norm_right := htG.norm_right
      norm_eq_one := hG.norm_eq_one
      mfderiv_ne_zero := fun y hy => hG.mfderiv_ne_zero (hG.nonpos_of_re (by simp [hy]))
      isConnected := hconn
      hasDualCurves := hK₂ (2 * k + 1) (by have := le_max_right K₁ K₂; omega) 1 norm_one G
        (by simpa using hGg)
      surjective_mfderiv := fun y hy ha hb => by
        have h1 := (htG.bijective_mfderiv ha hb).2
        rwa [hy, show levelMap (a ∘ H.proj) (b ∘ H.proj) G 1 = fun y =>
          (((a ∘ H.proj) y).im, ((b ∘ H.proj) y).im, (G y).im) from funext fun y => by
            simp [levelMap]] at h1
      odd_ncard := by
        show Odd {y | G y = 1 ∧ a (H.proj y) = -1 ∧ b (H.proj y) = -1}.ncard
        rw [hcount]
        exact hc.odd_ncard.mul (odd_two_mul_add_one k) }

end FurtherProofs.PropertyP
