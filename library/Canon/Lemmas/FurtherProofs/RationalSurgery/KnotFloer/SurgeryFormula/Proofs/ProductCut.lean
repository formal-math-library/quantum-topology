/-
Cuts of the second curve out of the band of the meridian, for the labels of the three steps.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductFinger
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductSecond

/-!
# The cut of the labels

A cut between the windows `i` and `i + 1` lies between the foot of the finger and the meridian of
the next window, and there the second curve is out of the middle half of the band of the meridian.
So near the cut the points of the band of the push off the curve are off the families of all three
steps, out of the tunnels and fixed by the push.  The segment of the radius of the basepoints is
fixed too if the push avoids it, and it misses the pushed family.

## Main results

* `KnotFloer.SurgeryFormula.IsFingerPush.radius_notMem_pushed`: the segment of the radius.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}

/-- A point off the middle halves of all bands is on no family of waves whose curve lies there. -/
theorem notMem_waveFamily {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 2) {γ : Circle → S} {p : S}
    (hp : p ∉ halfBands F) (hγ : p ∉ range γ) : p ∉ circleSet (waveFamily F v γ) := fun h => by
  obtain ⟨j, hj'⟩ := mem_iUnion.1 h
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [waveFamily_self] at hj'
    exact hγ hj'
  · obtain ⟨u, rfl⟩ := hj'
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [waveFamily_exp _ _ hj] at hp
    exact hp (band_mem_halfBands hj (p := (x, wave v x)) ((abs_wave_le v x).trans hv))

variable [RiemannSurface S] {a₀ δ₀ : ℝ} {q : ℕ} {ε b c η φ κ ν : ℝ} {γ δ : Circle → S} {i : ℤ}
  {Z : Set S} {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

omit [RiemannSurface S] in
/-- **The segment of the radius of the basepoints misses the pushed family**, and the push fixes
it, if it is among the points that the band of the push avoids: at that radius the lowered height
is below `-1 / 4`. -/
theorem IsFingerPush.radius_notMem_pushed (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e)
    (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 8) {r : ℝ} (hr : |r| ≤ 1 / 4)
      (hZ : F.band F.μ (F.s₀, r) ∈ Z) :
    e (F.band F.μ (F.s₀, r)) = F.band F.μ (F.s₀, r) ∧
      F.band F.μ (F.s₀, r) ∉ circleSet (pushedFamily F κ ν e) := by
  have hr1 : |r| < 1 := hr.trans_lt (by norm_num)
  have hfix : e (F.band F.μ (F.s₀, r)) = F.band F.μ (F.s₀, r) := P.fixes _ fun ⟨p, hp, hpe⟩ =>
    P.misses p (fingerBox_subset hp).1 (fingerBox_subset hp).2 (hpe ▸ hZ)
  refine ⟨hfix, notMem_waveFamily (by norm_num [lowWave]) (fun h => ?_) fun ⟨u, hu⟩ => ?_⟩
  · obtain ⟨j, hj, p, hp, hpe⟩ := mem_iUnion₂.1 h
    exact hj (F.band_disjoint j F.μ p (F.s₀, r) (hp.trans_lt (by norm_num)) hr1 hpe)
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨-, -, hgp⟩ := moveHeight_spec κ ν F.s₀
  have h1 := e.injective (hu.trans hfix.symm)
  rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hgp)] at h1
  have hb := (productHeight_mem hκ hν.le (s - (F.s₀ + π))).2
  obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (s, lowHeight κ ν F.s₀ s) (F.s₀, r)
    (by
      simp only [lowHeight]
      exact abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩) hr1 h1
  have he : lowHeight κ ν F.s₀ s = -(1 / 4) - κ - ν := by
    rw [show s = F.s₀ + (k : ℝ) * (2 * π) by simp only at hk; linarith, hgp.int_mul k, lowHeight,
      show F.s₀ - (F.s₀ + π) = π + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      (productHeight_spec κ ν).2.2.int_mul (-1) π, productHeight_pi.2]
  simp only at h2
  rw [he] at h2
  obtain ⟨h3, -⟩ := abs_le.1 hr
  linarith

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
