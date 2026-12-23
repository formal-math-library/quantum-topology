/-
One direction is enough in the law for crossings.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MovedCrossing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingFlip
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetLaws

/-!
# One direction is enough

The reflection of the ring exchanges the crossing with the holes which are joined, up to a motion.
So the law for crossings holds if the joined holes can be replaced by the crossing.

## Main result

* `FurtherProofs.PropertyP.ResolvesCrossings.of_smooth`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **One direction is enough** in the law for crossings. -/
theorem ResolvesCrossings.of_smooth {n : Counting}
    (h : ∀ {C : HoledCylinder} {κ : ℂ × ℂ → ℝ × C} {F G W : ℝ × C → ℂ}
      {hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region}
      {hG : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ G C.region}
      {hW : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ W C.region},
      (C.withHole F hF).IsRing κ crossingHole → (C.withHole G hG).IsRing κ smoothHole →
      (C.withHole W hW).IsRing κ foldHole →
      (C.withHole F hF).IsEqualOff G (κ '' {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2}) →
      (C.withHole F hF).IsEqualOff W (κ '' {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2}) →
      ∀ {K : Set (ℝ × C)}, κ '' {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 4} ⊆ K →
        (C.withHole W hW).IsInvisible n K → (C.withHole G hG).IsReplaceable n F K) :
    ResolvesCrossings n := by
  intro C κ F G W hF hG hW hκF hκG hκW hFG hFW K hK hWK
  refine ⟨?_, h hκF hκG hκW hFG hFW hK hWK⟩
  have hκ : ∀ r, (κ ∘ ringFlip) '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ r} =
      κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ r} := fun r => by
    have h1 : ∀ q : ℂ × ℂ, q.1 ≠ 0 ∧ ringHeight q ≤ r →
        (ringFlip q).1 ≠ 0 ∧ ringHeight (ringFlip q) ≤ r := fun q hq => by
      rwa [ringHeight, norm_ringFlip_fst, norm_ringFlip_snd, ← norm_ne_zero_iff, norm_ringFlip_fst,
        norm_ne_zero_iff]
    rw [image_comp]
    exact congrArg (κ '' ·) (Subset.antisymm (image_subset_iff.2 h1) fun q hq =>
      ⟨ringFlip q, h1 q hq, ringFlip_ringFlip q⟩)
  obtain ⟨Θ, hΘ⟩ := exists_isRingMotion
  obtain ⟨Ω, hΩ⟩ := hΘ.exists_symm
  obtain ⟨F', hF', hκF', hFF', ⟨m, hm⟩, -⟩ :=
    hκF.comp_ringFlip.exists_moved hΘ ((hκ 4).trans_subset hK)
  obtain ⟨G', hG', hκG', hGG', -, m', hm'⟩ := hκG.exists_moved hΩ hK
  have hκG'' : (C.withHole G' hG').IsRing (κ ∘ ringFlip) crossingHole := by
    have h1 := hκG'.comp_ringFlip
    have h2 : (fun q => crossingHole (ringFlip q)) ∘ ringFlip = crossingHole :=
      funext fun q => congrArg crossingHole (ringFlip_ringFlip q)
    rwa [h2] at h1
  have hκW' : (C.withHole W hW).IsRing (κ ∘ ringFlip) foldHole :=
    hκW.comp_ringFlip.withHole continuousOn_id (mapsTo_id _) hW (fun q _ => rfl)
      (fun q _ => foldHole_ringFlip_eq_zero) isSquareTimes_foldHole
  have h2 : ∀ {A B : ℝ × C → ℂ} {hA : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ A C.region},
      (C.withHole A hA).IsEqualOff B ((κ ∘ ringFlip) '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 2}) ↔
        (C.withHole A hA).IsEqualOff B (κ '' {q | q.1 ≠ 0 ∧ ringHeight q ≤ 2}) :=
    fun {A B hA} => iff_of_eq (congrArg (fun K => (C.withHole A hA).IsEqualOff B K) (hκ 2))
  have hG'F := (hGG'.symm hG').trans (hFG.symm hG)
  exact (h hκG'' hκF' hκW' (h2.2 (hG'F.trans (h2.1 hFF'))) (h2.2 (hG'F.trans hFW))
    ((hκ 4).trans_subset hK) hWK).of_isShift hm hm'

end FurtherProofs.PropertyP
