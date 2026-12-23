/-
Knots in sum position, cut by a plane `x = c` near the plane `x = 0`.
-/
import Canon.Knot.ConnectedSum
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SumPrinciple.LevelShift

/-!
# Sum position at a nearby level

Three knots `k₁`, `k₂`, `k` in sum position are the unit circle of the plane `z = 0` in a slab
`|x| < η` around the plane `x = 0`.  The plane `x = c` with `|c| < η` cuts them in the same way as
the plane `x = 0`: the level shift of `Knot.exists_levelShift`, followed by the change of
parameter that it induces on the circle, carries the three knots to three knots in sum position,
isotopic to the given ones, and the plane `x = c` to the plane `x = 0`.

## Main results

* `Knot.exists_isSumPosition_levelShift`: the three knots in sum position at the level `c`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- **Sum position at a nearby level.**  Let `k₁`, `k₂`, `k` be knots in sum position, `k₁` being
the unit circle where `-η < cos t` and on the left of the plane `x = -η` elsewhere, and `k₂` the
unit circle where `cos t < η` and on the right of the plane `x = η` elsewhere, with `0 < η ≤ 1`.
For `|c| < η` some diffeomorphism `Λ` of `ℝ³` with positive Jacobian determinant carries the
plane `x = c` onto the plane `x = 0`, respects the transversality to the planes `x = const` and
maps the unit circle onto itself, the point with parameter `t` to the point with parameter `φ t`,
and the knots `t ↦ Λ (kᵢ (φ⁻¹ t))` and `t ↦ Λ (k (φ⁻¹ t))` are again in sum position and isotopic
to `k₁`, `k₂` and `k`. -/
theorem exists_isSumPosition_levelShift
    (k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hsum : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) {η c : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (h₁ : ∀ t, -η < Real.cos t → k₁ 0 t = unknotCurve t)
    (h₁' : ∀ t, Real.cos t ≤ -η → k₁ 0 t 0 ≤ -η)
    (h₂ : ∀ t, Real.cos t < η → k₂ 0 t = unknotCurve t)
    (h₂' : ∀ t, η ≤ Real.cos t → η ≤ k₂ 0 t 0) (hc : |c| < η) :
    ∃ (Λ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (φ : ℝ → ℝ)
      (k₁' k₂' k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      (∀ p, 0 < (fderiv ℝ Λ p).det) ∧ (∀ p, Λ p 0 = 0 ↔ p 0 = c) ∧
      (∀ p w, w 0 ≠ 0 → fderiv ℝ Λ p w 0 ≠ 0) ∧
      ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
      Function.Surjective φ ∧ (∀ t, Λ (unknotCurve t) = unknotCurve (φ t)) ∧
      (∀ t, Real.cos (φ t) = 0 ↔ Real.cos t = c) ∧ (∀ t, k' 0 (φ t) = Λ (k 0 t)) ∧
      k₁'.IsotopicB k₁ ∧ k₂'.IsotopicB k₂ ∧ k'.IsotopicB k ∧
      IsSumPosition (k₁' 0) (k₂' 0) (k' 0) := by
  obtain ⟨Λ, ξ, φ, ψ, hdet, hmono, hξc, hξid, hΛ0, -, htr, hφ, hφpos, hφper, hψ, hψpos, hψper,
    hφψ, hψφ, hΛC⟩ := exists_levelShift hc hη1
  have hcl := (abs_lt.1 hc).1
  have hcu := (abs_lt.1 hc).2
  -- the level shift on the first coordinate of the circle
  have hcosφ : ∀ t, Real.cos (φ t) = ξ (Real.cos t) := fun t => by
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (hΛC t)
    simp only [hΛ0] at h
    exact h.symm
  have hcos : ∀ s, Real.cos s = ξ (Real.cos (ψ s)) := fun s => by
    rw [← hcosφ, hφψ]
  have hξη : ξ η = η := hξid η (by rw [abs_of_pos hη])
  have hξnη : ξ (-η) = -η := hξid (-η) (by rw [abs_neg, abs_of_pos hη])
  -- the three new knots
  have hiso : ∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      ((L.mapDiffeo Λ).reparam (fun _ => ψ) (fun _ => hψ) (fun _ => hψpos)
        fun _ => hψper).IsotopicB L := fun L =>
    (Link.isotopic_reparam (L.mapDiffeo Λ) (fun _ => ψ) (fun _ => hψ) (fun _ => hψpos)
      fun _ => hψper).symm.trans (Link.isotopic_mapDiffeo_of_det_pos L Λ hdet)
  have hcircle : ∀ s, Λ (unknotCurve (ψ s)) = unknotCurve s := fun s => by
    rw [hΛC, hφψ]
  refine ⟨Λ, φ, (k₁.mapDiffeo Λ).reparam (fun _ => ψ) (fun _ => hψ) (fun _ => hψpos)
      fun _ => hψper, (k₂.mapDiffeo Λ).reparam (fun _ => ψ) (fun _ => hψ) (fun _ => hψpos)
      fun _ => hψper, (k.mapDiffeo Λ).reparam (fun _ => ψ) (fun _ => hψ) (fun _ => hψpos)
      fun _ => hψper, hdet, fun p => ?_, htr, hφ, hφpos, hφper, fun s => ⟨ψ s, hφψ s⟩, hΛC,
    fun t => ?_, fun t => ?_, hiso k₁, hiso k₂, hiso k, ⟨⟨-η, neg_neg_of_pos hη, ?_, ?_⟩,
      ⟨η, hη, ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [hΛ0, ← hξc]
    exact hmono.injective.eq_iff
  · rw [hcosφ, ← hξc]
    exact hmono.injective.eq_iff
  · change Λ (k 0 (ψ (φ t))) = Λ (k 0 t)
    rw [hψφ]
  · -- the first knot is the unit circle where `-η < cos s`
    intro s hs
    change Λ (k₁ 0 (ψ s)) = unknotCurve s
    rw [hcos s, ← hξnη, hmono.lt_iff_lt] at hs
    rw [h₁ _ hs, hcircle]
  · -- and on the left of the plane `x = 0` where `cos s < 0`
    intro s hs
    change Λ (k₁ 0 (ψ s)) 0 < 0
    rw [hcos s, ← hξc, hmono.lt_iff_lt] at hs
    rw [hΛ0, ← hξc, hmono.lt_iff_lt]
    rcases le_or_gt (Real.cos (ψ s)) (-η) with h | h
    · exact lt_of_le_of_lt (h₁' _ h) hcl
    · rw [h₁ _ h]
      exact hs
  · -- the second knot is the unit circle where `cos s < η`
    intro s hs
    change Λ (k₂ 0 (ψ s)) = unknotCurve s
    rw [hcos s, ← hξη, hmono.lt_iff_lt] at hs
    rw [h₂ _ hs, hcircle]
  · -- and on the right of the plane `x = 0` where `0 < cos s`
    intro s hs
    change 0 < Λ (k₂ 0 (ψ s)) 0
    rw [hcos s, ← hξc, hmono.lt_iff_lt] at hs
    rw [hΛ0, ← hξc, hmono.lt_iff_lt]
    rcases le_or_gt η (Real.cos (ψ s)) with h | h
    · exact lt_of_lt_of_le hcu (h₂' _ h)
    · rw [h₂ _ h]
      exact hs
  · -- the sum follows the second knot where `0 ≤ cos s`
    intro s hs
    change Λ (k 0 (ψ s)) = Λ (k₂ 0 (ψ s))
    rw [hcos s, ← hξc, hmono.le_iff_le] at hs
    rcases le_or_gt 0 (Real.cos (ψ s)) with h | h
    · rw [hsum.2.2.1 _ h]
    · rw [hsum.2.2.2 _ h.le, h₁ _ (by linarith), h₂ _ (by linarith)]
  · -- and the first knot where `cos s ≤ 0`
    intro s hs
    change Λ (k 0 (ψ s)) = Λ (k₁ 0 (ψ s))
    rw [hcos s, ← hξc, hmono.le_iff_le] at hs
    rcases le_or_gt (Real.cos (ψ s)) 0 with h | h
    · rw [hsum.2.2.2 _ h]
    · rw [hsum.2.2.1 _ h.le, h₂ _ (by linarith), h₁ _ (by linarith)]

end Knot
