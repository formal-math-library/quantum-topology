/-
Settled families read at the rotated points.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.Settled
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedLinearization

/-!
# Rotated settled families

The rotation of the triangle carries each end to the next one and is there a translation or a half
turn up to an error that dies out exponentially.  So a settled family read at the rotated points is
settled, with the same tamed paths at abscissas read through the rotation; in particular so is a
family rotated twice.

## Main results

* `FloerTheory.RectangleSigns.IsRotatedFamily.settled`: **rotated settled families are settled**.
* `FloerTheory.RectangleSigns.IsSettledTriangleFamily.rotateFamily_twice`: two rotations.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis (cornerCoord rotateFamily EndomorphismFamily)
open FloerAnalysis.Orientation (EndLimit IsTamedPath)
open FarFloer.Signs (mapsTo_cornerCoord exists_forall_norm_le_of_endLimit)
open FarFloer.ContactIndependence (triangleStrip cornerPoint)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Tα Tβ Tγ T T' : Set X} {e₀ e₁ : ℝ × ℝ → ℝ × ℝ} {σ η : ℤˣ}

/-- The two subsets of an end may be exchanged. -/
theorem SettlesTo.symm (h : SettlesTo K e₀ T T' σ) : SettlesTo K e₀ T' T σ := by
  obtain ⟨J, a, α, R, hJ, ha, he⟩ := h
  refine ⟨J, a, α, R, ⟨hJ.1, fun q => ?_⟩, ha, he⟩
  obtain ⟨β, hβ, hpos, hT, hT'⟩ := hJ.2 q
  exact ⟨β, hβ, hpos, hT', hT⟩

/-- **An end read through an asymptotically affine map**: a family that deep in the end `σ` is
`K` read at `Φ` settles there to the path of `K` at `η σ`. -/
theorem SettlesTo.comp_near (h : SettlesTo K e₀ T T' (η * σ)) {e Φ : ℝ × ℝ → ℝ × ℝ}
    (he : EndLimit e (fun _ => 0) σ) {v : ℝ × ℝ}
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ((η : ℤ) : ℝ) * s + v.1 ∈ Icc (0 : ℝ) 1) {T₀ : ℝ}
    (hΦ : ∀ p ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * p.2 →
      Φ p = ((η : ℤ) : ℝ) • p + v + e p ∧ Φ p ∈ strip)
    (hK' : ∀ p ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * p.2 →
      K' (stripPoint (e₁ p)) = K (stripPoint (e₀ (Φ p)))) :
    SettlesTo K' e₁ T T' σ := by
  obtain ⟨J, a, α, R, hJ, ha, hR⟩ := h
  obtain ⟨T₁, hT₁⟩ := exists_forall_norm_le_of_endLimit he one_pos
  refine ⟨J, a ∘ Φ, fun s => α (((η : ℤ) : ℝ) * s + v.1), max (max T₀ T₁) (R + |v.2| + 1), hJ,
    ha.comp_near he hv hΦ, fun p hp hpT => ?_⟩
  simp only [max_le_iff] at hpT
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hpT
  have he2 := (norm_snd_le (e p)).trans (hT₁ p hp h₁)
  rw [Real.norm_eq_abs, abs_le] at he2
  obtain ⟨hI, hJK⟩ := hR (Φ p) (hΦ p hp h₀).2 (by
    rw [(hΦ p hp h₀).1]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Units.val_mul, Int.cast_mul]
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp at h₂ ⊢ <;>
        linarith [le_abs_self v.2, neg_abs_le v.2])
  exact ⟨hI, (hK' p hp h₀).trans hJK⟩

variable (h : IsRotatedFamily K K')
include h

/-- **A settled family read at the rotated points is settled.** -/
theorem IsRotatedFamily.settled (hK : IsSettledTriangleFamily Tα Tβ Tγ K) :
    IsSettledTriangleFamily Tγ Tα Tβ K' := by
  refine ⟨fun z => ?_, fun p hp q w => ?_, fun q => ?_, ?_, ?_, ?_⟩
  · have hc : ContDiffOn ℝ ∞ (fun b : (ℝ × ℝ) × (Fin d → ℂ) => (cornerCoord b.1, b.2))
        (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target) :=
      (FloerAnalysis.contDiffOn_cornerCoord.comp contDiff_fst.contDiffOn
        fun b hb => hb.1).prodMk contDiff_snd.contDiffOn
    refine ((hK.contDiffOn z).comp hc fun b hb => ⟨mapsTo_cornerCoord hb.1, hb.2⟩).congr ?_
    intro b hb
    exact congrArg (fun L => coefficients (fun _ => L) z (0, b.2)) (h b.1 hb.1)
  · rw [h p hp]
    exact hK.sq _ (mapsTo_cornerCoord hp) q w
  · obtain ⟨β, hβ, hpos, hiso⟩ := hK.tamed q
    refine ⟨β, hβ, fun p hp w hw => ?_, fun S hS => hiso S ?_⟩
    · simpa only [h p hp] using hpos _ (mapsTo_cornerCoord hp) w hw
    · simp only [mem_insert_iff, mem_singleton_iff] at hS ⊢
      tauto
  · obtain ⟨e, T₀, he, hΦ⟩ := FarFloer.Signs.exists_cornerCoord_left
    have hend : SettlesTo K id Tγ Tα ((-1 : ℤˣ) * -1) := by simpa using hK.right.symm
    refine hend.comp_near
      (e₁ := id) (σ := -1) (η := -1) (Φ := cornerCoord) (v := ((1 : ℝ), (0 : ℝ))) (T₀ := T₀) he
      (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (fun p hp ht => ?_)
      fun p hp ht => h p (hΦ p hp (by simpa using ht)).1
    obtain ⟨hpt, e'⟩ := hΦ p hp (by simpa using ht)
    exact ⟨by simpa using e', (mapsTo_cornerCoord hpt).1⟩
  · obtain ⟨e, T₀, he, hΦ⟩ := FarFloer.Signs.exists_cornerCoord_corner
    have hend : SettlesTo K id Tα Tβ ((1 : ℤˣ) * -1) := by simpa using hK.left
    refine hend.comp_near
      (e₁ := cornerPoint) (σ := -1) (η := 1) (Φ := cornerCoord ∘ cornerPoint)
      (v := ((0 : ℝ), Real.log 2 / π)) (T₀ := T₀) he (fun s hs => by simpa using hs)
      (fun q hq ht => ?_) fun q hq ht => h _ (hΦ q hq (by simpa using ht)).1
    obtain ⟨hpt, e'⟩ := hΦ q hq (by simpa using ht)
    exact ⟨by simpa using e', (mapsTo_cornerCoord hpt).1⟩
  · obtain ⟨e, T₀, he, hΦ⟩ := FarFloer.Signs.exists_cornerCoord_right
    have hend : SettlesTo K cornerPoint Tγ Tβ ((-1 : ℤˣ) * 1) := by simpa using hK.corner.symm
    refine hend.comp_near
      (e₁ := id) (σ := 1) (η := -1) (v := ((1 : ℝ), -(Real.log 2 / π))) (T₀ := T₀)
      (Φ := fun p => -p + ((1 : ℝ), -(Real.log 2 / π)) + e p) he
      (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2])
      (fun p hp ht => ⟨by simp, (hΦ p hp (by simpa using ht)).2.1⟩) fun p hp ht => ?_
    obtain ⟨hpt, -, -, e'⟩ := hΦ p hp (by simpa using ht)
    exact (h p hpt).trans (by rw [e'])

omit h

/-- **A settled family rotated twice is settled.** -/
theorem IsSettledTriangleFamily.rotateFamily_twice
    (hK : IsSettledTriangleFamily Tα Tβ Tγ K) :
    IsSettledTriangleFamily Tβ Tγ Tα (rotateFamily (rotateFamily K)) :=
  (isRotatedFamily_rotateFamily _).settled ((isRotatedFamily_rotateFamily K).settled hK)

end FloerTheory.RectangleSigns

end
