/-
Glued chart families and fields moved by the band.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedChart
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.GluedFirst

/-!
# The band moves the rectangle of a glued family

The inverse of the translation in the band fixes every time outside the band.  So a family of a
rectangle and a disc glued far out at an infinite end, read through it, is the family glued from
the moved rectangle and the disc, and the same holds of glued fields.

## Main results

* `FloerTheory.RectangleSigns.bandBack_of_le`, `FloerTheory.RectangleSigns.bandBack_of_ge`: the times
  outside the band.
* `FloerTheory.RectangleSigns.IsGluedChart.moveBand`,
  `FloerTheory.RectangleSigns.IsGluedChart.moveBand_start`: the moved families.
* `FloerTheory.RectangleSigns.glueEnd_comp_band`, `FloerTheory.RectangleSigns.glueStart_comp_band`: the
  moved fields.
-/

open scoped Manifold ContDiff Topology
open Set FloerAnalysis

noncomputable section

namespace FloerTheory.RectangleSigns

variable {h c₀ : ℝ} (hh : 1 / 5 ≤ h) (hc : |c₀| < bandRadius h)
include hh hc

/-- Before the band the move fixes the time. -/
theorem bandBack_of_le {t : ℝ} (ht : t ≤ 1 / 20) : bandBack h c₀ t = t :=
  (isHeightMove_bandBack hh hc).low t ht

/-- After the band the move fixes the time. -/
theorem bandBack_of_ge {t : ℝ} (ht : 3 * h ≤ t) : bandBack h c₀ t = t := by
  have key := (isHeightMove_band hh hc).invFun_apply t
  rwa [bandWeight_eq_zero (by linarith) (Or.inr ht), mul_zero, add_zero] at key

/-- Before the band times stay before it. -/
theorem bandBack_le_iff {a t : ℝ} (ha : a ≤ 1 / 20) : bandBack h c₀ t ≤ a ↔ t ≤ a := by
  conv_lhs => rw [← bandBack_of_le hh hc ha]
  exact (isHeightMove_bandBack hh hc).strictMono.le_iff_le

/-- After the band times stay after it. -/
theorem bandBack_le_iff_of_ge {a t : ℝ} (ha : 3 * h ≤ a) : bandBack h c₀ t ≤ a ↔ t ≤ a := by
  conv_lhs => rw [← bandBack_of_ge hh hc ha]
  exact (isHeightMove_bandBack hh hc).strictMono.le_iff_le

section Fields

variable {Y : Type*} {T : ℝ}

/-- A field glued at the last end, moved, is glued from the moved field. -/
theorem glueEnd_comp_band (hT : 3 * h ≤ T) (f g : ℝ × ℝ → Y) :
    glueEnd T f g ∘ movePoint (bandBack h c₀) =
      glueEnd T (f ∘ movePoint (bandBack h c₀)) g := by
  funext p
  simp only [Function.comp_apply, glueEnd_apply, movePoint, bandBack_le_iff_of_ge hh hc hT]
  split_ifs with ht
  · rfl
  · rw [bandBack_of_ge hh hc (by linarith)]

/-- A field glued at the first end, moved, is glued from the moved field. -/
theorem glueStart_comp_band (hT : 0 ≤ T) (f g : ℝ × ℝ → Y) :
    glueStart T f g ∘ movePoint (bandBack h c₀) =
      glueStart T (f ∘ movePoint (bandBack h c₀)) g := by
  funext p
  have hiff : ∀ t : ℝ, t + 2 * T ≤ T ↔ t ≤ -T := fun t => ⟨fun e => by linarith,
    fun e => by linarith⟩
  simp only [Function.comp_apply, glueStart, glueEnd_apply, add_shift_cancel, movePoint,
    Prod.snd_add, hiff, bandBack_le_iff hh hc (show -T ≤ 1 / 20 by linarith)]
  split_ifs with ht
  · rw [bandBack_of_le hh hc (by linarith)]
  · rfl

end Fields

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {T R : ℝ} {Φ Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The move of the points and fibres is smooth. -/
theorem contMDiff_band :
    ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) ∞
      fun q : (ℝ × ℝ) × (Fin d → ℂ) => (movePoint (bandBack h c₀) q.1, q.2) :=
  ((((isHeightMove_bandBack hh hc).contDiff_movePoint).comp contDiff_fst).prodMk
    contDiff_snd).contMDiff

/-- **The moved family at the last end**: the moved rectangle glued with the disc. -/
theorem IsGluedChart.moveBand (hΦ : IsGluedChart T R Φ Φ₁ Φ₂ V₁ V₂) (hR : 3 * h ≤ R)
    (hT : R ≤ T) :
    IsGluedChart T R (moveChart (bandBack h c₀) Φ) (moveChart (bandBack h c₀) Φ₁) Φ₂
      ((fun q => (movePoint (bandBack h c₀) q.1, q.2)) ⁻¹' V₁) V₂ where
  isOpen_main := hΦ.isOpen_main.preimage (contMDiff_band hh hc).continuous
  isOpen_moved := hΦ.isOpen_moved
  contMDiffOn_main :=
    hΦ.contMDiffOn_main.comp (contMDiff_band hh hc).contMDiffOn fun _ hq => hq
  contMDiffOn_moved := hΦ.contMDiffOn_moved
  main q hq hlt := by
    refine hΦ.main _ hq ?_
    show bandBack h c₀ q.1.2 < 2 * T - R
    rw [← bandBack_of_ge hh hc (show 3 * h ≤ 2 * T - R by linarith)]
    exact (isHeightMove_bandBack hh hc).strictMono hlt
  moved q hlt hq := by
    show Φ (movePoint (bandBack h c₀) q.1, q.2) = _
    rw [movePoint, bandBack_of_ge hh hc (by linarith)]
    exact hΦ.moved q hlt hq

/-- **The moved family at the first end**: the disc glued with the moved rectangle. -/
theorem IsGluedChart.moveBand_start
    (hΦ : IsGluedChart T R (fun q => Φ (q.1 + (0, -(2 * T)), q.2)) Φ₂ Φ₁ V₂ V₁) (hR : 0 ≤ R)
    (hT : R ≤ T) :
    IsGluedChart T R (fun q => moveChart (bandBack h c₀) Φ (q.1 + (0, -(2 * T)), q.2)) Φ₂
      (moveChart (bandBack h c₀) Φ₁) V₂
      ((fun q => (movePoint (bandBack h c₀) q.1, q.2)) ⁻¹' V₁) where
  isOpen_main := hΦ.isOpen_main
  isOpen_moved := hΦ.isOpen_moved.preimage (contMDiff_band hh hc).continuous
  contMDiffOn_main := hΦ.contMDiffOn_main
  contMDiffOn_moved :=
    hΦ.contMDiffOn_moved.comp (contMDiff_band hh hc).contMDiffOn fun _ hq => hq
  main q hq hlt := by
    have ht : (q.1 + ((0 : ℝ), -(2 * T))).2 ≤ 1 / 20 := by simp; linarith
    show Φ (movePoint (bandBack h c₀) (q.1 + (0, -(2 * T))), q.2) = _
    rw [movePoint, bandBack_of_le hh hc ht]
    exact hΦ.main q hq hlt
  moved q hlt hq := by
    set p : ℝ × ℝ := q.1 + (0, -(2 * T))
    have hp : -(2 * T) + R < p.2 := by simp [p]; linarith
    have hm : R < (movePoint (bandBack h c₀) p + (0, 2 * T)).2 := by
      have := (isHeightMove_bandBack hh hc).strictMono hp
      rw [bandBack_of_le hh hc (show -(2 * T) + R ≤ 1 / 20 by linarith)] at this
      simp [movePoint]; linarith
    have key := hΦ.moved (movePoint (bandBack h c₀) p + (0, 2 * T), q.2) hm
      (by rwa [add_shift_cancel])
    simpa only [moveChart, add_shift_cancel] using key

end FloerTheory.RectangleSigns

end
