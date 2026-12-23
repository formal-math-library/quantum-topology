/-
The disks of a framed tangle are moved to different levels.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.FlatFraming
import Canon.Lemmas.Kirby.EmbeddedTangle.LevelRow
import Canon.Lemmas.Kirby.EmbeddedTangle.Vertical

/-!
# Tangles with disks in level position

An isotopy of the box makes spanning disks of a framed tangle flat and round, in different levels,
such that near these levels the tangle is vertical and its framing is that of a ribbon in the plane
of the diagram.

## Main results

* `Kirby.exists_carries_levelDisks`: the disks are moved to different levels.
* `Kirby.exists_isMoved_levelPosition`: level position.
-/

open Set Function Metric TangleB StatementNotions
open RibbonGraphB (discCoords)

noncomputable section

namespace Kirby

variable {a c m : ℕ}

/-- An isotopy of the box carries spanning disks of a tangle to flat round disks in different
regular levels, such that the centres of the disks and the points of the tangle in these levels lie
in the plane `y = 0`. -/
theorem exists_carries_levelDisks {T : TangleB a c} {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}
    (hΔ : AreSpanningDisks T Δ) :
    ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T₁ : TangleB a c) (H x r : Fin m → ℝ), Carries Θ T T₁ ∧
      Injective H ∧ ∀ i, 0 < r i ∧ H i ∈ Ioo 0 T.height ∧
        Θ 1 '' (Δ i '' closedBall 0 1) =
          (fun u => discCoords (H i, u)) '' closedBall (x i : ℂ) (r i) ∧
        ∀ j ∈ T₁.jets, j.1.2.2 = H i → j.2.2.2 ≠ 0 ∧ j.1.2.1 = 0 ∧ |j.1.1 - x i| ≠ r i := by
  -- flat disks
  obtain ⟨Θ₀, ε, hΘ₀, hε⟩ := exists_isSupportedFamily_flatDisks (isOpen_openBox T.width T.height)
    hΔ.1 hΔ.2.1 hΔ.2.2.1
  obtain ⟨T₀, hT₀⟩ := exists_carries (T := T) hΘ₀
  have hΔ₀ := hT₀.areSpanningDisks hΔ
  let q : Fin m → ℝ × ℂ := fun i => discCoords.symm (Δ i 0)
  -- regular levels
  obtain ⟨Θ₁, T₁, H, hT₁, hH, hΘ₁, hreg⟩ := exists_carries_regularLevels hΔ₀ (p := q)
    (fun i => (hε i).1) fun i w hw => by
      rw [comp_apply, (hε i).2 w hw, show ((q i).1, (q i).2 + ε i • w) = q i + (0, ε i • w) from
        Prod.ext (add_zero _).symm rfl, map_add, discCoords.apply_symm_apply]
      simp [RibbonGraphB.discCoords_apply]
  have hΔ₁ := hT₁.areSpanningDisks hΔ₀
  have hball : ∀ i, (fun w => (q i).2 + ε i • w) '' closedBall (0 : ℂ) 1 =
      closedBall (q i).2 (ε i) := fun i => by
    rw [← affinity_unitClosedBall (hε i).1.le, ← image_smul, ← image_vadd, image_image]
    rfl
  -- points on the line of the diagram
  obtain ⟨Θ₂, T₂, x, r, hT₂, h₂⟩ := exists_carries_row hH (fun i => (hε i).1)
    (fun i u hu => by
      obtain ⟨w, hw, rfl⟩ := (hball i).symm.subset hu
      simp only
      rw [← hΘ₁ i w hw]
      exact (hΔ₁.2.2.1 i w hw).2)
    (fun i j hj hz => ⟨hreg i j hj hz, fun h => by
      obtain ⟨w, hw, e⟩ := (hball i).symm.subset (mem_closedBall.2 h.le)
      simp only at e
      have hw1 := (hΔ₁.2.2.2 i w hw j.2 (by
        show (Θ₁ 1 ((Θ₀ 1 ∘ Δ i) w), j.2) ∈ _
        rw [hΘ₁ i w hw, e, ← hz]
        exact T₁.jets_subset_orientedCarrier hj)).1
      rw [← e, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hε i).1.le] at h
      nlinarith [(hε i).1]⟩)
  refine ⟨_, T₂, H, x, r, (hT₀.trans hT₁).trans hT₂, hH, fun i => ⟨(h₂ i).1, ?_, ?_, (h₂ i).2.2⟩⟩
  · have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    have h : Θ₁ 1 ((Θ₀ 1 ∘ Δ i) 0) ∈ _ := (hΔ₁.2.2.1 i 0 h0).2
    rw [hΘ₁ i 0 h0, discCoords_mem_openBox, hT₁.height_eq, hT₀.height_eq] at h
    exact h.2
  · have h₃ : ∀ w ∈ closedBall (0 : ℂ) 1, Θ₂ 1 (Θ₁ 1 (Θ₀ 1 (Δ i w))) =
        Θ₂ 1 (discCoords (H i, (q i).2 + ε i • w)) := fun w hw => by
      rw [← hΘ₁ i w hw, comp_apply]
    rw [image_image, image_congr h₃, ← image_image (fun u => Θ₂ 1 (discCoords (H i, u)))
      (fun w => (q i).2 + ε i • w), hball]
    exact (h₂ i).2.1

/-- **Level position.**  An isotopy of the box carries a framed tangle with spanning disks to a
framed tangle with flat round disks in different levels, which have their centres in the plane
`y = 0`.  Near these levels the tangle is vertical and its framing vectors are `(0, -1, 0)`. -/
theorem exists_isMoved_levelPosition {T : FramedTangleB a c} {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}
    (hΔ : AreSpanningDisks T.toTangleB Δ) :
    ∃ (T₁ : FramedTangleB a c) (H x r : Fin m → ℝ),
      IsMoved T (range fun i => Δ i '' closedBall 0 1) T₁
        (range fun i => (fun u => discCoords (H i, u)) '' closedBall (x i : ℂ) (r i)) ∧
      Injective H ∧
      (∀ i, 0 < r i ∧ H i ∈ Ioo 0 T.height ∧ T₁.toTangleB.IsVerticalAt (H i) ∧ T₁.IsFlatAt (H i) ∧
        ∀ p ∈ T₁.carrier, p.2.2 = H i → |p.1 - x i| ≠ r i) ∧
      ∀ z ∉ Ioo 0 T.height, (T.toTangleB.IsVerticalAt z → T₁.toTangleB.IsVerticalAt z) ∧
        (T.IsFlatAt z → T₁.IsFlatAt z) := by
  obtain ⟨Θ, T', H, x, r, hT', hH, h⟩ := exists_carries_levelDisks hΔ
  obtain ⟨T₁, hT₁, hf₁⟩ := exists_framedCarries hT'.isSupportedFamily
  obtain rfl : T' = T₁.toTangleB := TangleB.ext_of (hT'.width_eq.trans hT₁.width_eq.symm)
    (hT'.height_eq.trans hT₁.height_eq.symm)
    (fun i t => by rw [hT'.arc_eq, hT₁.arc_eq]) fun j t => by rw [hT'.circle_eq, hT₁.circle_eq]
  have hHI : ∀ i, H i ∈ Ioo 0 T₁.height := fun i => hT₁.height_eq ▸ (h i).2.1
  obtain ⟨Θ₂, T₂, hT₂, hf₂, h₂⟩ := exists_framedCarries_vertical hH hHI fun i => (h i).2.2.2
  obtain ⟨T₃, hT₃, hp₃, h₃, h₃'⟩ := exists_isFlatAt (T := T₂) (fun i => hT₂.height_eq ▸ hHI i)
    (fun i => (h₂ i).2.1) fun i => (h₂ i).2.2.2
  obtain ⟨hw, hh, Θ', hΘ', ho, hp, hd⟩ :=
    (hT₁.isMoved hf₁ (range fun i => Δ i '' closedBall 0 1)).trans (hT₂.isMoved hf₂ _)
  refine ⟨T₃, H, x, r, ⟨?_, ?_, Θ', hΘ', ?_, hp.trans hp₃.symm, hd.trans ?_⟩, hH, fun i =>
    ⟨(h i).1, (h i).2.1, ?_, h₃ i, ?_⟩, fun z hz => ⟨fun hv => ?_, fun hv => h₃' z ?_⟩⟩
  · rw [hT₃, hw]
  · rw [hT₃, hh]
  · rw [hT₃, ho]
  · rw [← range_comp, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    exact (congrArg (Θ₂ 1 '' ·) (h i).2.2.1).trans (h₂ i).1
  · rw [hT₃]
    exact (h₂ i).2.1
  · rw [hT₃]
    exact (h₂ i).2.2.1
  · rw [hT₃]
    exact (hT₂.isVerticalAt_and_isFlatAt_of_notMem hf₂ (hT₁.height_eq ▸ hz)).1
      ((hT₁.isVerticalAt_and_isFlatAt_of_notMem hf₁ hz).1 hv)
  · exact (hT₂.isVerticalAt_and_isFlatAt_of_notMem hf₂ (hT₁.height_eq ▸ hz)).2
      ((hT₁.isVerticalAt_and_isFlatAt_of_notMem hf₁ hz).2 hv)

end Kirby

end
