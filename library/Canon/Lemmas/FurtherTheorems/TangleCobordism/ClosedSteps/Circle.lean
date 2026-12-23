/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Region
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Disc
import Canon.FurtherTheorems.TangleMovie

/-!
# Closed births and deaths

The birth or the death of a circle in a tangle, closed outside the box, is one of links.

## Main results

* `FurtherTheorems.TangleCobordism.exists_isBirthStep`,
  `FurtherTheorems.TangleCobordism.exists_isDeathStep`.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

open TangleB (proj toDiagramSpace planeEquiv vertProj_toDiagramSpace)
open FurtherTheorems.TangleMovie (Frame IsCircleStep disc openDisc AgreeOff)

/-- The squared distance of two points of the plane. -/
theorem norm_planeEquiv_sub_sq (p c : ℝ × ℝ) :
    ‖planeEquiv p - planeEquiv c‖ ^ 2 = (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- The vertical cylinder over a round disc. -/
theorem toDiagramSpace_mem_vertCylinder_iff {c : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ × ℝ × ℝ) :
    toDiagramSpace x ∈ Knot.vertCylinder (Metric.closedBall (planeEquiv c) ρ) ↔
      proj x ∈ disc c ρ := by
  rw [Knot.vertCylinder, mem_preimage, vertProj_toDiagramSpace, Metric.mem_closedBall,
    dist_eq_norm, ← pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero, norm_planeEquiv_sub_sq]
  rfl

variable {a b k₀ l₀ : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X Y : Σ P : Diagram.PD, P.Orientation}
  {T₀ : TangleB k₀ l₀} {A : Set ((ℝ × ℝ × ℝ) × ℝ)} {G H : Frame ε} {r t : ℝ}
  {R : G.diagram.Mark → H.diagram.Mark → Prop} {F : Knot.Frame X} {F' : Knot.Frame Y}
  {E : Knot.LinkCobordism F.link F'.link} {lt : ℝ → ℝ → Prop}

/-- What a closed part shows of a circle that is born or dies in a disc. -/
theorem exists_circle (h₀ : HasRays T₀) (hA : StaysInBox T₀.width T₀.height A)
    (hw : G.tangle.width = T₀.width) (hh : G.tangle.height = T₀.height)
    (hE : IsClosedPart T₀ A r t E) (h : IsCircleStep A G H r t R lt) :
    ∃ (c : ℝ × ℝ) (ρ y τ : ℝ) (q : ℝ → ℝ), 0 < ρ ∧ 0 < τ ∧ τ < 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ Knot.vertCylinder (Metric.closedBall (planeEquiv c) ρ) →
        ((x, u) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ Knot.vertCylinder (Metric.closedBall (planeEquiv c) ρ) →
        ((x, u) ∈ E.carrier ↔ x 2 = y ∧ ‖Diagram.vertProj x - planeEquiv c‖ ^ 2 = q u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (lt (r + (t - r) * u) (r + (t - r) * τ) → q u < 0) ∧
        (lt (r + (t - r) * τ) (r + (t - r) * u) → 0 < q u ∧ q u < ρ ^ 2)) ∧
      disc c ρ ⊆ G.rectangle ∧ AgreeOff G H R (disc c ρ) (openDisc c ρ) ∧
      ∃! y, proj (H.place y) ∈ openDisc c ρ := by
  obtain ⟨c, ρ, y, t₀, q, ht₀, hρ, ⟨hU, hoff⟩, hon, hq, hR, h1⟩ := h
  have hrt : 0 < t - r := sub_pos.2 (ht₀.1.trans ht₀.2)
  have hI : ∀ u ∈ Icc (0 : ℝ) 1, r + (t - r) * u ∈ Icc r t := fun u hu =>
    ⟨le_add_of_nonneg_right (mul_nonneg hrt.le hu.1), by
      linarith [mul_le_of_le_one_right hrt.le hu.2]⟩
  have hτ : r + (t - r) * ((t₀ - r) / (t - r)) = t₀ := by
    rw [mul_div_cancel₀ _ hrt.ne']
    ring
  refine ⟨c, ρ, -y, (t₀ - r) / (t - r), fun u => q (r + (t - r) * u), hρ,
    div_pos (sub_pos.2 ht₀.1) hrt, (div_lt_one hrt).2 (sub_lt_sub_right ht₀.2 r), ?_, ?_, ?_, hU,
    hR, h1⟩
  · intro u hu x hx
    obtain ⟨x, rfl⟩ := exists_toDiagramSpace_eq x
    rw [toDiagramSpace_mem_vertCylinder_iff hρ] at hx
    exact hE.mem_carrier_iff_of_still (fun u hu => hoff _ (hI u hu) x hx) hu
  · intro u hu x hx
    obtain ⟨x, rfl⟩ := exists_toDiagramSpace_eq x
    rw [toDiagramSpace_mem_vertCylinder_iff hρ] at hx
    have hR : proj x ∈ Ioo 0 T₀.width ×ˢ Ioo 0 T₀.height := by
      have := hU hx
      rwa [Frame.rectangle, hw, hh] at this
    rw [hE.mem_carrier_iff h₀ hA hu hR, hon _ (hI u hu) x hx, vertProj_toDiagramSpace,
      norm_planeEquiv_sub_sq]
    simp [toDiagramSpace, proj]
  · intro u hu
    rw [hτ]
    exact hq _ (hI u hu)

/-- **The closed birth of a circle is a birth**, in the disc of the birth, off which the frames
agree. -/
theorem exists_isBirthStep (h₀ : HasRays T₀) (hA : StaysInBox T₀.width T₀.height A)
    (hw : G.tangle.width = T₀.width) (hh : G.tangle.height = T₀.height)
    (hE : IsClosedPart T₀ A r t E) (h : IsCircleStep A G H r t R (· < ·)) :
    ∃ (c : ℝ × ℝ) (ρ : ℝ) (s : Knot.MovieStep X Y), s.kind = .birth ∧
      IsBirthStepIn F F' E s (planeEquiv c) ρ ∧ disc c ρ ⊆ G.rectangle ∧
      AgreeOff G H R (disc c ρ) (openDisc c ρ) ∧ ∃! y, proj (H.place y) ∈ openDisc c ρ := by
  have hrt : r < t := nonempty_Ioo.1 (let ⟨_, _, _, t₀, _, ht₀, _⟩ := h; ⟨t₀, ht₀⟩)
  obtain ⟨c, ρ, y, τ, q, h1, h2, h3, h4, h5, h6, h7⟩ := exists_circle h₀ hA hw hh hE h
  obtain ⟨s, hs, hs'⟩ := exists_tracksStatic .birth F F'
  simp only [add_lt_add_iff_left, mul_lt_mul_iff_right₀ (sub_pos.2 hrt)] at h6
  exact ⟨c, ρ, s, hs, ⟨y, τ, q, h1, h2, h3, h4, h5, h6, hs'⟩, h7⟩

/-- **The closed death of a circle is a death**, in the disc of the death, off which the frames
agree. -/
theorem exists_isDeathStep (h₀ : HasRays T₀) (hA : StaysInBox T₀.width T₀.height A)
    (hw : G.tangle.width = T₀.width) (hh : G.tangle.height = T₀.height)
    (hE : IsClosedPart T₀ A r t E) (h : IsCircleStep A G H r t R (· > ·)) :
    ∃ (c : ℝ × ℝ) (ρ : ℝ) (s : Knot.MovieStep X Y), s.kind = .death ∧
      IsDeathStepIn F F' E s (planeEquiv c) ρ ∧ disc c ρ ⊆ G.rectangle ∧
      AgreeOff G H R (disc c ρ) (openDisc c ρ) ∧ ∃! y, proj (H.place y) ∈ openDisc c ρ := by
  have hrt : r < t := nonempty_Ioo.1 (let ⟨_, _, _, t₀, _, ht₀, _⟩ := h; ⟨t₀, ht₀⟩)
  obtain ⟨c, ρ, y, τ, q, h1, h2, h3, h4, h5, h6, h7⟩ := exists_circle h₀ hA hw hh hE h
  obtain ⟨s, hs, hs'⟩ := exists_tracksStatic .death F F'
  simp only [gt_iff_lt, add_lt_add_iff_left, mul_lt_mul_iff_right₀ (sub_pos.2 hrt)] at h6
  exact ⟨c, ρ, s, hs, ⟨y, τ, q, h1, h2, h3, h4, h5, fun u hu => ⟨(h6 u hu).2, (h6 u hu).1⟩, hs'⟩,
    h7⟩

end FurtherTheorems.TangleCobordism
