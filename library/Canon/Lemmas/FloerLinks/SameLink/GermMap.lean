/-
Maps of a diagram that are radial near its crossings.
-/
import Canon.Lemmas.FloerLinks.SameLink.Coordinates
import Canon.Lemmas.FloerLinks.SameLink.Cut

/-!
# Germs at crossings

Near every crossing a piecewise linear map of the plane carries the over segment along one vector
and the two halves of the under segment along two vectors on the two sides of it, everything else
staying at a distance.  The mean of the two vectors gives a straight under segment that replaces
the bent one.

## Main definitions

* `FloerLinks.SameLink.crossPt`: the point of a crossing.
* `FloerLinks.SameLink.IsGermMap`: such a map.
* `FloerLinks.SameLink.IsRadii`: radii that keep what is replaced near the crossings.
* `FloerLinks.SameLink.IsTrackCuts`: cuts at these radii.

## Main results

* `FloerLinks.SameLink.IsGermMap.near_cases`: what comes near a crossing.
* `FloerLinks.SameLink.IsGermMap.side_pos`: the halves leave to the two sides.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram}

/-- The point of a crossing. -/
def crossPt (D : DrawnDiagram) (c : Fin D.numCrossings) : ℝ × ℝ :=
  point D (D.overEdge c) (overParam D c)

/-- Up to the radius `r` the map `F` carries the over segment of the crossing `c` along `v c`,
the under segment after the crossing along `p c` and before it along `m c`; the two halves of the
under segment leave to different sides, and all else stays `R` away from the crossing. -/
structure IsGermMap (D : DrawnDiagram) (F : ℝ × ℝ → ℝ × ℝ) (r R : ℝ)
    (v p m : Fin D.numCrossings → ℝ × ℝ) : Prop where
  /-- The map is one to one on the diagram. -/
  injective : InjOn F (diagramSupport D)
  /-- The radius is positive. -/
  r_pos : 0 < r
  /-- The distance is positive. -/
  R_pos : 0 < R
  /-- All else stays away. -/
  far : ∀ c e, ∀ a ∈ Icc (0 : ℝ) 1, ¬((e = D.overEdge c ∧ |a - overParam D c| < r) ∨
    (e = D.underEdge c ∧ |a - underParam D c| < r)) → R ≤ ‖F (point D e a) - F (crossPt D c)‖
  /-- The over segment. -/
  over_eq : ∀ c a, |a - overParam D c| ≤ r →
    F (point D (D.overEdge c) a) = F (crossPt D c) + (a - overParam D c) • v c
  /-- The under segment after the crossing. -/
  under_pos : ∀ c a, underParam D c ≤ a → a ≤ underParam D c + r →
    F (point D (D.underEdge c) a) = F (crossPt D c) + (a - underParam D c) • p c
  /-- The under segment before the crossing. -/
  under_neg : ∀ c a, underParam D c - r ≤ a → a ≤ underParam D c →
    F (point D (D.underEdge c) a) = F (crossPt D c) + (a - underParam D c) • m c
  /-- The halves leave to the two sides. -/
  sides : ∀ c, 0 < det2 (v c) (p c) * det2 (v c) (m c)

/-- The radius `ρ` of the repair and that, `η`, of the new under segment. -/
structure IsRadii (D : DrawnDiagram) (r R ρ η : ℝ) (v p m : Fin D.numCrossings → ℝ × ℝ) :
    Prop where
  /-- The inner radius is positive. -/
  η_pos : 0 < η
  /-- It is below the outer one. -/
  η_lt : η < ρ
  /-- The outer radius is within the germs. -/
  ρ_le : ρ ≤ r
  /-- The repair stays near the crossing. -/
  small : ∀ c, ρ * (‖v c‖ + ‖p c‖ + ‖m c‖) < R / 2
  /-- The new segment lies between the outer ends. -/
  low : ∀ c, η * |det2 (v c) (p c + m c)| < 2 * ρ * |det2 (v c) (p c)| ∧
    η * |det2 (v c) (p c + m c)| < 2 * ρ * |det2 (v c) (m c)|

/-- Cuts with marks at the distances `ρ` and, on under segments, `η` from the crossings and no
other cut nearer. -/
structure IsTrackCuts (D : DrawnDiagram) (S : Fin D.numEdges → Finset ℝ) (ρ η : ℝ) : Prop extends
    IsCuts D S where
  /-- The marks on over segments. -/
  over_marks : ∀ c, overParam D c - ρ ∈ S (D.overEdge c) ∧ overParam D c + ρ ∈ S (D.overEdge c)
  /-- No cut between them. -/
  over_between : ∀ c, ∀ y ∈ S (D.overEdge c), y ≤ overParam D c - ρ ∨ overParam D c + ρ ≤ y
  /-- The outer marks on under segments. -/
  under_marks : ∀ c, underParam D c - ρ ∈ S (D.underEdge c) ∧
    underParam D c + ρ ∈ S (D.underEdge c)
  /-- The inner marks on under segments. -/
  under_inner : ∀ c, underParam D c - η ∈ S (D.underEdge c) ∧
    underParam D c + η ∈ S (D.underEdge c)
  /-- No other cut between them. -/
  under_between : ∀ c, ∀ y ∈ S (D.underEdge c), y ≤ underParam D c - ρ ∨
    y = underParam D c - η ∨ y = underParam D c + η ∨ underParam D c + ρ ≤ y

/-- The mean direction of the two halves of the under segment. -/
def mid {ι : Type*} (p m : ι → ℝ × ℝ) (c : ι) : ℝ × ℝ :=
  (1 / 2 : ℝ) • (p c + m c)

/-- The determinant with the mean direction. -/
theorem det2_mid {ι : Type*} (v : ℝ × ℝ) (p m : ι → ℝ × ℝ) (c : ι) :
    det2 v (mid p m c) = (det2 v (p c) + det2 v (m c)) / 2 := by
  simp [mid, det2]
  ring

/-- Every point of the diagram is one of a segment. -/
theorem point_mem_diagramSupport {e : Fin D.numEdges} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    point D e a ∈ diagramSupport D :=
  mem_iUnion.2 ⟨e, mem_segment_iff.2 ⟨a, ha, rfl⟩⟩

namespace IsGermMap

variable {F : ℝ × ℝ → ℝ × ℝ} {r R : ℝ} {v p m : Fin D.numCrossings → ℝ × ℝ}
  (h : IsGermMap D F r R v p m)
include h

/-- The mean direction is independent of the over one. -/
theorem det_mid_ne (c : Fin D.numCrossings) : det2 (v c) (mid p m c) ≠ 0 := by
  rw [det2_mid]
  intro h'
  have h'' := h.sides c
  rw [show det2 (v c) (p c) = -det2 (v c) (m c) by linarith] at h''
  nlinarith [sq_nonneg (det2 (v c) (m c))]

/-- In the coordinates of the mean direction both halves go forwards. -/
theorem side_pos (c : Fin D.numCrossings) :
    0 < det2 (v c) (p c) / det2 (v c) (mid p m c) ∧
      0 < det2 (v c) (m c) / det2 (v c) (mid p m c) := by
  rw [det2_mid]
  rcases mul_pos_iff.1 (h.sides c) with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨div_pos a (by linarith), div_pos b (by linarith)⟩
  · exact ⟨div_pos_of_neg_of_neg a (by linarith), div_pos_of_neg_of_neg b (by linarith)⟩

/-- Of two crossings one is at least `R` away from the other. -/
theorem dist_cross {c c' : Fin D.numCrossings} (hne : c ≠ c') :
    R ≤ ‖F (crossPt D c') - F (crossPt D c)‖ := by
  refine h.far c _ _ (Ioo_subset_Icc_self (overParam_mem c')) ?_
  rintro (⟨e, -⟩ | ⟨e, -⟩)
  · exact hne (Sum.inl_injective (D.crossing_injective (a₁ := .inl c') (a₂ := .inl c) e)).symm
  · exact Sum.inl_ne_inr (D.crossing_injective (a₁ := .inl c') (a₂ := .inr c) e)

/-- A point of the diagram near a crossing lies on one of its germs. -/
theorem near_cases {c : Fin D.numCrossings} {e : Fin D.numEdges} {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hn : ‖F (point D e a) - F (crossPt D c)‖ < R) :
    (e = D.overEdge c ∧ F (point D e a) =
      F (crossPt D c) + (a - overParam D c) • v c + (0 : ℝ) • mid p m c) ∨
    ∃ x : ℝ, e = D.underEdge c ∧ F (point D e a) = F (crossPt D c) + x • v c +
      ((a - underParam D c) * (if underParam D c ≤ a then det2 (v c) (p c) else det2 (v c) (m c)) /
        det2 (v c) (mid p m c)) • mid p m c := by
  by_contra hno
  refine absurd hn (not_lt.2 (h.far c e a ha ?_))
  rintro (⟨rfl, hr⟩ | ⟨rfl, hr⟩)
  · exact hno (Or.inl ⟨rfl, by rw [zero_smul, add_zero, h.over_eq c a hr.le]⟩)
  · rw [abs_lt] at hr
    refine hno (Or.inr ?_)
    split_ifs with hs
    · refine ⟨(a - underParam D c) * (det2 (p c) (mid p m c) / det2 (v c) (mid p m c)), rfl, ?_⟩
      rw [h.under_pos c a hs (by linarith), add_assoc]
      conv_lhs => rw [eq_smul_add_smul (h.det_mid_ne c) (p c), smul_add, smul_smul, smul_smul]
      rw [mul_div_assoc]
    · refine ⟨(a - underParam D c) * (det2 (m c) (mid p m c) / det2 (v c) (mid p m c)), rfl, ?_⟩
      rw [h.under_neg c a (by linarith) (not_le.1 hs).le, add_assoc]
      conv_lhs => rw [eq_smul_add_smul (h.det_mid_ne c) (m c), smul_add, smul_smul, smul_smul]
      rw [mul_div_assoc]

end IsGermMap

end FloerLinks.SameLink
