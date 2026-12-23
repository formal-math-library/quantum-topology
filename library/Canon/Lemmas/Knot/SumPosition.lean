/-
Symmetries and first consequences of the sum position of three curves.
-/
import Canon.Knot.ConnectedSum
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.Rotation

/-!
# Capped curves and curves in sum position

Elementary facts about `Knot.IsRightCapped`, `Knot.IsLeftCapped` and `Knot.IsSumPosition`: a
capped curve lies on its side of the plane `x = 0` exactly where the parameter says so, the sum
is determined by the two summands, and the position is preserved by three rigid motions,
combined with changes of the parameter:

* the half turn about the `z`-axis together with a shift of the parameter by `π`, which exchanges
  right caps and left caps, hence the two summands;
* the reflection in the plane `z = 0`;
* the half turn about the `x`-axis together with the reversal of the parameter.
-/

namespace Knot

/-- The half turn about the `z`-axis moves the point of the unit circle with parameter `t + π` to
the point with parameter `t`. -/
theorem rotZ_pi_circle (t : ℝ) :
    rotZ Real.pi !₂[Real.cos (t + Real.pi), Real.sin (t + Real.pi), 0] =
      !₂[Real.cos t, Real.sin t, 0] := by
  rw [rotZ_pi]
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- The rotation by the angle `π` about the `x`-axis is the half turn
`(x, y, z) ↦ (x, -y, -z)`. -/
theorem rotX_pi (p : EuclideanSpace ℝ (Fin 3)) : rotX Real.pi p = !₂[p 0, -p 1, -p 2] := by
  rw [rotX_apply]
  ext i; fin_cases i <;> simp

/-- The half turn about the `x`-axis moves the point of the unit circle with parameter `-t` to
the point with parameter `t`. -/
theorem rotX_pi_circle (t : ℝ) :
    rotX Real.pi !₂[Real.cos (-t), Real.sin (-t), 0] = !₂[Real.cos t, Real.sin t, 0] := by
  rw [rotX_pi]
  ext i; fin_cases i <;> simp

/-- The reflection in the plane `z = 0` fixes the points of the unit circle of that plane. -/
theorem mirrorMap_circle (t : ℝ) :
    mirrorMap !₂[Real.cos t, Real.sin t, 0] = !₂[Real.cos t, Real.sin t, 0] := by
  rw [mirrorMap_apply]
  ext i; fin_cases i <;> simp

/-- The first coordinate changes sign under the half turn about the `z`-axis. -/
theorem rotZ_pi_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : rotZ Real.pi p 0 = -p 0 := by
  rw [rotZ_pi]
  simp

/-! ### Capped curves -/

/-- The unit circle of the plane `z = 0` is right-capped. -/
theorem isRightCapped_circle :
    IsRightCapped fun t => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)) :=
  ⟨-1, by norm_num, fun _ _ => rfl, fun _ ht => ht⟩

/-- The unit circle of the plane `z = 0` is left-capped. -/
theorem isLeftCapped_circle :
    IsLeftCapped fun t => (!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)) :=
  ⟨1, by norm_num, fun _ _ => rfl, fun _ ht => ht⟩

/-- A right-capped curve runs along the right half of the unit circle. -/
theorem IsRightCapped.eq_circle {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRightCapped k) {t : ℝ}
    (ht : 0 ≤ Real.cos t) : k t = !₂[Real.cos t, Real.sin t, 0] := by
  obtain ⟨c, hc, hcap, -⟩ := h
  exact hcap t (by linarith)

/-- A left-capped curve runs along the left half of the unit circle. -/
theorem IsLeftCapped.eq_circle {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsLeftCapped k) {t : ℝ}
    (ht : Real.cos t ≤ 0) : k t = !₂[Real.cos t, Real.sin t, 0] := by
  obtain ⟨c, hc, hcap, -⟩ := h
  exact hcap t (by linarith)

/-- A right-capped curve lies in the open half-space `x < 0` at the parameters where the unit
circle does. -/
theorem IsRightCapped.apply_zero_neg {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRightCapped k)
    {t : ℝ} (ht : Real.cos t < 0) : (k t) 0 < 0 := by
  obtain ⟨c, hc, -, hrest⟩ := h
  exact hrest t ht

/-- A left-capped curve lies in the open half-space `x > 0` at the parameters where the unit
circle does. -/
theorem IsLeftCapped.apply_zero_pos {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsLeftCapped k)
    {t : ℝ} (ht : 0 < Real.cos t) : 0 < (k t) 0 := by
  obtain ⟨c, hc, -, hrest⟩ := h
  exact hrest t ht

/-- A right-capped curve lies on the left of the plane `x = 0` exactly at the parameters where
the unit circle does. -/
theorem IsRightCapped.apply_zero_nonpos_iff {k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsRightCapped k) (t : ℝ) : (k t) 0 ≤ 0 ↔ Real.cos t ≤ 0 := by
  constructor
  · intro hk
    by_contra hc
    rw [h.eq_circle (le_of_lt (not_le.mp hc))] at hk
    exact hc (by simpa using hk)
  · intro hc
    rcases lt_or_eq_of_le hc with hlt | heq
    · exact (h.apply_zero_neg hlt).le
    · rw [h.eq_circle heq.ge]
      simpa using hc

/-- A left-capped curve lies on the right of the plane `x = 0` exactly at the parameters where
the unit circle does. -/
theorem IsLeftCapped.apply_zero_nonneg_iff {k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsLeftCapped k) (t : ℝ) : 0 ≤ (k t) 0 ↔ 0 ≤ Real.cos t := by
  constructor
  · intro hk
    by_contra hc
    rw [h.eq_circle (le_of_lt (not_le.mp hc))] at hk
    exact hc (by simpa using hk)
  · intro hc
    rcases lt_or_eq_of_le hc with hlt | heq
    · exact (h.apply_zero_pos hlt).le
    · rw [h.eq_circle heq.ge]
      simpa using hc

/-- The half turn about the `z`-axis, together with the shift of the parameter by `π`, carries a
right-capped curve to a left-capped curve. -/
theorem IsRightCapped.swap {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRightCapped k) :
    IsLeftCapped fun t => rotZ Real.pi (k (t + Real.pi)) := by
  obtain ⟨c, hc, hcap, hrest⟩ := h
  refine ⟨-c, by linarith, fun t ht => ?_, fun t ht => ?_⟩
  · show rotZ Real.pi (k (t + Real.pi)) = _
    rw [hcap (t + Real.pi) (by rw [Real.cos_add_pi]; linarith), rotZ_pi_circle]
  · have := hrest (t + Real.pi) (by rw [Real.cos_add_pi]; linarith)
    show 0 < rotZ Real.pi (k (t + Real.pi)) 0
    rw [rotZ_pi_apply_zero]
    linarith

/-- The half turn about the `z`-axis, together with the shift of the parameter by `π`, carries a
left-capped curve to a right-capped curve. -/
theorem IsLeftCapped.swap {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsLeftCapped k) :
    IsRightCapped fun t => rotZ Real.pi (k (t + Real.pi)) := by
  obtain ⟨c, hc, hcap, hrest⟩ := h
  refine ⟨-c, by linarith, fun t ht => ?_, fun t ht => ?_⟩
  · show rotZ Real.pi (k (t + Real.pi)) = _
    rw [hcap (t + Real.pi) (by rw [Real.cos_add_pi]; linarith), rotZ_pi_circle]
  · have := hrest (t + Real.pi) (by rw [Real.cos_add_pi]; linarith)
    show rotZ Real.pi (k (t + Real.pi)) 0 < 0
    rw [rotZ_pi_apply_zero]
    linarith

/-- The reflection in the plane `z = 0` carries a right-capped curve to a right-capped curve. -/
theorem IsRightCapped.mirror {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRightCapped k) :
    IsRightCapped fun t => mirrorMap (k t) := by
  obtain ⟨c, hc, hcap, hrest⟩ := h
  refine ⟨c, hc, fun t ht => ?_, fun t ht => hrest t ht⟩
  show mirrorMap (k t) = _
  rw [hcap t ht, mirrorMap_circle]

/-- The reflection in the plane `z = 0` carries a left-capped curve to a left-capped curve. -/
theorem IsLeftCapped.mirror {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsLeftCapped k) :
    IsLeftCapped fun t => mirrorMap (k t) := by
  obtain ⟨c, hc, hcap, hrest⟩ := h
  refine ⟨c, hc, fun t ht => ?_, fun t ht => hrest t ht⟩
  show mirrorMap (k t) = _
  rw [hcap t ht, mirrorMap_circle]

/-- The half turn about the `x`-axis, together with the reversal of the parameter, carries a
right-capped curve to a right-capped curve. -/
theorem IsRightCapped.reverse {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRightCapped k) :
    IsRightCapped fun t => rotX Real.pi (k (-t)) := by
  obtain ⟨c, hc, hcap, hrest⟩ := h
  refine ⟨c, hc, fun t ht => ?_, fun t ht => hrest (-t) (by rw [Real.cos_neg]; exact ht)⟩
  show rotX Real.pi (k (-t)) = _
  rw [hcap (-t) (by rw [Real.cos_neg]; exact ht), rotX_pi_circle]

/-- The half turn about the `x`-axis, together with the reversal of the parameter, carries a
left-capped curve to a left-capped curve. -/
theorem IsLeftCapped.reverse {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsLeftCapped k) :
    IsLeftCapped fun t => rotX Real.pi (k (-t)) := by
  obtain ⟨c, hc, hcap, hrest⟩ := h
  refine ⟨c, hc, fun t ht => ?_, fun t ht => hrest (-t) (by rw [Real.cos_neg]; exact ht)⟩
  show rotX Real.pi (k (-t)) = _
  rw [hcap (-t) (by rw [Real.cos_neg]; exact ht), rotX_pi_circle]

/-! ### Sum position -/

/-- In a sum position the sum lies on the left of the plane `x = 0` exactly at the parameters
where the unit circle does. -/
theorem IsSumPosition.apply_zero_nonpos_iff {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) (t : ℝ) : (k t) 0 ≤ 0 ↔ Real.cos t ≤ 0 := by
  obtain ⟨h₁, h₂, h6, h5⟩ := h
  constructor
  · intro hk
    by_contra hc
    have hc' : 0 < Real.cos t := not_le.mp hc
    rw [h6 t hc'.le] at hk
    have := h₂.apply_zero_pos hc'
    linarith
  · intro hc
    rw [h5 t hc]
    exact (h₁.apply_zero_nonpos_iff t).2 hc

/-- In a sum position the sum lies on the right of the plane `x = 0` exactly at the parameters
where the unit circle does. -/
theorem IsSumPosition.apply_zero_nonneg_iff {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) (t : ℝ) : 0 ≤ (k t) 0 ↔ 0 ≤ Real.cos t := by
  obtain ⟨h₁, h₂, h6, h5⟩ := h
  constructor
  · intro hk
    by_contra hc
    have hc' : Real.cos t < 0 := not_le.mp hc
    rw [h5 t hc'.le] at hk
    have := h₁.apply_zero_neg hc'
    linarith
  · intro hc
    rw [h6 t hc]
    exact (h₂.apply_zero_nonneg_iff t).2 hc

/-- In a sum position the sum meets the plane `x = 0` exactly at the parameters where the unit
circle does. -/
theorem IsSumPosition.apply_zero_eq_zero_iff {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) (t : ℝ) : (k t) 0 = 0 ↔ Real.cos t = 0 := by
  rw [le_antisymm_iff, h.apply_zero_nonpos_iff, h.apply_zero_nonneg_iff, ← le_antisymm_iff]

/-- In a sum position the image of the sum is made of the part of the first summand on the left
of the plane `x = 0` and the part of the second summand on its right. -/
theorem IsSumPosition.range_eq {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) :
    Set.range k = Set.range k₁ ∩ {p | p 0 ≤ 0} ∪ Set.range k₂ ∩ {p | 0 ≤ p 0} := by
  have hk := h
  obtain ⟨h₁, h₂, h6, h5⟩ := h
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    rcases le_total (Real.cos t) 0 with hc | hc
    · exact Or.inl ⟨⟨t, (h5 t hc).symm⟩, (hk.apply_zero_nonpos_iff t).2 hc⟩
    · exact Or.inr ⟨⟨t, (h6 t hc).symm⟩, (hk.apply_zero_nonneg_iff t).2 hc⟩
  · rintro (⟨⟨t, rfl⟩, hp⟩ | ⟨⟨t, rfl⟩, hp⟩)
    · exact ⟨t, h5 t ((h₁.apply_zero_nonpos_iff t).1 hp)⟩
    · exact ⟨t, h6 t ((h₂.apply_zero_nonneg_iff t).1 hp)⟩

/-- In a sum position the sum passes through the plane `x = 0` on the unit circle. -/
theorem IsSumPosition.eq_circle {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) {t : ℝ} (ht : Real.cos t = 0) :
    k t = !₂[Real.cos t, Real.sin t, 0] := by
  obtain ⟨h₁, -, -, h5⟩ := h
  rw [h5 t ht.le, h₁.eq_circle ht.ge]

/-- In a sum position the sum is determined by the two summands. -/
theorem IsSumPosition.unique {k₁ k₂ k k' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) (h' : IsSumPosition k₁ k₂ k') : k = k' := by
  obtain ⟨-, -, h6, h5⟩ := h
  obtain ⟨-, -, h6', h5'⟩ := h'
  funext t
  rcases le_total (Real.cos t) 0 with hc | hc
  · rw [h5 t hc, h5' t hc]
  · rw [h6 t hc, h6' t hc]

/-- A right-capped curve is in sum position with the unit circle as second summand and itself as
sum. -/
theorem IsRightCapped.isSumPosition {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsRightCapped k) :
    IsSumPosition k (fun t => !₂[Real.cos t, Real.sin t, 0]) k :=
  ⟨h, isLeftCapped_circle, fun _ ht => h.eq_circle ht, fun _ _ => rfl⟩

/-- A left-capped curve is in sum position with the unit circle as first summand and itself as
sum. -/
theorem IsLeftCapped.isSumPosition {k : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsLeftCapped k) :
    IsSumPosition (fun t => !₂[Real.cos t, Real.sin t, 0]) k k :=
  ⟨isRightCapped_circle, h, fun _ _ => rfl, fun _ ht => h.eq_circle ht⟩

/-- The half turn about the `z`-axis, together with the shift of the parameter by `π`, carries a
sum position to a sum position with the two summands exchanged. -/
theorem IsSumPosition.swap {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) :
    IsSumPosition (fun t => rotZ Real.pi (k₂ (t + Real.pi)))
      (fun t => rotZ Real.pi (k₁ (t + Real.pi))) (fun t => rotZ Real.pi (k (t + Real.pi))) := by
  obtain ⟨h₁, h₂, h6, h5⟩ := h
  refine ⟨h₂.swap, h₁.swap, fun t ht => ?_, fun t ht => ?_⟩
  · show rotZ Real.pi (k (t + Real.pi)) = rotZ Real.pi (k₁ (t + Real.pi))
    rw [h5 (t + Real.pi) (by rw [Real.cos_add_pi]; linarith)]
  · show rotZ Real.pi (k (t + Real.pi)) = rotZ Real.pi (k₂ (t + Real.pi))
    rw [h6 (t + Real.pi) (by rw [Real.cos_add_pi]; linarith)]

/-- The reflection in the plane `z = 0` carries a sum position to a sum position. -/
theorem IsSumPosition.mirror {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) :
    IsSumPosition (fun t => mirrorMap (k₁ t)) (fun t => mirrorMap (k₂ t))
      (fun t => mirrorMap (k t)) := by
  obtain ⟨h₁, h₂, h6, h5⟩ := h
  refine ⟨h₁.mirror, h₂.mirror, fun t ht => ?_, fun t ht => ?_⟩
  · show mirrorMap (k t) = mirrorMap (k₂ t)
    rw [h6 t ht]
  · show mirrorMap (k t) = mirrorMap (k₁ t)
    rw [h5 t ht]

/-- The half turn about the `x`-axis, together with the reversal of the parameter, carries a sum
position to a sum position. -/
theorem IsSumPosition.reverse {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) :
    IsSumPosition (fun t => rotX Real.pi (k₁ (-t))) (fun t => rotX Real.pi (k₂ (-t)))
      (fun t => rotX Real.pi (k (-t))) := by
  obtain ⟨h₁, h₂, h6, h5⟩ := h
  refine ⟨h₁.reverse, h₂.reverse, fun t ht => ?_, fun t ht => ?_⟩
  · show rotX Real.pi (k (-t)) = rotX Real.pi (k₂ (-t))
    rw [h6 (-t) (by rw [Real.cos_neg]; exact ht)]
  · show rotX Real.pi (k (-t)) = rotX Real.pi (k₁ (-t))
    rw [h5 (-t) (by rw [Real.cos_neg]; exact ht)]

end Knot
