/-
The 4-manifold of the 1-handles of two relative 2-handlebodies side by side.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Parts
import Canon.Lemmas.FurtherNotions.KirbySum.Sum

/-!
# The 1-handles of a boundary connected sum

The 4-manifold of the 1-handles of a boundary connected sum consists of those of its two parts, as
disjoint open subsets, and of the wall between them.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.isBodyEmbedding_putLeft`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.isBodyEmbedding_putRight`: the two parts.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.range_map_putLeft`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.range_map_putRight`: they are the two sides of the
  wall.
-/

open Set Metric

noncomputable section

namespace FurtherNotions.KirbySum

open RelativeHandlebody

variable {s t : ℕ} {h : ℝ}

/-- The squeezing function takes all positive values. -/
theorem exists_squeeze_eq {y : ℝ} (hy : 0 < y) : ∃ x, squeeze x = y := by
  rcases le_total (1 / 4) y with h | h
  · exact ⟨y, squeeze_of_ge h⟩
  have h1 : squeeze (min (1 / 8) (Real.log y)) ≤ y := by
    rw [squeeze_of_le (min_le_left _ _)]
    have := Real.exp_le_exp.2 (min_le_right (1 / 8) (Real.log y))
    rw [Real.exp_log hy] at this
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc ((min_le_left _ (Real.log y)).trans
    (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)) contDiff_squeeze.continuous.continuousOn
    ⟨h1, h.trans_eq (squeeze_of_ge le_rfl).symm⟩
  exact ⟨x, hx⟩

/-- Exactly the heights between `0` and `h` are compressed to heights between `0` and `1`. -/
theorem compress_mem_Ioo_iff (hh : 1 ≤ h) {z : ℝ} : compress h z ∈ Ioo 0 1 ↔ z ∈ Ioo 0 h := by
  refine ⟨fun hz => ?_, compress_mem_Ioo hh⟩
  have hm : StrictMono (compress h) := strictMono_of_deriv_pos (deriv_compress_pos hh)
  have h0 : compress h 0 = 0 := compress_of_le hh (by norm_num)
  have h1 : compress h h = 1 := by
    rw [compress_of_ge hh (by linarith), sub_sub_cancel]
  exact ⟨hm.lt_iff_lt.1 (h0.trans_lt hz.1), hm.lt_iff_lt.1 (hz.2.trans_eq h1.symm)⟩

/-- The function that tells the two sides of the wall apart. -/
def rightOfWall (s t : ℕ) (p : Space) : ℝ :=
  p 0 - wall s t (p 2)

/-- The first body is put to the left of the wall. -/
theorem rightOfWall_putLeft_neg (p : Space) : rightOfWall s t (putLeft s t h p) < 0 :=
  sub_neg.2 (putLeft_apply_zero_lt p)

/-- The second body is put to the right of the wall. -/
theorem rightOfWall_putRight_pos (p : Space) : 0 < rightOfWall s t (putRight s t h p) :=
  sub_pos.2 (lt_putRight_apply_zero p)

/-- A translation along the first axis changes the distance from the wall by its length. -/
theorem rightOfWall_add (p : Space) (r : ℝ) :
    rightOfWall s t (p + r • EuclideanSpace.single 0 1) = rightOfWall s t p + r := by
  simp [rightOfWall]
  ring

/-- Every point to the left of the wall is in the image of the first body's space. -/
theorem exists_putLeft_eq (hh : 1 ≤ h) {p : Space} (hp : rightOfWall s t p < 0) :
    ∃ q, putLeft s t h q = p := by
  obtain ⟨x, hx⟩ := exists_squeeze_eq (sub_pos.2 (sub_neg.1 hp))
  have h2 : compress h (stretch h (p 2)) = p 2 := (contDiff_compress hh).2.1 _
  refine ⟨!₂[wall s t (p 2) - x, p 1, stretch h (p 2)], ?_⟩
  ext i
  fin_cases i <;> simp [putLeft, warp, h2, hx]

/-- Every point to the right of the wall is in the image of the second body's space. -/
theorem exists_putRight_eq (hh : 1 ≤ h) {p : Space} (hp : 0 < rightOfWall s t p) :
    ∃ q, putRight s t h q = p := by
  obtain ⟨x, hx⟩ := exists_squeeze_eq hp
  have h2 : compress h (stretch h (p 2)) = p 2 := (contDiff_compress hh).2.1 _
  refine ⟨!₂[x, p 1, stretch h (p 2)], ?_⟩
  ext i
  fin_cases i <;> simp [putRight, warp, h2, hx, rightOfWall]

end FurtherNotions.KirbySum

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

open KirbySum

variable {s t s' t' : ℕ} (V : OneHandlebody s t) (V' : OneHandlebody s' t')

/-- The first 4-manifold is the part of the sum to the left of the wall. -/
theorem isBodyEmbedding_putLeft :
    V.region.IsBodyEmbedding (V.beside V').region (putLeft s t V.height) where
  contDiff := (isPositiveEmbedding_putLeft s t V.one_le_height).contDiff
  injective := (isPositiveEmbedding_putLeft s t V.one_le_height).injective
  det_pos := (isPositiveEmbedding_putLeft s t V.one_le_height).det_pos
  mem_carrier _ hp := compress_mem_Ioo V.one_le_height hp
  exists_foot φ hφ := by
    obtain (⟨i, hi, rfl⟩ | hφ) | ⟨i, hi, rfl⟩ := hφ
    · exact ⟨_, Or.inl (Or.inl ⟨i, by omega, rfl⟩), carriesFeet_putLeft_floor V.one_le_height hi⟩
    · exact ⟨_, Or.inl (Or.inr (Or.inl ⟨φ, hφ, rfl⟩)), fun _ _ _ => rfl⟩
    · exact ⟨_, Or.inr ⟨i, by omega, rfl⟩, carriesFeet_putLeft_ceiling V.one_le_height hi⟩
  exists_foot_of_eq ψ hψ b v hv p _ e := by
    refine (V.exists_carriesFeet_of_mem_beside V' hψ).resolve_right ?_
    rintro ⟨φ, -, h⟩
    exact putLeft_ne_putRight _ _ (e.symm.trans (h b hv))

/-- The second 4-manifold is the part of the sum to the right of the wall. -/
theorem isBodyEmbedding_putRight :
    V'.region.IsBodyEmbedding (V.beside V').region (putRight s t V'.height) where
  contDiff := (isPositiveEmbedding_putRight s t V'.one_le_height).contDiff
  injective := (isPositiveEmbedding_putRight s t V'.one_le_height).injective
  det_pos := (isPositiveEmbedding_putRight s t V'.one_le_height).det_pos
  mem_carrier _ hp := compress_mem_Ioo V'.one_le_height hp
  exists_foot φ hφ := by
    obtain (⟨i, hi, rfl⟩ | hφ) | ⟨i, hi, rfl⟩ := hφ
    · exact ⟨_, Or.inl (Or.inl ⟨s + i, by omega, rfl⟩),
        carriesFeet_putRight_floor V'.one_le_height i⟩
    · exact ⟨_, Or.inl (Or.inr (Or.inr ⟨φ, hφ, rfl⟩)), fun _ _ _ => rfl⟩
    · exact ⟨_, Or.inr ⟨t + i, by omega, rfl⟩, carriesFeet_putRight_ceiling V'.one_le_height i⟩
  exists_foot_of_eq ψ hψ b v hv p _ e := by
    refine (V.exists_carriesFeet_of_mem_beside V' hψ).resolve_left ?_
    rintro ⟨φ, -, h⟩
    exact putLeft_ne_putRight _ _ ((h b hv).symm.trans e)

/-- The feet are on the two sides of the wall. -/
theorem isCut_rightOfWall : (V.beside V').region.IsCut (rightOfWall s t) := fun x y h => by
  obtain rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩ := h
  · rfl
  have hv' := face_mem_closedBall hv.2.le
  have hw' := face_mem_closedBall (halfInvert_mem_halfShell hv).2.le
  rw [face_thicken, face_thicken]
  obtain ⟨ψ, -, h⟩ | ⟨ψ, -, h⟩ := V.exists_carriesFeet_of_mem_beside V' hφ
  · rw [h b hv', h (!b) hw', Function.comp_apply, Function.comp_apply,
      sign_neg (rightOfWall_putLeft_neg _), sign_neg (rightOfWall_putLeft_neg _)]
  · rw [h b hv', h (!b) hw', Function.comp_apply, Function.comp_apply,
      sign_pos (rightOfWall_putRight_pos _), sign_pos (rightOfWall_putRight_pos _)]

/-- The first 4-manifold fills the part of the sum to the left of the wall. -/
theorem range_map_putLeft : range (V.isBodyEmbedding_putLeft V').map =
    (V.beside V').region.part (rightOfWall s t) (-1) := by
  refine (V.isBodyEmbedding_putLeft V').range_map (Set.ext fun p => ⟨?_, fun h => ?_⟩)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(V.isBodyEmbedding_putLeft V').mem_carrier p hp, sign_neg (rightOfWall_putLeft_neg _)⟩
  · obtain ⟨q, rfl⟩ := exists_putLeft_eq V.one_le_height (sign_eq_neg_one_iff.1 h.2)
    exact ⟨q, (compress_mem_Ioo_iff V.one_le_height).1 h.1, rfl⟩

/-- The second 4-manifold fills the part of the sum to the right of the wall. -/
theorem range_map_putRight : range (V.isBodyEmbedding_putRight V').map =
    (V.beside V').region.part (rightOfWall s t) 1 := by
  refine (V.isBodyEmbedding_putRight V').range_map (Set.ext fun p => ⟨?_, fun h => ?_⟩)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(V.isBodyEmbedding_putRight V').mem_carrier p hp, sign_pos (rightOfWall_putRight_pos _)⟩
  · obtain ⟨q, rfl⟩ := exists_putRight_eq V'.one_le_height (sign_eq_one_iff.1 h.2)
    exact ⟨q, (compress_mem_Ioo_iff V'.one_le_height).1 h.1, rfl⟩

/-- The two 4-manifolds are disjoint in the sum. -/
theorem disjoint_range_bodyMap_beside : Disjoint (range (V.isBodyEmbedding_putLeft V').map)
    (range (V.isBodyEmbedding_putRight V').map) := by
  rw [range_map_putLeft, range_map_putRight]
  exact (V.isCut_rightOfWall V').disjoint_part (by decide)

/-- Apart from its two parts the sum consists of the wall. -/
theorem compl_range_union_range_beside : (range (V.isBodyEmbedding_putLeft V').map ∪
    range (V.isBodyEmbedding_putRight V').map)ᶜ =
      (V.beside V').region.part (rightOfWall s t) 0 := by
  rw [range_map_putLeft, range_map_putRight]
  exact (V.isCut_rightOfWall V').compl_part_union_part

/-- No foot meets the wall. -/
theorem rightOfWall_foot_ne_zero {φ : AttachingMap} (hφ : φ ∈ (V.beside V').region.feet) (b : Bool)
    {v : Space} (hv : v ∈ closedBall (0 : Space) 2) : rightOfWall s t (φ b v) ≠ 0 := by
  obtain ⟨ψ, -, h⟩ | ⟨ψ, -, h⟩ := V.exists_carriesFeet_of_mem_beside V' hφ <;> rw [h b hv]
  · exact (rightOfWall_putLeft_neg _).ne
  · exact (rightOfWall_putRight_pos _).ne'

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
