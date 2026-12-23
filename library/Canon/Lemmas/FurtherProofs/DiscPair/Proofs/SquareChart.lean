/-
The square face of the two bands in the coordinates of either band.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.PathInSquare
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.FramePosition

/-!
# The square face in the coordinates of a band

For each of the two bands the square face is seen as `[-1, 1]²` in such a way that the band joins
the sides `p = -1` and `p = 1`.

## Main definitions and results

* `FurtherProofs.DiscPair.squareChart`: the coordinates.
* `FurtherProofs.DiscPair.exists_strip_in_square`: what joins the two strands lies in the square.
-/

noncomputable section

open Set Function Topology Diagram Knot Knot.HaydenSundberg

namespace FurtherProofs.DiscPair

/-- The coordinates of the square face in which the band `i` runs from `-1` to `1`. -/
def squareMap (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then !₂[(18 - x 0) / 6, (x 1 - 22) / 6] else !₂[(x 1 - 22) / 6, (x 0 - 18) / 6]

/-- The inverse coordinates. -/
def squareInv (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then !₂[18 - 6 * y 0, 22 + 6 * y 1] else !₂[18 + 6 * y 1, 22 + 6 * y 0]

/-- The coordinates of the square face for the band `i`, as a homeomorphism of the plane. -/
def squareChart (i : Fin 2) : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := squareMap i
  invFun := squareInv i
  left_inv x := by
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> ext k <;> fin_cases k <;>
      simp [squareMap, squareInv] <;> ring
  right_inv x := by
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> ext k <;> fin_cases k <;>
      simp [squareMap, squareInv]
  continuous_toFun := by
    have h0 : ∀ k : Fin 2, Continuous fun x : EuclideanSpace ℝ (Fin 2) => x k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun k => ?_)
      fin_cases k
      exacts [(continuous_const.sub (h0 0)).div_const 6, ((h0 1).sub continuous_const).div_const 6]
    · refine (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun k => ?_)
      fin_cases k
      exacts [((h0 1).sub continuous_const).div_const 6, ((h0 0).sub continuous_const).div_const 6]
  continuous_invFun := by
    have h0 : ∀ k : Fin 2, Continuous fun x : EuclideanSpace ℝ (Fin 2) => x k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun k => ?_)
      fin_cases k
      exacts [continuous_const.sub (continuous_const.mul (h0 0)),
        continuous_const.add (continuous_const.mul (h0 1))]
    · refine (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun k => ?_)
      fin_cases k
      exacts [continuous_const.add (continuous_const.mul (h0 1)),
        continuous_const.add (continuous_const.mul (h0 0))]

theorem squareChart_zero (x : EuclideanSpace ℝ (Fin 2)) :
    squareChart 0 x = !₂[(18 - x 0) / 6, (x 1 - 22) / 6] :=
  rfl

theorem squareChart_one (x : EuclideanSpace ℝ (Fin 2)) :
    squareChart 1 x = !₂[(x 1 - 22) / 6, (x 0 - 18) / 6] :=
  rfl

/-- The open square in the coordinates of a band. -/
theorem mem_openSquare_iff (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ openSquare ↔ |squareChart i x 0| < 1 ∧ |squareChart i x 1| < 1 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [squareChart_zero, openSquare, mem_Ioo, mem_ofPred_eq, abs_lt]
    simp
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · simp only [squareChart_one, openSquare, mem_Ioo, mem_ofPred_eq, abs_lt]
    simp
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The height of the knot over the two sides that the band `i` joins. -/
def bandHeight : Fin 2 → ℝ := ![1, 0]

/-- The points of the two sides between the corners, in the coordinates of the plane. -/
theorem side_cases (i : Fin 2) {x : EuclideanSpace ℝ (Fin 2)} (h0 : |squareChart i x 0| = 1)
    (h1 : |squareChart i x 1| < 1) :
    (i = 0 ∧ (x 0 = 12 ∨ x 0 = 24) ∧ x 1 ∈ Ioo 16 28) ∨
      (i = 1 ∧ (x 1 = 16 ∨ x 1 = 28) ∧ x 0 ∈ Ioo 12 24) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨fun h0 h1 => .inl ⟨rfl, ?_, ?_⟩, fun h0 h1 => .inr ⟨rfl, ?_, ?_⟩⟩
  · rw [squareChart_zero, abs_eq zero_le_one] at h0
    simp at h0
    rcases h0 with h | h
    exacts [.inl (by linarith), .inr (by linarith)]
  · rw [squareChart_zero, abs_lt] at h1
    simp at h1
    constructor <;> linarith [h1.1, h1.2]
  · rw [squareChart_one, abs_eq zero_le_one] at h0
    simp at h0
    rcases h0 with h | h
    exacts [.inr (by linarith), .inl (by linarith)]
  · rw [squareChart_one, abs_lt] at h1
    simp at h1
    constructor <;> linarith [h1.1, h1.2]

section Sides

variable {F : Frame knotCode} (hF : HasSquareFace F)
include hF

/-- The strand at which the band begins is the side `p = -1`. -/
theorem HasSquareFace.mem_first (i : Fin 2) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ F.strand (bandDarts i 0) \ F.diagram.crossings) :
    squareChart i x 0 = -1 ∧ |squareChart i x 1| < 1 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : x 0 = 24 ∧ x 1 ∈ Icc 16 28 := by
      have := h.1
      rwa [hF.right] at this
    have h2 : x 1 ≠ 16 := fun h' => h.2 (hF.corner x (.inr h1.1) (.inl h'))
    have h3 : x 1 ≠ 28 := fun h' => h.2 (hF.corner x (.inr h1.1) (.inr h'))
    have h4 := lt_of_le_of_ne h1.2.1 h2.symm
    have h5 := lt_of_le_of_ne h1.2.2 h3
    rw [squareChart_zero]
    refine ⟨?_, abs_lt.2 ?_⟩
    · simp [h1.1]
      norm_num
    · constructor <;> simp <;> linarith
  · have h1 : x 1 = 16 ∧ x 0 ∈ Icc 12 24 := by
      have := h.1
      rwa [hF.bottom] at this
    have h2 : x 0 ≠ 12 := fun h' => h.2 (hF.corner x (.inl h') (.inl h1.1))
    have h3 : x 0 ≠ 24 := fun h' => h.2 (hF.corner x (.inr h') (.inl h1.1))
    have h4 := lt_of_le_of_ne h1.2.1 h2.symm
    have h5 := lt_of_le_of_ne h1.2.2 h3
    rw [squareChart_one]
    refine ⟨?_, abs_lt.2 ?_⟩
    · simp [h1.1]
      norm_num
    · constructor <;> simp <;> linarith

/-- The strand at which the band ends is the side `p = 1`. -/
theorem HasSquareFace.mem_second (i : Fin 2) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ F.strand (bandDarts i 2) \ F.diagram.crossings) :
    squareChart i x 0 = 1 ∧ |squareChart i x 1| < 1 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : x 0 = 12 ∧ x 1 ∈ Icc 16 28 := by
      have := h.1
      rwa [hF.left] at this
    have h2 : x 1 ≠ 16 := fun h' => h.2 (hF.corner x (.inl h1.1) (.inl h'))
    have h3 : x 1 ≠ 28 := fun h' => h.2 (hF.corner x (.inl h1.1) (.inr h'))
    have h4 := lt_of_le_of_ne h1.2.1 h2.symm
    have h5 := lt_of_le_of_ne h1.2.2 h3
    rw [squareChart_zero]
    refine ⟨?_, abs_lt.2 ?_⟩
    · simp [h1.1]
      norm_num
    · constructor <;> simp <;> linarith
  · have h1 : x 1 = 28 ∧ x 0 ∈ Icc 12 24 := by
      have := h.1
      rwa [hF.top] at this
    have h2 : x 0 ≠ 12 := fun h' => h.2 (hF.corner x (.inl h') (.inr h1.1))
    have h3 : x 0 ≠ 24 := fun h' => h.2 (hF.corner x (.inr h') (.inr h1.1))
    have h4 := lt_of_le_of_ne h1.2.1 h2.symm
    have h5 := lt_of_le_of_ne h1.2.2 h3
    rw [squareChart_one]
    refine ⟨?_, abs_lt.2 ?_⟩
    · simp [h1.1]
      norm_num
    · constructor <;> simp <;> linarith

/-- The points of the two sides lie on the diagram. -/
theorem HasSquareFace.exists_eq (i : Fin 2) {x : EuclideanSpace ℝ (Fin 2)}
    (h0 : |squareChart i x 0| = 1) (h1 : |squareChart i x 1| < 1) : ∃ j t, F.diagram j t = x := by
  have key : ∀ d, x ∈ F.strand d → ∃ j t, F.diagram j t = x := fun d ⟨θ, _, h, _⟩ => ⟨_, _, h.symm⟩
  rcases side_cases i h0 h1 with ⟨-, h2 | h2, h3⟩ | ⟨-, h2 | h2, h3⟩
  · exact key (bandDarts 0 2) (hF.left ▸ ⟨h2, Ioo_subset_Icc_self h3⟩)
  · exact key (bandDarts 0 0) (hF.right ▸ ⟨h2, Ioo_subset_Icc_self h3⟩)
  · exact key (bandDarts 1 0) (hF.bottom ▸ ⟨h2, Ioo_subset_Icc_self h3⟩)
  · exact key (bandDarts 1 2) (hF.top ▸ ⟨h2, Ioo_subset_Icc_self h3⟩)

/-- The knot is level over the two sides. -/
theorem HasSquareFace.height_eq (i : Fin 2) (j : Fin F.n) (t : ℝ)
    (h0 : |squareChart i (F.diagram j t) 0| = 1) (h1 : |squareChart i (F.diagram j t) 1| < 1) :
    F.link j t 2 = bandHeight i := by
  rcases side_cases i h0 h1 with ⟨rfl, h2, h3⟩ | ⟨rfl, h2, h3⟩
  exacts [hF.height_upright j t h2 h3, hF.height_level j t h2 h3]

/-- Near the two sides the diagram lies on them. -/
theorem HasSquareFace.eventually_eq (i : Fin 2) {x : EuclideanSpace ℝ (Fin 2)}
    (h0 : |squareChart i x 0| = 1) (h1 : |squareChart i x 1| < 1) :
    ∀ᶠ y in 𝓝 x, ∀ j t, F.diagram j t = y → squareChart i y 0 = squareChart i x 0 := by
  have hk : ∀ k : Fin 2, Continuous fun x : EuclideanSpace ℝ (Fin 2) => x k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have key : ∀ (k : Fin 2) {a b : ℝ}, x k ∈ Ioo a b → ∀ᶠ y in 𝓝 x, y k ∈ Ioo a b := fun k a b h =>
    (hk k).continuousAt.eventually_mem (Ioo_mem_nhds h.1 h.2)
  rcases side_cases i h0 h1 with ⟨rfl, h2 | h2, h3⟩ | ⟨rfl, h2 | h2, h3⟩
  · filter_upwards [key 0 (a := 11) (b := 13) ⟨by linarith, by linarith⟩, key 1 h3]
    rintro _ h4 h5 j t rfl
    rcases hF.near j t ⟨h4.1, by linarith [h4.2]⟩ ⟨by linarith [h5.1], by linarith [h5.2]⟩ with
      (h6 | h6) | h6 | h6
    · rw [squareChart_zero, squareChart_zero]
      simp [h2, h6]
    all_goals linarith [h4.2, h5.1, h5.2]
  · filter_upwards [key 0 (a := 23) (b := 25) ⟨by linarith, by linarith⟩, key 1 h3]
    rintro _ h4 h5 j t rfl
    rcases hF.near j t ⟨by linarith [h4.1], h4.2⟩ ⟨by linarith [h5.1], by linarith [h5.2]⟩ with
      (h6 | h6) | h6 | h6
    · linarith [h4.1]
    · rw [squareChart_zero, squareChart_zero]
      simp [h2, h6]
    all_goals linarith [h4.2, h5.1, h5.2]
  · filter_upwards [key 1 (a := 15) (b := 17) ⟨by linarith, by linarith⟩, key 0 h3]
    rintro _ h4 h5 j t rfl
    rcases hF.near j t ⟨by linarith [h5.1], by linarith [h5.2]⟩ ⟨h4.1, by linarith [h4.2]⟩ with
      (h6 | h6) | h6 | h6
    · linarith [h5.1]
    · linarith [h5.2]
    · rw [squareChart_one, squareChart_one]
      simp [h2, h6]
    · linarith [h4.2]
  · filter_upwards [key 1 (a := 27) (b := 29) ⟨by linarith, by linarith⟩, key 0 h3]
    rintro _ h4 h5 j t rfl
    rcases hF.near j t ⟨by linarith [h5.1], by linarith [h5.2]⟩ ⟨by linarith [h4.1], h4.2⟩ with
      (h6 | h6) | h6 | h6
    · linarith [h5.1]
    · linarith [h5.2]
    · linarith [h4.1]
    · rw [squareChart_one, squareChart_one]
      simp [h2, h6]

end Sides

end FurtherProofs.DiscPair

end
