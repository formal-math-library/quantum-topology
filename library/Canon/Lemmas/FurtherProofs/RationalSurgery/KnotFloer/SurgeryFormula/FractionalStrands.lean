/-
The function of a fractional slope glued from its strands across the band.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.FractionalLoop

/-!
# Gluing strands

A loop of slope `N / q` crosses the band about a meridian in strands: increasing families `A j`
of torus angles on the heights, with `q` of them in each turn, which are constant near the two
sides, the right end of `A j` being the left end of `A (j - N)`.  Following the longitude from the
right end of one strand to the left end of the same number glues them, for coprime `q` and `N`,
into one function of the longitudinal angle with a graph of slope `N / q`, whose branches over the
band are exactly the strands and off it exactly their ends.

## Main definitions

* `KnotFloer.SurgeryFormula.IsAngleStrands`: the strands.
* `KnotFloer.SurgeryFormula.stackedLevel`: the glued function.

## Main results

* `KnotFloer.SurgeryFormula.IsAngleStrands.isSlopeLevel`: it is the function of a loop.
* `KnotFloer.SurgeryFormula.IsAngleStrands.mem_range_torusLoop_iff`: the loop over the band.
* `KnotFloer.SurgeryFormula.IsAngleStrands.stackedLevel_outside`: the loop off the band.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- *Strands of slope `N / q`*: angles along the heights `[-1, 1]` of a band, increasing in the
index, constant outside `|θ| < 7 / 8` with the ends matched with a shift of `N`. -/
structure IsAngleStrands (q : ℕ) (N : ℤ) (A : ℤ → ℝ → ℝ) : Prop where
  pos : 0 < q
  coprime : IsCoprime (q : ℤ) N
  contDiff : ∀ j, ContDiff ℝ ∞ (A j)
  add_q : ∀ j θ, A (j + q) θ = A j θ + 2 * π
  strictMono : ∀ θ, StrictMono fun j => A j θ
  left : ∀ j θ, θ ≤ -(7 / 8) → A j θ = A j (-1)
  right : ∀ j θ, 7 / 8 ≤ θ → A j θ = A (j - N) (-1)

/-- The number of the window of the band nearest to a longitudinal angle. -/
def windowIndex (a₀ x : ℝ) : ℤ :=
  ⌊(x - a₀ + π) / (2 * π)⌋

/-- The strands glued along the longitude: over the window `i` the strand `N i`. -/
def stackedLevel (N : ℤ) (a₀ δ₀ : ℝ) (A : ℤ → ℝ → ℝ) (x : ℝ) : ℝ :=
  A (N * windowIndex a₀ x) (-(x - a₀ - windowIndex a₀ x * (2 * π)) / δ₀)

/-- The window of a number is the interval of length `2 π` about it. -/
theorem windowIndex_eq_iff {a₀ x : ℝ} {i : ℤ} :
    windowIndex a₀ x = i ↔ x - a₀ - i * (2 * π) ∈ Ico (-π) π := by
  rw [windowIndex, Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Translating by periods translates the window. -/
theorem windowIndex_add_int_mul (a₀ x : ℝ) (k : ℤ) :
    windowIndex a₀ (x + k * (2 * π)) = windowIndex a₀ x + k := by
  rw [windowIndex, windowIndex, show (x + k * (2 * π) - a₀ + π) / (2 * π) =
    (x - a₀ + π) / (2 * π) + k by field_simp; ring, Int.floor_add_intCast]

namespace IsAngleStrands

variable {q : ℕ} {N : ℤ} {A : ℤ → ℝ → ℝ} {a₀ δ₀ : ℝ} (h : IsAngleStrands q N A) (hδ : 0 < δ₀)
  (hδ1 : δ₀ ≤ 1)

include h

/-- Strands of several turns apart. -/
theorem add_mul (j k : ℤ) (θ : ℝ) : A (j + k * q) θ = A j θ + k * (2 * π) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hp : Periodic (fun i : ℤ => A i θ - i * (2 * π / q)) (q : ℤ) := fun i => by
    simp only [h.add_q]
    push_cast
    field_simp
    ring
  have e : A (j + k * q) θ - ((j + k * q : ℤ) : ℝ) * (2 * π / q) = A j θ - j * (2 * π / q) :=
    hp.int_mul k j
  push_cast at e
  have h2 : (q : ℝ) * (2 * π / q) = 2 * π := by field_simp
  linear_combination e + (k : ℝ) * h2

omit h in
/-- Over the window `i` the glued function is the strand `N i`. -/
theorem stackedLevel_eq {i : ℤ} {y : ℝ} (hy : y ∈ Ico (-π) π) :
    stackedLevel N a₀ δ₀ A (a₀ + i * (2 * π) + y) = A (N * i) (-y / δ₀) := by
  have hi : windowIndex a₀ (a₀ + i * (2 * π) + y) = i :=
    windowIndex_eq_iff.2 (by rwa [show a₀ + i * (2 * π) + y - a₀ - i * (2 * π) = y by ring])
  rw [stackedLevel, hi, show a₀ + i * (2 * π) + y - a₀ - i * (2 * π) = y by ring]

/-- Every strand is over some window. -/
theorem exists_window (j : ℤ) : ∃ i l : ℤ, j = N * i + l * q := by
  obtain ⟨u, v, huv⟩ := h.coprime
  exact ⟨v * j, u * j, by linear_combination (-j) * huv⟩

include hδ hδ1

omit h in
/-- At a height of the band the glued function is the strand. -/
theorem stackedLevel_band (i : ℤ) {θ : ℝ} (hθ : |θ| ≤ 1) :
    stackedLevel N a₀ δ₀ A (a₀ + i * (2 * π) - δ₀ * θ) = A (N * i) θ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  have hπ := Real.pi_gt_three
  rw [sub_eq_add_neg, stackedLevel_eq ⟨by nlinarith, by nlinarith⟩]
  congr 1
  field_simp

omit hδ1 in
/-- Off the band the glued function is at an end of a strand. -/
theorem stackedLevel_outside {x : ℝ}
    (hx : ∀ i : ℤ, δ₀ * (7 / 8) ≤ |x - a₀ - i * (2 * π)|) :
    ∃ j, stackedLevel N a₀ δ₀ A x = A j (-1) := by
  set i := windowIndex a₀ x
  have hi := hx i
  rw [stackedLevel]
  rcases le_abs'.1 hi with hy | hy
  · exact ⟨N * i - N, h.right _ _ ((le_div_iff₀ hδ).2 (by linarith))⟩
  · exact ⟨N * i, h.left _ _ ((div_le_iff₀ hδ).2 (by linarith))⟩

/-- **The glued function is the function of a loop of slope `N / q`.** -/
theorem isSlopeLevel : IsSlopeLevel q N (stackedLevel N a₀ δ₀ A) := by
  have hπ := Real.pi_gt_three
  refine ⟨h.pos, contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_, fun x k l e => ?_⟩
  · set i := windowIndex a₀ x
    have hI := windowIndex_eq_iff.1 (rfl : windowIndex a₀ x = i)
    -- near the ends of a window the strands of two windows agree
    have key : ∀ z : ℝ, z - a₀ - i * (2 * π) ∈ Ioo (-π - 1) π →
        stackedLevel N a₀ δ₀ A z = A (N * i) (-(z - a₀ - i * (2 * π)) / δ₀) := fun z hz => by
      rcases le_or_gt (-π) (z - a₀ - i * (2 * π)) with hge | hlt
      · conv_lhs => rw [show z = a₀ + i * (2 * π) + (z - a₀ - i * (2 * π)) by ring]
        exact stackedLevel_eq ⟨hge, hz.2⟩
      · conv_lhs => rw [show z = a₀ + ((i - 1 : ℤ) : ℝ) * (2 * π) +
          (z - a₀ - i * (2 * π) + 2 * π) by push_cast; ring]
        rw [stackedLevel_eq ⟨by linarith [hz.1], by linarith⟩,
          h.left _ _ ((div_le_iff₀ hδ).2 (by nlinarith [hz.1])),
          h.right _ _ ((le_div_iff₀ hδ).2 (by nlinarith))]
        congr 1
        ring
    have hev : stackedLevel N a₀ δ₀ A =ᶠ[𝓝 x]
        fun z => A (N * i) (-(z - a₀ - i * (2 * π)) / δ₀) := by
      filter_upwards [((continuous_id.sub continuous_const).sub continuous_const).continuousAt
        (Ioo_mem_nhds (by linarith [hI.1] : -π - 1 < x - a₀ - i * (2 * π)) hI.2)] with z hz
      exact key z hz
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact ((h.contDiff _).comp
      (((contDiff_id.sub contDiff_const).sub contDiff_const).neg.div_const δ₀)).contDiffAt
  · have hi := windowIndex_add_int_mul a₀ x (q : ℤ)
    push_cast at hi
    rw [stackedLevel, stackedLevel, hi, show N * (windowIndex a₀ x + (q : ℤ)) =
      N * windowIndex a₀ x + N * q by ring, h.add_mul]
    push_cast
    ring_nf
  · rw [stackedLevel, stackedLevel, windowIndex_add_int_mul] at e
    set i := windowIndex a₀ x
    rw [show -(x + k * (2 * π) - a₀ - ((i + k : ℤ) : ℝ) * (2 * π)) =
      -(x - a₀ - i * (2 * π)) by push_cast; ring, ← h.add_mul] at e
    have := (h.strictMono _).injective e
    exact h.coprime.dvd_of_dvd_mul_left ⟨l, by linarith⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}

/-- **Over the band the loop consists of the strands.** -/
theorem mem_range_torusLoop_iff {θ φ : ℝ} (hθ : |θ| ≤ 1) :
    torusPoint T (a₀ - δ₀ * θ) φ ∈ range (torusLoop T q (stackedLevel N a₀ δ₀ A)) ↔
      ∃ j, φ = A j θ := by
  have key : ∀ i : ℤ, stackedLevel N a₀ δ₀ A (a₀ - δ₀ * θ + i * (2 * π)) = A (N * i) θ :=
    fun i => by
    rw [show a₀ - δ₀ * θ + i * (2 * π) = a₀ + i * (2 * π) - δ₀ * θ by ring]
    exact stackedLevel_band hδ hδ1 i hθ
  rw [(h.isSlopeLevel hδ hδ1).mem_range_torusLoop_iff]
  constructor
  · rintro ⟨i, l, e⟩
    exact ⟨N * i + l * q, by rw [h.add_mul, e, key]⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, l, rfl⟩ := h.exists_window j
    exact ⟨i, l, by rw [h.add_mul, key]⟩

end IsAngleStrands

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
