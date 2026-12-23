/-
A word written on a circle.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.ArcLabels
import Canon.Lemmas.FurtherNotions.SurfaceStrata.CircleMap
import Mathlib.Data.List.GetD
import Mathlib.Topology.Algebra.Order.Floor

/-!
# A word written on a circle

The letters of a word stand on the arcs between points at equal distances on the unit circle.

## Main definitions

* `FurtherNotions.SurfaceStrata.arcPoint`, `FurtherNotions.SurfaceStrata.arcLetter`: the points and the
  letters on the arcs between them.

## Main results

* `FurtherNotions.SurfaceStrata.after_arcLetter`, `FurtherNotions.SurfaceStrata.before_arcLetter`: the
  letters on the two sides of a point.
* `FurtherNotions.SurfaceStrata.angleDiff_arcPoint`: the points follow one another around the circle.
-/

open ComplementaryLemmas.GluingStage Filter Set Topology

noncomputable section

namespace FurtherNotions.SurfaceStrata

variable {L : Type*} (w : List L) (b : L) (ε : ℝ)

/-- The letters of a word, repeated in both directions; `b` for the empty word. -/
def cyclicLetter (z : ℤ) : L := w.getD (z % w.length).toNat b

/-- The point `j` of `n` points at equal distances on the circle, the first one at the angle
`2πε/n`. -/
def arcPoint (n j : ℕ) : Circle := Circle.exp (2 * Real.pi * (j + ε) / n)

/-- The letters of a word on the arcs that begin at the points. -/
def arcLetter (ζ : Circle) : L :=
  cyclicLetter w b ⌊w.length * Circle.angleDiff 1 ζ / (2 * Real.pi) - ε⌋

variable {w b ε}

theorem cyclicLetter_natCast {j : ℕ} (h : j < w.length) : cyclicLetter w b j = w[j] := by
  rw [cyclicLetter, Int.emod_eq_of_lt (by simp) (by exact_mod_cast h), Int.toNat_natCast,
    List.getD_eq_getElem _ _ h]

theorem cyclicLetter_neg_one (h : w ≠ []) : cyclicLetter w b (-1) = w.getLast h := by
  have := List.length_pos_iff.2 h
  rw [cyclicLetter, Int.neg_emod_eq_sub_emod, Int.emod_eq_of_lt (by omega) (by omega),
    List.getLast_eq_getElem, List.getD_eq_getElem _ _ (by omega)]
  congr 1
  omega

theorem exp_angleDiff (ζ : Circle) : Circle.exp (Circle.angleDiff 1 ζ) = ζ :=
  (mul_one _).symm.trans Circle.exp_angleDiff_mul

/-- The letter at an angle. -/
theorem arcLetter_exp (t : ℝ) :
    arcLetter w b ε (Circle.exp t) = cyclicLetter w b ⌊w.length * t / (2 * Real.pi) - ε⌋ := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, t = Circle.angleDiff 1 (Circle.exp t) + n * (2 * Real.pi) :=
    Circle.exp_eq_exp.1 (exp_angleDiff _).symm
  have := Real.pi_pos
  rw [arcLetter, cyclicLetter, cyclicLetter]
  nth_rw 2 [hn]
  rw [show (w.length : ℝ) * (Circle.angleDiff 1 (Circle.exp t) + n * (2 * Real.pi)) /
    (2 * Real.pi) - ε = w.length * Circle.angleDiff 1 (Circle.exp t) / (2 * Real.pi) - ε +
      (w.length * n : ℤ) by push_cast; field_simp; ring, Int.floor_add_intCast,
    Int.add_mul_emod_self_left]

/-- The letter of a point stands just after it. -/
theorem after_arcLetter (ζ : Circle) : After (arcLetter w b ε) ζ (arcLetter w b ε ζ) := by
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = ζ := ⟨_, exp_angleDiff ζ⟩
  have := Real.pi_pos
  have h : Tendsto (fun t => w.length * (θ + t) / (2 * Real.pi) - ε) (𝓝[>] 0)
      (𝓝[≥] (w.length * θ / (2 * Real.pi) - ε)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by
        simp only [mem_Ici]
        gcongr
        linarith⟩
  filter_upwards [tendsto_pure.1 ((tendsto_floor_right_pure_floor _).comp h)] with t ht
  rw [← Circle.exp_add, arcLetter_exp, arcLetter_exp]
  exact congrArg _ ht

/-- Just before a point stands the previous letter. -/
theorem before_arcLetter (hw : w ≠ []) (j : ℕ) :
    Before (arcLetter w b ε) (arcPoint ε w.length j) (cyclicLetter w b (j - 1)) := by
  have := Real.pi_pos
  have hm : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_iff.2 hw
  have key (t : ℝ) : w.length * (2 * Real.pi * (j + ε) / w.length + -t) / (2 * Real.pi) - ε =
      j - w.length * t / (2 * Real.pi) := by
    field_simp
    ring
  have h : Tendsto (fun t => w.length * (2 * Real.pi * (j + ε) / w.length + -t) / (2 * Real.pi) - ε)
      (𝓝[>] 0) (𝓝[<] ((j : ℤ) : ℝ)) := by
    simp only [key]
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_⟩
    have : 0 < w.length * t / (2 * Real.pi) := by positivity
    simpa
  filter_upwards [tendsto_pure.1 ((tendsto_floor_left_pure_sub_one _).comp h)] with t ht
  rw [arcPoint, ← Circle.exp_add, arcLetter_exp]
  exact congrArg _ ht

theorem arcLetter_arcPoint {j : ℕ} (h : j < w.length) :
    arcLetter w b ε (arcPoint ε w.length j) = w[j] := by
  have := Real.pi_pos
  have hm : (0 : ℝ) < w.length := by exact_mod_cast (Nat.zero_le j).trans_lt h
  rw [arcPoint, arcLetter_exp,
    show w.length * (2 * Real.pi * (j + ε) / w.length) / (2 * Real.pi) - ε = ((j : ℤ) : ℝ) by
      push_cast; field_simp; ring, Int.floor_intCast, cyclicLetter_natCast h]

/-- The letter changes only at the points. -/
theorem eventually_arcLetter {ζ : Circle} (h : ∀ j < w.length, arcPoint ε w.length j ≠ ζ) :
    ∀ᶠ η in 𝓝 ζ, arcLetter w b ε η = arcLetter w b ε ζ := by
  obtain rfl | hw := eq_or_ne w []
  · exact .of_forall fun η => by simp [arcLetter, cyclicLetter]
  have hm : 0 < w.length := List.length_pos_iff.2 hw
  have := Real.pi_pos
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = ζ := ⟨_, exp_angleDiff ζ⟩
  rw [← isLocalHomeomorph_circleExp.map_nhds_eq, eventually_map]
  set x := w.length * θ / (2 * Real.pi) - ε with hx
  have hf : Tendsto (fun t => w.length * t / (2 * Real.pi) - ε) (𝓝 θ) (𝓝 x) :=
    Continuous.tendsto (by fun_prop) θ
  have hz : (⌊x⌋ : ℝ) ≠ x := fun hz => by
    refine h (⌊x⌋ % w.length).toNat
      (by have := Int.emod_lt_of_pos ⌊x⌋ (Int.natCast_pos.2 hm); omega) ?_
    rw [arcPoint, Circle.exp_eq_exp]
    refine ⟨-(⌊x⌋ / w.length), ?_⟩
    have h1 : (((⌊x⌋ % w.length).toNat : ℕ) : ℝ) = ⌊x⌋ - w.length * (⌊x⌋ / w.length : ℤ) := by
      have : (((⌊x⌋ % w.length).toNat : ℕ) : ℤ) = ⌊x⌋ - w.length * (⌊x⌋ / w.length) := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]
      exact_mod_cast this
    have : (0 : ℝ) < w.length := by exact_mod_cast hm
    rw [h1, hz, hx]
    push_cast
    field_simp
    ring
  filter_upwards [hf (Ioo_mem_nhds (lt_of_le_of_ne (Int.floor_le x) hz) (Int.lt_floor_add_one x))]
    with t ht
  rw [arcLetter_exp, arcLetter_exp, Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩]

/-- The angle of a point. -/
theorem angleDiff_arcPoint (h0 : 0 ≤ ε) (h1 : ε < 1) {n j : ℕ} (h : j < n) :
    Circle.angleDiff 1 (arcPoint ε n j) = 2 * Real.pi * (j + ε) / n := by
  have := Real.pi_pos
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast h
  have hn : (0 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) j]
  refine Circle.angleDiff_eq_of_exp_mul (by positivity) ?_ (mul_one _)
  rw [div_lt_iff₀ hn]
  gcongr
  linarith

/-- The points follow one another around the circle. -/
theorem angleDiff_arcPoint_lt (h0 : 0 ≤ ε) (h1 : ε < 1) {n i j : ℕ} (hij : i < j) (hj : j < n) :
    Circle.angleDiff 1 (arcPoint ε n i) < Circle.angleDiff 1 (arcPoint ε n j) := by
  have := Real.pi_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  rw [angleDiff_arcPoint h0 h1 (hij.trans hj), angleDiff_arcPoint h0 h1 hj]
  gcongr

end FurtherNotions.SurfaceStrata
