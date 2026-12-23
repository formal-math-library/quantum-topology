/-
The arcs of the two smoothings of a crossing in the unit disc.
-/
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Published2.LinkProjection.CrossingChart

/-!
# The arcs of the smoothings of a crossing

The standard smoothings of a crossing consist of two rounded corners.  At half scale they are simple
arcs in the unit disc between the ends of the coordinate axes, and so are the chords between these
ends.
-/

open Metric Set Skein
open scoped Manifold ContDiff

namespace Published2.SmoothingArcs

/-- The rounded corner at half scale runs inside the disc, except for its ends. -/
theorem smoothAbs_half {t : ℝ} (ht : |t| < 1) : (smoothAbs (2 * t) / 2) ^ 2 + t ^ 2 < 2 := by
  have h := smoothAbs_mul_self (2 * t)
  have h1 := Real.smoothTransition.le_one (2 - 2 * t * (2 * t))
  have ht' : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).2 ht
  by_cases h2 : 2 ≤ 2 * t * (2 * t)
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)] at h
    nlinarith
  · nlinarith

/-- The norm of the plane in coordinates. -/
theorem norm_sq_plane (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

/-- An arc of a standard smoothing, at half scale, runs inside the disc from the end `(s, 0)` of the
first axis to the end `(0, s c)` of the second one. -/
theorem exists_arc {c s : ℝ} (hc : c * c = 1) (hs : s * s = 1) :
    ∃ γ : Path (X := EuclideanSpace ℝ (Fin 2)) !₂[s, 0] !₂[0, s * c], Function.Injective γ ∧
      range γ = {v | s * (v 0 + c * v 1) = smoothAbs (2 * (v 1 - c * v 0)) / 2 ∧
        |v 1 - c * v 0| ≤ 1} ∧
      range γ ⊆ ball 0 1 ∪ {!₂[s, 0], !₂[0, s * c]} := by
  set S : ℝ → ℝ := fun t => smoothAbs (2 * t) / 2 with hS
  have habs : ∀ {t : ℝ}, t * t = 1 → |t| = 1 := fun ht =>
    (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 ht)
  have hSe : ∀ t, t * t = 1 → S t = 1 := fun t ht => by
    simp only [hS]
    rw [smoothAbs_eq_abs (by nlinarith), abs_mul, abs_two, mul_div_cancel_left₀ _ two_ne_zero,
      habs ht]
  have hSs : ∀ t, S (s * t) = S t := fun t => by
    rcases mul_self_eq_one_iff.1 hs with rfl | rfl
    · rw [one_mul]
    · simp only [hS, neg_one_mul, mul_neg, smoothAbs_neg]
  -- the arc with the parameter `t`
  let δ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => !₂[s * (S t - c * t) / 2, s * (t + c * S t) / 2]
  have h1 : ∀ t, δ t 1 - c * δ t 0 = s * t := fun t => by
    simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (s * t / 2) * hc
  have h2 : ∀ t, δ t 0 + c * δ t 1 = s * S t := fun t => by
    simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (s * S t / 2) * hc
  have hcont : Continuous δ := by
    have : Continuous S := (contDiff_smoothAbs.continuous.comp (by fun_prop)).div_const _
    fun_prop
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hinj : Function.Injective δ := fun t u htu => mul_left_cancel₀ hs0 <| (h1 t).symm.trans
    ((congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1 - c * v 0) htu).trans (h1 u))
  have hl : δ (-c) = !₂[s, 0] := by
    show !₂[s * (S (-c) - c * -c) / 2, s * (-c + c * S (-c)) / 2] = _
    rw [hSe (-c) (by rwa [neg_mul_neg]), mul_neg, hc]
    norm_num
  have hr : δ c = !₂[0, s * c] := by
    show !₂[s * (S c - c * c) / 2, s * (c + c * S c) / 2] = _
    rw [hSe c hc, hc]
    norm_num
    ring
  have hrange : range (fun τ : unitInterval => δ (c * (2 * τ - 1))) = δ '' Icc (-1) 1 := by
    ext v
    constructor
    · rintro ⟨τ, rfl⟩
      refine ⟨_, abs_le.1 ?_, rfl⟩
      rw [abs_mul, habs hc, one_mul, abs_le]
      constructor <;> linarith [τ.2.1, τ.2.2]
    · rintro ⟨t, ht, rfl⟩
      have ht' : |c * t| ≤ 1 := by rw [abs_mul, habs hc, one_mul]; exact abs_le.2 ht
      rw [abs_le] at ht'
      refine ⟨⟨(c * t + 1) / 2, by constructor <;> linarith⟩, ?_⟩
      show δ (c * (2 * ((c * t + 1) / 2) - 1)) = δ t
      congr 1
      linear_combination t * hc
  refine ⟨⟨⟨fun τ => δ (c * (2 * τ - 1)), by fun_prop⟩, by simpa using hl, by norm_num; exact hr⟩,
    fun τ υ h => Subtype.ext (by linarith [mul_left_cancel₀ hc0 (hinj h)]), hrange.trans ?_,
    hrange.subset.trans ?_⟩
  · ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · show _ = S (δ t 1 - c * δ t 0)
        rw [h1, h2, hSs, ← mul_assoc, hs, one_mul]
      · rw [h1, abs_mul, habs hs, one_mul]
        exact abs_le.2 ht
    · rintro ⟨hv, hv'⟩
      have hv : s * (v 0 + c * v 1) = S (v 1 - c * v 0) := hv
      refine ⟨s * (v 1 - c * v 0), abs_le.1 (by rwa [abs_mul, habs hs, one_mul]), ?_⟩
      ext i
      fin_cases i
      · show s * (S (s * (v 1 - c * v 0)) - c * (s * (v 1 - c * v 0))) / 2 = v 0
        rw [hSs, ← hv]
        linear_combination (v 0 / 2 + c * c * v 0 / 2) * hs + v 0 / 2 * hc
      · show s * (s * (v 1 - c * v 0) + c * S (s * (v 1 - c * v 0))) / 2 = v 1
        rw [hSs, ← hv]
        linear_combination (v 1 / 2 + c * c * v 1 / 2) * hs + v 1 / 2 * hc
  · rintro _ ⟨t, ht, rfl⟩
    rcases (abs_le.2 ht).lt_or_eq with h | h
    · have h3 : S t ^ 2 + t ^ 2 < 2 := smoothAbs_half h
      refine Or.inl (mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_))
      have h4 : (δ t 1 - c * δ t 0) ^ 2 + (δ t 0 + c * δ t 1) ^ 2 =
          (1 + c * c) * (δ t 0 ^ 2 + δ t 1 ^ 2) := by ring
      rw [h1, h2, hc, mul_pow, mul_pow, sq s, hs] at h4
      rw [norm_sq_plane]
      linarith
    · refine Or.inr ?_
      rcases mul_self_eq_one_iff.1 hc with rfl | rfl <;>
        rcases (abs_eq zero_le_one).1 h with rfl | rfl
      exacts [Or.inr hr, Or.inl hl, Or.inl (by simpa using hl), Or.inr hr]

/-- A chord of the disc from the end `(s, 0)` of the first axis to the end `(0, s c)` of the second
one. -/
theorem exists_chord {c s : ℝ} (hc : c * c = 1) (hs : s * s = 1) :
    ∃ γ : Path (X := EuclideanSpace ℝ (Fin 2)) !₂[s, 0] !₂[0, s * c], Function.Injective γ ∧
      range γ = {v | s * (v 0 + c * v 1) = 1 ∧ 0 ≤ s * v 0 ∧ 0 ≤ s * (c * v 1)} ∧
      range γ ⊆ ball 0 1 ∪ {!₂[s, 0], !₂[0, s * c]} := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  refine ⟨⟨⟨fun τ : unitInterval => !₂[s * (1 - (τ : ℝ)), s * c * (τ : ℝ)], by fun_prop⟩, by simp,
    by simp⟩, fun τ υ h => ?_, ?_, ?_⟩
  · have h0 : s * (1 - (τ : ℝ)) = s * (1 - (υ : ℝ)) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    exact Subtype.ext (by linarith [mul_left_cancel₀ hs0 h0])
  · ext v
    constructor
    · rintro ⟨τ, rfl⟩
      have h1 := τ.2.1
      have h2 := τ.2.2
      show s * (s * (1 - (τ : ℝ)) + c * (s * c * (τ : ℝ))) = 1 ∧ 0 ≤ s * (s * (1 - (τ : ℝ))) ∧
        0 ≤ s * (c * (s * c * (τ : ℝ)))
      have e1 : s * (s * (1 - (τ : ℝ))) = 1 - τ := by linear_combination (1 - (τ : ℝ)) * hs
      have e2 : s * (c * (s * c * (τ : ℝ))) = τ := by
        linear_combination c * c * (τ : ℝ) * hs + (τ : ℝ) * hc
      rw [mul_add, e1, e2]
      exact ⟨by ring, by linarith, h1⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨s * (c * v 1), h2, by linarith⟩, ?_⟩
      ext i
      fin_cases i
      · show s * (1 - s * (c * v 1)) = v 0
        linear_combination -s * h0 + v 0 * hs
      · show s * c * (s * (c * v 1)) = v 1
        linear_combination c * c * v 1 * hs + v 1 * hc
  · rintro _ ⟨τ, rfl⟩
    have h1 := τ.2.1
    have h2 := τ.2.2
    by_cases h3 : (τ : ℝ) * (1 - τ) = 0
    · refine Or.inr ?_
      show !₂[s * (1 - (τ : ℝ)), s * c * (τ : ℝ)] ∈ _
      rcases mul_eq_zero.1 h3 with h | h
      · exact Or.inl (by simp [h])
      · have h4 : (τ : ℝ) = 1 := by linarith
        exact Or.inr (by simp [h4])
    · refine Or.inl (mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_))
      rw [norm_sq_plane]
      show (s * (1 - (τ : ℝ))) ^ 2 + (s * c * (τ : ℝ)) ^ 2 < 1 ^ 2
      have h4 : 0 < (τ : ℝ) * (1 - τ) := lt_of_le_of_ne (mul_nonneg h1 (by linarith)) (Ne.symm h3)
      have e1 : (s * (1 - (τ : ℝ))) ^ 2 + (s * c * (τ : ℝ)) ^ 2 = 1 - 2 * (τ * (1 - τ)) := by
        linear_combination ((1 - (τ : ℝ)) ^ 2 + c * c * (τ : ℝ) ^ 2) * hs + (τ : ℝ) ^ 2 * hc
      linarith

/-- Two opposite sides of the square with the vertices `±1` on the axes. -/
theorem chords_iff (x w : ℝ) : (1 * (x + w) = 1 ∧ 0 ≤ 1 * x ∧ 0 ≤ 1 * w) ∨
    (-1 * (x + w) = 1 ∧ 0 ≤ -1 * x ∧ 0 ≤ -1 * w) ↔ |x| + |w| = 1 ∧ 0 ≤ x * w := by
  constructor
  · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
    · rw [one_mul] at h h1 h2
      exact ⟨by rwa [abs_of_nonneg h1, abs_of_nonneg h2], mul_nonneg h1 h2⟩
    · have h1 : x ≤ 0 := by linarith
      have h2 : w ≤ 0 := by linarith
      exact ⟨by rw [abs_of_nonpos h1, abs_of_nonpos h2]; linarith,
        mul_nonneg_of_nonpos_of_nonpos h1 h2⟩
  · rintro ⟨h, h'⟩
    rcases mul_nonneg_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg h2] at h
      exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · rw [abs_of_nonpos h1, abs_of_nonpos h2] at h
      exact Or.inr ⟨by linarith, by linarith, by linarith⟩

/-- The open disc with two ends of the axes lies in the closed disc. -/
theorem union_ends_subset {c s : ℝ} (hc : c * c = 1) (hs : s * s = 1) :
    ball 0 1 ∪ {!₂[s, 0], !₂[0, s * c]} ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine union_subset ball_subset_closedBall ?_
  rintro v (rfl | rfl) <;>
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane]
  · simp [sq, hs]
  · have h : s * c * (s * c) = 1 := by rw [mul_mul_mul_comm, hs, hc, one_mul]
    simp [sq, h]

/-- Vertical projection of space to the plane, in the standard coordinates. -/
theorem isVerticalChart_id : Export.IsVerticalChart (Manifold.Orientation.euclidean 3)
    (fun q => !₂[q 0, q 1]) (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) id :=
  ⟨rfl, contMDiff_id, Manifold.Orientation.Preserves.id _, Function.injective_id,
    fun _ => BoundarylessManifold.isInteriorPoint, fun _ => rfl, fun x _ _ => ⟨x, rfl⟩⟩

/-- Two lines of space, the line over the first axis at the height `1` and the line over the second
axis at the height `0`, have the standard picture of a crossing. -/
theorem isCrossingChart_lines : LinkProjection.IsCrossingChart (Manifold.Orientation.euclidean 3)
    (fun q => !₂[q 0, q 1])
    (range (fun x => !₂[x, 0, 1]) ∪ range fun y => !₂[0, y, 0])
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) id :=
  ⟨isVerticalChart_id, fun _ => 1, fun _ => 0, contDiff_const, contDiff_const, one_pos,
    inter_univ _⟩

end Published2.SmoothingArcs
