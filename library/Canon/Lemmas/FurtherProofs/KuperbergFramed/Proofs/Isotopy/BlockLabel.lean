/-
The exponents of the antipode in a block of common points.
-/
import Canon.Lemmas.Kuperberg.FramedCrossingSign
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.BlockCode

/-!
# Rotation numbers in a block

At a common point of a lower and an upper circle of a framed diagram the exponent of the antipode is
`⌊2 (ϑ_l - ϑ_u)⌋ + 1`, where `ϑ_l` and `ϑ_u` are the rotations of the two circles. In a stable block
the angle from the lower to the upper circle is a continuous function. It never makes a half turn
there if the circles run in the same direction, and is never zero if they run in opposite
directions; so in a block the exponent takes one of two neighbouring values, which the direction of
the crossing decides, and neighbours bound digons.

## Main results

* `StableBlocks.exists_isBlockLabel`: the exponents are labels of the blocks.
-/

open Set Function Module Filter Canon Canon.CodeValue Kuperberg
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

/-- A continuous function without integral values on a connected set has one integral part. -/
theorem floor_eq_of_isPreconnected {A : Type*} [TopologicalSpace A] {Q : Set A}
    (hQ : IsPreconnected Q) {g : A → ℝ} (hg : ContinuousOn g Q)
    (hne : ∀ x ∈ Q, ∀ z : ℤ, g x ≠ z) {x y : A} (hx : x ∈ Q) (hy : y ∈ Q) : ⌊g x⌋ = ⌊g y⌋ := by
  have key : ∀ {x y : A}, x ∈ Q → y ∈ Q → ⌊g x⌋ ≤ ⌊g y⌋ := fun {x y} hx hy => by
    by_contra hlt
    have h₁ : g y < ⌊g x⌋ := Int.floor_lt.1 (not_le.1 hlt)
    obtain ⟨z, hz, hz'⟩ := (hQ.image g hg).ordConnected.out (mem_image_of_mem g hy)
      (mem_image_of_mem g hx) ⟨h₁.le, Int.floor_le (g x)⟩
    exact hne z hz _ hz'
  exact le_antisymm (key hx hy) (key hy hx)

/-- The direction `(x + y b₁, y b₂)` of a vector with the coordinates `x` and `y` in an oriented
basis, of which the first vector has the angle zero: its angle `a` is an integer only if `y = 0` and
`x > 0`, it is half an odd integer only if `y = 0` and `x < 0`, and otherwise its sine has the sign
of `y`. -/
theorem sin_of_isAngle {x y b₁ b₂ κ a : ℝ} (hb : 0 < κ * b₂)
    (h : IsAngle (x + y * b₁) (y * b₂) a) :
    (y = 0 → 0 < x * Real.cos (2 * π * a)) ∧ (y ≠ 0 → 0 < κ * y * Real.sin (2 * π * a)) := by
  obtain ⟨ρ, hρ, hx, hy⟩ := h.exists_pos_mul
  constructor
  · rintro rfl
    have h2 := h.2
    simpa using h2
  · intro hy0
    have h₁ : Real.sin (2 * π * a) = y * b₂ / ρ := by
      rw [hy]
      field_simp
    rw [h₁, show κ * y * (y * b₂ / ρ) = y ^ 2 * (κ * b₂) / ρ by ring]
    positivity

/-- The integral part of minus twice an angle near the integer `z` or between `z` and `z + 1`, from
the sign of its sine. -/
theorem floor_neg_two_mul {a : ℝ} {z : ℤ} :
    (a - z ∈ Ioo (-(1 / 2)) (1 / 2 : ℝ) → (0 < Real.sin (2 * π * a) → ⌊-(2 * a)⌋ + 1 = -2 * z) ∧
      (Real.sin (2 * π * a) < 0 → ⌊-(2 * a)⌋ + 1 = -2 * z + 1)) ∧
    (a - z ∈ Ioo (0 : ℝ) 1 → (0 < Real.sin (2 * π * a) → ⌊-(2 * a)⌋ + 1 = -2 * z) ∧
      (Real.sin (2 * π * a) < 0 → ⌊-(2 * a)⌋ + 1 = -2 * z - 1)) := by
  have hsin : Real.sin (2 * π * a) = Real.sin (2 * π * (a - z)) := by
    rw [← Real.sin_sub_int_mul_two_pi _ z]
    congr 1
    ring
  rw [hsin]
  have hπ := Real.pi_pos
  have key : ∀ {w : ℤ}, (w : ℝ) ≤ -(2 * a) + 1 → -(2 * a) + 1 < w + 1 → ⌊-(2 * a)⌋ + 1 = w :=
    fun {w} h₁ h₂ => by
      rw [← Int.floor_add_one]
      exact Int.floor_eq_iff.2 ⟨h₁, h₂⟩
  refine ⟨fun ha => ⟨fun hs => key ?_ ?_, fun hs => key ?_ ?_⟩,
    fun ha => ⟨fun hs => key ?_ ?_, fun hs => key ?_ ?_⟩⟩
  all_goals push_cast
  · linarith [ha.2]
  · have : 0 < a - z := by
      by_contra hle
      refine hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_) <;> nlinarith [ha.1, ha.2]
    linarith
  · have : a - z < 0 := by
      by_contra hle
      refine hs.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) <;> nlinarith [ha.1, ha.2]
    linarith
  · linarith [ha.1]
  · have : a - z < 1 / 2 := by
      by_contra hle
      have h₁ : Real.sin (2 * π * (a - z)) = Real.sin (2 * π * (a - z) - 2 * π) := by
        rw [Real.sin_sub_two_pi]
      rw [h₁] at hs
      refine hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_) <;> nlinarith [ha.1, ha.2]
    linarith
  · linarith [ha.1]
  · linarith [ha.2]
  · have : 1 / 2 < a - z := by
      by_contra hle
      refine hs.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) <;> nlinarith [ha.1, ha.2]
    linarith

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {m m' : ℕ} {P : Type*} [TopologicalSpace P] {f : Fin m → ℝ × ℝ → F}
  {B : P → Fin m' → SimpleClosedCurve (𝓡 2) F} {U : Set P} {c : Fin m → ℝ} {u : Fin m' → ℝ}
  {K : Type}

/-- **The exponents of the antipode are labels of the blocks.** Let `D k p t` be a continuous angle
from the lower to the upper curve along the block `k`, for all members `p` of a connected family:
the angle of the velocity of the upper curve against the direction of growing angle in the band.
Then `⌊-2 D⌋ + 1` is a label of the blocks. -/
theorem StableBlocks.exists_isBlockLabel (S : StableBlocks f B U c u K) (hU : IsPreconnected U)
    {p₀ : P} (hp₀ : p₀ ∈ U) {D : K → P → ℝ → ℝ}
    (hD : ∀ k, ContinuousOn (fun w : P × ℝ => D k w.1 w.2) (U ×ˢ Icc (S.left k) (S.right k)))
    {κ : K → ℝ} (hrel : ∀ k, ∀ p ∈ U, ∀ t ∈ Icc (S.left k) (S.right k), ∃ b₁ b₂,
      0 < κ k * b₂ ∧ IsAngle (deriv (S.angle p k) t + deriv (S.height p k) t * b₁)
        (deriv (S.height p k) t * b₂) (D k p t)) :
    ∃ lab : K → Bool → ℤ, S.IsBlockLabel lab ∧ ∀ k, ∀ p ∈ U, ∀ t ∈ Icc (S.left k) (S.right k),
      deriv (S.height p k) t ≠ 0 →
        ⌊-(2 * D k p t)⌋ + 1 = lab k (decide (0 < deriv (S.height p k) t)) := by
  classical
  have hl : ∀ k, S.left k ∈ Icc (S.left k) (S.right k) := fun k =>
    left_mem_Icc.2 (S.left_lt_right k).le
  have hconn : ∀ k, IsPreconnected (U ×ˢ Icc (S.left k) (S.right k)) := fun k =>
    hU.prod isPreconnected_Icc
  suffices key : ∀ k, ∃ lab : Bool → ℤ,
      ((∀ p ∈ U, ∀ t ∈ Icc (S.left k) (S.right k), 0 < deriv (S.angle p k) t) →
        IsDigonPair lab 0 false true false) ∧
      (S.IsOpposite k → IsDigonPair lab 0 true true false) ∧
      ∀ p ∈ U, ∀ t ∈ Icc (S.left k) (S.right k), deriv (S.height p k) t ≠ 0 →
        ⌊-(2 * D k p t)⌋ + 1 = lab (decide (0 < deriv (S.height p k) t)) by
    choose lab h₁ h₂ h₃ using key
    exact ⟨lab, ⟨h₁, h₂⟩, h₃⟩
  intro k
  -- the sign of the sine
  have hκ : κ k ≠ 0 := fun h => by
    obtain ⟨b₁, b₂, hb, -⟩ := hrel k p₀ hp₀ _ (hl k)
    simp [h] at hb
  have hsin : ∀ p ∈ U, ∀ t ∈ Icc (S.left k) (S.right k), deriv (S.height p k) t ≠ 0 →
      Real.sin (2 * π * D k p t) ≠ 0 ∧ (0 < Real.sin (2 * π * D k p t) ↔
        (decide (0 < deriv (S.height p k) t) = decide (0 < κ k))) := by
    intro p hp t ht h0
    obtain ⟨b₁, b₂, hb, ha⟩ := hrel k p hp t ht
    have h := (sin_of_isAngle hb ha).2 h0
    refine ⟨fun hs => by simp [hs] at h, ?_⟩
    rw [decide_eq_decide]
    rcases hκ.lt_or_gt with h₁ | h₁ <;> rcases h0.lt_or_gt with h₂ | h₂
    · exact iff_of_true ((pos_iff_pos_of_mul_pos h).1 (mul_pos_of_neg_of_neg h₁ h₂))
        (iff_of_false h₂.not_gt h₁.not_gt)
    · exact iff_of_false (fun hs => (h.trans_le (mul_nonpos_of_nonpos_of_nonneg
        (mul_neg_of_neg_of_pos h₁ h₂).le hs.le)).false) fun h' => h₁.not_gt (h'.1 h₂)
    · exact iff_of_false (fun hs => (h.trans_le (mul_nonpos_of_nonpos_of_nonneg
        (mul_neg_of_pos_of_neg h₁ h₂).le hs.le)).false) fun h' => h₂.not_gt (h'.2 h₁)
    · exact iff_of_true ((pos_iff_pos_of_mul_pos h).1 (mul_pos h₁ h₂)) (iff_of_true h₂ h₁)
  -- the angle at integers and at halves
  have hint : ∀ {p t}, p ∈ U → t ∈ Icc (S.left k) (S.right k) → ∀ z : ℤ, 2 * D k p t = z →
      deriv (S.height p k) t = 0 := fun {p t} hp ht z hz => by
    by_contra h0
    refine (hsin p hp t ht h0).1 ?_
    rw [show 2 * π * D k p t = z * π by rw [← hz]; ring]
    exact Real.sin_int_mul_pi z
  have hcos : ∀ z : ℤ, Real.cos (2 * π * z) = 1 := fun z => by
    rw [mul_comm]
    exact Real.cos_int_mul_two_pi z
  by_cases hpos : ∀ p ∈ U, ∀ t ∈ Icc (S.left k) (S.right k), 0 < deriv (S.angle p k) t
  · -- the same direction
    have hne : ∀ w ∈ U ×ˢ Icc (S.left k) (S.right k), ∀ z : ℤ, D k w.1 w.2 + 1 / 2 ≠ z := by
      rintro ⟨p, t⟩ ⟨hp, ht⟩ z hz
      have hD' : D k p t = z - 1 / 2 := by linarith
      have h0 := hint hp ht (2 * z - 1) (by push_cast; linarith)
      obtain ⟨b₁, b₂, hb, ha⟩ := hrel k p hp t ht
      have h := (sin_of_isAngle hb ha).1 h0
      rw [hD', show 2 * π * ((z : ℝ) - 1 / 2) = 2 * π * z - π by ring, Real.cos_sub_pi, hcos] at h
      linarith [hpos p hp t ht]
    set z := ⌊D k p₀ (S.left k) + 1 / 2⌋
    have hz : ∀ p ∈ U, ∀ t ∈ Icc (S.left k) (S.right k), D k p t - z ∈ Ioo (-(1 / 2)) (1 / 2 : ℝ) :=
      fun p hp t ht => by
        have h₁ := floor_eq_of_isPreconnected (hconn k) (g := fun w => D k w.1 w.2 + 1 / 2)
          ((hD k).add continuousOn_const) hne (x := (p, t)) (y := (p₀, S.left k)) ⟨hp, ht⟩
          ⟨hp₀, hl k⟩
        obtain ⟨h₂, h₃⟩ := Int.floor_eq_iff.1 h₁
        have h₄ := hne (p, t) ⟨hp, ht⟩ z
        exact ⟨by linarith [h₂.lt_of_ne' h₄], by linarith⟩
    refine ⟨fun b => if b = decide (0 < κ k) then -2 * z else -2 * z + 1, fun _ => ⟨rfl, ?_⟩,
      fun h => absurd (hpos p₀ hp₀ _ (hl k)) (h p₀ hp₀ _ (hl k)).not_gt, fun p hp t ht h0 => ?_⟩
    · by_cases h : 0 < κ k <;> simp [h]
    · have h := (floor_neg_two_mul (a := D k p t) (z := z)).1 (hz p hp t ht)
      obtain ⟨h₁, h₂⟩ := hsin p hp t ht h0
      beta_reduce
      split_ifs with hif
      · exact h.1 (h₂.2 hif)
      · exact h.2 ((not_lt.1 fun h' => hif (h₂.1 h')).lt_of_ne h₁)
  by_cases hopp : S.IsOpposite k
  · -- opposite directions
    have hne : ∀ w ∈ U ×ˢ Icc (S.left k) (S.right k), ∀ z : ℤ, D k w.1 w.2 ≠ z := by
      rintro ⟨p, t⟩ ⟨hp, ht⟩ z hz
      have hD' : D k p t = z := hz
      have h0 := hint hp ht (2 * z) (by push_cast; linarith)
      obtain ⟨b₁, b₂, hb, ha⟩ := hrel k p hp t ht
      have h := (sin_of_isAngle hb ha).1 h0
      rw [hD', hcos] at h
      linarith [hopp p hp t ht]
    set z := ⌊D k p₀ (S.left k)⌋
    have hz : ∀ p ∈ U, ∀ t ∈ Icc (S.left k) (S.right k), D k p t - z ∈ Ioo (0 : ℝ) 1 :=
      fun p hp t ht => by
        have h₁ := floor_eq_of_isPreconnected (hconn k) (hD k) hne
          (x := (p, t)) (y := (p₀, S.left k)) ⟨hp, ht⟩ ⟨hp₀, hl k⟩
        obtain ⟨h₂, h₃⟩ := Int.floor_eq_iff.1 h₁
        have h₄ := hne (p, t) ⟨hp, ht⟩ z
        exact ⟨by linarith [h₂.lt_of_ne' h₄], by linarith⟩
    refine ⟨fun b => if b = decide (0 < κ k) then -2 * z else -2 * z - 1,
      fun h => absurd (h p₀ hp₀ _ (hl k)) (hopp p₀ hp₀ _ (hl k)).not_gt, fun _ => ⟨rfl, ?_⟩,
      fun p hp t ht h0 => ?_⟩
    · by_cases h : 0 < κ k <;> simp [h]
    · have h := (floor_neg_two_mul (a := D k p t) (z := z)).2 (hz p hp t ht)
      obtain ⟨h₁, h₂⟩ := hsin p hp t ht h0
      beta_reduce
      split_ifs with hif
      · exact h.1 (h₂.2 hif)
      · exact h.2 ((not_lt.1 fun h' => hif (h₂.1 h')).lt_of_ne h₁)
  · -- one crossing at most
    have h0 := ((S.deriv_ne_zero k).resolve_left hpos).resolve_left hopp
    refine ⟨fun _ => ⌊-(2 * D k p₀ (S.left k))⌋ + 1, fun h => absurd h hpos, fun h => absurd h hopp,
      fun p hp t ht _ => congrArg (· + 1) ?_⟩
    refine floor_eq_of_isPreconnected (hconn k) ((continuousOn_const.mul (hD k)).neg) ?_
      (x := (p, t)) (y := (p₀, S.left k)) ⟨hp, ht⟩ ⟨hp₀, hl k⟩
    rintro ⟨p, t⟩ ⟨hp, ht⟩ z hz
    have hz' : -(2 * D k p t) = z := hz
    exact h0 p hp t ht (hint hp ht (-z) (by push_cast; linarith))

end FurtherProofs.KuperbergFramed
