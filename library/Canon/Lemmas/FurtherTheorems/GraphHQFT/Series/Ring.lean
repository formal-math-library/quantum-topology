/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Annuli made of four triangles

The cell of a slot on the page of a coupon is an annulus of four triangles with the corners bottom,
left end, right end and top: the first one left of, the next above, the next below and the last
right of the slit.  The standard annulus `S¹ × [0, 1]` is cut in the same way, with the slit at
height zero.

## Main definitions

* `FurtherTheorems.GraphHQFT.ring`: the triangles of the standard annulus.
* `FurtherTheorems.GraphHQFT.IsRing`: four triangles that meet as these.

## Main results

* `FurtherTheorems.GraphHQFT.ring_eq_ring_iff_weight`: where the triangles meet.
* `FurtherTheorems.GraphHQFT.IsRing.exists_band`: such triangles make an embedded annulus.
-/

open Set Function
open scoped unitInterval Real

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The weights of a point of a triangle at the bottom, the ends of the slit and the top. -/
def ringWeight : Fin 4 → stdSimplex ℝ (Fin 3) → Fin 4 → ℝ :=
  ![fun q => ![q 0, q 1, 0, q 2], fun q => ![0, q 0, q 1, q 2], fun q => ![q 0, q 1, q 2, 0],
    fun q => ![q 0, 0, q 1, q 2]]

theorem ringWeight_nonneg (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) (i : Fin 4) :
    0 ≤ ringWeight m q i := by
  have h := q.2.1
  fin_cases m <;> fin_cases i
  exacts [h 0, h 1, le_rfl, h 2, le_rfl, h 0, h 1, h 2, h 0, h 1, h 2, le_rfl, h 0, le_rfl, h 1,
    h 2]

theorem sum_ringWeight (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    ringWeight m q 0 + ringWeight m q 1 + ringWeight m q 2 + ringWeight m q 3 = 1 := by
  have h := stdSimplex.sum_eq_one q
  rw [Fin.sum_univ_three] at h
  fin_cases m <;> simpa [ringWeight] using h

theorem continuous_ringWeight (m i : Fin 4) : Continuous fun q => ringWeight m q i := by
  have h : ∀ l, Continuous fun q : stdSimplex ℝ (Fin 3) => q l := fun l =>
    (continuous_apply l).comp continuous_subtype_val
  fin_cases m <;> fin_cases i
  exacts [h 0, h 1, continuous_const, h 2, continuous_const, h 0, h 1, h 2, h 0, h 1, h 2,
    continuous_const, h 0, continuous_const, h 1, h 2]

/-- The height of a point of a triangle: its weight at the bottom and the top. -/
def ringHeight (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) : ℝ :=
  ringWeight m q 0 + ringWeight m q 3

/-- The angle of a point of a triangle, in half turns from the side between the bottom and the left
end. -/
def ringAngle (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) : ℝ :=
  ringWeight m q 2 + ringWeight m q 3

theorem ringHeight_mem (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) : ringHeight m q ∈ I := by
  have h := ringWeight_nonneg m q
  exact ⟨add_nonneg (h 0) (h 3),
    by rw [ringHeight]; linarith [h 1, h 2, sum_ringWeight m q]⟩

theorem ringAngle_mem (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) : ringAngle m q ∈ I := by
  have h := ringWeight_nonneg m q
  exact ⟨add_nonneg (h 2) (h 3), by rw [ringAngle]; linarith [h 0, h 1, sum_ringWeight m q]⟩

/-- The sense in which a triangle turns round the slit. -/
def ringSign : Fin 4 → ℝ :=
  ![1, 1, -1, -1]

/-- **The triangles of the standard annulus.** -/
def ring (m : Fin 4) : C(stdSimplex ℝ (Fin 3), Circle × I) where
  toFun q := (Circle.exp (ringSign m * ringAngle m q * π), ⟨ringHeight m q, ringHeight_mem m q⟩)
  continuous_toFun := by
    have h := continuous_ringWeight m
    exact (Circle.exp.continuous.comp ((continuous_const.mul ((h 2).add (h 3))).mul
      continuous_const)).prodMk (((h 0).add (h 3)).subtype_mk _)

theorem ringSign_eq (m : Fin 4) : ringSign m = 1 ∨ ringSign m = -1 := by
  fin_cases m <;> simp [ringSign]

/-- Angles of one point of the circle, in the upper or the lower half. -/
theorem exp_mul_pi_eq_iff {e f a b : ℝ} (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) (ha : a ∈ I)
    (hb : b ∈ I) : Circle.exp (e * a * π) = Circle.exp (f * b * π) ↔
      a = b ∧ (e = f ∨ a = 0 ∨ a = 1) := by
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hb₀, hb₁⟩ := hb
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    have h : e * a = f * b + 2 * m := by
      have := Real.pi_pos.ne'
      field_simp at hm
      linarith
    obtain ⟨h₁, h₂⟩ : (-1 : ℝ) ≤ m ∧ (m : ℝ) ≤ 1 := by
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> constructor <;> linarith
    have h₁ : -1 ≤ m := by exact_mod_cast h₁
    have h₂ : m ≤ 1 := by exact_mod_cast h₂
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    all_goals push_cast at h
    all_goals rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    all_goals first
      | exact ⟨by linarith, .inl rfl⟩
      | exact ⟨by linarith, .inr (.inl (by linarith))⟩
      | exact ⟨by linarith, .inr (.inr (by linarith))⟩
  · rintro ⟨rfl, rfl | rfl | rfl⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by push_cast; ring⟩, ⟨-1, by push_cast; ring⟩, ⟨0, by simp⟩]

theorem ring_eq_ring_iff {m m' : Fin 4} {q q' : stdSimplex ℝ (Fin 3)} :
    ring m q = ring m' q' ↔ ringHeight m q = ringHeight m' q' ∧ ringAngle m q = ringAngle m' q' ∧
      (ringSign m = ringSign m' ∨ ringAngle m q = 0 ∨ ringAngle m q = 1) := by
  rw [← exp_mul_pi_eq_iff (ringSign_eq m) (ringSign_eq m') (ringAngle_mem m q)
    (ringAngle_mem m' q'), and_comm]
  exact Prod.ext_iff.trans (and_congr_right fun _ => Subtype.ext_iff)

/-- The corner that is not on a triangle. -/
def ringOpposite : Fin 4 → Fin 4 :=
  ![2, 0, 3, 1]

theorem ringWeight_opposite (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    ringWeight m q (ringOpposite m) = 0 := by
  fin_cases m <;> rfl

/-- The weight at the top by the angle and the height. -/
theorem ringWeight_three (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) : ringWeight m q 3 =
    if ringSign m = 1 then min (ringAngle m q) (ringHeight m q)
      else max 0 (ringAngle m q + ringHeight m q - 1) := by
  have h₀ := ringWeight_nonneg m q 0
  have h₁ := ringWeight_nonneg m q 1
  have h₂ := ringWeight_nonneg m q 2
  have h₃ := ringWeight_nonneg m q 3
  have hs := sum_ringWeight m q
  simp only [ringAngle, ringHeight]
  obtain ⟨e, e'⟩ | ⟨e, e'⟩ : (ringSign m = 1 ∧ (ringWeight m q 0 = 0 ∨ ringWeight m q 2 = 0)) ∨
      (ringSign m = -1 ∧ (ringWeight m q 1 = 0 ∨ ringWeight m q 3 = 0)) := by
    have h := ringWeight_opposite m q
    fin_cases m
    exacts [.inl ⟨rfl, .inr h⟩, .inl ⟨rfl, .inl h⟩, .inr ⟨rfl, .inr h⟩, .inr ⟨rfl, .inl h⟩]
  · rw [if_pos e]
    rcases e' with e' | e'
    · rw [min_eq_right] <;> linarith
    · rw [min_eq_left] <;> linarith
  · rw [if_neg (by rw [e]; norm_num)]
    rcases e' with e' | e'
    · rw [max_eq_right] <;> linarith
    · rw [max_eq_left] <;> linarith

theorem ringWeight_eq_of_ring_eq {m m' : Fin 4} {q q' : stdSimplex ℝ (Fin 3)}
    (e : ring m q = ring m' q') : ringWeight m q = ringWeight m' q' := by
  obtain ⟨hh, ha, hc⟩ := ring_eq_ring_iff.1 e
  have h₃ : ringWeight m q 3 = ringWeight m' q' 3 := by
    obtain ⟨h₀, h₁⟩ := ringHeight_mem m q
    have hl : max 0 (0 + ringHeight m q - 1) = min 0 (ringHeight m q) := by
      rw [min_eq_left h₀, max_eq_left]
      linarith
    have hr : max 0 (1 + ringHeight m q - 1) = min 1 (ringHeight m q) := by
      rw [min_eq_right h₁, add_sub_cancel_left, max_eq_right h₀]
    rw [ringWeight_three, ringWeight_three, ← hh, ← ha]
    rcases hc with hc | hc | hc <;> simp only [hc, hl, hr, ite_self]
  have hs := sum_ringWeight m q
  have hs' := sum_ringWeight m' q'
  simp only [ringHeight, ringAngle] at hh ha
  refine funext fun i => ?_
  match i with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith
  | 3 => exact h₃

/-- Inner points are in one triangle only. -/
theorem eq_of_ring_eq {m m' : Fin 4} {q q' : stdSimplex ℝ (Fin 3)} (hq : ∀ l, q l ≠ 0)
    (e : ring m q = ring m' q') : m = m' := by
  have h := ringWeight_opposite m' q'
  rw [← ringWeight_eq_of_ring_eq e] at h
  fin_cases m <;> fin_cases m' <;> first | rfl | exact absurd h (hq _)

/-- **Where the triangles meet**: they have the same weights there, and opposite triangles meet in
corners only. -/
theorem ring_eq_ring_iff_weight {m m' : Fin 4} {q q' : stdSimplex ℝ (Fin 3)} :
    ring m q = ring m' q' ↔
      ringWeight m q = ringWeight m' q' ∧ (m' = m.rev → ∃ i, ringWeight m q i = 1) := by
  have hs := sum_ringWeight m q
  have ho := ringWeight_opposite m q
  have ho' := ringWeight_opposite m' q'
  have h₀ := ringWeight_nonneg m q 0
  have h₁ := ringWeight_nonneg m q 1
  have h₂ := ringWeight_nonneg m q 2
  have h₃ := ringWeight_nonneg m q 3
  constructor
  · refine fun e => ⟨ringWeight_eq_of_ring_eq e, ?_⟩
    rintro rfl
    rw [← ringWeight_eq_of_ring_eq e] at ho'
    obtain ⟨-, -, hc⟩ := ring_eq_ring_iff.1 e
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ : (ringWeight m q 1 = 0 ∧ ringWeight m q 2 = 0) ∨
        (ringWeight m q 0 = 0 ∧ ringWeight m q 3 = 0) := by
      revert ho ho'
      generalize ringWeight m q = u
      fin_cases m
      exacts [fun a b => .inl ⟨b, a⟩, fun a b => .inr ⟨a, b⟩, fun a b => .inr ⟨b, a⟩,
        fun a b => .inl ⟨a, b⟩]
    all_goals
      simp only [ringAngle] at hc
      rcases hc with hc | hc | hc
    · fin_cases m <;> norm_num [ringSign, Fin.rev] at hc
    · exact ⟨0, by linarith⟩
    · exact ⟨3, by linarith⟩
    · fin_cases m <;> norm_num [ringSign, Fin.rev] at hc
    · exact ⟨1, by linarith⟩
    · exact ⟨2, by linarith⟩
  · rintro ⟨hw, hr⟩
    refine ring_eq_ring_iff.2 ⟨by simp only [ringHeight, hw], by simp only [ringAngle, hw], ?_⟩
    rw [← hw] at ho'
    simp only [ringAngle]
    by_cases hm : m' = m.rev
    · obtain ⟨i, hi⟩ := hr hm
      match i with
      | 0 => exact .inr (.inl (by linarith))
      | 1 => exact .inr (.inl (by linarith))
      | 2 => exact .inr (.inr (by linarith))
      | 3 => exact .inr (.inr (by linarith))
    · have key : ringSign m = ringSign m' ∨ (ringWeight m q 2 = 0 ∧ ringWeight m q 3 = 0) ∨
          (ringWeight m q 0 = 0 ∧ ringWeight m q 1 = 0) := by
        revert ho ho'
        generalize ringWeight m q = u
        fin_cases m <;> fin_cases m' <;> intro ho ho' <;>
          first
            | exact .inl rfl
            | exact absurd rfl hm
            | exact .inr (.inl ⟨ho, ho'⟩)
            | exact .inr (.inl ⟨ho', ho⟩)
            | exact .inr (.inr ⟨ho, ho'⟩)
            | exact .inr (.inr ⟨ho', ho⟩)
      exact key.imp_right <| Or.imp (fun h => by linarith) fun h => by linarith

/-- The triangles cover the standard annulus. -/
theorem exists_ring_eq (z : Circle × I) : ∃ m q, ring m q = z := by
  obtain ⟨θ, u, hu₀, hu₁⟩ := z
  obtain ⟨e, a, he, ⟨ha₀, ha₁⟩, rfl⟩ : ∃ e a : ℝ, (e = 1 ∨ e = -1) ∧ a ∈ I ∧
      Circle.exp (e * a * π) = θ := by
    have hπ := Real.pi_pos
    have h := abs_le.2 ⟨(Complex.neg_pi_lt_arg θ).le, Complex.arg_le_pi θ⟩
    refine ⟨if 0 ≤ Complex.arg θ then 1 else -1, |Complex.arg θ| / π, by split_ifs <;> simp,
      ⟨by positivity, (div_le_one hπ).2 h⟩, ?_⟩
    rw [mul_assoc, div_mul_cancel₀ _ hπ.ne']
    refine (congrArg Circle.exp ?_).trans (Circle.exp_arg θ)
    split_ifs with h₀
    · rw [abs_of_nonneg h₀, one_mul]
    · rw [abs_of_neg (not_le.1 h₀), neg_mul_neg, one_mul]
  have key : ∀ m (x y z : ℝ), ringSign m = e → 0 ≤ x → 0 ≤ y → 0 ≤ z → (h : x + y + z = 1) →
      (∀ q : stdSimplex ℝ (Fin 3), q 0 = x → q 1 = y → q 2 = z →
        ringAngle m q = a ∧ ringHeight m q = u) →
      ∃ m q, ring m q = (Circle.exp (e * a * π), ⟨u, hu₀, hu₁⟩) := by
    rintro m x y z rfl hx hy hz h H
    have hq : ![x, y, z] ∈ stdSimplex ℝ (Fin 3) := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        exacts [hx, hy, hz]
      · rw [Fin.sum_univ_three]
        exact h
    obtain ⟨h₁, h₂⟩ := H ⟨_, hq⟩ rfl rfl rfl
    exact ⟨m, ⟨_, hq⟩, Prod.ext (congrArg (fun b => Circle.exp (ringSign m * b * π)) h₁)
      (Subtype.ext h₂)⟩
  rcases he with rfl | rfl
  · rcases le_total a u with h | h
    · exact key 0 (u - a) (1 - u) a rfl (by linarith) (by linarith) ha₀ (by ring)
        fun q h₀ h₁ h₂ => by simp [ringAngle, ringHeight, ringWeight, h₀, h₂]
    · exact key 1 (1 - a) (a - u) u rfl (by linarith) (by linarith) hu₀ (by ring)
        fun q h₀ h₁ h₂ => by simp [ringAngle, ringHeight, ringWeight, h₁, h₂]
  · rcases le_total (a + u) 1 with h | h
    · exact key 2 u (1 - a - u) a rfl hu₀ (by linarith) ha₀ (by ring)
        fun q h₀ h₁ h₂ => by simp [ringAngle, ringHeight, ringWeight, h₀, h₂]
    · exact key 3 (1 - a) (1 - u) (a + u - 1) rfl (by linarith) (by linarith) (by linarith)
        (by ring) fun q h₀ h₁ h₂ => by simp [ringAngle, ringHeight, ringWeight, h₀, h₁, h₂]

/-- Maps of triangles that agree where the triangles meet make one map of the space that they
cover. -/
theorem exists_map_of_faces {ι X Y : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {f : ι → C(stdSimplex ℝ (Fin 3), X)} (hf : ∀ p, ∃ i q, f i q = p)
    {g : ι → C(stdSimplex ℝ (Fin 3), Y)} (h : ∀ i j q r, f i q = f j r → g i q = g j r) :
    ∃ H : C(X, Y), ∀ i q, H (f i q) = g i q := by
  let F : C((Σ _ : ι, stdSimplex ℝ (Fin 3)), X) :=
    ⟨fun p => f p.1 p.2, continuous_sigma fun i => (f i).continuous⟩
  have hF : Topology.IsQuotientMap F := .of_surjective_continuous
    (fun z => by
      obtain ⟨i, q, rfl⟩ := hf z
      exact ⟨⟨i, q⟩, rfl⟩) F.continuous
  let G : C((Σ _ : ι, stdSimplex ℝ (Fin 3)), Y) :=
    ⟨fun p => g p.1 p.2, continuous_sigma fun i => (g i).continuous⟩
  exact ⟨hF.lift G fun p p' e => h _ _ _ _ e, fun i q => DFunLike.congr_fun
    (hF.lift_comp G fun p p' e => h _ _ _ _ e) ⟨i, q⟩⟩

/-- Maps of triangles that meet as the triangles make an injective map of the space that they
cover. -/
theorem exists_injective_of_faces {ι X Y : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {f : ι → C(stdSimplex ℝ (Fin 3), X)} (hf : ∀ p, ∃ i q, f i q = p)
    {g : ι → C(stdSimplex ℝ (Fin 3), Y)} (h : ∀ i j q r, f i q = f j r ↔ g i q = g j r) :
    ∃ H : C(X, Y), Injective H ∧ ∀ i q, H (f i q) = g i q := by
  obtain ⟨H, hH⟩ := exists_map_of_faces hf fun i j q r => (h i j q r).1
  refine ⟨H, fun z z' e => ?_, hH⟩
  obtain ⟨i, q, rfl⟩ := hf z
  obtain ⟨j, r, rfl⟩ := hf z'
  rw [hH, hH] at e
  exact (h _ _ _ _).2 e

variable {Z : Type*} [TopologicalSpace Z] {f : Fin 4 → C(stdSimplex ℝ (Fin 3), Z)}

/-- **Four triangles that meet as those of the standard annulus.** -/
def IsRing (f : Fin 4 → C(stdSimplex ℝ (Fin 3), Z)) : Prop :=
  ∀ m m' q q', f m q = f m' q' ↔ ring m q = ring m' q'

/-- **Triangles that meet as those of the standard annulus make an embedded annulus.** -/
theorem IsRing.exists_band (hf : IsRing f) :
    ∃ β : C(Circle × I, Z), Injective β ∧ ∀ m q, β (ring m q) = f m q :=
  exists_injective_of_faces exists_ring_eq fun m m' q q' => (hf m m' q q').symm

end FurtherTheorems.GraphHQFT

end
