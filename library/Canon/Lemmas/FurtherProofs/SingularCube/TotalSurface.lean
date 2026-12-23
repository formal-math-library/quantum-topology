/-
The surface of all changes of a cube, described by pictures and by changes.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Changes
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.EdgeSurface

/-!
# The pictures in the surface of all changes

The surface of all changes of a cube is described by the links where and when the balls show
pictures, and by the saddles where and when a ball changes.  Both descriptions agree wherever both
are given, and there is one everywhere.

## Main results

* `FurtherProofs.SingularCube.IsSaddleCube.mem_totalSurface_iff`: the surface at the pictures.
* `FurtherProofs.SingularCube.IsSaddleCube.apply_mem_totalSurface_iff`: the surface at a change.
* `FurtherProofs.SingularCube.exists_mem_stillRegion_or_changeBox`: there is one everywhere.
-/

open Set Function Metric
open scoped ContDiff Manifold

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample

section Times

variable {N m : ℕ} {i : Fin N} {s : ℝ} {a b : Fin (m + 1)} {j k : Fin m}
  {q : EuclideanSpace ℝ (Fin 3)}

/-- Off the unit ball all pictures and changes are the same. -/
theorem turnEquation_eq_zero_congr (hq : 1 ≤ ‖q‖) (j k : ZMod 3) (s t : ℝ) :
    turnEquation j (s, q) = 0 ↔ turnEquation k (t, q) = 0 :=
  (turnEquation_eq_zero_iff_of_one_le j s hq).trans (turnEquation_eq_zero_iff_of_one_le k t hq).symm

/-- Two changes of a ball have a distance. -/
theorem eventTime_add_period_le (h : j < k) : eventTime i k + period m i ≤ eventTime i j := by
  have h1 : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast Fin.lt_def.1 h
  unfold eventTime
  nlinarith [twenty_le_period m i]

/-- A ball shows one picture at a time. -/
theorem eq_of_mem_restTimes (ha : s ∈ restTimes i a) (hb : s ∈ restTimes i b) : a = b := by
  have key {a b : Fin (m + 1)} (ha : s ∈ restTimes i a) (hb : s ∈ restTimes i b) : b ≤ a := by
    by_contra! h
    have h1 := Fin.lt_def.1 h
    let j : Fin m := ⟨a, by omega⟩
    linarith [(ha j).1 le_rfl, (hb j).2 (Fin.le_def.2 h1)]
  exact le_antisymm (key hb ha) (key ha hb)

/-- **In the box of a change** the ball shows the picture after it or the picture before it. -/
theorem eq_or_eq_of_mem_ball (ha : ∀ k : Fin m, (a ≤ k.castSucc → eventTime i k + 1 ≤ s) ∧
    (k.succ ≤ a → s ≤ eventTime i k)) (hs : s ∈ ball (eventTime i j + 1 / 2) (period m i / 2)) :
    a = j.castSucc ∧ eventTime i j + 1 ≤ s ∨ a = j.succ ∧ s ≤ eventTime i j := by
  have hs := abs_lt.1 (Real.dist_eq _ _ ▸ mem_ball.1 hs)
  rcases le_or_gt a j.castSucc with h | h
  · refine .inl ⟨h.antisymm (not_lt.1 fun h' => ?_), (ha j).1 h⟩
    have h1 := Fin.lt_def.1 h'
    rw [Fin.val_castSucc] at h1
    let k : Fin m := ⟨a, by omega⟩
    linarith [(ha k).1 le_rfl, eventTime_add_period_le (i := i) (Fin.lt_def.2 h1 : k < j)]
  · have h := Fin.castSucc_lt_iff_succ_le.1 h
    refine .inr ⟨(h.antisymm (not_lt.1 fun h' => ?_)).symm, (ha j).2 h⟩
    have h1 := Fin.lt_def.1 h'
    rw [Fin.val_succ] at h1
    let k : Fin m := ⟨j + 1, by omega⟩
    linarith [(ha k).2 (Fin.le_def.2 h1), eventTime_add_period_le (i := i)
      (Fin.lt_def.2 j.val.lt_succ_self : j < k)]

theorem le_of_mem_restTimes (ha : s ∈ restTimes i a) (k : Fin m) :
    (a ≤ k.castSucc → eventTime i k + 1 ≤ s) ∧ (k.succ ≤ a → s ≤ eventTime i k) :=
  ⟨fun h => ((ha k).1 h).le, fun h => ((ha k).2 h).le⟩

/-- Before and after a change its saddle is the picture. -/
theorem turnEquation_eq_zero_iff_of_mem (ha : s ∈ restTimes i a)
    (hs : s ∈ ball (eventTime i j + 1 / 2) (period m i / 2)) :
    turnEquation (j + 1 : ℕ) (s - eventTime i j, q) = 0 ↔ turnEquation (a : ℕ) (0, q) = 0 := by
  obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ := eq_or_eq_of_mem_ball (le_of_mem_restTimes ha) hs
  · rw [turnEquation_of_ge _ (by linarith) q]
    simp
  · rw [turnEquation_of_le _ (by linarith) q]
    simp

/-- A ball shows a picture or changes. -/
theorem exists_mem_restTimes_or (m : ℕ) (i : Fin N) (s : ℝ) :
    (∃ a : Fin (m + 1), s ∈ restTimes i a) ∨
      ∃ j : Fin m, s ∈ ball (eventTime i j + 1 / 2) (period m i / 2) := by
  refine or_iff_not_imp_right.2 fun h => ?_
  have h0 (j : Fin m) (hj : eventTime i j ≤ s) : eventTime i j + 1 < s := by
    by_contra! h1
    refine h ⟨j, ?_⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [twenty_le_period m i]
  have hm : ∃ a : ℕ, ∀ j : Fin m, a ≤ j → eventTime i j + 1 < s :=
    ⟨m, fun j hj => absurd j.2 hj.not_gt⟩
  have ha := Nat.find_spec hm
  refine ⟨⟨Nat.find hm, Nat.lt_succ_of_le (Nat.find_min' hm fun j hj => absurd j.2 hj.not_gt)⟩,
    fun j => ⟨fun hj => ha j hj, fun hj => ?_⟩⟩
  by_contra! h1
  refine Nat.find_min hm (Fin.le_def.1 hj : (j : ℕ) < Nat.find hm) fun k hk => ?_
  obtain rfl | hk := (Fin.le_def.2 hk : j ≤ k).eq_or_lt
  · exact h0 j h1
  · linarith [h0 j h1, eventTime_add_period_le (i := i) hk, twenty_le_period m i]

end Times

variable {Y : Type*} {N m : ℕ} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}

/-- The pictures and the changes fill the cylinder. -/
theorem exists_mem_stillRegion_or_changeBox (m : ℕ) (φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y)
    (p : ℝ × Y) :
    (∃ v : Fin N → Fin (m + 1), p ∈ stillRegion φ v) ∨ ∃ x : Fin N × Fin m, p ∈ changeBox φ x := by
  by_cases H : ∀ i, p.2 ∈ φ i '' closedBall 0 1 → ∃ a : Fin (m + 1), p.1 ∈ restTimes i a
  · choose! v hv using H
    exact .inl ⟨v, hv⟩
  · push Not at H
    obtain ⟨i, hi, H⟩ := H
    obtain ⟨a, ha⟩ | ⟨j, hj⟩ := exists_mem_restTimes_or m i p.1
    · exact absurd ha (H a)
    · exact .inr ⟨(i, j), hj, image_mono (closedBall_subset_ball (by norm_num)) hi⟩

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : (Fin N → Fin 3) → Set Y}

/-- In the balls the links are the pictures, the changes and nothing else. -/
theorem IsSaddleCube.mem_iff_turnEquation (h : IsSaddleCube L φ) {v : Fin N → Fin (m + 1)}
    {i : Fin N} {j : Fin m} {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hs : (s, φ i q) ∈ stillRegion φ v) (hq : ‖q‖ < 3 / 2)
    (hj : s ∈ ball (eventTime i j + 1 / 2) (period m i / 2)) :
    φ i q ∈ L (pictures v) ↔ turnEquation (j + 1 : ℕ) (s - eventTime i j, q) = 0 := by
  rw [h.mem_iff _ i (by linarith)]
  rcases le_or_gt ‖q‖ 1 with h₁ | h₁
  · exact (turnEquation_eq_zero_iff_of_mem
      (hs i (mem_image_of_mem _ (mem_closedBall_zero_iff.2 h₁))) hj).symm
  · exact turnEquation_eq_zero_congr h₁.le _ _ _ _

/-- Where and when the balls show the pictures `v`, the surface is the link `L v`. -/
theorem IsSaddleCube.mem_totalSurface_iff (h : IsSaddleCube L φ) {v : Fin N → Fin (m + 1)}
    {p : ℝ × Y} (hp : p ∈ stillRegion φ v) : p ∈ totalSurface m L φ ↔ p.2 ∈ L (pictures v) := by
  refine ⟨?_, fun hv => Or.inl ⟨v, hp, hv⟩⟩
  rintro (⟨w, hw, hpw⟩ | ⟨i, j, q, ⟨hj, -⟩, hq, hpq, hz⟩)
  · by_cases hb : p.2 ∈ ⋃ i, φ i '' closedBall 0 1
    · obtain ⟨i, q, hq, hpq⟩ := mem_iUnion.1 hb
      have hq₂ : ‖q‖ ≤ 2 := (mem_closedBall_zero_iff.1 hq).trans (by norm_num)
      rw [← hpq, h.mem_iff _ i hq₂] at hpw ⊢
      rwa [pictures, eq_of_mem_restTimes (hp i ⟨q, hq, hpq⟩) (hw i ⟨q, hq, hpq⟩)]
    · exact (h.mem_iff_of_notMem _ _ hb).1 hpw
  · obtain ⟨s, y⟩ := p
    obtain rfl : φ i q = y := hpq
    exact (h.mem_iff_turnEquation hp hq hj).2 hz

/-- A point lies in one box at most. -/
theorem IsSaddleCube.eq_of_mem_changeBox (h : IsSaddleCube L φ) {p : ℝ × Y} {x x' : Fin N × Fin m}
    (hx : p ∈ changeBox φ x) (hx' : p ∈ changeBox φ x') : x = x' := by
  obtain ⟨i, j⟩ := x
  obtain ⟨i', j'⟩ := x'
  have hb : ball (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2) ⊆ closedBall 0 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  obtain rfl : i = i' := by
    by_contra hne
    exact disjoint_left.1 (h.disjoint hne) (image_mono hb hx.2) (image_mono hb hx'.2)
  have key {j j' : Fin m} (hx : p ∈ changeBox φ (i, j)) (hx' : p ∈ changeBox φ (i, j')) :
      ¬j < j' := fun h => by
    have h1 := abs_lt.1 (Real.dist_eq _ _ ▸ mem_ball.1 hx.1)
    have h2 := abs_lt.1 (Real.dist_eq _ _ ▸ mem_ball.1 hx'.1)
    linarith [eventTime_add_period_le (i := i) h]
  exact congrArg _ (le_antisymm (not_lt.1 (key hx' hx)) (not_lt.1 (key hx hx')))

/-- In the boxes the surface is that of the change. -/
theorem IsSaddleCube.apply_mem_totalSurface_iff (h : IsSaddleCube L φ) {i : Fin N} {j : Fin m}
    {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hp : (s, φ i q) ∈ changeBox φ (i, j))
    (hq : ‖q‖ < 3 / 2) : (s, φ i q) ∈ totalSurface m L φ ↔
      turnEquation (j + 1 : ℕ) (s - eventTime i j, q) = 0 := by
  refine ⟨?_, fun hz => Or.inr ⟨i, j, q, hp, hq, rfl, hz⟩⟩
  rintro (⟨v, hv, hpv⟩ | ⟨i', j', q', hp', hq', hpq, hz⟩)
  · exact (h.mem_iff_turnEquation hv hq hp.1).1 hpv
  · have hb {r : EuclideanSpace ℝ (Fin 3)} (hr : ‖r‖ < 3 / 2) : r ∈ closedBall 0 2 :=
      mem_closedBall_zero_iff.2 (by linarith)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.eq_of_mem_changeBox hp' hp)
    rwa [h.injOn i' (hb hq') (hb hq) hpq] at hz

end FurtherProofs.SingularCube
