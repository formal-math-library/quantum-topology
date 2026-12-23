/-
Passages of families of lines in the punctured torus.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Longitude
import Canon.Lemmas.FurtherProofs.GraphManifold.WordRays

/-!
# Passages of families of lines

Closed curves in the punctured torus are read as lines through the unit squares of the plane.  Two
finite families of lines, whose classes are parallel in each family, pass over each other with one
sign exactly if the sets of slopes of straight lines over which they pass with both signs, or not at
all, have disjoint closures.  This is deduced here from the same statement about two lines.

## Main definitions

* `Words.IsOneWay`: all passages have the same sign.
* `Words.mixedSlopes`: the slopes of straight lines without this property.
* `Words.IsGeometry`: what is known about single lines.

## Main results

* `Words.IsGeometry.exists_isOneWay_iff_disjoint`: the passages of two families.
* `Words.IsGeometry.exists_isOneWay_iff_of_isBundle`: the passages of straight lines.
* `Words.IsGeometry.isOneWay_ray`: the directions with positive passages form a convex cone.
-/

open Set Topology
open scoped OnePoint

namespace FurtherProofs.GraphManifold.Words

/-- All passages of lines of the first set over lines of the second have the sign `ε`, and there are
some. -/
def IsOneWay (ε : ℤˣ) (S T : Set (ℤ → ZMod 4)) : Prop :=
  (∀ a ∈ S, ∀ b ∈ T, ∀ σ : ℤˣ, Passes σ a b → σ = ε) ∧ ∃ a ∈ S, ∃ b ∈ T, Passes ε a b

/-- The determinant of two directions. -/
def cross (v w : Fin 2 → ℤ) : ℤ :=
  v 0 * w 1 - v 1 * w 0

/-- The slopes of the straight lines over which the lines of `S` do not pass with exactly one
sign. -/
def mixedSlopes (ray : (Fin 2 → ℤ) → ℤ → ZMod 4) (S : Set (ℤ → ZMod 4)) : Set (OnePoint ℝ) :=
  {x | ∃ v, IsCoprime (v 0) (v 1) ∧ slope v = x ∧ ∀ ε, ¬ IsOneWay ε S {ray v}}

/-- What is known about lines: `ray v` is a straight line of direction `v`, `IsLine d a` holds for
the line `a` of a reduced word of class `d`, `IsStraight v a` for straight lines of direction `v`,
`IsTurning a` for those round a puncture, and `IsGood a` for those that never go to the left. -/
structure IsGeometry (ray : (Fin 2 → ℤ) → ℤ → ZMod 4) (IsLine : (Fin 2 → ℤ) → (ℤ → ZMod 4) → Prop)
    (IsStraight : (Fin 2 → ℤ) → (ℤ → ZMod 4) → Prop) (IsTurning IsGood : (ℤ → ZMod 4) → Prop) :
    Prop where
  passes_of_cross_pos {a b : ℤ → ZMod 4} {d e : Fin 2 → ℤ} (ha : IsLine d a) (hb : IsLine e b)
    {σ : ℤˣ} (h : 0 < σ * cross d e) : Passes σ a b
  passes_iff_of_cross_eq_zero {a b : ℤ → ZMod 4} {d e : Fin 2 → ℤ} (ha : IsLine d a)
    (hb : IsLine e b) (h : cross d e = 0) : Passes 1 a b ↔ Passes (-1) a b
  passes_symm {a b : ℤ → ZMod 4} {σ : ℤˣ} : Passes σ a b ↔ Passes (-σ) b a
  isStraight_ray {v : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1)) : IsStraight v (ray v)
  isLine_ray {v : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1)) : IsLine v (ray v)
  passes_ray_neg {v : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1)) {a : ℤ → ZMod 4} {σ : ℤˣ} :
    Passes σ a (ray (-v)) ↔ Passes (-σ) a (ray v)
  cross_pos_of_passes_ray {v w : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1))
    (hw : IsCoprime (w 0) (w 1)) {σ : ℤˣ} (h : Passes σ (ray v) (ray w)) : 0 < σ * cross v w
  isCoprime_of_isStraight {v : Fin 2 → ℤ} {a : ℤ → ZMod 4} (h : IsStraight v a) :
    IsCoprime (v 0) (v 1)
  isLine_of_isStraight {v : Fin 2 → ℤ} {a : ℤ → ZMod 4} (h : IsStraight v a) {d : Fin 2 → ℤ}
    (ha : IsLine d a) : ∃ k : ℤ, 0 < k ∧ d = k • v
  passes_iff_of_isStraight {v : Fin 2 → ℤ} {a : ℤ → ZMod 4} (h : IsStraight v a) {b : ℤ → ZMod 4}
    {σ : ℤˣ} : Passes σ a b ↔ Passes σ (ray v) b
  not_passes_of_isTurning {a b : ℤ → ZMod 4} (h : IsTurning a) {σ : ℤˣ} : ¬ Passes σ a b
  /-- The directions without passages of one sign form a convex cone. -/
  not_passes_ray {a : ℤ → ZMod 4} {d v w x : Fin 2 → ℤ} (ha : IsLine d a)
    (hv : IsCoprime (v 0) (v 1)) (hw : IsCoprime (w 0) (w 1)) (hx : IsCoprime (x 0) (x 1))
    {k m n : ℤ} (hk : 0 < k) (hm : 0 ≤ m) (hn : 0 ≤ n) (h : k • x = m • v + n • w) {σ : ℤˣ}
    (h1 : ¬ Passes σ a (ray v)) (h2 : ¬ Passes σ a (ray w)) : ¬ Passes σ a (ray x)
  /-- Lines of class zero. -/
  exists_passes_ray {a : ℤ → ZMod 4} (ha : IsLine 0 a) (h : ¬ IsTurning a) {v w : Fin 2 → ℤ}
    (hv : IsCoprime (v 0) (v 1)) (hw : IsCoprime (w 0) (w 1)) (hvw : cross v w ≠ 0) :
    ∃ σ : ℤˣ, Passes σ a (ray v) ∨ Passes σ a (ray w)
  /-- Lines of class zero. -/
  exists_passes {a b : ℤ → ZMod 4} (ha : IsLine 0 a) (h : ¬ IsTurning a) {e : Fin 2 → ℤ}
    (hb : IsLine e b) (hb' : IsGood b) (hb'' : ∀ v, ¬ IsStraight v b) : ∃ σ : ℤˣ, Passes σ a b
  isGood {b : ℤ → ZMod 4} {e : Fin 2 → ℤ} (hb : IsLine e b) (hb' : IsGood b) :
    e ≠ 0 ∧ ¬ IsTurning b
  /-- Two lines that are not straight. -/
  exists_isOneWay_iff {a b : ℤ → ZMod 4} {d e : Fin 2 → ℤ} (ha : IsLine d a)
    (ha' : ∀ v, ¬ IsStraight v a) (ha'' : ¬ IsTurning a) (hb : IsLine e b) (hb' : IsGood b)
    (hb'' : ∀ v, ¬ IsStraight v b) : (∃ ε, IsOneWay ε {a} {b}) ↔
      Disjoint (closure (mixedSlopes ray {a})) (closure (mixedSlopes ray {b}))

variable {ray : (Fin 2 → ℤ) → ℤ → ZMod 4} {IsLine : (Fin 2 → ℤ) → (ℤ → ZMod 4) → Prop}
  {IsStraight : (Fin 2 → ℤ) → (ℤ → ZMod 4) → Prop} {IsTurning IsGood : (ℤ → ZMod 4) → Prop}
  {S T : Set (ℤ → ZMod 4)} {u v w : Fin 2 → ℤ} {a b : ℤ → ZMod 4} {σ ε : ℤˣ}

/-- The lines of `S` are straight lines of direction `v`, up to lines round punctures. -/
def IsBundle (IsStraight : (Fin 2 → ℤ) → (ℤ → ZMod 4) → Prop) (IsTurning : (ℤ → ZMod 4) → Prop)
    (v : Fin 2 → ℤ) (S : Set (ℤ → ZMod 4)) : Prop :=
  (∃ a ∈ S, ¬ IsTurning a) ∧ ∀ a ∈ S, ¬ IsTurning a → IsStraight v a

/-- One straight line is a bundle. -/
theorem isBundle_singleton (h : IsStraight w a) (ha : ¬ IsTurning a) :
    IsBundle IsStraight IsTurning w {a} :=
  ⟨⟨a, rfl, ha⟩, fun _ hb _ => eq_of_mem_singleton hb ▸ h⟩

/-! ### Directions and slopes -/

theorem cross_smul_left (k : ℤ) (v w : Fin 2 → ℤ) : cross (k • v) w = k * cross v w := by
  simp only [cross, Pi.smul_apply, smul_eq_mul]; ring

theorem cross_smul_right (k : ℤ) (v w : Fin 2 → ℤ) : cross v (k • w) = k * cross v w := by
  simp only [cross, Pi.smul_apply, smul_eq_mul]; ring

theorem cross_swap (v w : Fin 2 → ℤ) : cross w v = -cross v w := by
  simp only [cross]; ring

/-- Parallel directions have the same slope. -/
theorem slope_eq_slope_iff (hv : v ≠ 0) (hw : w ≠ 0) : slope v = slope w ↔ cross v w = 0 := by
  rw [slope, slope, cross]
  split_ifs with h1 h2 h2
  · simp [h1, h2]
  · simp [h1, h2, apply_zero_ne_zero hv h1]
  · simp [h1, h2, apply_zero_ne_zero hw h2]
  · have h1' : (v 1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h1
    have h2' : (w 1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h2
    rw [OnePoint.coe_eq_coe, div_eq_div_iff h1' h2', sub_eq_zero, mul_comm (v 1)]
    exact_mod_cast Iff.rfl

/-- Coprime directions with a common positive multiple agree. -/
theorem eq_of_smul_eq_smul (hv : IsCoprime (v 0) (v 1)) (hw : IsCoprime (w 0) (w 1)) {k l : ℤ}
    (hk : 0 < k) (hl : 0 < l) (h : k • v = l • w) : v = w := by
  have h0 : k * v 0 = l * w 0 := congrFun h 0
  have h1 : k * v 1 = l * w 1 := congrFun h 1
  obtain ⟨x, y, hxy⟩ := hv
  obtain ⟨x', y', hxy'⟩ := hw
  have hkl : k = l := Int.dvd_antisymm hk.le hl.le
    ⟨x' * v 0 + y' * v 1, by linear_combination -l * hxy' - x' * h0 - y' * h1⟩
    ⟨x * w 0 + y * w 1, by linear_combination -k * hxy + x * h0 + y * h1⟩
  exact smul_right_injective _ hk.ne' (hkl ▸ h)

/-- Near each slope there are others. -/
theorem exists_slope_notMem {C : Set (OnePoint ℝ)} (hC : IsClosed C)
    (hv : IsCoprime (v 0) (v 1)) (h : slope v ∉ C) :
    ∃ w : Fin 2 → ℤ, IsCoprime (w 0) (w 1) ∧ cross v w ≠ 0 ∧ slope w ∉ C := by
  obtain ⟨q, hq, hqv⟩ := (OnePoint.denseRange_coe.comp Rat.denseRange_cast
    OnePoint.continuous_coe).exists_mem_open (hC.isOpen_compl.inter isOpen_compl_singleton)
    (Filter.nonempty_of_mem (f := 𝓝[≠] slope v) (Filter.inter_mem
      (mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds h)) self_mem_nhdsWithin))
  have hw : IsCoprime (![q.num, q.den] 0) (![q.num, q.den] 1) :=
    Int.isCoprime_iff_gcd_eq_one.2 q.reduced
  have hs : slope ![q.num, q.den] = ((q : ℝ) : OnePoint ℝ) := by
    rw [slope, if_neg (by simp), Rat.cast_def]
    simp
  refine ⟨![q.num, q.den], hw, fun h0 => hqv ?_, hs ▸ hq⟩
  exact hs.symm.trans ((slope_eq_slope_iff (ne_zero_of_isCoprime hv)
    (ne_zero_of_isCoprime hw)).2 h0).symm

/-- Coprime parallel directions agree up to sign. -/
theorem eq_or_eq_neg_of_cross_eq_zero (hv : IsCoprime (v 0) (v 1)) (hw : IsCoprime (w 0) (w 1))
    (h : cross v w = 0) : w = v ∨ w = -v := by
  obtain ⟨x, y, hxy⟩ := id hv
  rw [cross] at h
  have key : (1 : ℤ) • w = (x * w 0 + y * w 1) • v := by
    ext i
    fin_cases i
    · show 1 * w 0 = (x * w 0 + y * w 1) * v 0
      linear_combination -w 0 * hxy - y * h
    · show 1 * w 1 = (x * w 0 + y * w 1) * v 1
      linear_combination -w 1 * hxy + x * h
  rcases lt_trichotomy (x * w 0 + y * w 1) 0 with h | h | h
  · refine Or.inr (eq_of_smul_eq_smul hw (by simpa using hv.neg_neg) one_pos (neg_pos.2 h) ?_)
    rw [key, smul_neg, neg_smul, neg_neg]
  · rw [h, zero_smul, one_smul] at key
    exact absurd key (ne_zero_of_isCoprime hw)
  · exact Or.inl (eq_of_smul_eq_smul hw hv one_pos h key)

/-- The sign of a number is unique. -/
theorem units_eq_of_pos {x : ℤ} (h1 : 0 < σ * x) (h2 : 0 < ε * x) : σ = ε := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl
  · rfl
  · simp only [Units.val_one, Units.val_neg] at h1 h2; linarith
  · simp only [Units.val_one, Units.val_neg] at h1 h2; linarith
  · rfl

/-- A number that is not zero has a sign. -/
theorem exists_units_pos {x : ℤ} (hx : x ≠ 0) : ∃ σ : ℤˣ, 0 < σ * x := by
  rcases hx.lt_or_gt with h | h
  · exact ⟨-1, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩

/-- Multiples of a direction with coefficients of one sign are positive multiples of it or of the
opposite one. -/
theorem exists_units_smul {x : ℤ} (hx : x ≠ 0)
    (hS : ∀ a ∈ S, ¬ IsTurning a → ∃ k : ℤ, 0 < k * x ∧ IsLine (k • u) a) :
    ∃ σ : ℤˣ, ∀ a ∈ S, ¬ IsTurning a → ∃ k : ℤ, 0 < k ∧ IsLine (k • (σ : ℤ) • u) a := by
  obtain ⟨σ, hσ⟩ := exists_units_pos hx
  refine ⟨σ, fun a ha ha' => ?_⟩
  obtain ⟨k, hk, hka⟩ := hS a ha ha'
  refine ⟨k * σ, (mul_pos_iff_of_pos_right (mul_self_pos.2 hx)).1 ?_, ?_⟩
  · convert mul_pos hk hσ using 1
    ring
  · rwa [smul_smul, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]

/-- The opposite of a coprime direction is coprime. -/
theorem isCoprime_units_smul (hv : IsCoprime (v 0) (v 1)) (σ : ℤˣ) :
    IsCoprime (((σ : ℤ) • v) 0) (((σ : ℤ) • v) 1) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using hv
  · simpa using hv.neg_neg

/-- Positive multiples of a direction lie on the same side of another. -/
theorem cross_smul_left_pos {k : ℤ} (hk : 0 < k) :
    0 < ε * cross (k • u) v ↔ 0 < ε * cross u v := by
  rw [cross_smul_left, mul_left_comm, mul_pos_iff_of_pos_left hk]

/-- Positive multiples of a direction lie on the same side of another. -/
theorem cross_smul_right_pos {k : ℤ} (hk : 0 < k) :
    0 < ε * cross u (k • v) ↔ 0 < ε * cross u v := by
  rw [cross_smul_right, mul_left_comm, mul_pos_iff_of_pos_left hk]

/-! ### Passages and classes -/

namespace IsOneWay

/-- The sets of lines may be exchanged. -/
theorem symm (H : IsGeometry ray IsLine IsStraight IsTurning IsGood) (h : IsOneWay ε S T) :
    IsOneWay (-ε) T S := by
  obtain ⟨h1, a, ha, b, hb, h2⟩ := h
  refine ⟨fun b hb a ha σ hσ => ?_, b, hb, a, ha, ?_⟩
  · rw [← h1 a ha b hb (-σ) (H.passes_symm.2 (by simpa using hσ)), neg_neg]
  · simpa using H.passes_symm.1 h2

/-- Two lines of the families. -/
theorem singleton (h : IsOneWay ε S T) (ha : a ∈ S) (hb : b ∈ T) (hp : Passes ε a b) :
    IsOneWay ε {a} {b} := by
  refine ⟨?_, a, rfl, b, rfl, hp⟩
  rintro _ rfl _ rfl σ hσ
  exact h.1 _ ha _ hb σ hσ

end IsOneWay

namespace IsGeometry

variable (H : IsGeometry ray IsLine IsStraight IsTurning IsGood) {d e : Fin 2 → ℤ}

include H

/-- Lines of parallel classes pass with both signs or not at all. -/
theorem passes_neg (ha : IsLine d a) (hb : IsLine e b) (h : cross d e = 0) (hσ : Passes σ a b) :
    Passes (-σ : ℤˣ) a b := by
  have h1 := H.passes_iff_of_cross_eq_zero ha hb h
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using h1.1 (by simpa using hσ)
  · simpa using h1.2 (by simpa using hσ)

/-- Lines that pass with one sign have different directions. -/
theorem cross_ne_zero (h : IsOneWay ε S T) (haS : a ∈ S) (hbT : b ∈ T) (ha : IsLine d a)
    (hb : IsLine e b) (hσ : Passes σ a b) : cross d e ≠ 0 := fun h0 =>
  neg_units_ne_self σ ((h.1 a haS b hbT (-σ) (H.passes_neg ha hb h0 hσ)).trans
    (h.1 a haS b hbT σ hσ).symm)

/-- The sign of the passages. -/
theorem cross_pos (h : IsOneWay ε S T) (haS : a ∈ S) (hbT : b ∈ T) (ha : IsLine d a)
    (hb : IsLine e b) (h0 : cross d e ≠ 0) : 0 < ε * cross d e := by
  obtain ⟨σ, hσ⟩ := exists_units_pos h0
  rwa [← h.1 a haS b hbT σ (H.passes_of_cross_pos ha hb hσ)]

/-- Straight lines read backwards. -/
theorem isOneWay_ray_neg (hv : IsCoprime (v 0) (v 1)) (h : IsOneWay ε S {ray v}) :
    IsOneWay (-ε) S {ray (-v)} := by
  obtain ⟨h1, a, ha, _, rfl, h2⟩ := h
  refine ⟨?_, a, ha, _, rfl, (H.passes_ray_neg hv).2 (by simpa using h2)⟩
  rintro a ha _ rfl σ hσ
  rw [← h1 a ha _ rfl (-σ) (by simpa using (H.passes_ray_neg hv).1 hσ), neg_neg]

/-- Whether a family passes over a straight line with one sign depends on the slope only. -/
theorem slope_mem_mixedSlopes_iff (hv : IsCoprime (v 0) (v 1)) :
    slope v ∈ mixedSlopes ray S ↔ ∀ ε, ¬ IsOneWay ε S {ray v} := by
  refine ⟨?_, fun h => ⟨v, hv, rfl, h⟩⟩
  rintro ⟨w, hw, hwv, h⟩ ε hε
  rcases eq_or_eq_neg_of_cross_eq_zero hv hw ((slope_eq_slope_iff (ne_zero_of_isCoprime hv)
    (ne_zero_of_isCoprime hw)).1 hwv.symm) with rfl | rfl
  · exact h ε hε
  · exact h _ (H.isOneWay_ray_neg hv hε)

/-- A family passes with one sign over the other straight lines. -/
theorem exists_isOneWay_ray (hv : IsCoprime (v 0) (v 1)) (h : slope v ∉ mixedSlopes ray S) :
    ∃ ε, IsOneWay ε S {ray v} := by
  rw [H.slope_mem_mixedSlopes_iff hv] at h
  push Not at h
  exact h

/-- The direction of a straight line is that of its class. -/
theorem eq_of_isStraight (h : IsStraight w a) (hu : IsCoprime (u 0) (u 1)) {k : ℤ} (hk : 0 < k)
    (ha : IsLine (k • u) a) : w = u := by
  obtain ⟨l, hl, hlk⟩ := H.isLine_of_isStraight h ha
  exact (eq_of_smul_eq_smul hu (H.isCoprime_of_isStraight h) hk hl hlk).symm

/-- The slopes of a bundle of straight lines. -/
theorem mixedSlopes_of_isBundle (hS : IsBundle IsStraight IsTurning w S) :
    mixedSlopes ray S = {slope w} := by
  obtain ⟨⟨a, ha, ha'⟩, hS⟩ := hS
  have hw := H.isCoprime_of_isStraight (hS a ha ha')
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨w, hw, rfl, fun ε hε => ?_⟩)
  · rintro _ ⟨v, hv, rfl, h⟩
    by_contra hvw
    obtain ⟨σ, hσ⟩ := exists_units_pos (mt (slope_eq_slope_iff (ne_zero_of_isCoprime hw)
      (ne_zero_of_isCoprime hv)).2 (Ne.symm hvw))
    refine h σ ⟨?_, a, ha, _, rfl, (H.passes_iff_of_isStraight (hS a ha ha')).2
      (H.passes_of_cross_pos (H.isLine_ray hw) (H.isLine_ray hv) hσ)⟩
    rintro b hb _ rfl τ hτ
    have hb' : ¬ IsTurning b := fun h => H.not_passes_of_isTurning h hτ
    exact units_eq_of_pos (H.cross_pos_of_passes_ray hw hv
      ((H.passes_iff_of_isStraight (hS b hb hb')).1 hτ)) hσ
  · obtain ⟨-, b, hb, _, rfl, hp⟩ := hε
    have hb' : ¬ IsTurning b := fun h => H.not_passes_of_isTurning h hp
    have h := H.cross_pos_of_passes_ray hw hw ((H.passes_iff_of_isStraight (hS b hb hb')).1 hp)
    rw [(slope_eq_slope_iff (ne_zero_of_isCoprime hw) (ne_zero_of_isCoprime hw)).1 rfl,
      mul_zero] at h
    exact h.false

/-- A bundle of straight lines passes as one of them. -/
theorem isOneWay_ray_left_iff (hS : IsBundle IsStraight IsTurning w S) :
    IsOneWay ε {ray w} T ↔ IsOneWay ε S T := by
  obtain ⟨⟨a, ha, ha'⟩, hS⟩ := hS
  constructor
  · rintro ⟨h1, _, rfl, b, hb, h2⟩
    exact ⟨fun c hc b hb σ hσ => h1 _ rfl b hb σ ((H.passes_iff_of_isStraight
      (hS c hc fun h => H.not_passes_of_isTurning h hσ)).1 hσ), a, ha, b, hb,
      (H.passes_iff_of_isStraight (hS a ha ha')).2 h2⟩
  · rintro ⟨h1, c, hc, b, hb, h2⟩
    refine ⟨?_, _, rfl, b, hb, (H.passes_iff_of_isStraight
      (hS c hc fun h => H.not_passes_of_isTurning h h2)).1 h2⟩
    rintro _ rfl b hb σ hσ
    exact h1 a ha b hb σ ((H.passes_iff_of_isStraight (hS a ha ha')).2 hσ)

/-- The passages of a bundle of straight lines. -/
theorem exists_isOneWay_iff_of_isBundle (hS : IsBundle IsStraight IsTurning w S) :
    (∃ ε, IsOneWay ε S T) ↔ slope w ∉ mixedSlopes ray T := by
  obtain ⟨⟨a, ha, ha'⟩, hS'⟩ := id hS
  rw [H.slope_mem_mixedSlopes_iff (H.isCoprime_of_isStraight (hS' a ha ha'))]
  push Not
  exact ⟨fun ⟨ε, h⟩ => ⟨_, ((H.isOneWay_ray_left_iff hS).2 h).symm H⟩,
    fun ⟨ε, h⟩ => ⟨_, (H.isOneWay_ray_left_iff hS).1 (h.symm H)⟩⟩

/-- The directions with positive passages only form a convex cone. -/
theorem isOneWay_ray (hS : ∀ a ∈ S, ∃ d, IsLine d a) (hu : IsCoprime (u 0) (u 1))
    (hv : IsCoprime (v 0) (v 1)) (hw : IsCoprime (w 0) (w 1)) {k m n : ℤ} (hk : 0 < k) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (h : k • w = m • u + n • v) (h1 : IsOneWay 1 S {ray u})
    (h2 : IsOneWay 1 S {ray v}) : IsOneWay 1 S {ray w} := by
  have hneg {z : Fin 2 → ℤ} (hz : IsOneWay 1 S {ray z}) {a} (ha : a ∈ S) :
      ¬ Passes (-1 : ℤˣ) a (ray z) := fun hp => neg_units_ne_self 1 (hz.1 a ha _ rfl _ hp)
  have hnonneg {z : Fin 2 → ℤ} (hz' : IsCoprime (z 0) (z 1)) (hz : IsOneWay 1 S {ray z}) {a d}
      (ha : a ∈ S) (hd : IsLine d a) : 0 ≤ cross d z := by
    by_contra hlt
    exact hneg hz ha (H.passes_of_cross_pos hd (H.isLine_ray hz') (by simpa using hlt))
  have hpos {z : Fin 2 → ℤ} (hz' : IsCoprime (z 0) (z 1)) (hz : IsOneWay 1 S {ray z}) :
      ∃ a ∈ S, ∃ d, IsLine d a ∧ 0 < cross d z := by
    obtain ⟨a, ha, _, rfl, hp⟩ := id hz.2
    obtain ⟨d, hd⟩ := hS a ha
    have h := H.cross_pos hz ha rfl hd (H.isLine_ray hz')
      (H.cross_ne_zero hz ha rfl hd (H.isLine_ray hz') hp)
    exact ⟨a, ha, d, hd, by simpa using h⟩
  have hcross (d : Fin 2 → ℤ) : k * cross d w = m * cross d u + n * cross d v := by
    rw [← cross_smul_right, h]
    simp only [cross, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hex : ∃ a ∈ S, ∃ d, IsLine d a ∧ 0 < cross d w := by
    have hmn : 0 < m ∨ 0 < n := by
      by_contra! h0
      rw [h0.1.antisymm hm, h0.2.antisymm hn, zero_smul, zero_smul, add_zero] at h
      exact (smul_ne_zero hk.ne' (ne_zero_of_isCoprime hw)) h
    rcases hmn with hmn | hmn
    · obtain ⟨a, ha, d, hd, hp⟩ := hpos hu h1
      refine ⟨a, ha, d, hd, pos_of_mul_pos_right (a := k) ?_ hk.le⟩
      rw [hcross]
      exact add_pos_of_pos_of_nonneg (mul_pos hmn hp) (mul_nonneg hn (hnonneg hv h2 ha hd))
    · obtain ⟨a, ha, d, hd, hp⟩ := hpos hv h2
      refine ⟨a, ha, d, hd, pos_of_mul_pos_right (a := k) ?_ hk.le⟩
      rw [hcross]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hm (hnonneg hu h1 ha hd)) (mul_pos hmn hp)
  obtain ⟨a, ha, d, hd, hp⟩ := hex
  refine ⟨?_, a, ha, _, rfl, H.passes_of_cross_pos hd (H.isLine_ray hw) (by simpa using hp)⟩
  rintro b hb _ rfl σ hσ
  obtain ⟨e, he⟩ := hS b hb
  refine (Int.units_eq_one_or σ).resolve_right fun h0 => ?_
  exact H.not_passes_ray he hu hv hw hk hm hn h (hneg h1 hb) (hneg h2 hb) (h0 ▸ hσ)

/-- The slopes of a family of lines of one direction are those of its lines. -/
theorem mixedSlopes_eq_biUnion (h0 : ∃ a ∈ S, ¬ IsTurning a)
    (hS : ∀ a ∈ S, ¬ IsTurning a → ∃ k : ℤ, 0 < k ∧ IsLine (k • u) a) :
    mixedSlopes ray S = ⋃ a ∈ {a ∈ S | ¬ IsTurning a}, mixedSlopes ray {a} := by
  refine Subset.antisymm ?_ (iUnion₂_subset ?_)
  · rintro _ ⟨v, hv, rfl, h⟩
    by_contra hS'
    have key (a) (ha : a ∈ S) (ha' : ¬ IsTurning a) :
        ∃ ε, IsOneWay ε {a} {ray v} ∧ 0 < ε * cross u v := by
      obtain ⟨ε, hε⟩ := H.exists_isOneWay_ray hv fun h => hS' (mem_biUnion ⟨ha, ha'⟩ h)
      obtain ⟨k, hk, hka⟩ := hS a ha ha'
      obtain ⟨_, rfl, _, rfl, hp⟩ := id hε.2
      exact ⟨ε, hε, (cross_smul_left_pos hk).1 (H.cross_pos hε rfl rfl hka (H.isLine_ray hv)
        (H.cross_ne_zero hε rfl rfl hka (H.isLine_ray hv) hp))⟩
    obtain ⟨a, ha, ha'⟩ := h0
    obtain ⟨ε, hε, hε'⟩ := key a ha ha'
    obtain ⟨c, hc, _, rfl, hp⟩ := id hε.2
    refine h ε ⟨?_, c, eq_of_mem_singleton hc ▸ ha, _, rfl, hp⟩
    rintro b hb _ rfl σ hσ
    obtain ⟨τ, hτ, hτ'⟩ := key b hb fun h => H.not_passes_of_isTurning h hσ
    exact (hτ.1 b rfl _ rfl σ hσ).trans (units_eq_of_pos hτ' hε')
  · rintro a ⟨ha, ha'⟩ _ ⟨v, hv, rfl, h⟩
    refine ⟨v, hv, rfl, fun ε hε => ?_⟩
    obtain ⟨b, hb, _, rfl, hp⟩ := id hε.2
    obtain ⟨k, hk, hka⟩ := hS a ha ha'
    obtain ⟨l, hl, hlb⟩ := hS b hb fun h => H.not_passes_of_isTurning h hp
    have h1 := (cross_smul_left_pos hl).1 (H.cross_pos hε hb rfl hlb (H.isLine_ray hv)
      (H.cross_ne_zero hε hb rfl hlb (H.isLine_ray hv) hp))
    exact h ε (hε.singleton ha rfl (H.passes_of_cross_pos hka (H.isLine_ray hv)
      ((cross_smul_left_pos hk).2 h1)))

/-- The common slope of a family of parallel classes. -/
theorem slope_mem_mixedSlopes (hu : IsCoprime (u 0) (u 1))
    (hS : ∀ a ∈ S, ∃ k : ℤ, IsLine (k • u) a) : slope u ∈ mixedSlopes ray S := by
  refine (H.slope_mem_mixedSlopes_iff hu).2 fun ε hε => ?_
  obtain ⟨a, ha, _, rfl, hp⟩ := id hε.2
  obtain ⟨k, hk⟩ := hS a ha
  refine H.cross_ne_zero hε ha rfl hk (H.isLine_ray hu) hp ?_
  rw [cross_smul_left, cross, mul_comm (u 0), sub_self, mul_zero]

/-- A family that is no bundle has lines that are not straight. -/
theorem exists_not_isStraight (hu : IsCoprime (u 0) (u 1)) (h0 : ∃ a ∈ S, ¬ IsTurning a)
    (hS : ∀ a ∈ S, ¬ IsTurning a → ∃ k : ℤ, 0 < k ∧ IsLine (k • u) a)
    (hSb : ¬ IsBundle IsStraight IsTurning u S) :
    ∃ a ∈ S, ¬ IsTurning a ∧ ∀ w, ¬ IsStraight w a := by
  by_contra! h
  refine hSb ⟨h0, fun a ha ha' => ?_⟩
  obtain ⟨w, hw⟩ := h a ha ha'
  obtain ⟨k, hk, hka⟩ := hS a ha ha'
  exact H.eq_of_isStraight hw hu hk hka ▸ hw

/-- Each line of a family that is no bundle may be replaced by one that is not straight. -/
theorem exists_mixedSlopes_subset (hu : IsCoprime (u 0) (u 1))
    (hS : ∀ a ∈ S, ¬ IsTurning a → ∃ k : ℤ, 0 < k ∧ IsLine (k • u) a)
    (hSb : ¬ IsBundle IsStraight IsTurning u S) (ha : a ∈ S) (ha' : ¬ IsTurning a) :
    ∃ b ∈ S, ¬ IsTurning b ∧ (∀ w, ¬ IsStraight w b) ∧
      mixedSlopes ray {a} ⊆ mixedSlopes ray {b} := by
  by_cases h : ∃ w, IsStraight w a
  · obtain ⟨w, hw⟩ := h
    obtain ⟨k, hk, hka⟩ := hS a ha ha'
    obtain ⟨b, hb, hb', hb''⟩ := H.exists_not_isStraight hu ⟨a, ha, ha'⟩ hS hSb
    obtain ⟨l, hl, hlb⟩ := hS b hb hb'
    obtain rfl := H.eq_of_isStraight hw hu hk hka
    refine ⟨b, hb, hb', hb'', ?_⟩
    rw [H.mixedSlopes_of_isBundle (isBundle_singleton hw ha'), singleton_subset_iff]
    exact H.slope_mem_mixedSlopes hu fun c hc => ⟨l, eq_of_mem_singleton hc ▸ hlb⟩
  · push Not at h
    exact ⟨a, ha, ha', h, Subset.rfl⟩

/-- Two lines whose slopes are separated pass with one sign. -/
theorem exists_isOneWay_of_disjoint (ha : IsLine d a) (ha' : ¬ IsTurning a) (hb : IsLine e b)
    (hb' : IsGood b)
    (h : Disjoint (closure (mixedSlopes ray {a})) (closure (mixedSlopes ray {b}))) :
    ∃ ε, IsOneWay ε {a} {b} := by
  have h' := h.mono subset_closure subset_closure
  by_cases hw : ∃ w, IsStraight w a
  · obtain ⟨w, hw⟩ := hw
    rw [H.mixedSlopes_of_isBundle (isBundle_singleton hw ha'), disjoint_singleton_left] at h'
    exact (H.exists_isOneWay_iff_of_isBundle (isBundle_singleton hw ha')).2 h'
  by_cases hw' : ∃ w, IsStraight w b
  · obtain ⟨w, hw'⟩ := hw'
    have hT := isBundle_singleton hw' (H.isGood hb hb').2
    rw [H.mixedSlopes_of_isBundle hT, disjoint_singleton_right] at h'
    obtain ⟨ε, hε⟩ := (H.exists_isOneWay_iff_of_isBundle hT).2 h'
    exact ⟨_, hε.symm H⟩
  · push Not at hw hw'
    exact (H.exists_isOneWay_iff ha hw ha' hb hb' hw').2 h

/-- Passages of two families whose classes are positive multiples of two directions. -/
theorem exists_isOneWay_iff_of_pos (hSf : S.Finite) (hTf : T.Finite)
    (hu : IsCoprime (u 0) (u 1)) (hv : IsCoprime (v 0) (v 1)) (huv : cross u v ≠ 0)
    (hS : ∀ a ∈ S, ¬ IsTurning a → ∃ k : ℤ, 0 < k ∧ IsLine (k • u) a)
    (hT : ∀ b ∈ T, ¬ IsTurning b → ∃ k : ℤ, 0 < k ∧ IsLine (k • v) b)
    (hS0 : ∃ a ∈ S, ¬ IsTurning a) (hT0 : ∃ b ∈ T, ¬ IsTurning b)
    (hgood : ∀ b ∈ T, IsGood b) (hSb : ¬ IsBundle IsStraight IsTurning u S)
    (hTb : ¬ IsBundle IsStraight IsTurning v T) :
    (∃ ε, IsOneWay ε S T) ↔
      Disjoint (closure (mixedSlopes ray S)) (closure (mixedSlopes ray T)) := by
  obtain ⟨γ, hγ⟩ := exists_units_pos huv
  have hp {a b} (ha : a ∈ S) (ha' : ¬ IsTurning a) (hb : b ∈ T) (hb' : ¬ IsTurning b) :
      Passes γ a b := by
    obtain ⟨k, hk, hka⟩ := hS a ha ha'
    obtain ⟨l, hl, hlb⟩ := hT b hb hb'
    exact H.passes_of_cross_pos hka hlb
      ((cross_smul_left_pos hk).2 ((cross_smul_right_pos hl).2 hγ))
  rw [H.mixedSlopes_eq_biUnion hS0 hS, H.mixedSlopes_eq_biUnion hT0 hT,
    (hSf.subset (sep_subset _ _)).closure_biUnion, (hTf.subset (sep_subset _ _)).closure_biUnion]
  simp only [disjoint_iUnion_left, disjoint_iUnion_right]
  constructor
  · rintro ⟨ε, hε⟩ b ⟨hb, hb'⟩ a ⟨ha, ha'⟩
    obtain ⟨a₁, ha₁, ha₁', ha₁'', hsub⟩ := H.exists_mixedSlopes_subset hu hS hSb ha ha'
    obtain ⟨b₁, hb₁, hb₁', hb₁'', hsub'⟩ := H.exists_mixedSlopes_subset hv hT hTb hb hb'
    obtain ⟨k, -, hka⟩ := hS a₁ ha₁ ha₁'
    obtain ⟨l, -, hlb⟩ := hT b₁ hb₁ hb₁'
    have hp₁ := hp ha₁ ha₁' hb₁ hb₁'
    obtain rfl := hε.1 a₁ ha₁ b₁ hb₁ γ hp₁
    exact ((H.exists_isOneWay_iff hka ha₁'' ha₁' hlb (hgood b₁ hb₁) hb₁'').1
      ⟨γ, hε.singleton ha₁ hb₁ hp₁⟩).mono (closure_mono hsub) (closure_mono hsub')
  · intro h
    obtain ⟨a, ha, ha'⟩ := hS0
    obtain ⟨b, hb, hb'⟩ := hT0
    refine ⟨γ, fun a ha b hb σ hσ => ?_, a, ha, b, hb, hp ha ha' hb hb'⟩
    have ha' : ¬ IsTurning a := fun h => H.not_passes_of_isTurning h hσ
    have hb' : ¬ IsTurning b := fun h => H.not_passes_of_isTurning h (σ := -σ)
      (by simpa using H.passes_symm.1 hσ)
    obtain ⟨k, -, hka⟩ := hS a ha ha'
    obtain ⟨l, -, hlb⟩ := hT b hb hb'
    obtain ⟨ε, hε⟩ := H.exists_isOneWay_of_disjoint hka ha' hlb (hgood b hb)
      (h b ⟨hb, hb'⟩ a ⟨ha, ha'⟩)
    exact (hε.1 a rfl b rfl σ hσ).trans (hε.1 a rfl b rfl γ (hp ha ha' hb hb')).symm

/-- **Passages of two sets of lines**, whose classes are parallel in each set. -/
theorem exists_isOneWay_iff_disjoint (hS : S.Finite) (hT : T.Finite)
    (hu : IsCoprime (u 0) (u 1)) (hv : IsCoprime (v 0) (v 1))
    (hS' : ∀ a ∈ S, ∃ k : ℤ, IsLine (k • u) a) (hT' : ∀ b ∈ T, ∃ k : ℤ, IsLine (k • v) b)
    (hgood : ∀ b ∈ T, IsGood b) (hSb : ∀ w, ¬ IsBundle IsStraight IsTurning w S)
    (hTb : ∀ w, ¬ IsBundle IsStraight IsTurning w T) :
    (∃ ε, IsOneWay ε S T) ↔
      Disjoint (closure (mixedSlopes ray S)) (closure (mixedSlopes ray T)) := by
  have key {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (huv : cross u v ≠ 0)
      (hSx : ∀ a ∈ S, ¬ IsTurning a → ∃ k : ℤ, 0 < k * x ∧ IsLine (k • u) a)
      (hTy : ∀ b ∈ T, ¬ IsTurning b → ∃ k : ℤ, 0 < k * y ∧ IsLine (k • v) b)
      (hS0 : ∃ a ∈ S, ¬ IsTurning a) (hT0 : ∃ b ∈ T, ¬ IsTurning b) :
      (∃ ε, IsOneWay ε S T) ↔
        Disjoint (closure (mixedSlopes ray S)) (closure (mixedSlopes ray T)) := by
    obtain ⟨σ, hσ⟩ := exists_units_smul hx hSx
    obtain ⟨τ, hτ⟩ := exists_units_smul hy hTy
    refine H.exists_isOneWay_iff_of_pos hS hT (isCoprime_units_smul hu σ)
      (isCoprime_units_smul hv τ) ?_ hσ hτ hS0 hT0 hgood (hSb _) (hTb _)
    rw [cross_smul_left, cross_smul_right]
    exact mul_ne_zero σ.ne_zero (mul_ne_zero τ.ne_zero huv)
  constructor
  · rintro ⟨ε, hε⟩
    obtain ⟨a₀, ha₀, b₀, hb₀, hp⟩ := id hε.2
    obtain ⟨k₀, hk₀⟩ := hS' a₀ ha₀
    obtain ⟨l₀, hl₀⟩ := hT' b₀ hb₀
    have h0 := H.cross_ne_zero hε ha₀ hb₀ hk₀ hl₀ hp
    rw [cross_smul_left, cross_smul_right] at h0
    have huv := right_ne_zero_of_mul (right_ne_zero_of_mul h0)
    have hk := left_ne_zero_of_mul h0
    have hl := left_ne_zero_of_mul (right_ne_zero_of_mul h0)
    have hTy (b) (hb : b ∈ T) (_ : ¬ IsTurning b) :
        ∃ l : ℤ, 0 < l * (ε * k₀ * cross u v) ∧ IsLine (l • v) b := by
      obtain ⟨l, hlb⟩ := hT' b hb
      have hl : l ≠ 0 := left_ne_zero_of_smul (H.isGood hlb (hgood b hb)).1
      have h := H.cross_pos hε ha₀ hb hk₀ hlb (by
        rw [cross_smul_left, cross_smul_right]
        exact mul_ne_zero hk (mul_ne_zero hl huv))
      rw [cross_smul_left, cross_smul_right] at h
      exact ⟨l, by linarith, hlb⟩
    have hy : (ε : ℤ) * k₀ * cross u v ≠ 0 := mul_ne_zero (mul_ne_zero ε.ne_zero hk) huv
    have hT0 : ∃ b ∈ T, ¬ IsTurning b := ⟨b₀, hb₀, (H.isGood hl₀ (hgood b₀ hb₀)).2⟩
    obtain ⟨τ, hτ⟩ := exists_units_smul hy hTy
    obtain ⟨b, hb, -, hb'⟩ := H.exists_not_isStraight (isCoprime_units_smul hv τ) hT0 hτ (hTb _)
    obtain ⟨l, hlb⟩ := hT' b hb
    refine (key (mul_ne_zero (mul_ne_zero ε.ne_zero hl) huv) hy huv (fun a ha ha' => ?_) hTy
      ⟨a₀, ha₀, fun h => H.not_passes_of_isTurning h hp⟩ hT0).1 ⟨ε, hε⟩
    obtain ⟨k, hka⟩ := hS' a ha
    have hk : k ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hka
      obtain ⟨σ, hσ⟩ := H.exists_passes hka ha' hlb (hgood b hb) hb'
      exact H.cross_ne_zero hε ha hb hka hlb hσ (by simp [cross])
    have h := H.cross_pos hε ha hb₀ hka hl₀ (by
      rw [cross_smul_left, cross_smul_right]
      exact mul_ne_zero hk (mul_ne_zero hl huv))
    rw [cross_smul_left, cross_smul_right] at h
    exact ⟨k, by linarith, hka⟩
  · intro h
    have hvS : slope v ∉ closure (mixedSlopes ray S) :=
      disjoint_right.1 h (subset_closure (H.slope_mem_mixedSlopes hv hT'))
    have huT : slope u ∉ closure (mixedSlopes ray T) :=
      disjoint_left.1 h (subset_closure (H.slope_mem_mixedSlopes hu hS'))
    have huv : cross u v ≠ 0 := fun h0 => hvS (subset_closure
      ((slope_eq_slope_iff (ne_zero_of_isCoprime hu) (ne_zero_of_isCoprime hv)).2 h0 ▸
        H.slope_mem_mixedSlopes hu hS'))
    obtain ⟨w, hw, hvw, hwS⟩ := exists_slope_notMem isClosed_closure hv hvS
    obtain ⟨α, hα⟩ := H.exists_isOneWay_ray hv fun h => hvS (subset_closure h)
    obtain ⟨β, hβ⟩ := H.exists_isOneWay_ray hw fun h => hwS (subset_closure h)
    obtain ⟨γ, hγ⟩ := H.exists_isOneWay_ray hu fun h => huT (subset_closure h)
    have hvu : cross v u ≠ 0 := cross_swap u v ▸ neg_ne_zero.2 huv
    refine (key (mul_ne_zero α.ne_zero huv) (mul_ne_zero γ.ne_zero hvu) huv (fun a ha ha' => ?_)
      (fun b hb _ => ?_) ?_ ?_).2 h
    · obtain ⟨k, hka⟩ := hS' a ha
      have hk : k ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hka
        obtain ⟨σ, hσ | hσ⟩ := H.exists_passes_ray hka ha' hv hw hvw
        · exact H.cross_ne_zero hα ha rfl hka (H.isLine_ray hv) hσ (by simp [cross])
        · exact H.cross_ne_zero hβ ha rfl hka (H.isLine_ray hw) hσ (by simp [cross])
      have h := H.cross_pos hα ha rfl hka (H.isLine_ray hv)
        (cross_smul_left k u v ▸ mul_ne_zero hk huv)
      rw [cross_smul_left] at h
      exact ⟨k, by linarith, hka⟩
    · obtain ⟨l, hlb⟩ := hT' b hb
      have hl : l ≠ 0 := left_ne_zero_of_smul (H.isGood hlb (hgood b hb)).1
      have h := H.cross_pos hγ hb rfl hlb (H.isLine_ray hu)
        (cross_smul_left l v u ▸ mul_ne_zero hl hvu)
      rw [cross_smul_left] at h
      exact ⟨l, by linarith, hlb⟩
    · obtain ⟨-, a, ha, _, -, hp⟩ := hα
      exact ⟨a, ha, fun h => H.not_passes_of_isTurning h hp⟩
    · obtain ⟨-, b, hb, _, -, hp⟩ := hγ
      exact ⟨b, hb, fun h => H.not_passes_of_isTurning h hp⟩

end IsGeometry

end FurtherProofs.GraphManifold.Words
