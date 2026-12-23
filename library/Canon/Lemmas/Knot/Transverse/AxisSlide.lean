/-
Sliding the clockwise edges of a clear transverse polygon to the other side of the axis.
-/
import Canon.Lemmas.Knot.Transverse.NearClass
import Canon.Lemmas.Knot.Transverse.Bend
import Canon.Lemmas.Knot.Polygon.Subdivision

/-!
# Sliding to the axis

When no horizontal segment from the axis to a clockwise edge meets the rest of a transverse
polygon, every short piece of such an edge can be pulled over the axis: its midpoint slides
linearly to a point of the axis at a height between those of its ends, a different height for
every piece, and then a little beyond.  All edges then run counterclockwise.

* `Knot.IsTransPath.exists_axis_bends`: the slide, as bends of the pieces.
* `Knot.IsTransPath.exists_counterclockwise`: the resulting polygon.
-/

open scoped InnerProductSpace Manifold

open PolyLink

noncomputable section

namespace Knot

variable {n : ℕ}

/-- Values can be chosen in given open intervals, different for different indices. -/
theorem exists_injOn_mem_Ioo {ι : Type*} (S : Finset ι) (lo hi : ι → ℝ)
    (h : ∀ x ∈ S, lo x < hi x) :
    ∃ f : ι → ℝ, Set.InjOn f S ∧ ∀ x ∈ S, f x ∈ Set.Ioo (lo x) (hi x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨f, hf, hfm⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨y, hy, hyS⟩ := ((Set.Ioo_infinite (h a (Finset.mem_insert_self a S))).sdiff
      ((S.finite_toSet).image f)).nonempty
    refine ⟨Function.update f a y, ?_, fun x hx => ?_⟩
    · intro x hx x' hx' he
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx hx'
      rcases hx with rfl | hx <;> rcases hx' with rfl | hx'
      · rfl
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hx' ha)] at he
        exact (hyS ⟨x', hx', he.symm⟩).elim
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hx ha)] at he
        exact (hyS ⟨x, hx, he⟩).elim
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hx ha),
          Function.update_of_ne (ne_of_mem_of_not_mem hx' ha)] at he
        exact hf hx hx' he
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [Function.update_self]
        exact hy
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hx ha)]
        exact hfm x hx

/-- A point of the segment from `A` to a point between `E` and `P` is a combination of `P` with a
point of the segment from `A` to `E`. -/
theorem exists_cone_combination {V : Type*} [AddCommGroup V] [Module ℝ V] (A E P : V) {t u : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) (htu : 0 < t * u) :
    ∃ σ ∈ Set.Ico (0 : ℝ) 1, ∃ ν ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • A + t • ((1 - u) • E + u • P) = σ • (A + ν • (E - A)) + (1 - σ) • P := by
  have hσ0 : 0 ≤ 1 - t * u := by nlinarith [ht.1, ht.2, hu.1, hu.2]
  refine ⟨1 - t * u, ⟨hσ0, by linarith⟩, t * (1 - u) / (1 - t * u),
    ⟨div_nonneg (mul_nonneg ht.1 (sub_nonneg.2 hu.2)) hσ0,
      div_le_one_of_le₀ (by nlinarith [ht.2]) hσ0⟩, ?_⟩
  have h1 : (1 - t * u) * (t * (1 - u) / (1 - t * u)) = t * (1 - u) := by
    rcases hσ0.eq_or_lt with h0 | h0
    · have : t * (1 - u) = 0 := by nlinarith [ht.1, ht.2, hu.1, hu.2]
      rw [this, zero_div, mul_zero]
    · field_simp
  have e : ∀ σ ν : ℝ, σ • (A + ν • (E - A)) = σ • A + (σ * ν) • (E - A) := fun σ ν => by module
  rw [e, h1]
  module

/-- The point of the axis at height `z`, moved by `ε` times `-(A + E)` horizontally. -/
def axisVertex (A E : R3) (ε z : ℝ) : R3 := !₂[-ε * (A 0 + E 0), -ε * (A 1 + E 1), z]

/-- The fraction `k / (2 M)`: the `k`-th of the break points that cut a gap into `2 M` equal
halves of pieces. -/
def halfFraction (M k : ℕ) : ℝ := k / (2 * M)

/-- The break points that cut every gap of `B` into `2 M` equal parts. -/
def halvedBreaks (B : Set ℝ) (M : ℕ) : Set ℝ :=
  {x | ∃ a b, IsGap B a b ∧ ∃ k < 2 * M, x = a + halfFraction M k * (b - a)}

/-- The piece `l` of the gap from `a` to `b`, cut into `M` equal pieces. -/
def pieceInterval (M : ℕ) (a b : ℝ) (l : ℕ) : Set ℝ :=
  Set.Icc (a + halfFraction M (2 * l) * (b - a)) (a + halfFraction M (2 * l + 2) * (b - a))

theorem halfFraction_zero (M : ℕ) : halfFraction M 0 = 0 := by simp [halfFraction]

theorem halfFraction_two_mul {M : ℕ} (hM : 0 < M) : halfFraction M (2 * M) = 1 := by
  simp only [halfFraction]
  push_cast
  exact div_self (by positivity)

theorem halfFraction_succ (M k : ℕ) :
    halfFraction M (k + 1) = halfFraction M k + 1 / (2 * M) := by
  simp only [halfFraction]
  push_cast
  ring

theorem halfFraction_lt {M : ℕ} (hM : 0 < M) {k l : ℕ} (hkl : k < l) :
    halfFraction M k < halfFraction M l :=
  div_lt_div_of_pos_right (by exact_mod_cast hkl) (by positivity)

theorem halfFraction_le (M : ℕ) {k l : ℕ} (hkl : k ≤ l) : halfFraction M k ≤ halfFraction M l :=
  div_le_div_of_nonneg_right (by exact_mod_cast hkl) (by positivity)

theorem halfFraction_mem {M : ℕ} (hM : 0 < M) {k : ℕ} (hk : k ≤ 2 * M) :
    halfFraction M k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by rw [← halfFraction_zero M]; exact halfFraction_le M (Nat.zero_le k),
    by rw [← halfFraction_two_mul hM]; exact halfFraction_le M hk⟩

/-- The halved break points and their gaps. -/
theorem isBreakSet_halvedBreaks {B : Set ℝ} {γ : ℝ} (hB : IsBreakSet B γ) {M : ℕ} (hM : 0 < M) :
    IsBreakSet (halvedBreaks B M) (1 / (2 * M) * γ) ∧ B ⊆ halvedBreaks B M ∧
      (∀ a b, IsGap B a b → ∀ k < 2 * M, IsGap (halvedBreaks B M)
        (a + halfFraction M k * (b - a)) (a + halfFraction M (k + 1) * (b - a))) ∧
      ∀ x y, IsGap (halvedBreaks B M) x y → ∃ a b, IsGap B a b ∧ ∃ k < 2 * M,
        x = a + halfFraction M k * (b - a) ∧ y = a + halfFraction M (k + 1) * (b - a) := by
  obtain ⟨B', h1, h2, hmem, h3, h4⟩ := hB.exists_subdivision (M := 2 * M) (by omega)
    (halfFraction_zero M) (halfFraction_two_mul hM)
    (fun k _ => halfFraction_lt hM (Nat.lt_succ_self k))
    (δ := 1 / (2 * M)) (by positivity) (fun k _ => by rw [halfFraction_succ]; linarith)
  obtain rfl : B' = halvedBreaks B M := Set.ext hmem
  exact ⟨h1, h2, h3, h4⟩

/-- `IsPieceLevels B q M z`: a height for every piece of a clockwise edge, strictly between those
of its ends, periodic, and different for pieces that are not translates of each other. -/
structure IsPieceLevels (B : Fin n → Set ℝ) (q : Fin n → ℝ → R3) (M : ℕ)
    (z : Fin n → ℝ → ℝ → ℕ → ℝ) : Prop where
  /-- The levels are periodic. -/
  periodic : ∀ i a b (k : ℤ) l,
    z i (a + k * (2 * Real.pi)) (b + k * (2 * Real.pi)) l = z i a b l
  /-- The level of a piece lies between the heights of its ends. -/
  mem : ∀ i a b l, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 → l < M →
    z i a b l ∈ Set.Ioo (q i (a + halfFraction M (2 * l) * (b - a)) 2)
      (q i (a + halfFraction M (2 * l + 2) * (b - a)) 2)
  /-- Different pieces have different levels. -/
  inj : ∀ i a b l i' a' b' l', IsGap (B i) a b → cross2 (q i a) (q i b) < 0 → l < M →
    IsGap (B i') a' b' → cross2 (q i' a') (q i' b') < 0 → l' < M → z i a b l = z i' a' b' l' →
    i = i' ∧ l = l' ∧ ∃ k : ℤ, a = a' + k * (2 * Real.pi) ∧ b = b' + k * (2 * Real.pi)

/-- `IsAxisPolygon B q M z ε p`: the family `p` follows `q`, except that on every piece of a
clockwise edge it passes `axisVertex` at the middle. -/
def IsAxisPolygon (B : Fin n → Set ℝ) (q : Fin n → ℝ → R3) (M : ℕ)
    (z : Fin n → ℝ → ℝ → ℕ → ℝ) (ε : ℝ) (p : Fin n → ℝ → R3) : Prop :=
  ∀ i a b, IsGap (B i) a b → ∀ k ≤ 2 * M,
    (cross2 (q i a) (q i b) < 0 → ∀ l, k = 2 * l + 1 → p i (a + halfFraction M k * (b - a)) =
      axisVertex (q i (a + halfFraction M (2 * l) * (b - a)))
        (q i (a + halfFraction M (2 * l + 2) * (b - a))) ε (z i a b l)) ∧
    (¬(cross2 (q i a) (q i b) < 0 ∧ Odd k) →
      p i (a + halfFraction M k * (b - a)) = q i (a + halfFraction M k * (b - a)))

namespace IsTransPath

variable {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- **Two lifted points.**  Let `U` and `U'` be points of clockwise edges of a clear family whose
heights are within `w` of the levels `z`, `z'`.  If the points at the fractions `σ`, `σ'`, with
`σ' ≤ σ`, of the segments to them from the points of the axis at these levels coincide, and the
height gap `g` exceeds `4 w`, then the heights and levels are in opposite order or equal: the
height of `U` minus that of `U'` and `z - z'` are not both negative and not both positive, and if
`U` and `U'` differ in height by `0` then `z = z'`. -/
theorem not_lifted_eq {U U' : R3} {σ σ' z z' w g : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1)
    (hσ' : σ' ∈ Set.Icc (0 : ℝ) σ) (hgap : g * (1 - σ' / σ) ≤ |U 2 - U' 2|) (hg : 4 * w < g)
    (hw : |U 2 - z| ≤ w) (hw' : |U' 2 - z'| ≤ w) (hzz : |z - z'| ≤ 2 * w)
    (heq : σ * U 2 + (1 - σ) * z = σ' * U' 2 + (1 - σ') * z') :
    ¬(U 2 - U' 2 ≤ 0 ∧ z < z') ∧ ¬(0 ≤ U 2 - U' 2 ∧ z' < z) := by
  rw [abs_le] at hw hw' hzz
  have hσ1 : 0 < 1 - σ' := by linarith [hσ'.2, hσ.2]
  have e : σ * (U 2 - U' 2) = (σ - σ') * (z - U' 2) + (1 - σ') * (z' - z) := by linarith
  have h1 : |z - U' 2| ≤ 3 * w := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |(σ - σ') * (z - U' 2)| ≤ (σ - σ') * (3 * w) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hσ'.2)]
    exact mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hσ'.2)
  rw [abs_le] at h2
  have h3 : g * (σ - σ') ≤ σ * |U 2 - U' 2| := by
    rcases hσ.1.eq_or_lt with h0 | h0
    · rw [← h0] at hσ'
      simp [← h0, le_antisymm hσ'.2 hσ'.1]
    · have := mul_le_mul_of_nonneg_left hgap h0.le
      rwa [show σ * (g * (1 - σ' / σ)) = g * (σ - σ') by field_simp] at this
  have h4 := mul_le_mul_of_nonneg_left hg.le (sub_nonneg.2 hσ'.2)
  have h5 : 0 ≤ w * (σ - σ') := mul_nonneg (by linarith) (sub_nonneg.2 hσ'.2)
  constructor <;> rintro ⟨hU, hz⟩
  · rw [abs_of_nonpos hU] at h3
    have := mul_pos hσ1 (sub_pos.2 hz)
    linarith
  · rw [abs_of_nonneg hU] at h3
    have := mul_pos hσ1 (sub_pos.2 hz)
    linarith

/-- A division point of an edge. -/
theorem apply_halfFraction (h : IsTransPath B γ μ C q) {M : ℕ} (hM : 0 < M) {i : Fin n} {a b : ℝ}
    (hg : IsGap (B i) a b) {k : ℕ} (hk : k ≤ 2 * M) :
    a + halfFraction M k * (b - a) ∈ Set.Icc a b ∧ ∀ m, q i (a + halfFraction M k * (b - a)) m =
      q i a m + halfFraction M k * (q i b m - q i a m) := by
  obtain ⟨hk0, hk1⟩ := halfFraction_mem hM hk
  have hd := sub_pos.2 hg.2.2.1
  have hx : a + halfFraction M k * (b - a) ∈ Set.Icc a b := ⟨by nlinarith, by nlinarith⟩
  refine ⟨hx, fun m => ?_⟩
  rw [h.apply_of_gap' hg hx, add_sub_cancel_left, mul_div_assoc, div_self hd.ne', mul_one]

/-- The height rises along a clockwise edge. -/
theorem rise_pos (h : IsTransPath B γ μ C q) {i : Fin n} {a b : ℝ} (hg : IsGap (B i) a b)
    (hab : cross2 (q i a) (q i b) < 0) :
    0 < q i b 2 - q i a 2 ∧ q i b 2 - q i a 2 ≤ C * (2 * Real.pi) := by
  have h1 := h.rate i a b hg
  have h2 := mul_pos h.rate_pos (sub_pos.2 hg.2.2.1)
  unfold contactIncrement at h1
  refine ⟨by linarith, ?_⟩
  have h3 := (le_abs_self _).trans ((abs_apply_le_norm (q i b - q i a) 2).trans
    (h.speed i a b hg))
  simp only [PiLp.sub_apply] at h3
  exact h3.trans
    (mul_le_mul_of_nonneg_left (by linarith [hg.le_two_pi (h.breaks i)]) h.speed_pos.le)

/-- Levels of the pieces exist. -/
theorem exists_isPieceLevels (h : IsTransPath B γ μ C q) {M : ℕ} (hM : 0 < M) :
    ∃ z, IsPieceLevels B q M z := by
  classical
  set S : Finset (Fin n × ℝ × ℝ × ℕ) :=
    (Set.Finite.toFinset (Set.finite_iUnion fun i : Fin n => ((((h.breaks i).finite_gaps).prod
      (Finset.range M).finite_toSet).image fun p : (ℝ × ℝ) × ℕ => (i, p.1.1, p.1.2, p.2)))).filter
      fun x => cross2 (q x.1 x.2.1) (q x.1 x.2.2.1) < 0 with hS
  have hSmem : ∀ x, x ∈ S ↔ (IsGap (B x.1) x.2.1 x.2.2.1 ∧ x.2.1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      x.2.2.2 < M) ∧ cross2 (q x.1 x.2.1) (q x.1 x.2.2.1) < 0 := by
    intro x
    rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hx, hc'⟩
      obtain ⟨i, ⟨⟨a, b⟩, l⟩, ⟨⟨hg', ha⟩, hl⟩, rfl⟩ := Set.mem_iUnion.1 hx
      exact ⟨⟨hg', ha, by simpa using hl⟩, hc'⟩
    · rintro ⟨⟨hg', ha, hl⟩, hc'⟩
      exact ⟨Set.mem_iUnion.2 ⟨x.1, ((x.2.1, x.2.2.1), x.2.2.2),
        ⟨⟨hg', ha⟩, by simpa using hl⟩, rfl⟩, hc'⟩
  obtain ⟨f, hfinj, hfmem⟩ := exists_injOn_mem_Ioo S
    (fun x => q x.1 (x.2.1 + halfFraction M (2 * x.2.2.2) * (x.2.2.1 - x.2.1)) 2)
    (fun x => q x.1 (x.2.1 + halfFraction M (2 * x.2.2.2 + 2) * (x.2.2.1 - x.2.1)) 2) fun x hx => by
      obtain ⟨⟨hg', -, hl⟩, hc'⟩ := (hSmem x).1 hx
      rw [(h.apply_halfFraction hM hg' (by omega)).2, (h.apply_halfFraction hM hg' (by omega)).2]
      have h1 : halfFraction M (2 * x.2.2.2) < halfFraction M (2 * x.2.2.2 + 2) :=
        halfFraction_lt hM (by omega)
      have h2 := mul_lt_mul_of_pos_right h1 (h.rise_pos hg' hc').1
      linarith
  let key : Fin n → ℝ → ℝ → ℕ → Fin n × ℝ × ℝ × ℕ := fun i a b l =>
    (i, toIcoMod Real.two_pi_pos 0 a, toIcoMod Real.two_pi_pos 0 a + (b - a), l)
  have hmod : ∀ a : ℝ, ∃ k : ℤ, toIcoMod Real.two_pi_pos 0 a = a + k * (2 * Real.pi) := fun a =>
    ⟨-toIcoDiv Real.two_pi_pos 0 a, by rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring⟩
  let z : Fin n → ℝ → ℝ → ℕ → ℝ := fun i a b l => f (key i a b l)
  have hz : ∀ i a b l, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 → l < M →
      key i a b l ∈ S ∧ q i (a + halfFraction M (2 * l) * (b - a)) 2 < z i a b l ∧
        z i a b l < q i (a + halfFraction M (2 * l + 2) * (b - a)) 2 := by
    intro i a b l hg' hab hl
    obtain ⟨k, hk⟩ := hmod a
    have e : toIcoMod Real.two_pi_pos 0 a + (b - a) = b + k * (2 * Real.pi) := by rw [hk]; ring
    have hper : ∀ y, q i (y + k * (2 * Real.pi)) = q i y := fun y => (h.periodic i).int_mul k y
    have hmemS : key i a b l ∈ S := by
      rw [hSmem]
      have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 a
      rw [zero_add] at h1
      refine ⟨⟨?_, ⟨h1.1, h1.2.le⟩, hl⟩, ?_⟩
      · simp only [key]
        rw [e, hk]
        exact hg'.shift (h.breaks i) k
      · simp only [key]
        rw [e, hk, hper, hper]
        exact hab
    refine ⟨hmemS, ?_⟩
    have h2 := hfmem _ hmemS
    simp only [key, z] at h2 ⊢
    have e' : ∀ ν : ℝ, toIcoMod Real.two_pi_pos 0 a + ν * (toIcoMod Real.two_pi_pos 0 a + (b - a) -
        toIcoMod Real.two_pi_pos 0 a) = a + ν * (b - a) + k * (2 * Real.pi) := fun ν => by
      rw [hk]; ring
    rw [e', e', hper, hper] at h2
    exact h2
  refine ⟨z, fun i a b k l => ?_, fun i a b l hg' hab hl => (hz i a b l hg' hab hl).2,
    fun i a b l i' a' b' l' hg' hab hl hg'' hab' hl' he => ?_⟩
  · simp only [z, key]
    rw [← zsmul_eq_mul, toIcoMod_add_zsmul]
    congr 4
    ring
  · have h1 := hfinj (hz i a b l hg' hab hl).1 (hz i' a' b' l' hg'' hab' hl').1 he
    simp only [key, Prod.mk.injEq] at h1
    obtain ⟨hii, ha, hb, hll⟩ := h1
    obtain ⟨k, hk⟩ := hmod a
    obtain ⟨k', hk'⟩ := hmod a'
    exact ⟨hii, hll, k' - k, by push_cast; linarith, by push_cast; linarith⟩

/-- The polygon through the axis, or beyond it. -/
theorem exists_isAxisPolygon (h : IsTransPath B γ μ C q) {M : ℕ} (hM : 0 < M)
    {z : Fin n → ℝ → ℝ → ℕ → ℝ} (hz : IsPieceLevels B q M z) (ε : ℝ) :
    ∃ p : Fin n → ℝ → R3, (∀ i, Function.Periodic (p i) (2 * Real.pi)) ∧
      (∀ i, IsPLPath (halvedBreaks (B i) M) (1 / (2 * M) * γ) (p i)) ∧
        IsAxisPolygon B q M z ε p := by
  classical
  let W : Fin n → ℝ → ℝ → ℕ → R3 := fun i a b k =>
    if cross2 (q i a) (q i b) < 0 ∧ Odd k then
      axisVertex (q i (a + halfFraction M (k - 1) * (b - a)))
        (q i (a + halfFraction M (k + 1) * (b - a))) ε (z i a b (k / 2))
    else q i (a + halfFraction M k * (b - a))
  have hWper : ∀ i a b (l : ℤ) k,
      W i (a + l * (2 * Real.pi)) (b + l * (2 * Real.pi)) k = W i a b k := by
    intro i a b l k
    have hper : ∀ y, q i (y + l * (2 * Real.pi)) = q i y := fun y => (h.periodic i).int_mul l y
    have e : ∀ ν : ℝ, a + l * (2 * Real.pi) + ν * (b + l * (2 * Real.pi) - (a + l * (2 * Real.pi))) =
        a + ν * (b - a) + l * (2 * Real.pi) := fun ν => by ring
    simp only [W, e, hper, hz.periodic]
  have hex : ∀ i, ∃ p : ℝ → R3, Function.Periodic p (2 * Real.pi) ∧
      IsPLPath (halvedBreaks (B i) M) (1 / (2 * M) * γ) p ∧
      ∀ a b, IsGap (B i) a b → ∀ k ≤ 2 * M,
        p (a + halfFraction M k * (b - a)) = W i a b k := fun i => by
    refine (h.breaks i).exists_subdivided_path (by omega) (halfFraction_zero M)
      (halfFraction_two_mul hM) (fun k _ => halfFraction_lt hM (Nat.lt_succ_self k))
      (isBreakSet_halvedBreaks (h.breaks i) hM).1 (fun x => Iff.rfl) (p := q i) (hWper i)
      (fun a b _ => by simp [W, halfFraction_zero]) (fun a b _ => ?_)
    simp [W, halfFraction_two_mul hM, Nat.not_odd_iff_even.2 (even_two_mul M)]
  choose p hper hpl hval using hex
  refine ⟨p, hper, hpl, fun i a b hg k hk => ⟨fun hab l hl => ?_, fun hk' => ?_⟩⟩
  · subst hl
    rw [hval i a b hg _ hk]
    simp only [W]
    rw [if_pos ⟨hab, odd_two_mul_add_one l⟩, show (2 * l + 1) / 2 = l by omega]
    simp
  · rw [hval i a b hg k hk]
    simp only [W]
    rw [if_neg hk']

/-- The edges of the polygon through the axis, and of the one beyond it. -/
theorem axisPolygon_gap (h : IsTransPath B γ μ C q) {M : ℕ} (hM : 0 < M)
    (hne : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0)
    {z : Fin n → ℝ → ℝ → ℕ → ℝ} (hz : IsPieceLevels B q M z) {ε : ℝ} {p : Fin n → ℝ → R3}
    (hp : IsAxisPolygon B q M z ε p) {i : Fin n} {x y : ℝ}
    (hxy : IsGap (halvedBreaks (B i) M) x y) :
    (ε = 0 → 0 < contactIncrement (p i x) (p i y) ∧ (p i x = q i x ∨ p i y = q i y)) ∧
      (0 < ε → 0 < cross2 (p i x) (p i y)) := by
  obtain ⟨a, b, hg, k, hk, rfl, rfl⟩ := (isBreakSet_halvedBreaks (h.breaks i) hM).2.2.2 x y hxy
  have hd := sub_pos.2 hg.2.2.1
  by_cases hab : cross2 (q i a) (q i b) < 0
  · obtain ⟨l, hl⟩ : ∃ l, k = 2 * l ∨ k = 2 * l + 1 := ⟨k / 2, by omega⟩
    obtain ⟨hxA, -⟩ := h.apply_halfFraction hM hg (k := 2 * l) (by omega)
    obtain ⟨hxE, -⟩ := h.apply_halfFraction hM hg (k := 2 * l + 2) (by omega)
    have hc' : cross2 (q i (a + halfFraction M (2 * l) * (b - a)))
        (q i (a + halfFraction M (2 * l + 2) * (b - a))) < 0 := by
      rw [h.cross2_of_gap hg hxA hxE]
      refine mul_neg_of_pos_of_neg (div_pos ?_ hd) hab
      linarith [mul_lt_mul_of_pos_right (halfFraction_lt hM (show 2 * l < 2 * l + 2 by omega)) hd]
    obtain ⟨hz1, hz2⟩ := hz.mem i a b l hg hab (by omega)
    rcases hl with rfl | rfl
    · rw [(hp i a b hg _ hk.le).2 fun h' => Nat.not_odd_iff_even.2 (even_two_mul l) h'.2,
        (hp i a b hg (2 * l + 1) hk).1 hab l rfl]
      refine ⟨fun he => ⟨?_, Or.inl rfl⟩, fun he => ?_⟩
      · subst he
        simp [contactIncrement, cross2, axisVertex]
        linarith
      · simp only [cross2] at hc' ⊢
        simp [axisVertex]
        nlinarith
    · rw [(hp i a b hg (2 * l + 1) hk.le).1 hab l rfl, show 2 * l + 1 + 1 = 2 * l + 2 by ring,
        (hp i a b hg (2 * l + 2) (by omega)).2
          fun h' => Nat.not_odd_iff_even.2 ⟨l + 1, by ring⟩ h'.2]
      refine ⟨fun he => ⟨?_, Or.inr rfl⟩, fun he => ?_⟩
      · subst he
        simp [contactIncrement, cross2, axisVertex]
        linarith
      · simp only [cross2] at hc' ⊢
        simp [axisVertex]
        nlinarith
  · rw [(hp i a b hg k hk.le).2 fun h' => hab h'.1, (hp i a b hg (k + 1) hk).2 fun h' => hab h'.1]
    obtain ⟨hx, -⟩ := h.apply_halfFraction hM hg hk.le
    obtain ⟨hy, -⟩ := h.apply_halfFraction hM hg (k := k + 1) hk
    have hfrac := div_pos (sub_pos.2 hxy.2.2.1) hd
    rw [h.cross2_of_gap hg hx hy, h.contactIncrement_of_gap hg hx hy]
    exact ⟨fun _ => ⟨mul_pos hfrac (lt_of_lt_of_le (mul_pos h.rate_pos hd) (h.rate i a b hg)),
      Or.inl rfl⟩, fun _ => mul_pos hfrac ((not_lt.1 hab).lt_of_ne (hne i a b hg).symm)⟩

/-- Every point of the deformation to the axis is a point of the polygon or lies over a piece of a
clockwise edge. -/
theorem eq_or_lifted (h : IsTransPath B γ μ C q) {M : ℕ} (hM : 0 < M)
    {z : Fin n → ℝ → ℝ → ℕ → ℝ} {p : Fin n → ℝ → R3} (hp : IsAxisPolygon B q M z 0 p)
    (hpl : ∀ i, IsPLPath (halvedBreaks (B i) M) (1 / (2 * M) * γ) (p i)) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) (x : ℝ) :
    (1 - u) • q i x + u • p i x = q i x ∨
      ∃ a b l, IsGap (B i) a b ∧ cross2 (q i a) (q i b) < 0 ∧ l < M ∧ x ∈ pieceInterval M a b l ∧
        ∃ s ∈ pieceInterval M a b l, ∃ σ ∈ Set.Ico (0 : ℝ) 1, (1 - u) • q i x + u • p i x =
          σ • q i s + (1 - σ) • EuclideanSpace.single 2 (z i a b l) := by
  obtain ⟨hB', hsub, -, hgaps⟩ := isBreakSet_halvedBreaks (h.breaks i) hM
  obtain ⟨x₀, y₀, hxy, hx₀, hy₀⟩ := hB'.exists_gap x
  obtain ⟨a, b, hg', k, hk, rfl, rfl⟩ := hgaps x₀ y₀ hxy
  have hq0 : IsPLPath (halvedBreaks (B i) M) (1 / (2 * M) * γ) (q i) :=
    (h.pl i).superset hsub hB'.gap
  have hlen := sub_pos.2 hxy.2.2.1
  set τ := (x - (a + halfFraction M k * (b - a))) /
    (a + halfFraction M (k + 1) * (b - a) - (a + halfFraction M k * (b - a))) with hτdef
  have hτ : τ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hlen.le, (div_le_one hlen).2 (by linarith)⟩
  have hs : ∀ ν ∈ Set.Icc (0 : ℝ) 1, q i (a + halfFraction M k * (b - a) +
      ν * (a + halfFraction M (k + 1) * (b - a) - (a + halfFraction M k * (b - a)))) =
      q i (a + halfFraction M k * (b - a)) + ν • (q i (a + halfFraction M (k + 1) * (b - a)) -
        q i (a + halfFraction M k * (b - a))) := fun ν hν => by
    rw [hq0.2 _ _ hxy.2.2.1 hxy.2.2.2 _ ⟨le_add_of_nonneg_right (mul_nonneg hν.1 hlen.le),
      by linarith [mul_le_mul_of_nonneg_right hν.2 hlen.le]⟩, add_sub_cancel_left, mul_div_assoc,
      div_self hlen.ne', mul_one]
  rw [hq0.2 _ _ hxy.2.2.1 hxy.2.2.2 x ⟨hx₀, hy₀.le⟩,
    (hpl i).2 _ _ hxy.2.2.1 hxy.2.2.2 x ⟨hx₀, hy₀.le⟩, ← hτdef]
  by_cases hab : cross2 (q i a) (q i b) < 0
  swap
  · left
    rw [(hp i a b hg' k hk.le).2 fun h' => hab h'.1, (hp i a b hg' (k + 1) hk).2 fun h' => hab h'.1]
    module
  obtain ⟨l, hl⟩ : ∃ l, k = 2 * l ∨ k = 2 * l + 1 := ⟨k / 2, by omega⟩
  have hd := sub_pos.2 hg'.2.2.1
  have hP : ∀ A E : R3, axisVertex A E 0 (z i a b l) = EuclideanSpace.single 2 (z i a b l) := by
    intro A E
    ext m
    fin_cases m <;> simp [axisVertex]
  have hmid1 := mul_le_mul_of_nonneg_right (halfFraction_le M (show 2 * l ≤ k by omega)) hd.le
  have hmid2 := mul_le_mul_of_nonneg_right
    (halfFraction_le M (show k + 1 ≤ 2 * l + 2 by omega)) hd.le
  have hxp : x ∈ pieceInterval M a b l := ⟨by linarith, by linarith⟩
  have hsp : ∀ ν ∈ Set.Icc (0 : ℝ) 1, a + halfFraction M k * (b - a) +
      ν * (a + halfFraction M (k + 1) * (b - a) - (a + halfFraction M k * (b - a))) ∈
        pieceInterval M a b l := fun ν hν =>
    ⟨by linarith [mul_nonneg hν.1 hlen.le], by linarith [mul_le_mul_of_nonneg_right hν.2 hlen.le]⟩
  rcases hl with rfl | rfl
  · rw [(hp i a b hg' _ hk.le).2 fun h' => Nat.not_odd_iff_even.2 (even_two_mul l) h'.2,
      (hp i a b hg' (2 * l + 1) hk).1 hab l rfl, hP]
    set A := q i (a + halfFraction M (2 * l) * (b - a))
    set E := q i (a + halfFraction M (2 * l + 1) * (b - a))
    set P := EuclideanSpace.single (2 : Fin 3) (z i a b l)
    have e : (1 - u) • (A + τ • (E - A)) + u • (A + τ • (P - A)) =
        (1 - τ) • A + τ • ((1 - u) • E + u • P) := by module
    rw [e]
    rcases (mul_nonneg hτ.1 hu.1).eq_or_lt with h0 | h0
    · left
      rcases mul_eq_zero.1 h0.symm with h' | h' <;> rw [h'] <;> module
    · obtain ⟨σ, hσ, ν, hν, he⟩ := exists_cone_combination A E P hτ hu h0
      refine Or.inr ⟨a, b, l, hg', hab, by omega, hxp, _, hsp ν hν, σ, hσ, ?_⟩
      rw [he, hs ν hν]
  · rw [(hp i a b hg' (2 * l + 1) hk.le).1 hab l rfl,
      (hp i a b hg' (2 * l + 1 + 1) hk).2
        fun h' => Nat.not_odd_iff_even.2 ⟨l + 1, by ring⟩ h'.2, hP]
    set A := q i (a + halfFraction M (2 * l + 1) * (b - a))
    set E := q i (a + halfFraction M (2 * l + 1 + 1) * (b - a))
    set P := EuclideanSpace.single (2 : Fin 3) (z i a b l)
    have e : (1 - u) • (A + τ • (E - A)) + u • (P + τ • (E - P)) =
        (1 - (1 - τ)) • E + (1 - τ) • ((1 - u) • A + u • P) := by module
    rw [e]
    have hτ' : 1 - τ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    rcases (mul_nonneg hτ'.1 hu.1).eq_or_lt with h0 | h0
    · left
      rcases mul_eq_zero.1 h0.symm with h' | h'
      · rw [show τ = 1 by linarith]
        module
      · rw [h']
        module
    · obtain ⟨σ, hσ, ν, hν, he⟩ := exists_cone_combination E A P hτ' hu h0
      refine Or.inr ⟨a, b, l, hg', hab, by omega, hxp, _,
        hsp (1 - ν) ⟨by linarith [hν.2], by linarith [hν.1]⟩, σ, hσ, ?_⟩
      rw [he, hs (1 - ν) ⟨by linarith [hν.2], by linarith [hν.1]⟩]
      module

/-- The height over a piece stays close to its level. -/
theorem abs_sub_level_le (h : IsTransPath B γ μ C q) {M : ℕ} (hM : 0 < M)
    {z : Fin n → ℝ → ℝ → ℕ → ℝ} (hz : IsPieceLevels B q M z) {i : Fin n} {a b : ℝ} {l : ℕ} {s : ℝ}
    (hg : IsGap (B i) a b) (hab : cross2 (q i a) (q i b) < 0) (hl : l < M)
    (hs : s ∈ pieceInterval M a b l) :
    s ∈ Set.Icc a b ∧ |q i s 2 - z i a b l| ≤ C * (2 * Real.pi) / M := by
  obtain ⟨h1, h1v⟩ := h.apply_halfFraction hM hg (k := 2 * l) (by omega)
  obtain ⟨h2, h2v⟩ := h.apply_halfFraction hM hg (k := 2 * l + 2) (by omega)
  have hs' : s ∈ Set.Icc a b := ⟨h1.1.trans hs.1, hs.2.trans h2.2⟩
  refine ⟨hs', ?_⟩
  obtain ⟨hz1, hz2⟩ := hz.mem i a b l hg hab hl
  obtain ⟨hr, hrle⟩ := h.rise_pos hg hab
  have hd := sub_pos.2 hg.2.2.1
  rw [h.apply_of_gap' hg hs']
  rw [h1v] at hz1
  rw [h2v] at hz2
  have hlo : halfFraction M (2 * l) ≤ (s - a) / (b - a) := by
    rw [le_div_iff₀ hd]
    linarith [hs.1]
  have hhi : (s - a) / (b - a) ≤ halfFraction M (2 * l + 2) := by
    rw [div_le_iff₀ hd]
    linarith [hs.2]
  have := mul_le_mul_of_nonneg_right hlo hr.le
  have := mul_le_mul_of_nonneg_right hhi hr.le
  have hwid : (halfFraction M (2 * l + 2) - halfFraction M (2 * l)) * (q i b 2 - q i a 2) ≤
      C * (2 * Real.pi) / M := by
    rw [show halfFraction M (2 * l + 2) - halfFraction M (2 * l) = 1 / M by
      simp only [halfFraction]; push_cast; field_simp; ring, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hrle (by positivity)
  rw [abs_le]
  constructor <;> linarith

/-- The end of one piece is not above the beginning of a later one within `γ`, and the levels
are in the same order. -/
theorem level_lt (h : IsTransPath B γ μ C q) {M : ℕ} (hM : 0 < M)
    {z : Fin n → ℝ → ℝ → ℕ → ℝ} (hz : IsPieceLevels B q M z) {i : Fin n} {a b a' b' : ℝ} {l l' : ℕ}
    {s s' : ℝ} (hg : IsGap (B i) a b) (hab : cross2 (q i a) (q i b) < 0) (hl : l < M)
    (hg' : IsGap (B i) a' b') (hab' : cross2 (q i a') (q i b') < 0) (hl' : l' < M)
    (hs : s ∈ pieceInterval M a b l) (hs' : s' ∈ pieceInterval M a' b' l')
    (hlt : a < a' ∨ a = a' ∧ l < l') (hclose : s' - s < γ) :
    s ≤ s' ∧ z i a b l < z i a' b' l' := by
  obtain ⟨p1, p1v⟩ := h.apply_halfFraction hM hg (k := 2 * l + 2) (by omega)
  obtain ⟨p2, p2v⟩ := h.apply_halfFraction hM hg' (k := 2 * l') (by omega)
  obtain ⟨-, hz2⟩ := hz.mem i a b l hg hab hl
  obtain ⟨hz1', -⟩ := hz.mem i a' b' l' hg' hab' hl'
  rw [p1v] at hz2
  rw [p2v] at hz1'
  obtain ⟨hr1, -⟩ := h.rise_pos hg hab
  obtain ⟨hr2, -⟩ := h.rise_pos hg' hab'
  have hd := sub_pos.2 hg.2.2.1
  rcases hlt with hlt | ⟨rfl, hll⟩
  · have hba : b ≤ a' := not_lt.1 fun hcon => hg.notMem hg'.1 hlt hcon
    have hbeq : b = a' := hba.eq_or_lt.resolve_right fun hcon => by
      linarith [(h.breaks i).gap b hg.2.1 a' hg'.1 hcon, hs.2, p1.2, hs'.1, p2.1]
    refine ⟨by linarith [hs.2, p1.2, hs'.1, p2.1], ?_⟩
    have := mul_le_mul_of_nonneg_right (halfFraction_mem hM (show 2 * l + 2 ≤ 2 * M by omega)).2
      hr1.le
    have := mul_nonneg (halfFraction_mem hM (show 2 * l' ≤ 2 * M by omega)).1 hr2.le
    have hqb : q i b 2 = q i a' 2 := by rw [hbeq]
    linarith
  · obtain rfl : b = b' := hg.eq_of_left hg'
    have hle := halfFraction_le M (show 2 * l + 2 ≤ 2 * l' by omega)
    refine ⟨by linarith [hs.2, hs'.1, mul_le_mul_of_nonneg_right hle hd.le], ?_⟩
    have := mul_le_mul_of_nonneg_right hle hr1.le
    linarith

/-- Two lifted points of the deformation to the axis are equal only on one piece, at equal
parameters. -/
theorem eq_of_lifted (h : IsTransPath B γ μ C q) {M : ℕ} (hM : 0 < M)
    {z : Fin n → ℝ → ℝ → ℕ → ℝ} (hz : IsPieceLevels B q M z) {g c r₀ R : ℝ} (hg : 0 < g)
    (hr₀μ : r₀ ≤ μ / (4 * C ^ 2)) (hr₀γ : r₀ ≤ γ) (hR : ∀ i t, ‖q i t‖ ≤ R)
    (hgap : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 → ∀ s ∈ Set.Icc a b,
      ∀ j t, ∀ σ ∈ Set.Icc (0 : ℝ) 1, q j t 0 = σ * q i s 0 → q j t 1 = σ * q i s 1 →
        g * (1 - σ) ≤ |q j t 2 - q i s 2|)
    (hfar : FarSep q r₀ c) (hwg : 4 * (C * (2 * Real.pi) / M) < g)
    (hwc : 4 * (C * (2 * Real.pi) / M) + 8 * (C * (2 * Real.pi) / M) * R / g < c)
    {Q : Fin n → ℝ → R3}
    {γ' μ' C' : ℝ} (hQ : IsTransPath (fun i => halvedBreaks (B i) M) γ' μ' C' Q)
    {i j : Fin n} {x x' a b a' b' s s' σ σ' : ℝ} {l l' : ℕ}
    (hga : IsGap (B i) a b) (hab : cross2 (q i a) (q i b) < 0) (hl : l < M)
    (hx : x ∈ pieceInterval M a b l) (hs : s ∈ pieceInterval M a b l)
    (hga' : IsGap (B j) a' b') (hab' : cross2 (q j a') (q j b') < 0) (hl' : l' < M)
    (hx' : x' ∈ pieceInterval M a' b' l') (hs' : s' ∈ pieceInterval M a' b' l')
    (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hσ' : σ' ∈ Set.Icc (0 : ℝ) σ) (heqx : Q i x = Q j x')
    (heq : σ • q i s + (1 - σ) • EuclideanSpace.single 2 (z i a b l) =
      σ' • q j s' + (1 - σ') • EuclideanSpace.single 2 (z j a' b' l')) :
    i = j ∧ ∃ k : ℤ, x - x' = k * (2 * Real.pi) := by
  have hμ := h.rate_pos
  have hC := h.speed_pos
  set w := C * (2 * Real.pi) / M with hwdef
  have hw0 : 0 < w := by positivity
  -- equal pieces
  have hsame : ∀ k : ℤ, i = j → a = a' + k * (2 * Real.pi) → b = b' + k * (2 * Real.pi) → l = l' →
      i = j ∧ ∃ k : ℤ, x - x' = k * (2 * Real.pi) := by
    intro k hij ha hb hll
    subst hij hll
    refine ⟨rfl, k, ?_⟩
    have hx'' : x' + k * (2 * Real.pi) ∈ pieceInterval M a b l := by
      rw [ha, hb]
      constructor <;> linarith [hx'.1, hx'.2]
    have heq' : Q i x = Q i (x' + k * (2 * Real.pi)) := heqx.trans ((hQ.periodic i).int_mul k x').symm
    have hg1 := (isBreakSet_halvedBreaks (h.breaks i) hM).2.2.1 a b hga (2 * l) (by omega)
    have hg2 := (isBreakSet_halvedBreaks (h.breaks i) hM).2.2.1 a b hga (2 * l + 1) (by omega)
    rcases lt_trichotomy x (x' + k * (2 * Real.pi)) with hlt | he | hgt
    · exact absurd heq' (hQ.ne_of_two_gaps hg1 hg2 hx.1 hlt hx''.2)
    · linarith
    · exact absurd heq'.symm (hQ.ne_of_two_gaps hg1 hg2 hx''.1 hgt hx.2)
  have e0 := congrArg (fun p : R3 => p 0) heq
  have e1 := congrArg (fun p : R3 => p 1) heq
  have e2 := congrArg (fun p : R3 => p 2) heq
  simp at e0 e1 e2
  rcases hσ.1.eq_or_lt with h0 | hσ0
  · have h0' : σ' = 0 := le_antisymm (h0 ▸ hσ'.2) hσ'.1
    rw [← h0, h0'] at e2
    obtain ⟨hij, hll, k, ha, hb⟩ :=
      hz.inj i a b l j a' b' l' hga hab hl hga' hab' hl' (by linarith)
    exact hsame k hij ha hb hll
  obtain ⟨-, hsw⟩ := h.abs_sub_level_le hM hz hga hab hl hs
  obtain ⟨hs'I, hs'w⟩ := h.abs_sub_level_le hM hz hga' hab' hl' hs'
  rw [← hwdef] at hsw hs'w
  set r := σ' / σ with hrdef
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hσ'.1 hσ0.le, (div_le_one hσ0).2 hσ'.2⟩
  have hU0 : q i s 0 = r * q j s' 0 := by rw [hrdef]; field_simp; linarith
  have hU1 : q i s 1 = r * q j s' 1 := by rw [hrdef]; field_simp; linarith
  have hgapr := hgap j a' b' hga' hab' s' hs'I i s r hr hU0 hU1
  -- the levels and heights are close
  have hsw' := abs_le.1 hsw
  have hs'w' := abs_le.1 hs'w
  have hzz : |z i a b l - z j a' b' l'| ≤ 2 * w := by
    have e : z i a b l - z j a' b' l' =
        σ * (z i a b l - q i s 2) + σ' * (q j s' 2 - z j a' b' l') := by linarith
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hσ.1, abs_of_nonneg hσ'.1, abs_sub_comm (z i a b l)]
    have b1 := mul_le_mul_of_nonneg_left hsw hσ.1
    have b2 := mul_le_mul_of_nonneg_left hs'w hσ'.1
    have b3 : σ * w ≤ w := mul_le_of_le_one_left hw0.le hσ.2.le
    have b4 : σ' * w ≤ w := mul_le_of_le_one_left hw0.le (hσ'.2.trans hσ.2.le)
    linarith
  obtain ⟨hnotlt, hnotgt⟩ := not_lifted_eq (U := q i s) (U' := q j s') (g := g) hσ hσ' hgapr hwg
    hsw hs'w hzz e2
  have hzz' := abs_le.1 hzz
  have hD : |q i s 2 - q j s' 2| ≤ 4 * w := abs_le.2 ⟨by linarith, by linarith⟩
  by_cases hsep : i ≠ j ∨ ∀ k : ℤ, r₀ ≤ |s - s' - k * (2 * Real.pi)|
  · -- parameters that are not close
    exfalso
    have h1 := (hfar i j s s' hsep).trans (norm_le_abs_add_abs_add_abs _)
    simp only [PiLp.sub_apply, hU0, hU1] at h1
    rw [show r * q j s' 0 - q j s' 0 = -((1 - r) * q j s' 0) by ring,
      show r * q j s' 1 - q j s' 1 = -((1 - r) * q j s' 1) by ring, abs_neg, abs_neg, abs_mul,
      abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2)] at h1
    have b0 := mul_le_mul_of_nonneg_left ((abs_apply_le_norm (q j s') 0).trans (hR j s'))
      (sub_nonneg.2 hr.2)
    have b1 := mul_le_mul_of_nonneg_left ((abs_apply_le_norm (q j s') 1).trans (hR j s'))
      (sub_nonneg.2 hr.2)
    have h2 : 1 - r ≤ 4 * w / g := by rw [le_div_iff₀ hg]; linarith
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR j s')
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 2 * R)
    have h4 : 4 * w / g * (2 * R) = 8 * w * R / g := by ring
    linarith
  push Not at hsep
  obtain ⟨rfl, k, hk⟩ := hsep
  rw [abs_lt] at hk
  set a'' := a' + k * (2 * Real.pi) with ha''
  set b'' := b' + k * (2 * Real.pi) with hb''
  set s'' := s' + k * (2 * Real.pi) with hs''def
  have hga'' : IsGap (B i) a'' b'' := hga'.shift (h.breaks i) k
  have hperq : ∀ y, q i (y + k * (2 * Real.pi)) = q i y := fun y => (h.periodic i).int_mul k y
  have hs'' : s'' ∈ pieceInterval M a'' b'' l' := by
    rw [ha'', hb'', hs''def]
    constructor <;> linarith [hs'.1, hs'.2]
  have hab'' : cross2 (q i a'') (q i b'') < 0 := by rw [ha'', hb'', hperq, hperq]; exact hab'
  have hz'' : z i a'' b'' l' = z i a' b' l' := hz.periodic i a' b' k l'
  have hqs : q i s'' = q i s' := hperq s'
  have hmono := h.monoRate i (x := s'') (X := q i s'') (by rw [sub_self, norm_zero]; positivity)
  have hrad : ⟪q i s - q i s'', contactDir (q i s'')⟫_ℝ = q i s 2 - q i s'' 2 :=
    inner_sub_contactDir_radial (by rw [hqs]; exact hU0) (by rw [hqs]; exact hU1)
  rcases lt_trichotomy a a'' with hlt | haa | hgt
  · exfalso
    obtain ⟨hss, hzlt⟩ := h.level_lt hM hz hga hab hl hga'' hab'' hl' hs hs'' (Or.inl hlt)
      (by linarith)
    refine hnotlt ⟨?_, hz'' ▸ hzlt⟩
    have h1 := hmono s s'' (by linarith) hss (by linarith)
    rw [show q i s'' - q i s = -(q i s - q i s'') by abel, inner_neg_left, hrad, hqs] at h1
    linarith [mul_nonneg (half_pos hμ).le (sub_nonneg.2 hss)]
  · have hbb : b = b'' := hga.eq_of_left (haa ▸ hga'')
    rcases lt_trichotomy l l' with hll | hll | hll
    · exfalso
      obtain ⟨hss, hzlt⟩ := h.level_lt hM hz hga hab hl hga'' hab'' hl' hs hs''
        (Or.inr ⟨haa, hll⟩) (by linarith)
      refine hnotlt ⟨?_, hz'' ▸ hzlt⟩
      have h1 := hmono s s'' (by linarith) hss (by linarith)
      rw [show q i s'' - q i s = -(q i s - q i s'') by abel, inner_neg_left, hrad, hqs] at h1
      linarith [mul_nonneg (half_pos hμ).le (sub_nonneg.2 hss)]
    · exact hsame k rfl haa hbb hll
    · exfalso
      obtain ⟨hss, hzlt⟩ := h.level_lt hM hz hga'' hab'' hl' hga hab hl hs'' hs
        (Or.inr ⟨haa.symm, hll⟩) (by linarith)
      refine hnotgt ⟨?_, hz'' ▸ hzlt⟩
      have h1 := hmono s'' s (by linarith) hss (by linarith)
      rw [hrad, hqs] at h1
      linarith [mul_nonneg (half_pos hμ).le (sub_nonneg.2 hss)]
  · exfalso
    obtain ⟨hss, hzlt⟩ := h.level_lt hM hz hga'' hab'' hl' hga hab hl hs'' hs (Or.inl hgt)
      (by linarith)
    refine hnotgt ⟨?_, hz'' ▸ hzlt⟩
    have h1 := hmono s'' s (by linarith) hss (by linarith)
    rw [hrad, hqs] at h1
    linarith [mul_nonneg (half_pos hμ).le (sub_nonneg.2 hss)]

/-- **Sliding to the axis.**  If no horizontal segment from the axis to a clockwise edge meets an
injective transverse polygon without radial edges, then after more break points one bend of each
clockwise edge, over the axis, gives counterclockwise edges, with injective mixtures, without
changing the transverse isotopy class of the nearby links. -/
theorem exists_axis_bends (h : IsTransPath B γ μ C q) (hγ : 0 < γ)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hne : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0) (hclear : IsClear B q) :
    ∃ (B₁ : Fin n → Set ℝ) (γ₁ : ℝ), (∀ i, IsBreakSet (B₁ i) γ₁) ∧ (∀ i, B i ⊆ B₁ i) ∧
      ∃ (B' : Fin n → Set ℝ) (γ' μ' C' : ℝ) (q' : Fin n → ℝ → R3),
        IsTransPath B' γ' μ' C' q' ∧ (∀ δ, IsBend B₁ B' δ q q') ∧ MixInjective B₁ q q' ∧
        (∀ i a b, IsGap (B' i) a b → 0 < cross2 (q' i a) (q' i b)) ∧
        ∀ L : Link (𝓡 3) R3 n, NearTransverseIso q L → NearTransverseIso q' L := by
  classical
  have hμ := h.rate_pos
  have hC := h.speed_pos
  obtain ⟨g, hg, hgap⟩ := h.exists_height_gap hinj hclear
  obtain ⟨R, hR, hRle⟩ := h.exists_norm_le
  set r₀ := min (μ / (4 * C ^ 2)) γ with hr₀def
  have hr₀ : 0 < r₀ := lt_min (by positivity) hγ
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ => q)
    (fun i => (h.continuous i).comp continuous_snd) (fun _ => h.periodic) (fun _ => hinj) hr₀
  -- the number of pieces of a clockwise edge
  set hmax := min (g / 5) (c / (5 + 8 * R / g)) with hmaxdef
  have hmax0 : 0 < hmax := lt_min (by positivity) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (max (C * (2 * Real.pi) / hmax) 1)
  have hM1 : (1 : ℝ) < M := (le_max_right _ _).trans_lt hM
  have hM0 : 0 < M := by exact_mod_cast zero_lt_one.trans hM1
  have hM' : (0 : ℝ) < M := by linarith
  set w := C * (2 * Real.pi) / M with hwdef
  have hwle : w ≤ hmax := by
    have h1 := ((le_max_left _ _).trans_lt hM).le
    rw [div_le_iff₀ hmax0] at h1
    rw [hwdef, div_le_iff₀ hM']
    linarith
  have hw0 : 0 < w := by positivity
  have hwg : 4 * w < g := by linarith [hwle.trans (min_le_left _ _)]
  have hwc : 4 * w + 8 * w * R / g < c := by
    have h1 := hwle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : w * (8 * R / g) = 8 * w * R / g := by ring
    linarith
  obtain ⟨z, hz⟩ := h.exists_isPieceLevels hM0
  set B' : Fin n → Set ℝ := fun i => halvedBreaks (B i) M with hB'def
  have hB' : ∀ i, IsBreakSet (B' i) (1 / (2 * M) * γ) := fun i =>
    (isBreakSet_halvedBreaks (h.breaks i) hM0).1
  obtain ⟨h₀, -⟩ := h.subdivide hB' fun i => (isBreakSet_halvedBreaks (h.breaks i) hM0).2.1
  obtain ⟨p, hpper, hppl, hp⟩ := h.exists_isAxisPolygon hM0 hz 0
  obtain ⟨μ₁, C₁, h₁⟩ := exists_isTransPath (B := B') hB' hppl hpper
    fun i x y hxy => ((h.axisPolygon_gap hM0 hne hz hp hxy).1 rfl).1
  have hq₀ : IsTransPath B' (1 / (2 * M) * γ) (min μ μ₁) (max C C₁) q :=
    h₀.mono (lt_min hμ h₁.rate_pos) (min_le_left _ _) (le_max_left _ _)
  have hq₁ : IsTransPath B' (1 / (2 * M) * γ) (min μ μ₁) (max C C₁) p :=
    h₁.mono (lt_min hμ h₁.rate_pos) (min_le_right _ _) (le_max_right _ _)
  -- the pieces
  have hpieces : ∀ i, ∃ B₁ : Set ℝ, IsBreakSet B₁ (1 / M * γ) ∧ B i ⊆ B₁ ∧
      B₁ ⊆ halvedBreaks (B i) M ∧
      (∀ x, x ∈ B₁ → ∃ a b, IsGap (B i) a b ∧ ∃ l < M,
        x = a + halfFraction M (2 * l) * (b - a)) ∧
      ∀ x y, IsGap B₁ x y → ∃ a b, IsGap (B i) a b ∧ ∃ l < M,
        x = a + halfFraction M (2 * l) * (b - a) ∧
        y = a + halfFraction M (2 * l + 2) * (b - a) := fun i => by
    obtain ⟨B₁, h1, h2, h3, -, h5⟩ := (h.breaks i).exists_subdivision hM0
      (φ := fun l => halfFraction M (2 * l)) (by simp [halfFraction]) (halfFraction_two_mul hM0)
      (fun l _ => halfFraction_lt hM0 (by omega)) (δ := 1 / M) (by positivity)
      (fun l _ => le_of_eq (by simp only [halfFraction]; push_cast; field_simp; ring))
    refine ⟨B₁, h1, h2, fun x hx => ?_, fun x hx => (h3 x).1 hx, fun x y hxy => ?_⟩
    · obtain ⟨a, b, hg, l, hl, rfl⟩ := (h3 x).1 hx
      exact ⟨a, b, hg, 2 * l, by omega, rfl⟩
    · obtain ⟨a, b, hg, l, hl, hx, hy⟩ := h5 x y hxy
      exact ⟨a, b, hg, l, hl, hx, by rw [hy]; ring_nf⟩
  choose B₁ hB₁ hsub₁ hsub₁' hmem₁ hgaps₁ using hpieces
  refine ⟨B₁, _, hB₁, hsub₁, ?_⟩
  have heq₁ : ∀ {ε : ℝ} {p' : Fin n → ℝ → R3}, IsAxisPolygon B q M z ε p' →
      ∀ i, ∀ x ∈ B₁ i, p' i x = q i x := by
    intro ε p' hp' i x hx
    obtain ⟨a, b, hg, l, hl, rfl⟩ := hmem₁ i x hx
    exact (hp' i a b hg (2 * l) (by omega)).2
      fun h' => Nat.not_odd_iff_even.2 (even_two_mul l) h'.2
  have hfix : ∀ i x y, IsGap (B' i) x y → p i x = q i x ∨ p i y = q i y := fun i x y hxy =>
    ((h.axisPolygon_gap hM0 hne hz hp hxy).1 rfl).2
  have hmixed₀ : ∀ θ, IsWeight B₁ θ →
      IsTransPath B' (1 / (2 * M) * γ) (min μ μ₁) (max C C₁) (mixPath q p θ) := fun θ hθ =>
    hq₀.mixture hq₁ hB₁ hsub₁' (heq₁ hp) hfix hθ
  -- a point of the polygon and a lifted point
  have hmixed : ∀ i a b l s σ, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 → l < M →
      s ∈ pieceInterval M a b l → σ ∈ Set.Ico (0 : ℝ) 1 → ∀ j y,
      q j y ≠ σ • q i s + (1 - σ) • EuclideanSpace.single 2 (z i a b l) := by
    intro i a b l s σ hga hab hl hs hσ j y heq
    obtain ⟨hsI, hsw⟩ := h.abs_sub_level_le hM0 hz hga hab hl hs
    have h1 := hgap i a b hga hab s hsI j y σ ⟨hσ.1, hσ.2.le⟩
      (by rw [heq]; simp) (by rw [heq]; simp)
    have e : q j y 2 - q i s 2 = -((1 - σ) * (q i s 2 - z i a b l)) := by
      rw [heq]; simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos (sub_pos.2 hσ.2)] at h1
    have := mul_le_mul_of_nonneg_left hsw (sub_pos.2 hσ.2).le
    have := mul_lt_mul_of_pos_right (show w < g by linarith) (sub_pos.2 hσ.2)
    rw [← hwdef] at *
    linarith
  -- the combinations are injective
  have hinjQ : MixInjective B₁ q p := by
    intro θ hθ i j x x' heq
    have e : ∀ k y, mixPath q p θ k y = (1 - θ k y) • q k y + θ k y • p k y := fun k y => by
      simp only [mixPath]
      module
    have heq' := (e i x).symm.trans (heq.trans (e j x'))
    rcases h.eq_or_lifted hM0 hp hppl (hθ.mem i x) i x with
      h1 | ⟨a, b, l, hga, hab, hl, hx, s, hs, σ, hσ, h1⟩ <;>
      rcases h.eq_or_lifted hM0 hp hppl (hθ.mem j x') j x' with
        h2 | ⟨a', b', l', hga', hab', hl', hx', s', hs', σ', hσ', h2⟩
    · exact hinj i j x x' (h1.symm.trans (heq'.trans h2))
    · exact absurd (h1.symm.trans (heq'.trans h2))
        (hmixed j a' b' l' s' σ' hga' hab' hl' hs' hσ' i x)
    · exact absurd (h2.symm.trans (heq'.symm.trans h1))
        (hmixed i a b l s σ hga hab hl hs hσ j x')
    · rcases le_total σ' σ with hle | hle
      · exact h.eq_of_lifted hM0 hz hg (min_le_left _ _) (min_le_right _ _) hRle hgap (hfar ())
          hwg hwc (hmixed₀ θ hθ) hga hab hl hx hs hga' hab' hl' hx' hs' hσ ⟨hσ'.1, hle⟩ heq
          (h1.symm.trans (heq'.trans h2))
      · obtain ⟨hji, k, hk⟩ := h.eq_of_lifted hM0 hz hg (min_le_left _ _) (min_le_right _ _) hRle
          hgap (hfar ()) hwg hwc (hmixed₀ θ hθ) hga' hab' hl' hx' hs' hga hab hl hx hs hσ'
          ⟨hσ.1, hle⟩ heq.symm (h2.symm.trans (heq'.symm.trans h1))
        exact ⟨hji.symm, -k, by push_cast; linarith⟩
  have hseg : ∀ u : ℝ, (fun i t => (1 - u) • q i t + u • p i t) = mixPath q p fun _ _ => u :=
    fun u => by
      funext i t
      simp only [mixPath]
      module
  have hQclass : ∀ L : Link (𝓡 3) R3 n, NearTransverseIso q L → NearTransverseIso p L :=
    fun L hL => nearTransverseIso_of_segment
      (fun u hu => hseg u ▸ hmixed₀ _ (isWeight_const B₁ hu))
      (fun u hu i j s t he => hinjQ _ (isWeight_const B₁ hu) i j s t
        (by rwa [← hseg u])) hL
  -- beyond the axis
  obtain ⟨η, hη, hpert⟩ := hq₁.exists_bounds_of_close
  set μ₂ := min μ μ₁ / 2 with hμ₂
  set C₂ := max C C₁ + 1 with hC₂
  have hμ₂pos : 0 < μ₂ := half_pos (lt_min hμ h₁.rate_pos)
  have hC₂pos : 0 < C₂ := by positivity
  have : CompactSpace {θ : Fin n → ℝ → ℝ | IsWeight B₁ θ} :=
    isCompact_iff_compactSpace.1 (isCompact_setOf_isWeight B₁)
  obtain ⟨c₂, hc₂, hfar₂⟩ := exists_farSep (K := {θ : Fin n → ℝ → ℝ | IsWeight B₁ θ})
    (fun θ => mixPath q p θ.1)
    (continuous_mixPath hB₁ h.continuous hq₁.continuous (heq₁ hp))
    (fun θ i => (hmixed₀ θ.1 θ.2).periodic i) (fun θ => hinjQ θ.1 θ.2)
    (show 0 < μ₂ / (8 * C₂ ^ 2) by positivity)
  set ε := min η (min (μ₂ / (16 * C₂)) (c₂ / 8)) / (4 * R) with hεdef
  have hε : 0 < ε := by
    have : 0 < min η (min (μ₂ / (16 * C₂)) (c₂ / 8)) :=
      lt_min hη (lt_min (by positivity) (by linarith))
    positivity
  have hεR : ε * (4 * R) = min η (min (μ₂ / (16 * C₂)) (c₂ / 8)) := by
    rw [hεdef, div_mul_cancel₀]
    positivity
  obtain ⟨p', hp'per, hp'pl, hp'⟩ := h.exists_isAxisPolygon hM0 hz ε
  have hcloseB : ∀ i, ∀ x ∈ B' i, ‖p' i x - p i x‖ ≤ ε * (4 * R) := by
    intro i x hx
    obtain ⟨a, b, hga, k, hk, rfl⟩ := hx
    by_cases hcase : cross2 (q i a) (q i b) < 0 ∧ Odd k
    · obtain ⟨hab, l, rfl⟩ := hcase
      rw [(hp' i a b hga _ hk.le).1 hab l rfl, (hp i a b hga _ hk.le).1 hab l rfl]
      refine (norm_le_abs_add_abs_add_abs _).trans ?_
      set A := q i (a + halfFraction M (2 * l) * (b - a))
      set E := q i (a + halfFraction M (2 * l + 2) * (b - a))
      have hA : ∀ m, |A m| ≤ R := fun m => (abs_apply_le_norm _ m).trans (hRle i _)
      have hE : ∀ m, |E m| ≤ R := fun m => (abs_apply_le_norm _ m).trans (hRle i _)
      simp [axisVertex, abs_mul, abs_of_pos hε]
      have b0 := mul_le_mul_of_nonneg_left ((abs_add_le (A 0) (E 0)).trans
        (add_le_add (hA 0) (hE 0))) hε.le
      have b1 := mul_le_mul_of_nonneg_left ((abs_add_le (A 1) (E 1)).trans
        (add_le_add (hA 1) (hE 1))) hε.le
      linarith
    · rw [(hp' i a b hga _ hk.le).2 hcase, (hp i a b hga _ hk.le).2 hcase, sub_self, norm_zero]
      positivity
  obtain ⟨h₂, -⟩ := hpert p' hp'per hp'pl
    fun i x hx => (hcloseB i x hx).trans (hεR.le.trans (min_le_left _ _))
  have hQ₁ : IsTransPath B' (1 / (2 * M) * γ) μ₂ C₂ p :=
    hq₁.mono hμ₂pos (by linarith [lt_min hμ h₁.rate_pos]) (by linarith)
  have hclose : ∀ i t, ‖p' i t - p i t‖ ≤ min (μ₂ / (16 * C₂)) (c₂ / 8) := fun i t =>
    (IsPLPath.norm_sub_le_of_breaks (hB' i) (hppl i) (hp'pl i) (hcloseB i) t).trans
      (hεR.le.trans (min_le_right _ _))
  have hbend : ∀ δ, IsBend B₁ B' δ q p' := fun δ => by
    refine ⟨hsub₁', heq₁ hp', fun i x y hxy hneg t ht hI => ?_, fun i x y hxy hneg => ?_⟩
    all_goals
      obtain ⟨a, b, hga, l, hl, rfl, rfl⟩ := hgaps₁ i x y hxy
      obtain ⟨hxA, -⟩ := h.apply_halfFraction hM0 hga (k := 2 * l) (by omega)
      obtain ⟨hxE, -⟩ := h.apply_halfFraction hM0 hga (k := 2 * l + 2) (by omega)
      have hd := sub_pos.2 hga.2.2.1
      have hr : 0 < (a + halfFraction M (2 * l + 2) * (b - a) -
          (a + halfFraction M (2 * l) * (b - a))) / (b - a) :=
        div_pos (sub_pos.2 hxy.2.2.1) hd
      have hg1 := (isBreakSet_halvedBreaks (h.breaks i) hM0).2.2.1 a b hga (2 * l) (by omega)
      have hg2 := (isBreakSet_halvedBreaks (h.breaks i) hM0).2.2.1 a b hga (2 * l + 1) (by omega)
      rw [h.cross2_of_gap hga hxA hxE] at hneg
    · have hab : ¬cross2 (q i a) (q i b) < 0 := fun hab => hneg (mul_neg_of_pos_of_neg hr hab)
      have hk : ∀ k ≤ 2 * M, p' i (a + halfFraction M k * (b - a)) =
          q i (a + halfFraction M k * (b - a)) := fun k hk =>
        (hp' i a b hga k hk).2 fun h' => hab h'.1
      rcases hI.1.eq_or_lt with rfl | hxt
      · exact hk _ (by omega)
      rcases hI.2.eq_or_lt with rfl | hty
      · exact hk _ (by omega)
      rcases lt_trichotomy t (a + halfFraction M (2 * l + 1) * (b - a)) with ht' | rfl | ht'
      · exact (hg1.notMem ht hxt ht').elim
      · exact hk _ (by omega)
      · exact (hg2.notMem ht ht' hty).elim
    · have hab := neg_of_mul_neg_right hneg hr.le
      have hc' : cross2 (q i (a + halfFraction M (2 * l) * (b - a)))
          (q i (a + halfFraction M (2 * l + 2) * (b - a))) < 0 := by
        rwa [h.cross2_of_gap hga hxA hxE]
      refine ⟨_, hg1, hg2, ?_⟩
      have g1 := (h.axisPolygon_gap hM0 hne hz hp' hg1).2 hε
      have g2 := (h.axisPolygon_gap hM0 hne hz hp' hg2).2 hε
      rw [heq₁ hp' i _ hxy.1] at g1
      rw [heq₁ hp' i _ hxy.2.1] at g2
      refine ⟨?_, ?_, ?_, g1.ne', g2.ne', fun hn => absurd hn g1.le.not_gt,
        fun hn => absurd hn g2.le.not_gt⟩
      all_goals
        rw [(hp' i a b hga (2 * l + 1) (by omega)).1 hab l rfl]
      · set A := q i (a + halfFraction M (2 * l) * (b - a))
        set E := q i (a + halfFraction M (2 * l + 2) * (b - a))
        have ea : area2 A E (axisVertex A E ε (z i a b l)) = cross2 A E * (1 + 2 * ε) := by
          simp [area2, axisVertex, cross2]
          ring
        rw [ea]
        exact mul_neg_of_neg_of_pos hc' (by linarith)
      · simpa [axisVertex] using (hz.mem i a b l hga hab hl).1
      · simpa [axisVertex] using (hz.mem i a b l hga hab hl).2
  have hq₂ : IsTransPath B' (1 / (2 * M) * γ) μ₂ C₂ q :=
    hq₀.mono hμ₂pos (by linarith [lt_min hμ h₁.rate_pos]) (by linarith)
  have hmix : MixInjective B₁ q p' := fun θ hθ =>
    ((hmixed₀ θ hθ).mono hμ₂pos (by linarith [lt_min hμ h₁.rate_pos]) (by linarith)).injective_of_close
      ((hbend 1).mixture hB₁ hq₂ h₂ hθ) (hfar₂ ⟨θ, hθ⟩) fun i t => by
        have e : mixPath q p' θ i t - mixPath q p θ i t = θ i t • (p' i t - p i t) := by
          simp only [mixPath]
          module
        rw [e, norm_smul, Real.norm_of_nonneg (hθ.mem i t).1]
        exact (((mul_le_of_le_one_left (norm_nonneg _) (hθ.mem i t).2).trans (hclose i t)).trans
          (min_le_right _ _)).trans_lt (by linarith)
  have hone := isWeight_const B₁ (u := 1) ⟨zero_le_one, le_rfl⟩
  exact ⟨B', _, μ₂, C₂, p', h₂, hbend, hmix,
    fun i x y hxy => (h.axisPolygon_gap hM0 hne hz hp' hxy).2 hε,
    fun L hL => hQ₁.nearTransverseIso_of_close h₂
      (mixPath_one q p ▸ hfar₂ ⟨_, hone⟩) hc₂ hclose (hQclass L hL)⟩

/-- **Counterclockwise edges.**  If no horizontal segment from the axis to a clockwise edge meets
an injective transverse polygon without radial edges, there is an injective transverse polygon
with counterclockwise edges whose nearby links are in the same transverse isotopy class. -/
theorem exists_counterclockwise (h : IsTransPath B γ μ C q) (hγ : 0 < γ)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hne : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0) (hclear : IsClear B q)
    {L : Link (𝓡 3) R3 n} (hL : NearTransverseIso q L) :
    ∃ (B' : Fin n → Set ℝ) (γ' μ' C' : ℝ) (q' : Fin n → ℝ → R3), IsTransPath B' γ' μ' C' q' ∧
      (∀ i j s t, q' i s = q' j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ i a b, IsGap (B' i) a b → 0 < cross2 (q' i a) (q' i b)) ∧ NearTransverseIso q' L := by
  obtain ⟨_, _, -, -, B', γ', μ', C', q', h', -, hmix, hpos, hclass⟩ :=
    h.exists_axis_bends hγ hinj hne hclear
  exact ⟨B', γ', μ', C', q', h', hmix.injective, hpos, hclass L hL⟩

end IsTransPath

end Knot
