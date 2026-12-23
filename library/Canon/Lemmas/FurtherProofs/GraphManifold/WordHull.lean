/-
Graphs that are not straight, and the lines that pass over them one way.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.WordSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.WordStraight
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic

/-!
# The hull of a graph

A line that never goes to the left is the graph of a function on the columns of squares, and the
straight lines that pass over it with both signs are those whose slopes lie in an interval, its
hull.  A line that passes over the graph with one sign only passes over straight lines with slopes
near the hull with this sign only.

## Main definitions

* `Words.hull`: the hull of a graph.

## Main results

* `Words.lt_of_mem_hull`, `Words.eventually_of_mem_hull`: lines that do not pass over a graph with
  a given sign.
* `Words.slope_mem_hull`, `Words.isCompact_hull`: the hull is compact and contains the slope of the
  graph.
* `Words.exists_shifts_of_mem_hull`: the graph and straight lines with slopes in the hull.
* `Words.exists_mem_hull`: lines that pass over a graph with a given sign.
-/

namespace FurtherProofs.GraphManifold.Words

variable {a b : ℤ → ZMod 4} {σ : ℤ}

/-- If the vectors of a set can be cut at the places in between and none of them lies two below a
difference of `c`, then none lies one below a line that is met by a difference of `c`. -/
theorem lt_of_split {V : Set (ℤ × ℤ)}
    (hV : ∀ {l j L : ℤ}, (l, j) ∈ V → 0 < L → L < l → ∃ j', (L, j') ∈ V ∧ (l - L, j - j') ∈ V)
    {c : ℤ → ℤ} (H : ∀ {l j : ℤ}, (l, j) ∈ V → ∀ s, c (s + l) - c s ≤ j + 1) {θ : ℝ}
    (hθ : ∃ L s : ℤ, 0 < L ∧ θ * L + 1 ≤ c (s + L) - c s) {l j : ℤ} (h : (l, j) ∈ V) (hl : 0 < l) :
    θ * l < j + 1 := by
  classical
  have hex : ∃ L : ℕ, 0 < L ∧ ∃ s : ℤ, θ * L + 1 ≤ c (s + L) - c s := by
    obtain ⟨L, s, hL, hs⟩ := hθ
    lift L to ℕ using hL.le
    exact ⟨L, by omega, s, by simpa using hs⟩
  obtain ⟨h1, s, h2⟩ := Nat.find_spec hex
  set L := Nat.find hex
  have hmin : ∀ l : ℕ, 0 < l → l < L → ∀ s : ℤ, (c (s + l) - c s : ℝ) < θ * l + 1 :=
    fun l h3 h4 s => not_le.1 fun h5 => Nat.find_min hex h4 ⟨h3, s, h5⟩
  have hlt : ∀ {l : ℕ} {j : ℤ}, 0 < l → l < L → ((l : ℤ), j) ∈ V → θ * l < j + 1 := by
    intro l j h3 h4 h5
    have h6 := H h5 s
    have h7 := hmin (L - l) (by omega) (by omega) (s + l)
    rw [Nat.cast_sub h4.le, Nat.cast_sub h4.le, add_assoc, add_sub_cancel] at h7
    have h8 : (c (s + l) - c s : ℝ) ≤ j + 1 := by exact_mod_cast h6
    linarith
  have hL : ∀ {j : ℤ}, ((L : ℤ), j) ∈ V → θ * L ≤ j := fun {j} h5 => by
    have h8 : (c (s + L) - c s : ℝ) ≤ j + 1 := by exact_mod_cast H h5 s
    linarith
  lift l to ℕ using hl.le
  induction l using Nat.strong_induction_on generalizing j with
  | _ l ih =>
  rw [Int.cast_natCast]
  rcases lt_trichotomy l L with h3 | rfl | h3
  · exact hlt (by omega) h3 h
  · exact (hL h).trans_lt (lt_add_one _)
  · obtain ⟨j', h4, h5⟩ := hV h (L := L) (by omega) (by omega)
    rw [← Nat.cast_sub h3.le] at h5
    have h6 := ih (l - L) (by omega) h5 (by omega)
    have h7 := hL h4
    push_cast [Nat.cast_sub h3.le] at h6
    linarith

/-- The slopes between the extreme slopes of a graph: lines of these slopes pass over the graph both
ways. -/
def hull (c : ℤ → ℤ) : Set ℝ :=
  {θ | (∃ L s : ℤ, 0 < L ∧ θ * L + 1 ≤ c (s + L) - c s) ∧
    ∃ L s : ℤ, 0 < L ∧ c (s + L) - c s ≤ θ * L - 1}

/-- Shifts are cut at columns in between, also after reflections. -/
theorem split_reflect {a : ℤ → ZMod 4} {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) {l j L : ℤ}
    (h : (ε * l, δ * j) ∈ shifts a) (hδ : δ = 1 ∨ δ = -1) (hL : 0 < L) (hl : L < l) :
    ∃ j', (ε * L, δ * j') ∈ shifts a ∧ (ε * (l - L), δ * (j - j')) ∈ shifts a := by
  obtain ⟨j', h1, h2⟩ : ∃ j', (ε * L, j') ∈ shifts a ∧ (ε * l - ε * L, δ * j - j') ∈ shifts a := by
    rcases hε with rfl | rfl
    · exact shifts_split_of_pos h (by omega) (by omega)
    · exact shifts_split_of_neg h (by omega) (by omega)
  have hδ' : δ * (δ * j') = j' := by rcases hδ with rfl | rfl <;> ring
  exact ⟨δ * j', by rwa [hδ'], by rwa [mul_sub, mul_sub, hδ']⟩

/-- A line that does not pass over a graph with the sign `σ` does not pass over lines with slopes in
its hull with this sign, and even has some distance to them. -/
theorem lt_of_mem_hull {a : ℤ → ZMod 4} {c : ℤ → ℤ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (H : ∀ {l j : ℤ}, (l, j) ∈ shifts a → ∀ s, σ * j < σ * (c (s + l) - c s) + 2) {θ : ℝ}
    (hθ : θ ∈ hull c) {l j : ℤ} (h : (l, j) ∈ shifts a) (hl : l ≠ 0) :
    (σ : ℝ) * j < σ * (θ * l) + 1 := by
  obtain ⟨ε, hε, hl⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * l := by
    rcases hl.lt_or_gt with hl | hl
    · exact ⟨-1, Or.inr rfl, by omega⟩
    · exact ⟨1, Or.inl rfl, by omega⟩
  obtain ⟨⟨L, s, hL, hs⟩, L', s', hL', hs'⟩ := hθ
  have key := lt_of_split (V := {v | (ε * v.1, -σ * v.2) ∈ shifts a}) (c := fun s => -σ * c (ε * s))
    (θ := -σ * ε * θ) (fun h1 h2 h3 => split_reflect hε h1 (by omega) h2 h3) (fun {l j} h1 s => by
      have := H h1 (ε * s)
      rw [← mul_add] at this
      rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp at this ⊢ <;> omega)
    (by
      rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl
      · exact ⟨L', s', hL', by simp; linarith⟩
      · refine ⟨L, -(s + L), hL, ?_⟩
        simp
        linarith
      · exact ⟨L, s, hL, by simp; linarith⟩
      · refine ⟨L', -(s' + L'), hL', ?_⟩
        simp
        linarith) (l := ε * l) (j := -σ * j) (by
      show (ε * (ε * l), -σ * (-σ * j)) ∈ shifts a
      rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> simpa using h) hl
  rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> push_cast at key ⊢ <;> linarith

section periodic

variable {a : ℤ → ZMod 4} {N : ℤ} (ha : Function.Periodic a N)

include ha

open Filter Topology in
/-- A line that does not pass over a graph with the sign `σ` does not pass with this sign over lines
with slopes near those in its hull, unless it has such a slope itself. -/
theorem eventually_of_mem_hull (hN : 0 < N) {c : ℤ → ℤ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (H : ∀ {l j : ℤ}, (l, j) ∈ shifts a → ∀ s, σ * j < σ * (c (s + l) - c s) + 2) {θ : ℝ}
    (hθ : θ ∈ hull c) (hne : lineX a N = 0 ∨ (lineY a N : ℝ) ≠ θ * lineX a N) :
    ∀ᶠ θ' : ℝ in 𝓝 θ, ∀ l j, (l, j) ∈ shifts a → (σ : ℝ) * j ≤ σ * (θ' * l) + 1 := by
  obtain ⟨F, hF, hF'⟩ := exists_finset_shifts ha hN
  have h0 : ∀ {j : ℤ}, (0, j) ∈ shifts a → (σ : ℝ) * j ≤ 1 := fun {j} h => by
    have := H h 0
    simp only [add_zero, sub_self, mul_zero, zero_add] at this
    exact_mod_cast Int.lt_add_one_iff.1 this
  -- the finitely many shifts of one period
  have h1 : ∀ᶠ θ' : ℝ in 𝓝 θ, ∀ v ∈ F, (σ : ℝ) * v.2 ≤ σ * (θ' * v.1) + 1 := by
    refine (Filter.eventually_all_finset F).2 fun v hv => ?_
    by_cases hv0 : v.1 = 0
    · have hv1 := hF v hv
      rw [show v = (v.1, v.2) from rfl, hv0] at hv1
      exact Eventually.of_forall fun θ' => by simpa [hv0] using h0 hv1
    · have h2 := lt_of_mem_hull hσ H hθ (hF v hv) hv0
      have hc : Continuous fun θ' : ℝ => (σ : ℝ) * (θ' * v.1) + 1 := by fun_prop
      exact (hc.tendsto θ).eventually (lt_mem_nhds h2) |>.mono fun _ h => h.le
  by_cases hFe : F = ∅
  · exact Eventually.of_forall fun θ' l j h => by
      obtain ⟨v, hv, -⟩ := hF' l j h
      simp [hFe] at hv
  -- a whole period
  have h2 : ∀ᶠ θ' : ℝ in 𝓝 θ, (σ : ℝ) * lineY a N ≤ σ * (θ' * lineX a N) := by
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hFe
    obtain ⟨n, n', hn, hn', -⟩ := hF v hv
    have h3 : ∀ b : ℕ, 0 < b → ((b * lineX a N, b * lineY a N) : ℤ × ℤ) ∈ shifts a := fun b hb =>
      ⟨n, n + b * N, by have : 0 < (b : ℤ) * N := by positivity
                        omega, hn', by rwa [apply_add_mul_period ha], by
        rw [column_add_mul_period ha, lineY_add_mul_period ha, add_sub_cancel_left,
          add_sub_cancel_left]⟩
    by_cases hX : lineX a N = 0
    · have h4 := h0 (by simpa [hX] using h3 2 two_pos)
      have h5 : σ * (2 * lineY a N) ≤ 1 := by exact_mod_cast h4
      rw [mul_left_comm] at h5
      have h6 : (σ : ℝ) * lineY a N ≤ 0 := by exact_mod_cast (by omega : σ * lineY a N ≤ 0)
      exact Eventually.of_forall fun θ' => by simpa [hX] using h6
    · have hne := hne.resolve_left hX
      have h4 : (σ : ℝ) * lineY a N ≤ σ * (θ * lineX a N) := by
        by_contra h4
        rw [not_le, ← sub_pos] at h4
        obtain ⟨b, hb⟩ := exists_nat_gt (1 / ((σ : ℝ) * lineY a N - σ * (θ * lineX a N)))
        have hb0 : 0 < b := Nat.cast_pos.1 ((one_div_pos.2 h4).trans hb)
        have h5 := lt_of_mem_hull hσ H hθ (h3 b hb0) (mul_ne_zero (by exact_mod_cast hb0.ne') hX)
        rw [div_lt_iff₀ h4] at hb
        push_cast at h5
        linarith
      have h5 : (σ : ℝ) * lineY a N < σ * (θ * lineX a N) := by
        refine h4.lt_of_ne fun e => hne ?_
        rcases hσ with rfl | rfl <;> simpa using e
      have hc : Continuous fun θ' : ℝ => (σ : ℝ) * (θ' * lineX a N) := by fun_prop
      exact (hc.tendsto θ).eventually (lt_mem_nhds h5) |>.mono fun _ h => h.le
  filter_upwards [h1, h2] with θ' h3 h4 l j h
  obtain ⟨v, hv, b, rfl, rfl⟩ := hF' l j h
  have h5 := h3 v hv
  have h6 : (b : ℝ) * (σ * lineY a N) ≤ b * (σ * (θ' * lineX a N)) :=
    mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg b)
  push_cast
  linarith

end periodic


/-! ### The slopes in the hull -/

section graph

variable {c : ℤ → ℤ} {e : Fin 2 → ℤ} (h : IsGraph c b (lineX b) (lineY b)) (hb : IsLine e b)

include h

/-- The hull in terms of shifts. -/
theorem mem_hull_iff {θ : ℝ} : θ ∈ hull c ↔ (∃ l j : ℤ, (l, j) ∈ shifts b ∧ θ * l + 1 ≤ j) ∧
    ∃ l j : ℤ, (l, j) ∈ shifts b ∧ (j : ℝ) ≤ θ * l - 1 := by
  refine and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨L, s, hL, hs⟩
    exact ⟨L, _, h.mem_shifts.2 ⟨hL, s, rfl⟩, by exact_mod_cast hs⟩
  · rintro ⟨l, j, hlj, hj⟩
    obtain ⟨hl, s, rfl⟩ := h.mem_shifts.1 hlj
    exact ⟨l, s, hl, by exact_mod_cast hj⟩
  · rintro ⟨L, s, hL, hs⟩
    exact ⟨L, _, h.mem_shifts.2 ⟨hL, s, rfl⟩, by exact_mod_cast hs⟩
  · rintro ⟨l, j, hlj, hj⟩
    obtain ⟨hl, s, rfl⟩ := h.mem_shifts.1 hlj
    exact ⟨l, s, hl, by exact_mod_cast hj⟩

include hb

/-- A graph goes to the right. -/
theorem class_pos : 0 < e 1 := by
  obtain ⟨-, N, hN, hp, -, h1⟩ := hb
  obtain ⟨m, hm, -⟩ := h.exists_column 0
  have h2 := lineX_add_mul_period hp m 1
  have h3 := h.mono (Int.add_one_le_of_lt (by omega : m < m + 1 * N))
  have h4 := (h.isWalk.of_three hm).1
  omega

/-- The slope of a graph that is not straight is in its hull. -/
theorem slope_mem_hull (hs : ∀ v, ¬ IsStraight v b) (hw : IsWide b) : (e 0 / e 1 : ℝ) ∈ hull c := by
  have h1 := class_pos h hb
  have h1' : (0 : ℝ) < e 1 := by exact_mod_cast h1
  have h2 : ¬ ∀ l j, (l, j) ∈ shifts b → |e 1 * j - e 0 * l| < |e 1| := fun h2 => by
    obtain ⟨v, hv⟩ := hb.exists_isStraight hw h1.ne' h2
    exact hs v hv
  push Not at h2
  obtain ⟨l, j, h3, h4⟩ := h2
  obtain ⟨-, N, hN, hp, h5, h6⟩ := hb
  obtain ⟨k, hk⟩ := sub_mem_shifts hp hN h3
  have h7 := hk k le_rfl
  rw [h5, h6] at h7
  rw [abs_of_pos h1, le_abs] at h4
  have e1 : ∀ x : ℝ, (e 0 / e 1 : ℝ) * x = e 0 * x / e 1 := fun x => by ring
  rw [mem_hull_iff h]
  rcases h4 with h4 | h4
  · have h8 : (e 1 : ℝ) ≤ e 1 * j - e 0 * l := by exact_mod_cast h4
    refine ⟨⟨l, j, h3, ?_⟩, _, _, h7, ?_⟩
    · rw [e1, ← le_sub_iff_add_le, div_le_iff₀ h1']
      linarith
    · rw [e1, le_sub_iff_add_le, le_div_iff₀ h1']
      push_cast
      linarith
  · have h8 : (e 1 : ℝ) ≤ -(e 1 * j - e 0 * l) := by exact_mod_cast h4
    refine ⟨⟨_, _, h7, ?_⟩, l, j, h3, ?_⟩
    · rw [e1, ← le_sub_iff_add_le, div_le_iff₀ h1']
      push_cast
      linarith
    · rw [e1, le_sub_iff_add_le, le_div_iff₀ h1']
      linarith

/-- The hull is compact. -/
theorem isCompact_hull (hs : ∀ v, ¬ IsStraight v b) (hw : IsWide b) : IsCompact (hull c) := by
  have h0 := slope_mem_hull h hb hs hw
  have h1 : (0 : ℝ) < e 1 := by exact_mod_cast class_pos h hb
  obtain ⟨-, N, hN, hp, h5, h6⟩ := hb
  obtain ⟨F, hF, hF'⟩ := exists_finset_shifts hp hN
  rw [h5, h6] at hF'
  have hpos : ∀ {l j : ℤ}, (l, j) ∈ shifts b → (0 : ℝ) < l := fun hlj => by
    exact_mod_cast (h.mem_shifts.1 hlj).1
  suffices heq : hull c = (⋃ v ∈ F, Set.Icc (e 0 / e 1 : ℝ) ((v.2 - 1) / v.1)) ∪
      ⋃ v ∈ F, Set.Icc ((v.2 + 1) / v.1 : ℝ) (e 0 / e 1) by
    rw [heq]
    exact (F.isCompact_biUnion fun _ _ => isCompact_Icc).union
      (F.isCompact_biUnion fun _ _ => isCompact_Icc)
  have h0' := (mem_hull_iff h).1 h0
  ext θ
  rw [mem_hull_iff h]
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_Icc, exists_prop]
  constructor
  · rintro ⟨⟨l, j, h2, h3⟩, l', j', h2', h3'⟩
    rcases le_total (e 0 / e 1 : ℝ) θ with hθ | hθ
    · obtain ⟨v, hv, k, rfl, rfl⟩ := hF' l j h2
      refine Or.inl ⟨v, hv, hθ, ?_⟩
      rw [le_div_iff₀ (hpos (hF v hv))]
      rw [div_le_iff₀ h1] at hθ
      have := mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg (α := ℝ) k)
      push_cast at h3
      linarith
    · obtain ⟨v, hv, k, rfl, rfl⟩ := hF' l' j' h2'
      refine Or.inr ⟨v, hv, ?_, hθ⟩
      rw [div_le_iff₀ (hpos (hF v hv))]
      rw [le_div_iff₀ h1] at hθ
      have := mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg (α := ℝ) k)
      push_cast at h3'
      linarith
  · rintro (⟨v, hv, h2, h3⟩ | ⟨v, hv, h2, h3⟩)
    · rw [le_div_iff₀ (hpos (hF v hv))] at h3
      obtain ⟨-, l, j, h4, h4'⟩ := h0'
      refine ⟨⟨v.1, v.2, hF v hv, by linarith⟩, l, j, h4, h4'.trans ?_⟩
      have := mul_le_mul_of_nonneg_right h2 (hpos h4).le
      linarith
    · rw [div_le_iff₀ (hpos (hF v hv))] at h2
      obtain ⟨⟨l, j, h4, h4'⟩, -⟩ := h0'
      refine ⟨⟨l, j, h4, le_trans ?_ h4'⟩, v.1, v.2, hF v hv, by linarith⟩
      have := mul_le_mul_of_nonneg_right h3 (hpos h4).le
      linarith

omit hb in
/-- The hull is convex. -/
theorem mem_hull_of_le {θ θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ hull c) (h₂ : θ₂ ∈ hull c) (h1 : θ₁ ≤ θ)
    (h2 : θ ≤ θ₂) : θ ∈ hull c := by
  rw [mem_hull_iff h] at *
  obtain ⟨-, l, j, h3, h4⟩ := h₁
  obtain ⟨⟨l', j', h3', h4'⟩, -⟩ := h₂
  have h5 : (0 : ℝ) < l := by exact_mod_cast (h.mem_shifts.1 h3).1
  have h5' : (0 : ℝ) < l' := by exact_mod_cast (h.mem_shifts.1 h3').1
  have h6 := mul_le_mul_of_nonneg_right h1 h5.le
  have h6' := mul_le_mul_of_nonneg_right h2 h5'.le
  exact ⟨⟨l', j', h3', by linarith⟩, l, j, h3, by linarith⟩

/-- Multiples of the class are shifts. -/
theorem mul_mem_shifts {k : ℤ} (hk : 0 < k) : (k * e 1, k * e 0) ∈ shifts b := by
  have h1 := class_pos h hb
  obtain ⟨-, N, hN, hp, h5, h6⟩ := hb
  have h2 := add_mul_period (h.periodic hp) 0 k
  rw [h5, h6] at h2
  exact h.mem_shifts.2 ⟨by positivity, 0, by omega⟩

/-- A graph has shifts above lines of smaller slopes. -/
theorem exists_shifts_of_lt {θ : ℝ} (hθ : θ < e 0 / e 1) :
    ∃ l j : ℤ, (l, j) ∈ shifts b ∧ θ * l + 1 < j := by
  rw [lt_div_iff₀ (by exact_mod_cast class_pos h hb), ← sub_pos] at hθ
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (e 0 - θ * e 1))
  have hk0 : 0 < k := Nat.cast_pos.1 ((one_div_pos.2 hθ).trans hk)
  rw [div_lt_iff₀ hθ] at hk
  refine ⟨_, _, mul_mem_shifts h hb (k := k) (by omega), ?_⟩
  push_cast
  linarith

/-- A graph has shifts below lines of greater slopes. -/
theorem exists_shifts_of_gt {θ : ℝ} (hθ : e 0 / e 1 < θ) :
    ∃ l j : ℤ, (l, j) ∈ shifts b ∧ (j : ℝ) < θ * l - 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast class_pos h hb), ← sub_pos] at hθ
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (θ * e 1 - e 0))
  have hk0 : 0 < k := Nat.cast_pos.1 ((one_div_pos.2 hθ).trans hk)
  rw [div_lt_iff₀ hθ] at hk
  refine ⟨_, _, mul_mem_shifts h hb (k := k) (by omega), ?_⟩
  push_cast
  linarith

/-- Between the slope of a graph and another slope in its hull the graph passes both ways. -/
theorem exists_shifts_of_mem_hull {θ θ₀ : ℝ} (h₀ : θ₀ ∈ hull c)
    (h1 : θ₀ < θ ∧ θ < e 0 / e 1 ∨ e 0 / e 1 < θ ∧ θ < θ₀) :
    (∃ l j : ℤ, (l, j) ∈ shifts b ∧ θ * l + 1 < j) ∧
      ∃ l j : ℤ, (l, j) ∈ shifts b ∧ (j : ℝ) < θ * l - 1 := by
  obtain ⟨⟨l, j, h2, h3⟩, l', j', h2', h3'⟩ := (mem_hull_iff h).1 h₀
  have hl : (0 : ℝ) < l := by exact_mod_cast (h.mem_shifts.1 h2).1
  have hl' : (0 : ℝ) < l' := by exact_mod_cast (h.mem_shifts.1 h2').1
  rcases h1 with ⟨h1, h4⟩ | ⟨h1, h4⟩
  · exact ⟨exists_shifts_of_lt h hb h4, l', j', h2', by linarith [mul_lt_mul_of_pos_right h1 hl']⟩
  · exact ⟨⟨l, j, h2, by linarith [mul_lt_mul_of_pos_right h4 hl]⟩, exists_shifts_of_gt h hb h1⟩

/-- If a line passes over a graph with the sign `σ`, then it passes with this sign over straight
lines with slopes as near as one likes to one in the hull of the graph. -/
theorem exists_mem_hull (hs : ∀ v, ¬ IsStraight v b) (hw : IsWide b) (hσ : σ = 1 ∨ σ = -1)
    {l j s : ℤ} (hj : σ * (c (s + l) - c s) + 2 ≤ σ * j) :
    ∃ θ₀ ∈ hull c, θ₀ ∈ closure {θ : ℝ | σ * (θ * l) + 1 < σ * j} := by
  have h0 := slope_mem_hull h hb hs hw
  by_cases h1 : (σ : ℝ) * ((e 0 / e 1 : ℝ) * l) + 1 < σ * j
  · exact ⟨_, h0, subset_closure h1⟩
  rw [not_lt] at h1
  have hj' : (σ : ℝ) * (c (s + l) - c s) + 2 ≤ σ * j := by exact_mod_cast hj
  have hl : l ≠ 0 := by
    rintro rfl
    simp at h1 hj'
    linarith
  have hl' : (l : ℝ) ≠ 0 := Int.cast_ne_zero.2 hl
  have e0 : (j - σ : ℝ) / l * l = j - σ := div_mul_cancel₀ _ hl'
  generalize (j - σ : ℝ) / l = θ₀ at e0
  generalize (e 0 / e 1 : ℝ) = μ at h0 h1
  obtain ⟨⟨L, t, hL, ht⟩, L', t', hL', ht'⟩ := h0
  have hle : ∀ {x y : ℝ} {L : ℤ}, 0 < L → x ≤ y → x * L ≤ y * L := fun hL h =>
    mul_le_mul_of_nonneg_right h (by exact_mod_cast hL.le)
  refine ⟨θ₀, ?_, Metric.mem_closure_iff.2 fun r hr => ⟨θ₀ - σ * (r / (2 * l)), ?_, ?_⟩⟩
  · rcases hl.lt_or_gt with hl | hl
    · have hl' : (l : ℝ) < 0 := by exact_mod_cast hl
      rcases hσ with rfl | rfl
      · have h2 : μ ≤ θ₀ := (mul_le_mul_right_of_neg hl').1 (by push_cast at *; linarith)
        refine ⟨⟨-l, s + l, by omega, ?_⟩, L', t', hL', ?_⟩
        · rw [add_neg_cancel_right]
          push_cast at *
          linarith
        · linarith [hle hL' h2]
      · have h2 : θ₀ ≤ μ := (mul_le_mul_right_of_neg hl').1 (by push_cast at *; linarith)
        refine ⟨⟨L, t, hL, ?_⟩, -l, s + l, by omega, ?_⟩
        · linarith [hle hL h2]
        · rw [add_neg_cancel_right]
          push_cast at *
          linarith
    · have hl' : (0 : ℝ) < l := by exact_mod_cast hl
      rcases hσ with rfl | rfl
      · have h2 : θ₀ ≤ μ := le_of_mul_le_mul_right (by push_cast at *; linarith) hl'
        refine ⟨⟨L, t, hL, ?_⟩, l, s, hl, ?_⟩
        · linarith [hle hL h2]
        · push_cast at *
          linarith
      · have h2 : μ ≤ θ₀ := le_of_mul_le_mul_right (by push_cast at *; linarith) hl'
        refine ⟨⟨l, s, hl, ?_⟩, L', t', hL', ?_⟩
        · push_cast at *
          linarith
        · linarith [hle hL' h2]
  · have e1 : r / (2 * l) * l = r / 2 := by field_simp
    have e2 : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    show (σ : ℝ) * ((θ₀ - σ * (r / (2 * l))) * l) + 1 < σ * j
    rw [sub_mul, e0, mul_assoc, e1, mul_sub, mul_sub, e2, ← mul_assoc, e2]
    linarith
  · have e1 : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have e2 : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
    rw [Real.dist_eq, sub_sub_cancel, abs_mul, e1, one_mul, abs_div, abs_mul, abs_two,
      abs_of_pos hr, div_lt_iff₀ (by positivity)]
    nlinarith

end graph

end FurtherProofs.GraphManifold.Words
