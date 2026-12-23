/-
The places of two jogs at a crossing.
-/
import Canon.Lemmas.Knot.RectSurface.Ordered.Insert
import Canon.Lemmas.Knot.RectSurface.Ordered.Jog
import Canon.Lemmas.Knot.RectSurface.Ordered.Marks
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Sites of jogs

A jog site on a circle is a time inside an interval of the rail, an interval of the other kind on
which the shift of the jog is taken back, and a window of less than one period that contains both
and no time of a common point of two circles.  Both times of a crossing have sites that keep off
each other (`Knot.SpineModel.IsRectilinear.exists_sites`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ}

/-- A place for a jog. -/
structure Site where
  /-- The circle. -/
  circle : ℕ
  /-- The number of the gap between turning times with the jog. -/
  index : ℤ
  /-- The time of the jog. -/
  time : ℝ
  /-- The number of the gap in which the shift is taken back. -/
  back : ℤ
  /-- The beginning of the way back. -/
  low : ℝ
  /-- The end of the way back. -/
  high : ℝ
  /-- The centre of the window. -/
  centre : ℝ
  /-- Half the length of the window. -/
  radius : ℝ

/-- The two sites fit the rails, with margin `ρ`. -/
structure AreSites (g : ℕ) (r : ℕ → Rail) (ρ : ℝ) (S : Fin 2 → Site) : Prop where
  pos : 0 < ρ
  lt : ∀ s, (S s).circle < 2 * g
  parity : ∀ s : Fin 2, (S s).index % 2 = ((s : ℕ) : ℤ)
  back_parity : ∀ s : Fin 2, (S s).back % 2 ≠ ((s : ℕ) : ℤ)
  time_mem : ∀ s, (r (S s).circle).τ (S s).index + 4 * ρ < (S s).time ∧
    (S s).time + 4 * ρ < (r (S s).circle).τ ((S s).index + 1)
  back_mem : ∀ s, (r (S s).circle).τ (S s).back + ρ < (S s).low ∧ (S s).low < (S s).high ∧
    (S s).high + ρ < (r (S s).circle).τ ((S s).back + 1)
  radius_lt : ∀ s, (S s).radius < π
  in_window : ∀ s, |(S s).time - (S s).centre| + 4 * ρ ≤ (S s).radius ∧
    |(S s).low - (S s).centre| + ρ ≤ (S s).radius ∧ |(S s).high - (S s).centre| + ρ ≤ (S s).radius
  mark_far : ∀ (s : Fin 2) (n : ℤ),
    ((S s).circle + 1 < 2 * g → (S s).radius + ρ < |π + n * (2 * π) - (S s).centre|) ∧
      (0 < (S s).circle → (S s).radius + ρ < |n * (2 * π) - (S s).centre|)
  apart : ∀ (s s' : Fin 2), (S s).circle = (S s').circle → ∀ n : ℤ,
    ∀ x ∈ Icc (S s).low (S s).high, 4 * ρ < |x + n * (2 * π) - (S s').time|
  gap : ∀ l < 2 * g, ∀ i, 4 * ρ ≤ (r l).τ (i + 2) - (r l).τ i

variable {d : SpineData} {r : ℕ → Rail}

theorem Rail.IsRailOf.exists_gap_pos {c : ℝ → EuclideanSpace ℝ (Fin 3)} {r : Rail}
    (h : r.IsRailOf c) : ∃ γ > 0, ∀ i, γ ≤ r.τ (i + 2) - r.τ i := by
  have hm : 0 < 2 * r.m := by linarith [h.pos]
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image (Finset.range (2 * r.m))
    (fun i : ℕ => r.τ ((i : ℤ) + 2) - r.τ i) ⟨0, Finset.mem_range.2 hm⟩
  refine ⟨_, sub_pos.2 (h.strictMono (by omega : (i₀ : ℤ) < i₀ + 2)), fun i => ?_⟩
  have hM : (2 * r.m : ℤ) ≠ 0 := by omega
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = i % (2 * r.m) :=
    ⟨(i % (2 * r.m)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hM)⟩
  have hl' : l < 2 * r.m := by
    have := Int.emod_lt_of_pos i (show (0 : ℤ) < 2 * r.m by omega)
    omega
  have hi : i = l + i / (2 * r.m) * (2 * r.m) := by linarith [Int.emod_add_mul_ediv i (2 * r.m)]
  have e := hmin l (Finset.mem_range.2 hl')
  rw [hi, show (l : ℤ) + i / (2 * r.m) * (2 * r.m) + 2 = l + 2 + i / (2 * r.m) * (2 * r.m) by ring,
    h.period_int, h.period_int]
  linarith

namespace IsRectilinear

/-- The window and the way back of a site at a time that is not one of a common point. -/
theorem exists_site (h : IsRectilinear g a δ d r) (hδ : IsWindow g a δ) {l : ℕ}
    (hl : l < 2 * g) {t : ℝ}
    (ht : ∀ n : ℤ, (l + 1 < 2 * g → t ≠ π + n * (2 * π)) ∧ (0 < l → t ≠ n * (2 * π)))
    {p : ℤ} (hp : p = 0 ∨ p = 1) {E : Set ℝ} (hE : E.Countable) :
    ∃ (A B z : ℝ) (i : ℤ), t ∈ Ioo A B ∧ z ∈ Ioo A B ∧ B ≤ A + 2 * π ∧ i % 2 = p ∧
      z ∈ Ioo ((r l).τ i) ((r l).τ (i + 1)) ∧ z ∉ E ∧
      ∀ n : ℤ, (l + 1 < 2 * g → π + n * (2 * π) ∉ Ioo A B) ∧
        (0 < l → n * (2 * π) ∉ Ioo A B) := by
  have hr := h.rail l hl
  have hπ := Real.pi_pos
  suffices hwin : ∃ (A B : ℝ) (i : ℤ), t ∈ Ioo A B ∧ B ≤ A + 2 * π ∧ i % 2 = p ∧
      max A ((r l).τ i) < min B ((r l).τ (i + 1)) ∧
      ∀ n : ℤ, (l + 1 < 2 * g → π + n * (2 * π) ∉ Ioo A B) ∧
        (0 < l → n * (2 * π) ∉ Ioo A B) by
    obtain ⟨A, B, i, htA, hAB, hip, hlt, hm⟩ := hwin
    obtain ⟨z, hz, hzE⟩ := (Set.Countable.dense_compl ℝ hE).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hlt)
    exact ⟨A, B, z, i, htA,
      ⟨(le_max_left _ _).trans_lt hzE.1, hzE.2.trans_le (min_le_left _ _)⟩, hAB, hip,
      ⟨(le_max_right _ _).trans_lt hzE.1, hzE.2.trans_le (min_le_right _ _)⟩, hz, hm⟩
  -- the marks have the kinds of their intervals
  have hmarkH : l + 1 < 2 * g → ∀ n : ℤ, ∃ i : ℤ, i % 2 = 1 ∧
      π + n * (2 * π) ∈ Ioo ((r l).τ i) ((r l).τ (i + 1)) := fun hk n => by
    obtain ⟨q, hq⟩ := (h.marks hδ hk n).1
    exact ⟨2 * q + 1, by omega, by rwa [show 2 * q + 1 + 1 = 2 * q + 2 by ring]⟩
  have hmarkV : 0 < l → ∀ n : ℤ, ∃ i : ℤ, i % 2 = 0 ∧
      (n * (2 * π) : ℝ) ∈ Ioo ((r l).τ i) ((r l).τ (i + 1)) := fun hk n => by
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    obtain ⟨q, hq⟩ := (h.marks hδ hl n).2
    exact ⟨2 * q, by omega, hq⟩
  -- an interval of the wanted kind meets every window ending at a mark
  have hmeet : ∀ A B : ℝ, A < B → B ≤ A + 2 * π → ∀ iA : ℤ,
      A ∈ Ioo ((r l).τ iA) ((r l).τ (iA + 1)) → (B = A + 2 * π ∨ ∃ iB : ℤ,
        iB % 2 ≠ iA % 2 ∧ B ∈ Ioo ((r l).τ iB) ((r l).τ (iB + 1))) →
      ∃ i : ℤ, i % 2 = p ∧ max A ((r l).τ i) < min B ((r l).τ (i + 1)) := by
    intro A B hAB _ iA hA hB
    by_cases hpA : iA % 2 = p
    · exact ⟨iA, hpA, max_lt (lt_min hAB hA.2) (lt_min (hA.1.trans hAB) (hr.strictMono (lt_add_one _)))⟩
    rcases hB with rfl | ⟨iB, hne, hB⟩
    · have h2 : (r l).τ (iA + 2) ≤ (r l).τ iA + 2 * π := by
        rw [← hr.period]
        exact hr.strictMono.monotone (by have := hr.pos; omega)
      refine ⟨iA + 1, by omega, max_lt (lt_min hAB (hA.2.trans (hr.strictMono (lt_add_one _))))
        (lt_min ?_ (hr.strictMono (lt_add_one _)))⟩
      rw [show iA + 2 = iA + 1 + 1 by ring] at h2
      linarith [hr.strictMono (lt_add_one (iA + 1)), hA.1]
    · exact ⟨iB, by omega, max_lt (lt_min hAB (hAB.trans hB.2))
        (lt_min hB.1 (hr.strictMono (lt_add_one _)))⟩
  by_cases h1 : l + 1 < 2 * g <;> by_cases h0 : 0 < l
  · -- both kinds: consecutive multiples of π
    set k : ℤ := ⌊t / π⌋ with hk
    have hk1 : (k : ℝ) * π ≤ t := (le_div_iff₀ hπ).1 (Int.floor_le _)
    have hk2 : t < (k + 1 : ℝ) * π := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one _)
    have hno : ∀ n : ℤ, (π + n * (2 * π) : ℝ) ∉ Ioo (k * π) ((k + 1) * π) ∧
        (n * (2 * π) : ℝ) ∉ Ioo (k * π) ((k + 1) * π) := fun n => by
      constructor <;> intro hm
      · have a1 : (k : ℝ) < 2 * n + 1 := lt_of_mul_lt_mul_right (by linarith [hm.1]) hπ.le
        have a2 : (2 * n + 1 : ℝ) < k + 1 := lt_of_mul_lt_mul_right (by linarith [hm.2]) hπ.le
        norm_cast at a1 a2
        omega
      · have a1 : (k : ℝ) < 2 * n := lt_of_mul_lt_mul_right (by linarith [hm.1]) hπ.le
        have a2 : (2 * n : ℝ) < k + 1 := lt_of_mul_lt_mul_right (by linarith [hm.2]) hπ.le
        norm_cast at a1 a2
        omega
    obtain ⟨n, hn | hn⟩ : ∃ n : ℤ, k = 2 * n ∨ k = 2 * n + 1 := ⟨k / 2, by omega⟩
    · obtain ⟨iA, pA, hA⟩ := hmarkV h0 n
      obtain ⟨iB, pB, hB⟩ := hmarkH h1 n
      have eA : (k : ℝ) * π = n * (2 * π) := by rw [hn]; push_cast; ring
      have eB : ((k : ℝ) + 1) * π = π + n * (2 * π) := by rw [hn]; push_cast; ring
      have htA : (k : ℝ) * π < t := hk1.lt_of_ne fun e => (ht n).2 h0 (by linarith)
      obtain ⟨i, hi, hlt⟩ := hmeet _ _ (htA.trans hk2) (by linarith) iA (eA ▸ hA)
        (Or.inr ⟨iB, by omega, eB ▸ hB⟩)
      exact ⟨_, _, i, ⟨htA, hk2⟩, by linarith, hi, hlt,
        fun m => ⟨fun _ => (hno m).1, fun _ => (hno m).2⟩⟩
    · obtain ⟨iA, pA, hA⟩ := hmarkH h1 n
      obtain ⟨iB, pB, hB⟩ := hmarkV h0 (n + 1)
      have eA : (k : ℝ) * π = π + n * (2 * π) := by rw [hn]; push_cast; ring
      have eB : ((k : ℝ) + 1) * π = ((n + 1 : ℤ) : ℝ) * (2 * π) := by rw [hn]; push_cast; ring
      have htA : (k : ℝ) * π < t := hk1.lt_of_ne fun e => (ht n).1 h1 (by linarith)
      obtain ⟨i, hi, hlt⟩ := hmeet _ _ (htA.trans hk2) (by linarith) iA (eA ▸ hA)
        (Or.inr ⟨iB, by omega, eB ▸ hB⟩)
      exact ⟨_, _, i, ⟨htA, hk2⟩, by linarith, hi, hlt,
        fun m => ⟨fun _ => (hno m).1, fun _ => (hno m).2⟩⟩
  all_goals
    -- one kind: one period from a mark
    obtain ⟨c₀, iA, hc₀, hA, hc⟩ : ∃ (c₀ : ℝ) (iA : ℤ → ℤ),
        (∀ n : ℤ, t ≠ c₀ + n * (2 * π)) ∧
        (∀ n : ℤ, c₀ + n * (2 * π) ∈ Ioo ((r l).τ (iA n)) ((r l).τ (iA n + 1))) ∧
        ∀ n : ℤ, (l + 1 < 2 * g → c₀ = π) ∧ (0 < l → c₀ = 0) := by
      first
        | choose f _ hf using hmarkH h1
          exact ⟨π, f, fun n => (ht n).1 h1, hf, fun n => ⟨fun _ => rfl, fun hh => absurd hh h0⟩⟩
        | choose f _ hf using hmarkV (by omega)
          exact ⟨0, f, fun n => by rw [zero_add]; exact (ht n).2 (by omega),
            fun n => by rw [zero_add]; exact hf n,
            fun n => ⟨fun hh => absurd hh h1, fun _ => rfl⟩⟩
    set n := ⌊(t - c₀) / (2 * π)⌋ with hndef
    have hn1 : (n : ℝ) * (2 * π) ≤ t - c₀ := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le _)
    have hn2 : t - c₀ < (n + 1 : ℝ) * (2 * π) :=
      (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one _)
    have htA : c₀ + n * (2 * π) < t :=
      (show c₀ + n * (2 * π) ≤ t by linarith).lt_of_ne fun e => hc₀ n e.symm
    obtain ⟨i, hi, hlt⟩ := hmeet (c₀ + n * (2 * π)) (c₀ + n * (2 * π) + 2 * π) (by linarith)
      le_rfl (iA n) (hA n) (Or.inl rfl)
    have hno : ∀ m : ℤ, c₀ + m * (2 * π) ∉
        Ioo (c₀ + n * (2 * π)) (c₀ + n * (2 * π) + 2 * π) := fun m hm => by
      have a1 : (n : ℝ) < m :=
        lt_of_mul_lt_mul_right (by linarith [hm.1]) Real.two_pi_pos.le
      have a2 : (m : ℝ) < n + 1 :=
        lt_of_mul_lt_mul_right (by linarith [hm.2]) Real.two_pi_pos.le
      norm_cast at a1 a2
      omega
    refine ⟨_, _, i, ⟨htA, by linarith⟩, le_rfl, hi, hlt,
      fun m => ⟨fun hh => ?_, fun hh => ?_⟩⟩
    · simpa [(hc m).1 hh] using hno m
    · rw [show (m : ℝ) * (2 * π) = c₀ + m * (2 * π) by rw [(hc m).2 hh, zero_add]]; exact hno m

/-- A margin below a positive number, below finitely many of them. -/
theorem eventually_margin {x : ℝ} (hx : 0 < x) (K : ℝ) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), K * ρ < x := by
  have : Tendsto (fun ρ => K * ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul K).mono_left nhdsWithin_le_nhds
  exact this.eventually (gt_mem_nhds hx)

/-- **A crossing has a pair of sites with every small margin.** -/
theorem exists_sites (h : IsRectilinear g a δ d r) (hδ : IsWindow g a δ) {k j : ℕ} {θ φ : ℝ}
    (hc : IsCrossing g a d r k θ j φ) :
    ∃ S : Fin 2 → Site, (S 0).circle = j ∧ (S 0).time = φ ∧ (S 1).circle = k ∧ (S 1).time = θ ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), AreSites g r ρ S := by
  classical
  obtain ⟨qH, hqH⟩ := hc.hor
  obtain ⟨qV, hqV⟩ := h.exists_vert_interior hc
  set l : Fin 2 → ℕ := ![j, k] with hldef
  set t : Fin 2 → ℝ := ![φ, θ] with htdef
  set i₀ : Fin 2 → ℤ := ![2 * qV, 2 * qH + 1] with hidef
  have hl : ∀ s, l s < 2 * g := fun s => by fin_cases s; exacts [hc.lt_snd, hc.lt_fst]
  have hti : ∀ s, t s ∈ Ioo ((r (l s)).τ (i₀ s)) ((r (l s)).τ (i₀ s + 1)) := fun s => by
    fin_cases s
    · exact hqV
    · show θ ∈ Ioo ((r k).τ (2 * qH + 1)) ((r k).τ (2 * qH + 1 + 1))
      rwa [show 2 * qH + 1 + 1 = 2 * qH + 2 by ring]
  have hpar : ∀ s : Fin 2, i₀ s % 2 = ((s : ℕ) : ℤ) := fun s => by
    fin_cases s
    · show (2 * qV) % 2 = 0
      omega
    · show (2 * qH + 1) % 2 = 1
      omega
  have hne : ∀ s, ∀ n : ℤ, (l s + 1 < 2 * g → t s ≠ π + n * (2 * π)) ∧
      (0 < l s → t s ≠ n * (2 * π)) := fun s => by
    fin_cases s
    exacts [(h.crossing_ne_mark hδ hc).2, (h.crossing_ne_mark hδ hc).1]
  have hE : ((range fun n : ℤ => φ + n * (2 * π)) ∪ range fun n : ℤ => θ + n * (2 * π)).Countable :=
    (countable_range _).union (countable_range _)
  choose A B z ib htw hzw hlen hib hz hzE hmark using fun s : Fin 2 =>
    h.exists_site hδ (hl s) (hne s) (p := 1 - ((s : ℕ) : ℤ)) (by omega) hE
  -- how much room there is
  obtain ⟨η, hη, hzfar⟩ : ∃ η > 0, ∀ (s s' : Fin 2) (n : ℤ), η ≤ |z s + n * (2 * π) - t s'| := by
    have hone : ∀ s s' : Fin 2, ∃ η > 0, ∀ n : ℤ, η ≤ |z s + n * (2 * π) - t s'| := fun s s' => by
      obtain ⟨η, hη, hb⟩ := exists_translate_dist (z s) (t s')
      refine ⟨η, hη, fun n => (hb n).resolve_left fun e => hzE s ?_⟩
      have e' : z s = t s' + (-n : ℤ) * (2 * π) := by push_cast; linarith
      fin_cases s'
      exacts [Or.inl ⟨-n, e'.symm⟩, Or.inr ⟨-n, e'.symm⟩]
    choose η hη hb using hone
    exact ⟨min (min (η 0 0) (η 0 1)) (min (η 1 0) (η 1 1)),
      lt_min (lt_min (hη _ _) (hη _ _)) (lt_min (hη _ _) (hη _ _)), fun s s' n => by
      refine le_trans ?_ (hb s s' n)
      fin_cases s <;> fin_cases s' <;> simp⟩
  set S : Fin 2 → Site := fun s =>
    { circle := l s, index := i₀ s, time := t s, back := ib s
      low := z s - min (min (z s - (r (l s)).τ (ib s)) ((r (l s)).τ (ib s + 1) - z s))
        (min (z s - A s) (min (B s - z s) η)) / 4
      high := z s + min (min (z s - (r (l s)).τ (ib s)) ((r (l s)).τ (ib s + 1) - z s))
        (min (z s - A s) (min (B s - z s) η)) / 4
      centre := (A s + B s) / 2
      radius := (B s - A s) / 2 - min (min (t s - A s) (B s - t s))
        (min (z s - A s) (B s - z s)) / 2 } with hSdef
  set w : Fin 2 → ℝ := fun s => min (min (z s - (r (l s)).τ (ib s)) ((r (l s)).τ (ib s + 1) - z s))
    (min (z s - A s) (min (B s - z s) η)) with hwdef
  set v : Fin 2 → ℝ := fun s => min (min (t s - A s) (B s - t s)) (min (z s - A s) (B s - z s))
    with hvdef
  have hw : ∀ s, 0 < w s := fun s => lt_min (lt_min (by linarith [(hz s).1]) (by linarith [(hz s).2]))
    (lt_min (by linarith [(hzw s).1]) (lt_min (by linarith [(hzw s).2]) hη))
  have hw' : ∀ s, w s ≤ z s - (r (l s)).τ (ib s) ∧ w s ≤ (r (l s)).τ (ib s + 1) - z s ∧
      w s ≤ z s - A s ∧ w s ≤ B s - z s ∧ w s ≤ η := fun s => by
    simp only [hwdef]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  have hv : ∀ s, 0 < v s := fun s => lt_min (lt_min (by linarith [(htw s).1])
    (by linarith [(htw s).2])) (lt_min (by linarith [(hzw s).1]) (by linarith [(hzw s).2]))
  have hv' : ∀ s, v s ≤ t s - A s ∧ v s ≤ B s - t s ∧ v s ≤ z s - A s ∧ v s ≤ B s - z s :=
    fun s => by
      simp only [hvdef]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  have hSlow : ∀ s, (S s).low = z s - w s / 4 ∧ (S s).high = z s + w s / 4 ∧
      (S s).radius = (B s - A s) / 2 - v s / 2 := fun s => ⟨rfl, rfl, rfl⟩
  refine ⟨S, rfl, rfl, rfl, rfl, ?_⟩
  choose γ hγ hgap using fun l : {l : ℕ // l < 2 * g} => (h.rail l.1 l.2).exists_gap_pos
  have hevG : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ l ∈ (Finset.range (2 * g)).attach,
      4 * ρ < γ ⟨l.1, Finset.mem_range.1 l.2⟩ :=
    (Finset.eventually_all _).2 fun l _ => eventually_margin (hγ _) 4
  filter_upwards [self_mem_nhdsWithin, hevG,
    eventually_all.2 fun s => eventually_margin (sub_pos.2 (hti s).1) 4,
    eventually_all.2 fun s => eventually_margin (sub_pos.2 (hti s).2) 4,
    eventually_all.2 fun s => eventually_margin (hw s) 16,
    eventually_all.2 fun s => eventually_margin (hv s) 16] with ρ hρ hρG hρ1 hρ2 hρw hρv
  have hρ0 : (0 : ℝ) < ρ := hρ
  exact {
    pos := hρ0
    lt := hl
    parity := hpar
    back_parity := fun s => by
      show ib s % 2 ≠ _
      rw [hib s]
      omega
    time_mem := fun s => ⟨by linarith [hρ1 s], by linarith [hρ2 s]⟩
    back_mem := fun s => by
      rw [(hSlow s).1, (hSlow s).2.1]
      exact ⟨by linarith [hρw s, (hw' s).1], by linarith [hw s],
        by linarith [hρw s, (hw' s).2.1]⟩
    radius_lt := fun s => by
      rw [(hSlow s).2.2]
      linarith [hlen s, hv s]
    in_window := fun s => by
      rw [(hSlow s).1, (hSlow s).2.1, (hSlow s).2.2]
      obtain ⟨v1, v2, v3, v4⟩ := hv' s
      obtain ⟨-, -, w3, w4, -⟩ := hw' s
      have b1 : |t s - (A s + B s) / 2| ≤ (B s - A s) / 2 - v s :=
        abs_le.2 ⟨by linarith, by linarith⟩
      have b2 : |z s - w s / 4 - (A s + B s) / 2| ≤ (B s - A s) / 2 - v s * (3 / 4) :=
        abs_le.2 ⟨by linarith [hw s], by linarith [hw s]⟩
      have b3 : |z s + w s / 4 - (A s + B s) / 2| ≤ (B s - A s) / 2 - v s * (3 / 4) :=
        abs_le.2 ⟨by linarith [hw s], by linarith [hw s]⟩
      exact ⟨by linarith [hρv s, b1], by linarith [hρv s, b2], by linarith [hρv s, b3]⟩
    mark_far := fun s n => by
      rw [(hSlow s).2.2]
      show (_ → _ < |_ - (A s + B s) / 2|) ∧ (_ → _ < |_ - (A s + B s) / 2|)
      have key : ∀ x : ℝ, x ∉ Ioo (A s) (B s) →
          (B s - A s) / 2 - v s / 2 + ρ < |x - (A s + B s) / 2| := fun x hx => by
        have hρv' := hρv s
        rcases not_and_or.1 hx with hx | hx <;> rw [not_lt] at hx
        · exact lt_of_lt_of_le (b := -(x - (A s + B s) / 2)) (by linarith [hv s]) (neg_le_abs _)
        · exact lt_of_lt_of_le (b := x - (A s + B s) / 2) (by linarith [hv s]) (le_abs_self _)
      exact ⟨fun hh => key _ ((hmark s n).1 hh), fun hh => key _ ((hmark s n).2 hh)⟩
    apart := fun s s' _ n x hx => by
      rw [(hSlow s).1, (hSlow s).2.1] at hx
      show 4 * ρ < |x + n * (2 * π) - t s'|
      have h1 := hzfar s s' n
      have h2 := abs_sub_abs_le_abs_sub (z s + n * (2 * π) - t s') (x + n * (2 * π) - t s')
      rw [show z s + n * (2 * π) - t s' - (x + n * (2 * π) - t s') = z s - x by ring] at h2
      have h3 : |z s - x| ≤ w s / 4 := abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
      linarith [hρw s, (hw' s).2.2.2.2]
    gap := fun l hl' i => by
      linarith [hρG ⟨l, Finset.mem_range.2 hl'⟩ (Finset.mem_attach _ _), hgap ⟨l, hl'⟩ i] }

end IsRectilinear

end Knot.SpineModel

end
