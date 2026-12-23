import Canon.Lemmas.Graph.SmallNorm.Main

/-!
# The Dynkin graphs have norm less than two

Each of `A_n`, `D_n`, `E₆`, `E₇`, `E₈` has a positive vector `x` with `B x < 2 x` at every
vertex, so its norm is less than two.

* `SmallNormGraph.Finite.graphNorm_lt`: the finite models have norm less than `2`.
-/

open scoped ENNReal

namespace SmallNormGraph

variable {V : Type*}

/-- A sum against adjacency numbers at most `1` is at most the sum over the neighbours. -/
theorem sum_mul_le_sum {B : ℕ → ℕ} (x : ℕ → ℕ) (s t : Finset ℕ) (hB : ∀ b, B b ≤ 1)
    (hs : ∀ b ∈ t, B b ≠ 0 → b ∈ s) : ∑ b ∈ t, B b * x b ≤ ∑ b ∈ s, x b := by
  classical
  calc ∑ b ∈ t, B b * x b ≤ ∑ b ∈ t, if b ∈ s then x b else 0 :=
        Finset.sum_le_sum fun b hb => by
          by_cases h : B b = 0
          · simp [h]
          · rw [if_pos (hs b hb h)]
            simpa using Nat.mul_le_mul_right (x b) (hB b)
    _ = ∑ b ∈ t ∩ s, x b := Finset.sum_ite_mem t s x
    _ ≤ ∑ b ∈ s, x b := Finset.sum_le_sum_of_subset Finset.inter_subset_right

/-- The adjacency numbers `B` have a positive vector `x` with `B x < 2 x` at every vertex. -/
def Subharmonic {W : Type*} [Fintype W] (B : W → W → ℕ) : Prop :=
  ∃ x : W → ℕ, (∀ a, 0 < x a) ∧ ∀ a, ∑ b, B a b * x b < 2 * x a

/-- The vector `(i + 1) (n - i)` of a path. -/
theorem subharmonic_path (n : ℕ) : Subharmonic (onFin pathAdj n) := by
  refine ⟨fun i => ((i : ℕ) + 1) * (n - i), fun i => Nat.mul_pos (by omega) (by omega),
    fun i => ?_⟩
  simp only [onFin]
  rw [Fin.sum_univ_eq_sum_range (fun b => pathAdj i b * ((b + 1) * (n - b))) n]
  obtain ⟨i, hin⟩ := i
  obtain ⟨r, hr⟩ : ∃ r, n = i + 1 + r := ⟨n - i - 1, by omega⟩
  dsimp only
  have hx : ∀ b ∈ Finset.range n, pathAdj i b ≠ 0 →
      b ∈ Finset.range n ∧ ((i : ℕ) + 1 = b ∨ b + 1 = i) := fun b hb h =>
    ⟨hb, (ite_ne_right_iff.1 h).1⟩
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
  · refine lt_of_le_of_lt (sum_mul_le_sum _ {1} _ (fun b => pathAdj_le_one _ b) fun b hb h => ?_) ?_
    · have := (hx b hb h).2
      simp
      omega
    · subst hr
      simp [hi]
  · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    subst hr
    refine lt_of_le_of_lt (sum_mul_le_sum _ {l, l + 2} _ (fun b => pathAdj_le_one _ b)
      fun b hb h => ?_) ?_
    · have := (hx b hb h).2
      simp
      omega
    · rw [Finset.sum_pair (by omega)]
      have e1 : l + 1 + 1 + r - l = r + 2 := by omega
      have e2 : l + 1 + 1 + r - (l + 2) = r := by omega
      have e3 : l + 1 + 1 + r - (l + 1) = r + 1 := by omega
      rw [e1, e2, e3]
      nlinarith

/-- The vector `L + 1`, `L + 1`, `2 L - 4 (k - 2) ^ 2` of a fork, for large `L`. -/
theorem subharmonic_fork {n : ℕ} (hn : 4 ≤ n) : Subharmonic (onFin forkAdj n) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 8 * n * n := ⟨_, rfl⟩
  let x : ℕ → ℕ := fun k => if k < 2 then L + 1 else 2 * L - 4 * ((k - 2) * (k - 2))
  have hbig : ∀ q, q ≤ n → 8 * (q * q) ≤ L := fun q hq => by
    rw [hL, mul_assoc]
    exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul hq hq)
  refine ⟨fun i => x i, fun i => ?_, fun i => ?_⟩
  · simp only [x]
    split_ifs
    · omega
    · have := hbig ((i : ℕ) - 2) (by omega)
      have : 0 < L := by rw [hL]; positivity
      omega
  have xs : ∀ k, k < 2 → x k = L + 1 := fun k hk => if_pos hk
  have xl : ∀ q, x (q + 2) = 2 * L - 4 * (q * q) := fun q => by simp [x]
  simp only [onFin]
  rw [Fin.sum_univ_eq_sum_range (fun b => forkAdj i b * x b) n]
  have hx : ∀ b, forkAdj i b ≠ 0 → ((i : ℕ) + 1 = b ∧ 1 ≤ (i : ℕ)) ∨ (b + 1 = i ∧ 1 ≤ b) ∨
      ((i : ℕ) = 0 ∧ b = 2) ∨ ((i : ℕ) = 2 ∧ b = 0) := fun b h => (ite_ne_right_iff.1 h).1
  rcases (by omega : (i : ℕ) < 2 ∨ (i : ℕ) = 2 ∨ 3 ≤ (i : ℕ)) with hi | hi | hi
  · refine lt_of_le_of_lt (sum_mul_le_sum _ {2} _ (fun b => forkAdj_le_one _ b) fun b _ h => ?_) ?_
    · have := hx b h
      simp
      omega
    · rw [Finset.sum_singleton, xs _ hi, show x 2 = _ from xl 0]
      omega
  · refine lt_of_le_of_lt (sum_mul_le_sum _ {0, 1, 3} _ (fun b => forkAdj_le_one _ b)
      fun b _ h => ?_) ?_
    · have := hx b h
      simp
      omega
    · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, hi,
        xs 0 (by omega), xs 1 (by omega), show x 3 = _ from xl 1, show x 2 = _ from xl 0]
      have := hbig 1 (by omega)
      omega
  · obtain ⟨q, hq⟩ : ∃ q, (i : ℕ) = q + 3 := ⟨(i : ℕ) - 3, by omega⟩
    rw [hq] at hx ⊢
    have hin : q + 3 < n := hq ▸ i.2
    rw [show x (q + 3) = _ from xl (q + 1)]
    by_cases hend : q + 4 = n
    · refine lt_of_le_of_lt (sum_mul_le_sum _ {q + 2} _ (fun b => forkAdj_le_one _ b)
        fun b hb h => ?_) ?_
      · have := hx b h
        simp at hb ⊢
        omega
      · rw [Finset.sum_singleton, xl]
        have := hbig (q + 1) (by omega)
        nlinarith [Nat.sub_add_cancel (show 4 * (q * q) ≤ 2 * L by nlinarith),
          Nat.sub_add_cancel (show 4 * ((q + 1) * (q + 1)) ≤ 2 * L by omega)]
    · refine lt_of_le_of_lt (sum_mul_le_sum _ {q + 2, q + 4} _ (fun b => forkAdj_le_one _ b)
        fun b hb h => ?_) ?_
      · have := hx b h
        simp
        omega
      · rw [Finset.sum_pair (by omega), xl, show x (q + 4) = _ from xl (q + 2)]
        have := hbig (q + 2) (by omega)
        nlinarith [Nat.sub_add_cancel (show 4 * (q * q) ≤ 2 * L by nlinarith),
          Nat.sub_add_cancel (show 4 * ((q + 1) * (q + 1)) ≤ 2 * L by nlinarith),
          Nat.sub_add_cancel (show 4 * ((q + 2) * (q + 2)) ≤ 2 * L by omega)]

/-- The vector `(16, 30, 42, 30, 16; 22)` of `E₆`. -/
theorem subharmonic_twig_six : Subharmonic (onFin (twigAdj 2 5) 6) :=
  ⟨![16, 30, 42, 30, 16, 22], by decide, by decide⟩

/-- The vector `(34, 66, 96, 75, 52, 27; 49)` of `E₇`. -/
theorem subharmonic_twig_seven : Subharmonic (onFin (twigAdj 2 6) 7) :=
  ⟨![34, 66, 96, 75, 52, 27, 49], by decide, by decide⟩

/-- The vector `(92, 182, 270, 220, 168, 114, 58; 136)` of `E₈`. -/
theorem subharmonic_twig_eight : Subharmonic (onFin (twigAdj 2 7) 8) :=
  ⟨![92, 182, 270, 220, 168, 114, 58, 136], by decide, by decide⟩

/-- A graph with a positive vector `x` with `B x < 2 x` everywhere has norm less than `2`. -/
theorem Subharmonic.graphNorm_lt {W : Type*} [Fintype W] {B : W → W → ℕ} (hB : Subharmonic B)
    (G : PointedGraph V) (h : Iso G.adj B) : G.graphNorm < 2 := by
  classical
  obtain ⟨x, hx, hBx⟩ := hB
  obtain ⟨e, he⟩ := h
  have : Nonempty W := ⟨e.symm G.base⟩
  let r : W → ℝ := fun a => (∑ b, (B a b : ℝ) * x b) / x a
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset W) r Finset.univ_nonempty
  have hr0 : 0 ≤ r m := div_nonneg (Finset.sum_nonneg fun b _ =>
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hr2 : r m < 2 := (div_lt_iff₀ (Nat.cast_pos.2 (hx m))).2 (by exact_mod_cast hBx m)
  have hle : G.graphNorm ≤ ENNReal.ofReal (r m) := by
    refine FinsuppOpNorm.le_ofReal_of_pos (fun v w => (G.adj v w : ℝ)) G.graphNorm rfl
      (fun v w => Nat.cast_nonneg _) (fun v w => by rw [G.adj_comm]) (fun v => (x (e.symm v) : ℝ))
      (fun v => Nat.cast_pos.2 (hx _)) hr0 fun v u => ?_
    have h2 : ∑ j ∈ u, (G.adj v j : ℝ) * x (e.symm j) =
        ∑ b ∈ u.map e.symm.toEmbedding, (B (e.symm v) b : ℝ) * x b := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ => by simp [← he]
    rw [h2]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ?_
    exact (div_le_iff₀ (Nat.cast_pos.2 (hx _))).1 (hm (e.symm v) (Finset.mem_univ _))
  refine hle.trans_lt ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact (ENNReal.ofReal_lt_ofReal_iff two_pos).2 hr2

/-- **The Dynkin graphs have norm less than two.** -/
theorem Finite.graphNorm_lt (G : PointedGraph V) (h : Finite G.adj) : G.graphNorm < 2 := by
  rcases h with ⟨n, -, h⟩ | ⟨n, hn, h⟩ | h | h | h
  · exact (subharmonic_path n).graphNorm_lt G h
  · exact (subharmonic_fork hn).graphNorm_lt G h
  · exact subharmonic_twig_six.graphNorm_lt G h
  · exact subharmonic_twig_seven.graphNorm_lt G h
  · exact subharmonic_twig_eight.graphNorm_lt G h

end SmallNormGraph
