/-
Values of flat connections on paths.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.FlatConnection
import Canon.Lemmas.LinkHomotopy.HomotopicIn
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Values of flat connections on paths

A flat connection on an open subset of a normed space, given on segments, has a value on every
path inside the subset: the product of its values on the segments of any fine inscribed polygon.
The values form a cocycle, so they only depend on the homotopy class of the path in the subset.

## Main results

* `LinkHomotopy.IsFlatOn.isCocycleOn_pathValue`: the values form a cocycle.
* `LinkHomotopy.IsFlatOn.pathValue_eq_of_convex`: in a convex part they are those of the ends.
* `LinkHomotopy.IsFlatOn.map_pathValue`: they are natural in the connection.
-/

open Set Filter Metric
open scoped unitInterval Topology

namespace LinkHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [Group G]

/-- The product of the values of `c` along the first `n` steps of a chain of points. -/
def chainValue (c : E → E → G) (f : ℕ → E) : ℕ → G
  | 0 => 1
  | n + 1 => chainValue c f n * c (f n) (f (n + 1))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The value on a longer chain. -/
theorem chainValue_add (c : E → E → G) (f : ℕ → E) (m : ℕ) : ∀ n,
    chainValue c f (m + n) = chainValue c f m * chainValue c (fun k => f (m + k)) n
  | 0 => by simp [chainValue]
  | n + 1 => by
    rw [← add_assoc, chainValue, chainValue_add c f m n, chainValue, mul_assoc]
    rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Chains with the same points have the same value. -/
theorem chainValue_congr (c : E → E → G) {f g : ℕ → E} : ∀ {n}, (∀ k ≤ n, f k = g k) →
    chainValue c f n = chainValue c g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [chainValue, chainValue, chainValue_congr c fun k hk => h k (hk.trans n.le_succ),
      h n n.le_succ, h (n + 1) le_rfl]

/-- Two chains joined by rungs that cut the space between them into small pieces. -/
theorem IsFlatOn.chainValue_ladder {U : Set E} {c : E → E → G} (hc : IsFlatOn U c) (f g : ℕ → E) :
    ∀ n, (∀ k < n, ∃ W, Convex ℝ W ∧ W ⊆ U ∧ f k ∈ W ∧ f (k + 1) ∈ W ∧ g k ∈ W ∧ g (k + 1) ∈ W) →
      f 0 ∈ U → g 0 ∈ U →
      chainValue c f n * c (f n) (g n) = c (f 0) (g 0) * chainValue c g n
  | 0, _, _, _ => by simp [chainValue]
  | n + 1, h, hf, hg => by
    obtain ⟨W, hW, hWU, h1, h2, h3, h4⟩ := h n n.lt_succ_self
    rw [chainValue, chainValue, mul_assoc, hc.mul_eq hW hWU h1 h2 h4, ← hc.mul_eq hW hWU h1 h3 h4,
      ← mul_assoc, hc.chainValue_ladder f g n (fun k hk => h k (hk.trans n.lt_succ_self)) hf hg,
      mul_assoc]

/-- A chain in a convex piece of the set has the value of its two ends. -/
theorem IsFlatOn.chainValue_of_convex {U W : Set E} {c : E → E → G} (hc : IsFlatOn U c)
    (hW : Convex ℝ W) (hWU : W ⊆ U) {f : ℕ → E} : ∀ n, (∀ k ≤ n, f k ∈ W) →
      chainValue c f n = c (f 0) (f n)
  | 0, h => by rw [chainValue, hc.apply_self (hWU (h 0 le_rfl))]
  | n + 1, h => by
    rw [chainValue, hc.chainValue_of_convex hW hWU n fun k hk => h k (hk.trans n.le_succ),
      hc.mul_eq hW hWU (h 0 (Nat.zero_le _)) (h n n.le_succ) (h (n + 1) le_rfl)]

/-- The vertices of the inscribed polygon with `N` equal steps. -/
noncomputable def inscribed {a b : E} (γ : Path a b) (N k : ℕ) : E :=
  γ.extend ((k : ℝ) / N)

/-- The value of a connection on a path: the eventual value on its inscribed polygons. -/
noncomputable def pathValue (c : E → E → G) (a b : E) (γ : Path a b) : G :=
  Classical.epsilon fun L => ∀ᶠ N in atTop, chainValue c (inscribed γ N) N = L

omit [NormedSpace ℝ E] in
/-- Points of an inscribed polygon lie on the path. -/
theorem inscribed_mem_range {a b : E} (γ : Path a b) (N k : ℕ) :
    inscribed γ N k ∈ range γ := by
  rw [← Path.extend_range]
  exact mem_range_self _

namespace IsFlatOn

variable {U : Set E} {c : E → E → G}

/-- A family of paths in an open set has uniform balls in it around short pieces. -/
theorem exists_fine (hU : IsOpen U) {F : I × I → E} (hF : Continuous F) (hFU : ∀ z, F z ∈ U) :
    ∃ δ > 0, ∀ z : I × I, ∃ W, Convex ℝ W ∧ W ⊆ U ∧ ∀ z' : I × I, dist z' z < δ → F z' ∈ W := by
  choose r hr hball using fun z : I × I => Metric.isOpen_iff.1 hU _ (hFU z)
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (I × I))) isCompact_univ
    (c := fun z : I × I => F ⁻¹' ball (F z) (r z)) (fun z => isOpen_ball.preimage hF)
    (fun z _ => mem_iUnion.2 ⟨z, mem_ball_self (hr z)⟩)
  refine ⟨δ, hδ, fun z => ?_⟩
  obtain ⟨w, hw⟩ := h z (mem_univ _)
  exact ⟨_, convex_ball _ _, hball w, fun z' hz' => hw hz'⟩

/-- The inscribed polygons of a path eventually have a constant value. -/
theorem exists_limit (hc : IsFlatOn U c) (hU : IsOpen U) {a b : E} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ U) : ∃ L, ∀ᶠ N in atTop, chainValue c (inscribed γ N) N = L := by
  obtain ⟨δ, hδ, hfine⟩ := exists_fine hU (γ.continuous.comp (continuous_snd (X := I)))
    (fun z => hγ z.2)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
  -- refining a polygon with more than `2 / δ` steps keeps its value
  have refine' : ∀ N M : ℕ, N₀ ≤ N → 0 < M →
      chainValue c (inscribed γ (N * M)) (N * M) = chainValue c (inscribed γ N) N := by
    intro N M hN hM
    have hN' : (0 : ℝ) < N := lt_of_lt_of_le (lt_trans (by positivity) hN₀) (by exact_mod_cast hN)
    have hstep : (1 : ℝ) / N < δ := by
      rw [div_lt_iff₀ hN']
      have := (div_lt_iff₀ hδ).1 hN₀
      have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have key : ∀ m ≤ N, chainValue c (inscribed γ (N * M)) (m * M) =
        chainValue c (inscribed γ N) m := by
      intro m
      induction m with
      | zero => simp [chainValue]
      | succ m ih =>
        intro hm
        have hm' : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
        let z : I := ⟨(m : ℝ) / N, by positivity, (div_le_one hN').2 (by linarith)⟩
        obtain ⟨W, hW, hWU, hmem⟩ := hfine (z, z)
        have hin : ∀ s : ℝ, (m : ℝ) / N ≤ s → s ≤ ((m : ℝ) + 1) / N → γ.extend s ∈ W := by
          intro s h1 h2
          have hs : s ∈ Icc (0 : ℝ) 1 :=
            ⟨le_trans (by positivity) h1, h2.trans ((div_le_one hN').2 hm')⟩
          rw [Path.extend_apply γ hs]
          refine hmem (z, ⟨s, hs⟩) ?_
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq,
            abs_of_nonneg (by simpa [z] using h1)]
          rw [add_div] at h2
          simp only [z]
          linarith
        rw [add_mul, one_mul, chainValue_add, ih (Nat.le_of_succ_le hm), chainValue,
          hc.chainValue_of_convex hW hWU M]
        · congr 2 <;> simp only [inscribed] <;> (congr 1; simp [field])
        intro k hk
        have hk' : (k : ℝ) ≤ M := by exact_mod_cast hk
        refine hin _ ?_ ?_ <;> push_cast <;>
          rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> nlinarith
    simpa using key N le_rfl
  refine ⟨chainValue c (inscribed γ (N₀ + 1)) (N₀ + 1), eventually_atTop.2 ⟨N₀ + 1, fun N hN => ?_⟩⟩
  rw [← refine' N (N₀ + 1) (by omega) (by omega), mul_comm, refine' (N₀ + 1) N (by omega) (by omega)]

/-- The value on a path is the eventual value on its inscribed polygons. -/
theorem eventually_eq_pathValue (hc : IsFlatOn U c) (hU : IsOpen U) {a b : E} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ U) : ∀ᶠ N in atTop, chainValue c (inscribed γ N) N = pathValue c a b γ :=
  Classical.epsilon_spec (p := fun L => ∀ᶠ N in atTop, chainValue c (inscribed γ N) N = L)
    (hc.exists_limit hU γ hγ)

/-- On a path in a convex piece of the set the value is that of the ends. -/
theorem pathValue_eq_of_convex (hc : IsFlatOn U c) (hU : IsOpen U) {W : Set E} (hW : Convex ℝ W)
    (hWU : W ⊆ U) {a b : E} (γ : Path a b) (hγ : ∀ t, γ t ∈ W) : pathValue c a b γ = c a b := by
  obtain ⟨N, hN, hN0⟩ := ((hc.eventually_eq_pathValue hU γ fun t => hWU (hγ t)).and
    (eventually_ge_atTop 1)).exists
  rw [← hN, hc.chainValue_of_convex hW hWU N fun k _ => ?_]
  · simp [inscribed, div_self (by positivity : (N : ℝ) ≠ 0)]
  · obtain ⟨t, ht⟩ := inscribed_mem_range γ N k
    rw [← ht]
    exact hγ t

/-- The values of a flat connection on the paths in its set form a cocycle. -/
theorem isCocycleOn_pathValue (hc : IsFlatOn U c) (hU : IsOpen U) :
    VanKampen.IsCocycleOn U (pathValue c) := by
  refine ⟨fun {a b d} p q hp hq => ?_, fun {a b} p q hp hq h => ?_⟩
  · obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((hc.eventually_eq_pathValue hU p hp).and
      (hc.eventually_eq_pathValue hU q hq))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (hc.eventually_eq_pathValue hU (p.trans q) (Path.trans_mem hp hq))
    obtain ⟨N, hN, hN', hN0⟩ : ∃ N, N₁ ≤ N ∧ N₂ ≤ N ∧ 0 < N :=
      ⟨N₁ + N₂ + 1, by omega, by omega, by omega⟩
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [← (hN₁ N hN).1, ← (hN₁ N hN).2, ← hN₂ (N + N) (by omega), chainValue_add]
    congr 1 <;> refine chainValue_congr c fun k hk => ?_
    all_goals
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
      simp only [inscribed]
    · rw [Path.extend_trans_of_le_half]
      · congr 1; push_cast; field_simp; ring
      · push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    · rw [Path.extend_trans_of_half_le]
      · congr 1; push_cast; field_simp; ring
      · push_cast; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · obtain ⟨F, hF⟩ : ∃ F : Path.Homotopy p q, ∀ z, F z ∈ U :=
      Path.HomotopicIn.exists_homotopy ⟨hp, hq, h⟩
    obtain ⟨δ, hδ, hfine⟩ := exists_fine hU F.continuous hF
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((hc.eventually_eq_pathValue hU p hp).and
      (hc.eventually_eq_pathValue hU q hq))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
    obtain ⟨N, hN, hN', hN0⟩ : ∃ N, N₁ ≤ N ∧ N₂ ≤ N ∧ 0 < N :=
      ⟨N₁ + N₂ + 1, by omega, by omega, by omega⟩
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    have hstep : (1 : ℝ) / N < δ := by
      rw [div_lt_iff₀ hN0']
      have := (div_lt_iff₀ hδ).1 hN₂
      have : (N₂ : ℝ) ≤ N := by exact_mod_cast hN'
      nlinarith
    let P : ℕ → I := fun k => projIcc 0 1 zero_le_one ((k : ℝ) / N)
    have hP : ∀ k, k < N → dist (P (k + 1)) (P k) < δ := fun k hk => by
      have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      have m1 : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0').2 (by linarith)⟩
      have m2 : ((k + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0').2 (by push_cast; linarith)⟩
      simp only [P, projIcc_of_mem _ m1, projIcc_of_mem _ m2, Subtype.dist_eq, Real.dist_eq]
      rw [show ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N by push_cast; ring,
        abs_of_pos (by positivity)]
      exact hstep
    let row : ℕ → ℕ → E := fun j k => F (P j, P k)
    have hP0 : P 0 = 0 := by simp [P]
    have hPN : P N = 1 := by simp [P, hN0'.ne']
    have hrow : ∀ j, row j 0 = a ∧ row j N = b := fun j => by
      simp only [row, hP0, hPN]; exact ⟨F.source _, F.target _⟩
    have hab : a ∈ U ∧ b ∈ U := ⟨p.source ▸ hp 0, p.target ▸ hp 1⟩
    have key : ∀ j ≤ N, chainValue c (row j) N = chainValue c (row 0) N := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro hj
        have h := hc.chainValue_ladder (row j) (row (j + 1)) N (fun k hk => by
          obtain ⟨W, hW, hWU, hmem⟩ := hfine (P j, P k)
          refine ⟨W, hW, hWU, hmem _ (by simp [hδ]), hmem _ ?_, hmem _ ?_, hmem _ ?_⟩
          all_goals simp only [Prod.dist_eq, dist_self, max_lt_iff]
          exacts [⟨hδ, hP k hk⟩, ⟨hP j hj, hδ⟩, ⟨hP j hj, hP k hk⟩]) (hF _) (hF _)
        rw [(hrow j).1, (hrow j).2, (hrow (j + 1)).1, (hrow (j + 1)).2, hc.apply_self hab.1,
          hc.apply_self hab.2, one_mul, mul_one] at h
        rw [← h, ih (Nat.le_of_succ_le hj)]
    rw [← (hN₁ N hN).1, ← (hN₁ N hN).2]
    calc chainValue c (inscribed p N) N = chainValue c (row 0) N :=
          chainValue_congr c fun k hk => by
            simp only [row, hP0, inscribed]
            exact (F.apply_zero _).symm
      _ = chainValue c (row N) N := (key N le_rfl).symm
      _ = chainValue c (inscribed q N) N := chainValue_congr c fun k hk => by
            simp only [row, hPN, inscribed]
            exact F.apply_one _

/-- A connection that agrees on segments in the set with the image of another has the image
values on paths. -/
theorem map_pathValue {H : Type*} [Group H] {c' : E → E → H} {U' : Set E} (hc : IsFlatOn U c)
    (hU : IsOpen U) (hc' : IsFlatOn U' c') (hU' : IsOpen U') (hUU : U ⊆ U') (φ : G →* H)
    (h : ∀ x y, segment ℝ x y ⊆ U → φ (c x y) = c' x y) {a b : E} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ U) : φ (pathValue c a b γ) = pathValue c' a b γ := by
  obtain ⟨δ, hδ, hfine⟩ := exists_fine hU (γ.continuous.comp (continuous_snd (X := I)))
    (fun z => hγ z.2)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((hc.eventually_eq_pathValue hU γ hγ).and
    (hc'.eventually_eq_pathValue hU' γ fun t => hUU (hγ t)))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
  obtain ⟨N, hN, hN', hN0⟩ : ∃ N, N₁ ≤ N ∧ N₂ ≤ N ∧ 0 < N :=
    ⟨N₁ + N₂ + 1, by omega, by omega, by omega⟩
  have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hstep : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hN0']
    have := (div_lt_iff₀ hδ).1 hN₂
    have : (N₂ : ℝ) ≤ N := by exact_mod_cast hN'
    nlinarith
  rw [← (hN₁ N hN).1, ← (hN₁ N hN).2]
  have key : ∀ m ≤ N, φ (chainValue c (inscribed γ N) m) = chainValue c' (inscribed γ N) m := by
    intro m
    induction m with
    | zero => simp [chainValue]
    | succ m ih =>
      intro hm
      rw [chainValue, chainValue, map_mul, ih (Nat.le_of_succ_le hm), h]
      have hm' : (m : ℝ) + 1 ≤ N := by exact_mod_cast hm
      have m1 : (m : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0').2 (by linarith)⟩
      have m2 : ((m + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0').2 (by push_cast; linarith)⟩
      obtain ⟨W, hW, hWU, hmem⟩ := hfine (⟨_, m1⟩, ⟨_, m1⟩)
      refine (hW.segment_subset ?_ ?_).trans hWU <;> simp only [inscribed]
      · rw [Path.extend_apply γ m1]
        exact hmem (⟨_, m1⟩, ⟨_, m1⟩) (by simp [hδ])
      · rw [Path.extend_apply γ m2]
        refine hmem (⟨_, m1⟩, ⟨_, m2⟩) ?_
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq,
          show ((m + 1 : ℕ) : ℝ) / N - (m : ℝ) / N = 1 / N by push_cast; ring,
          abs_of_pos (by positivity)]
        exact hstep
  exact key N le_rfl

end IsFlatOn

end LinkHomotopy
