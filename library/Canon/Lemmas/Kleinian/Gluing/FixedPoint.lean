/-
Fixed points of non-expanding maps that contract after boundedly many steps where they move
points boundedly.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The fixed point of the gluing map

A map of a complete metric space that does not increase distances, and one of whose iterates
shrinks infinitesimally by a definite factor wherever the map moves points by at most a given
amount, has exactly one fixed point if any two points are joined by paths of almost their
distance: integrate the contraction along such a path from a point to its image.  Uniqueness
makes the fixed point invariant under every map that commutes with the given one.

## Main results

* `Kleinian.Gluing.dist_le_mul_of_eventually_dist_le`: a bound on small steps along a Lipschitz
  path bounds the distance of its ends.
* `Kleinian.Gluing.existsUnique_isFixedPt`: the fixed point.
-/

open Set Filter Topology Function

namespace Kleinian.Gluing

/-- Integration along a path: if `f` stretches small steps from every point of an `l`-Lipschitz
path on `[0, 1]` at most by the factor `c`, then it moves the ends apart by at most `c * l`. -/
theorem dist_le_mul_of_eventually_dist_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Continuous f) {γ : ℝ → X} {c l : ℝ} (hc : 0 ≤ c)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) ≤ l * |s - t|)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ y in 𝓝 (γ t), dist (f y) (f (γ t)) ≤ c * dist y (γ t)) :
    dist (f (γ 0)) (f (γ 1)) ≤ c * l := by
  set s := {t : ℝ | dist (f (γ 0)) (f (γ t)) ≤ c * l * t} with hs
  have hγc : ContinuousOn γ (Icc 0 1) := by
    refine (LipschitzOnWith.of_dist_le' fun a ha b hb => ?_).continuousOn (K := Real.toNNReal l)
    simpa [Real.dist_eq] using hγ a ha b hb
  have hclosed : IsClosed (s ∩ Icc 0 1) := by
    have : IsClosed {t | t ∈ Icc (0 : ℝ) 1 ∧ dist (f (γ 0)) (f (γ t)) ≤ c * l * t} :=
      isClosed_Icc.isClosed_le
        ((continuous_const (y := f (γ 0))).dist continuous_id |>.comp_continuousOn
          (hf.comp_continuousOn hγc)) (by fun_prop)
    convert this using 1
    ext t
    simp [hs, and_comm]
  have h1 : (1 : ℝ) ∈ s := hclosed.mem_of_ge_of_forall_exists_gt
    (by simp [hs]) zero_le_one fun t ⟨hts, ht⟩ => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
      have hev := (hγc t ht').eventually (hloc t ht')
      have hev' : ∀ᶠ u in 𝓝[Ioc t 1] t, dist (f (γ u)) (f (γ t)) ≤ c * dist (γ u) (γ t) :=
        hev.filter_mono (nhdsWithin_mono t fun u hu =>
          (⟨ht.1.trans hu.1.le, hu.2⟩ : 0 ≤ u ∧ u ≤ 1))
      have : (𝓝[Ioc t 1] t).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT ht.2]
        infer_instance
      obtain ⟨u, hu, hfu⟩ := ((eventually_mem_nhdsWithin (a := t) (s := Ioc t 1)).and hev').exists
      refine ⟨u, ?_, hu⟩
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hu.1.le, hu.2⟩
      have hstep := hγ u hu' t ht'
      rw [abs_of_nonneg (by linarith [hu.1])] at hstep
      have := mul_le_mul_of_nonneg_left hstep hc
      rw [dist_comm] at hfu
      simp only [hs, mem_ofPred_eq] at hts ⊢
      linarith [dist_triangle (f (γ 0)) (f (γ t)) (f (γ u)), mul_comm c l]
  simpa [hs] using h1

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- One iterate contracts the step from a point to its image by a definite factor. -/
private theorem dist_iterate_le_mul (hT : LipschitzWith 1 T)
    (hpath : ∀ x y : X, ∀ ε > (0 : ℝ), ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ (dist x y + ε) * |s - t|)
    {D c : ℝ} (hc : 0 ≤ c) {L : ℕ}
    (hloc : ∀ x, dist x (T x) ≤ D → ∀ᶠ y in 𝓝 x, dist (T^[L] y) (T^[L] x) ≤ c * dist y x)
    {x y : X} (hxy : 2 * dist x y + dist x (T x) < D) :
    dist (T^[L] x) (T^[L] y) ≤ c * dist x y := by
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  -- choose the excess of the path
  obtain ⟨η, hη, hηD, hηa⟩ : ∃ η > (0 : ℝ), 2 * (dist x y + η) + dist x (T x) ≤ D ∧
      c * (dist x y + η) ≤ a := by
    refine ⟨min ((D - (2 * dist x y + dist x (T x))) / 2) ((a - c * dist x y) / (c + 1)),
      lt_min (by linarith) (div_pos (by linarith) (by linarith)), ?_, ?_⟩
    · linarith [min_le_left ((D - (2 * dist x y + dist x (T x))) / 2)
        ((a - c * dist x y) / (c + 1))]
    · have := mul_le_mul_of_nonneg_left
        (min_le_right ((D - (2 * dist x y + dist x (T x))) / 2)
          ((a - c * dist x y) / (c + 1))) hc
      have h' : c * ((a - c * dist x y) / (c + 1)) ≤ a - c * dist x y := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        nlinarith
      rw [mul_add]
      linarith
  obtain ⟨γ, h0, h1, hγ⟩ := hpath x y η hη
  refine (le_trans ?_ hηa)
  have := dist_le_mul_of_eventually_dist_le (f := T^[L]) ((hT.iterate L).continuous)
    hc hγ fun t ht => hloc _ ?_
  · simpa [h0, h1] using this
  have hxt : dist x (γ t) ≤ dist x y + η := by
    have := hγ 0 (by simp) t ht
    rw [h0, zero_sub, abs_neg, abs_of_nonneg ht.1] at this
    exact this.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hTt : dist (T x) (T (γ t)) ≤ dist x (γ t) := by
    simpa using hT.dist_le_mul x (γ t)
  linarith [dist_triangle (γ t) x (T (γ t)), dist_triangle x (T x) (T (γ t)),
    dist_comm x (γ t)]

/-- **The fixed point of the gluing map.**  A map of a non-empty complete metric space in which
almost shortest paths exist, which does not increase distances and one of whose iterates, for
each bound `D`, contracts infinitesimally by a definite factor at the points that the map moves
by at most `D`, has exactly one fixed point. -/
theorem existsUnique_isFixedPt [CompleteSpace X] [Nonempty X] (hT : LipschitzWith 1 T)
    (hpath : ∀ x y : X, ∀ ε > (0 : ℝ), ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ (dist x y + ε) * |s - t|)
    (hloc : ∀ D : ℝ, ∃ L : ℕ, ∃ c : ℝ, c < 1 ∧
      ∀ x, dist x (T x) ≤ D → ∀ᶠ y in 𝓝 x, dist (T^[L] y) (T^[L] x) ≤ c * dist y x) :
    ∃! x, IsFixedPt T x := by
  have key : ∀ D : ℝ, ∃ L : ℕ, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ x y, 2 * dist x y + dist x (T x) < D → dist (T^[L] x) (T^[L] y) ≤ c * dist x y := by
    intro D
    obtain ⟨L, c, hc, h⟩ := hloc D
    refine ⟨L, max c 0, le_max_right _ _, max_lt hc one_pos, fun x y hxy =>
      dist_iterate_le_mul hT hpath (le_max_right _ _) (fun z hz => ?_) hxy⟩
    exact (h z hz).mono fun w hw =>
      hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  -- the orbit of a point is a Cauchy sequence
  set d := dist x₀ (T x₀)
  obtain ⟨L, c, hc0, hc1, hL⟩ := key (3 * d + 1)
  have hanti : Antitone fun n => dist (T^[n] x₀) (T^[n + 1] x₀) :=
    antitone_nat_of_succ_le fun n => by
      simpa [Function.iterate_succ_apply'] using hT.dist_le_mul (T^[n] x₀) (T^[n + 1] x₀)
  have hd : ∀ n, dist (T^[n] x₀) (T^[n + 1] x₀) ≤ d := fun n => by
    simpa [d] using hanti (Nat.zero_le n)
  set a := fun m => T^[L * m] x₀
  have hstep : ∀ m, dist (T^[L * m] x₀) (T^[L * m + 1] x₀) ≤ c ^ m * d := fun m => by
    induction m with
    | zero => simp [d]
    | succ m ih =>
      have h := hL (T^[L * m] x₀) (T^[L * m + 1] x₀) ?_
      · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Nat.add_assoc,
          show L + L * m = L * (m + 1) by ring] at h
        rw [pow_succ', mul_assoc]
        exact h.trans (mul_le_mul_of_nonneg_left ih hc0)
      · rw [← Function.iterate_succ_apply' T]
        have := hd (L * m)
        linarith
  have hblock : ∀ m, dist (a m) (a (m + 1)) ≤ L * d * c ^ m := fun m => by
    have h := dist_le_Ico_sum_of_dist_le (f := fun n => T^[n] x₀)
      (Nat.le_add_right (L * m) L) (d := fun _ => c ^ m * d)
      fun {n} hn _ => (hanti hn).trans (hstep m)
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h
    rw [Nat.add_sub_cancel_left] at h
    simp only [a, Nat.mul_succ]
    exact h.trans_eq (by ring)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric c _ hc1 hblock)
  have hfix : IsFixedPt T z := by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto' (((hT.continuous.tendsto z).comp hz).dist hz)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const d) fun m => ?_)
    simpa [a, dist_comm, Function.iterate_succ_apply'] using hstep m
  refine ⟨z, hfix, fun y hy => ?_⟩
  obtain ⟨L', c', -, hc1', hL'⟩ := key (2 * dist z y + 1)
  have h := hL' z y (by rw [show T z = z from hfix, dist_self]; linarith)
  rw [(hfix.iterate L').eq, (IsFixedPt.iterate hy L').eq] at h
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := z) (y := y), dist_comm z y])

end Kleinian.Gluing
