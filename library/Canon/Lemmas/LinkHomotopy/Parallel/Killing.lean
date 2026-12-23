/-
Abelian invariants of loops that die near every point of a convex set.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.LinkHomotopy.HomotopicIn
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.BigOperators.Fin

/-!
# Invariants that die locally

Let a subset `C` of a compact convex set `X` be dense and locally path connected from inside: two
nearby points of `C` are joined by a small path in `C`.  A homotopy invariant of paths in `C` with
values in an abelian group that dies on the small loops of `C` near every point of `X` dies on
every loop of `C`: the loop bounds a cone in `X`, which is cut into small squares.

## Main results

* `LinkHomotopy.IsLocallyJoined`: the local hypothesis.
* `LinkHomotopy.IsLocallyJoined.exists_path`: `C` is path connected.
* `LinkHomotopy.IsLocallyJoined.eq_one`: the invariant dies.
-/

open Set Metric Filter
open scoped Topology unitInterval

noncomputable section

namespace LinkHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X C : Set E}

/-- The set `C` is dense in `X`, and near every point of `X` its points are joined by small paths
inside it. -/
def IsLocallyJoined (X C : Set E) : Prop :=
  C ⊆ X ∧ (∀ x ∈ X, ∀ ε > 0, ∃ y ∈ C, dist y x < ε) ∧
    ∀ x ∈ X, ∀ ε > 0, ∃ η > 0, ∀ y ∈ C, ∀ z ∈ C, dist y x < η → dist z x < η →
      ∃ q : Path y z, ∀ t, q t ∈ C ∧ dist (q t) x < ε

namespace IsLocallyJoined

omit [NormedSpace ℝ E] in
/-- The uniform form of the local hypothesis. -/
theorem exists_uniform (h : IsLocallyJoined X C) (hX : IsCompact X) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ y ∈ C, ∀ z ∈ C, dist y z < η →
      ∃ q : Path y z, ∀ t, q t ∈ C ∧ dist (q t) y < ε := by
  choose η hη hjoin using fun x : X => h.2.2 x x.2 (ε / 2) (by linarith)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hX
    (c := fun x : X => ball (x : E) (min (η x) (ε / 2))) (fun x => isOpen_ball) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (lt_min (hη _) (by linarith))⟩
  refine ⟨δ, hδ, fun y hy z hz hyz => ?_⟩
  obtain ⟨x, hx⟩ := hleb y (h.1 hy)
  have hyx := mem_ball.1 (hx (mem_ball_self hδ))
  have hzx := mem_ball.1 (hx (mem_ball'.2 hyz))
  obtain ⟨q, hq⟩ := hjoin x y hy z hz (hyx.trans_le (min_le_left _ _))
    (hzx.trans_le (min_le_left _ _))
  refine ⟨q, fun t => ⟨(hq t).1, ?_⟩⟩
  linarith [dist_triangle (q t) x y, (hq t).2, dist_comm (x : E) y,
    min_le_right (η x) (ε / 2)]

omit [NormedSpace ℝ E] in
/-- Loops that die near every point die uniformly. -/
theorem exists_uniform_kill (hX : IsCompact X) {A : Type*} [One A]
    {Φ : ∀ a b : E, Path a b → A}
    (hkill : ∀ x ∈ X, ∃ ρ > 0, ∀ y (l : Path y y), (∀ t, l t ∈ C ∧ dist (l t) x < ρ) → Φ _ _ l = 1) :
    ∃ ρ > 0, ∀ x ∈ X, ∀ y (l : Path y y), (∀ t, l t ∈ C ∧ dist (l t) x < ρ) → Φ _ _ l = 1 := by
  choose ρ hρ hdie using fun x : X => hkill x x.2
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hX
    (c := fun x : X => ball (x : E) (ρ x)) (fun x => isOpen_ball) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hρ _)⟩
  refine ⟨δ, hδ, fun x hx y l hl => ?_⟩
  obtain ⟨x', hx'⟩ := hleb x hx
  exact hdie x' y l fun t => ⟨(hl t).1, hx' (hl t).2⟩

/-- The points `0, 1 / N, …, 1` of the unit interval. -/
def grid (N i : ℕ) : I :=
  projIcc 0 1 zero_le_one (i / N)

/-- The first grid point. -/
theorem grid_zero (N : ℕ) : grid N 0 = 0 := projIcc_of_le_left _ (by simp)

/-- The last grid point. -/
theorem grid_self {N : ℕ} (hN : N ≠ 0) : grid N N = 1 :=
  projIcc_of_right_le _ (by rw [div_self (Nat.cast_ne_zero.2 hN)])

/-- The grid is increasing. -/
theorem grid_mono (N : ℕ) {i j : ℕ} (h : i ≤ j) : grid N i ≤ grid N j :=
  monotone_projIcc _ (div_le_div_of_nonneg_right (by exact_mod_cast h) N.cast_nonneg)

/-- Neighbouring grid points. -/
theorem dist_grid (N i : ℕ) : dist (grid N i) (grid N (i + 1)) ≤ 1 / N := by
  have h := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N)
  rw [NNReal.coe_one, one_mul] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  push_cast
  norm_num

omit [NormedSpace ℝ E] in
/-- A chain of paths in a set gives a path in it between the ends. -/
theorem exists_path_of_chain {y z : E} {N : ℕ} (v : ℕ → E) (hv0 : v 0 = y) (hvN : v N = z)
    (hv : ∀ i < N, ∃ q : Path (v i) (v (i + 1)), ∀ t, q t ∈ C) (hy : y ∈ C) :
    ∃ q : Path y z, ∀ t, q t ∈ C := by
  induction N generalizing z with
  | zero => exact ⟨(Path.refl y).cast rfl (hvN.symm.trans hv0), fun _ => hy⟩
  | succ N ih =>
    obtain ⟨q, hq⟩ := ih rfl fun i hi => hv i (hi.trans N.lt_succ_self)
    obtain ⟨r, hr⟩ := hv N N.lt_succ_self
    exact ⟨(q.trans r).cast rfl hvN.symm, Path.trans_mem hq hr⟩

/-- A locally joined subset of a compact convex set is path connected. -/
theorem exists_path (h : IsLocallyJoined X C) (hX : IsCompact X) (hconv : Convex ℝ X) {y z : E}
    (hy : y ∈ C) (hz : z ∈ C) : ∃ q : Path y z, ∀ t, q t ∈ C := by
  classical
  obtain ⟨η, hη, hjoin⟩ := h.exists_uniform hX one_pos
  let F : I → E := Path.segment y z
  have hF : ∀ t, F t ∈ X := Path.segment_mem_of_convex hconv (h.1 hy) (h.1 hz)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (Path.segment y z).continuous) (η / 3)
    (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : N ≠ 0 := fun e => by
    rw [e, Nat.cast_zero] at hN
    exact (one_div_pos.2 hδ).not_gt hN
  choose c hcC hc using fun t => h.2.1 (F t) (hF t) (η / 3) (by linarith)
  let v : ℕ → E := fun i => if i = 0 then y else if i = N then z else c (grid N i)
  have hv : ∀ i, v i ∈ C ∧ dist (v i) (F (grid N i)) < η / 3 := by
    intro i
    simp only [v]
    split_ifs with h0 h1
    · subst h0; simp [F, grid_zero, hy, hη]
    · subst h1; simp [F, grid_self hN0, hz, hη]
    · exact ⟨hcC _, hc _⟩
  refine exists_path_of_chain v (if_pos rfl) (by simp [v, hN0]) (N := N) (fun i _ => ?_) hy
  have hstep : dist (F (grid N i)) (F (grid N (i + 1))) < η / 3 := hδ' ((dist_grid N i).trans_lt (by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hN
    linarith))
  obtain ⟨q, hq⟩ := hjoin (v i) (hv i).1 (v (i + 1)) (hv (i + 1)).1 (by
    linarith [dist_triangle4 (v i) (F (grid N i)) (F (grid N (i + 1))) (v (i + 1)), (hv i).2,
      (hv (i + 1)).2, dist_comm (F (grid N (i + 1))) (v (i + 1))])
  exact ⟨q, fun t => (hq t).1⟩

variable {A : Type*} [CommGroup A] {Φ : ∀ a b : E, Path a b → A}

omit [NormedSpace ℝ E] in
/-- A cocycle inverts on the reversed path. -/
theorem cocycle_symm (hΦ : VanKampen.IsCocycleOn C Φ) {a b : E} {q : Path a b}
    (hq : ∀ t, q t ∈ C) : Φ _ _ q.symm = (Φ _ _ q)⁻¹ := by
  have ha : a ∈ C := by simpa using hq 0
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← hΦ.1 q q.symm hq (Path.symm_mem hq)]
  refine (hΦ.2 _ (Path.refl a) (Path.trans_mem hq (Path.symm_mem hq)) (fun _ => ha) ?_).trans
    (hΦ.refl ha)
  rw [Path.subtypeMk_trans q q.symm hq (Path.symm_mem hq), Path.subtypeMk_symm q hq]
  exact ⟨(Path.Homotopy.reflTransSymm (q.subtypeMk hq)).symm⟩

omit [NormedSpace ℝ E] in
/-- The value of a path is the product of the values of its pieces. -/
theorem cocycle_prod_subpath (hΦ : VanKampen.IsCocycleOn C Φ) {a b : E} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ C) (t : ℕ → I) (m : ℕ) :
    ∏ i ∈ Finset.range m, Φ _ _ (γ.subpath (t i) (t (i + 1))) =
      Φ _ _ (γ.subpath (t 0) (t m)) := by
  induction m with
  | zero =>
    rw [Finset.prod_range_zero, Path.subpath_self, hΦ.refl (hγ _)]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, ← hΦ.1 (γ.subpath (t 0) (t m)) _ (fun _ => hγ _) fun _ => hγ _]
    refine hΦ.2 _ _ (Path.trans_mem (fun _ => hγ _) fun _ => hγ _) (fun _ => hγ _) ?_
    rw [Path.subtypeMk_trans (γ.subpath (t 0) (t m)) _ (fun _ => hγ _) fun _ => hγ _]
    exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
      ⟨Path.Homotopy.subpathTransSubpath (γ.subtypeMk hγ) (t 0) (t m) (t (m + 1))⟩

/-- **An abelian invariant of loops that dies near every point dies.** -/
theorem eq_one (h : IsLocallyJoined X C) (hX : IsCompact X) (hconv : Convex ℝ X)
    (hΦ : VanKampen.IsCocycleOn C Φ)
    (hkill : ∀ x ∈ X, ∃ ρ > 0, ∀ y (l : Path y y), (∀ t, l t ∈ C ∧ dist (l t) x < ρ) → Φ _ _ l = 1)
    {x₀ : E} (γ : Path x₀ x₀) (hγ : ∀ t, γ t ∈ C) : Φ _ _ γ = 1 := by
  classical
  obtain ⟨ρ, hρ, hdie⟩ := exists_uniform_kill hX hkill
  obtain ⟨η₀, hη₀, hjoin⟩ := h.exists_uniform hX (show 0 < ρ / 4 by linarith)
  let η := min η₀ (ρ / 4)
  have hη : 0 < η := lt_min hη₀ (by linarith)
  have hx₀ : x₀ ∈ C := by simpa using hγ 0
  -- the cone
  let F : I × I → E := fun w => (1 - (w.1 : ℝ)) • γ w.2 + (w.1 : ℝ) • x₀
  have hFc : Continuous F := by fun_prop
  have hFX : ∀ w, F w ∈ X := fun w =>
    hconv (h.1 (hγ _)) (h.1 hx₀) (sub_nonneg.2 w.1.2.2) w.1.2.1 (sub_add_cancel 1 _)
  have hF0 : ∀ t, F (0, t) = γ t := fun t => by simp [F]
  have hF1 : ∀ t, F (1, t) = x₀ := fun t => by simp [F]
  have hFl : ∀ u, F (u, 1) = F (u, 0) := fun u => by simp [F]
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hFc) (η / 3) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : N ≠ 0 := fun e => by
    rw [e, Nat.cast_zero] at hN
    exact (one_div_pos.2 hδ).not_gt hN
  have hNδ : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  -- nearby points of the subset
  choose c hcC hc using fun w => h.2.1 (F w) (hFX w) (η / 3) (by linarith)
  let v : ℕ → ℕ → E := fun k i => if k = 0 then γ (grid N i) else if k = N then x₀
    else c (grid N k, grid N (if i = N then 0 else i))
  have hv : ∀ k i, v k i ∈ C ∧ dist (v k i) (F (grid N k, grid N i)) < η / 3 := by
    intro k i
    simp only [v]
    split_ifs with h0 h1 h2
    · subst h0; exact ⟨hγ _, by simp [grid_zero, hF0, hη]⟩
    · subst h1; simp [grid_self hN0, hF1, hx₀, hη]
    · subst h2
      refine ⟨hcC _, ?_⟩
      rw [grid_self hN0, hFl, ← grid_zero i]
      exact hc _
    · exact ⟨hcC _, hc _⟩
  have hvloop : ∀ k, v k N = v k 0 := fun k => by
    simp only [v]
    split_ifs with h0 h1 h2 <;>
      first
        | rfl
        | simp [grid_zero, grid_self hN0]
  -- the edges
  let e : E → E → A := fun y z => if hh : y ∈ C ∧ z ∈ C ∧ dist y z < η then
    Φ _ _ (hjoin y hh.1 z hh.2.1 (hh.2.2.trans_le (min_le_left _ _))).choose else 1
  have he : ∀ y z, y ∈ C → z ∈ C → dist y z < η →
      ∃ q : Path y z, (∀ t, q t ∈ C ∧ dist (q t) y < ρ / 4) ∧ Φ _ _ q = e y z :=
    fun y z hy hz hyz => ⟨_, (hjoin y hy z hz (hyz.trans_le (min_le_left _ _))).choose_spec,
      ((dif_pos (show y ∈ C ∧ z ∈ C ∧ dist y z < η from ⟨hy, hz, hyz⟩)).trans rfl : e y z = _).symm⟩
  have hηρ : η ≤ ρ / 4 := min_le_right _ _
  have hsquare : ∀ a b c' d, a ∈ C → b ∈ C → c' ∈ C → d ∈ C → dist a b < η → dist a c' < η →
      dist b d < η → dist c' d < η → e a b * e b d = e a c' * e c' d := by
    intro a b c' d ha hb hc' hd hab hac hbd hcd
    obtain ⟨q₁, hq₁, e₁⟩ := he a b ha hb hab
    obtain ⟨q₂, hq₂, e₂⟩ := he b d hb hd hbd
    obtain ⟨q₃, hq₃, e₃⟩ := he a c' ha hc' hac
    obtain ⟨q₄, hq₄, e₄⟩ := he c' d hc' hd hcd
    have m₁ : ∀ t, q₁ t ∈ C ∧ dist (q₁ t) a < ρ := fun t => ⟨(hq₁ t).1, by linarith [(hq₁ t).2]⟩
    have m₂ : ∀ t, q₂ t ∈ C ∧ dist (q₂ t) a < ρ := fun t =>
      ⟨(hq₂ t).1, by linarith [(hq₂ t).2, dist_triangle (q₂ t) b a, dist_comm a b]⟩
    have m₃ : ∀ t, q₃ t ∈ C ∧ dist (q₃ t) a < ρ := fun t => ⟨(hq₃ t).1, by linarith [(hq₃ t).2]⟩
    have m₄ : ∀ t, q₄ t ∈ C ∧ dist (q₄ t) a < ρ := fun t =>
      ⟨(hq₄ t).1, by linarith [(hq₄ t).2, dist_triangle (q₄ t) c' a, dist_comm a c']⟩
    have hl := hdie a (h.1 ha) a ((q₁.trans q₂).trans (q₃.trans q₄).symm)
      (Path.trans_mem (s := {z | z ∈ C ∧ dist z a < ρ}) (Path.trans_mem m₁ m₂)
        (Path.symm_mem (Path.trans_mem m₃ m₄)))
    rw [hΦ.1 _ _ (Path.trans_mem (fun t => (hq₁ t).1) fun t => (hq₂ t).1)
        (Path.symm_mem (Path.trans_mem (fun t => (hq₃ t).1) fun t => (hq₄ t).1)),
      cocycle_symm hΦ (Path.trans_mem (fun t => (hq₃ t).1) fun t => (hq₄ t).1),
      hΦ.1 q₁ q₂ (fun t => (hq₁ t).1) (fun t => (hq₂ t).1),
      hΦ.1 q₃ q₄ (fun t => (hq₃ t).1) (fun t => (hq₄ t).1), e₁, e₂, e₃, e₄, mul_inv_eq_one] at hl
    exact hl
  have hnear : ∀ k i k' i', dist (grid N k, grid N i) (grid N k', grid N i') < δ →
      dist (v k i) (v k' i') < η := fun k i k' i' hd => by
    linarith [dist_triangle4 (v k i) (F (grid N k, grid N i)) (F (grid N k', grid N i')) (v k' i'),
      (hv k i).2, (hv k' i').2, hδ' hd, dist_comm (F (grid N k', grid N i')) (v k' i')]
  have hd1 : ∀ k i, dist (v k i) (v k (i + 1)) < η := fun k i => hnear _ _ _ _ (by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact (dist_grid N i).trans_lt hNδ)
  have hd2 : ∀ k i, dist (v k i) (v (k + 1) i) < η := fun k i => hnear _ _ _ _ (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact (dist_grid N k).trans_lt hNδ)
  let S : ℕ → A := fun k => ∏ i ∈ Finset.range N, e (v k i) (v k (i + 1))
  have hrow : ∀ k, S k = S (k + 1) := by
    intro k
    have hprod : (∏ i ∈ Finset.range N, e (v k i) (v k (i + 1))) *
        ∏ i ∈ Finset.range N, e (v k (i + 1)) (v (k + 1) (i + 1)) =
        (∏ i ∈ Finset.range N, e (v k i) (v (k + 1) i)) *
          ∏ i ∈ Finset.range N, e (v (k + 1) i) (v (k + 1) (i + 1)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hsquare _ _ _ _ (hv k i).1 (hv k (i + 1)).1
        (hv (k + 1) i).1 (hv (k + 1) (i + 1)).1 (hd1 k i) (hd2 k i) (hd2 k (i + 1))
        (hd1 (k + 1) i)
    have hshift : ∏ i ∈ Finset.range N, e (v k (i + 1)) (v (k + 1) (i + 1)) =
        ∏ i ∈ Finset.range N, e (v k i) (v (k + 1) i) := by
      have h1 := Finset.prod_range_succ (fun i => e (v k i) (v (k + 1) i)) N
      rw [Finset.prod_range_succ', hvloop k, hvloop (k + 1)] at h1
      exact mul_right_cancel h1
    rw [hshift, mul_comm (∏ i ∈ Finset.range N, e (v k i) (v (k + 1) i))] at hprod
    exact mul_right_cancel hprod
  have hconst : ∀ k, S k = S 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [← hrow k, ih]
  have hSN : S N = 1 := Finset.prod_eq_one fun i _ => by
    obtain ⟨q, hq, eq⟩ := he x₀ x₀ hx₀ hx₀ (by rw [dist_self]; exact hη)
    have : v N i = x₀ ∧ v N (i + 1) = x₀ := by simp [v, hN0]
    rw [this.1, this.2, ← eq]
    exact hdie x₀ (h.1 hx₀) x₀ q fun t => ⟨(hq t).1, by linarith [(hq t).2]⟩
  have hS0 : S 0 = ∏ i ∈ Finset.range N, Φ _ _ (γ.subpath (grid N i) (grid N (i + 1))) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have h0 : v 0 i = γ (grid N i) ∧ v 0 (i + 1) = γ (grid N (i + 1)) := by simp [v]
    rw [h0.1, h0.2]
    obtain ⟨q, hq, eq⟩ := he _ _ (hγ (grid N i)) (hγ (grid N (i + 1))) (h0.1 ▸ h0.2 ▸ hd1 0 i)
    rw [← eq]
    have hsub : ∀ t, γ.subpath (grid N i) (grid N (i + 1)) t ∈ C ∧
        dist (γ.subpath (grid N i) (grid N (i + 1)) t) (γ (grid N i)) < ρ := fun t => by
      refine ⟨hγ _, ?_⟩
      obtain ⟨s, hs, es⟩ : γ.subpath (grid N i) (grid N (i + 1)) t ∈
          γ '' Icc (grid N i) (grid N (i + 1)) := by
        rw [← Path.range_subpath_of_le γ _ _ (grid_mono N i.le_succ)]
        exact mem_range_self t
      have hsd : dist ((0 : I), s) ((0 : I), grid N i) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        refine lt_of_le_of_lt ?_ ((dist_grid N i).trans_lt hNδ)
        rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hs.1)),
          abs_of_nonpos (sub_nonpos.2 (Subtype.coe_le_coe.2 (grid_mono N i.le_succ)))]
        linarith [Subtype.coe_le_coe.2 hs.2]
      have := hδ' hsd
      rw [hF0, hF0, es] at this
      linarith
    have hl := hdie _ (h.1 (hγ (grid N i))) _ (q.trans (γ.subpath (grid N i) (grid N (i + 1))).symm)
      (Path.trans_mem (s := {z | z ∈ C ∧ dist z (γ (grid N i)) < ρ})
        (fun t => ⟨(hq t).1, by linarith [(hq t).2]⟩) (Path.symm_mem hsub))
    rw [hΦ.1 _ _ (fun t => (hq t).1) (Path.symm_mem fun t => (hsub t).1),
      cocycle_symm hΦ (fun t => (hsub t).1), mul_inv_eq_one] at hl
    exact hl
  rw [cocycle_prod_subpath hΦ γ hγ (grid N) N, ← hconst N, hSN, grid_zero, grid_self hN0] at hS0
  rw [hS0]
  exact VanKampen.congr_of_forall_eq Φ _ _ fun t => by rw [Path.subpath_zero_one]; rfl

end IsLocallyJoined

end LinkHomotopy

end
