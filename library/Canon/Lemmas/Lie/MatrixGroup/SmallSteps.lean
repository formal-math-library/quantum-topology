/-
Polygons with small steps in a closed group of matrices.
-/
import Canon.Lemmas.Lie.MatrixGroup.ExpChart
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Subpath

/-!
# Polygons with small steps

In a closed group `G` of matrices of determinant `1` a step from `x` to `x * exp X`, with `X` a
small element of the Lie algebra, has the segment `t ↦ x * exp (t X)`, and two paths that stay
in one chart and have the same ends are homotopic.  Hence the homotopy class of the polygon
through given vertices does not change when they move by small steps, and is that of any curve
through them whose arcs stay in the charts.

## Main definitions

* `Gauge.SmallSteps.Chart`: a chart of `G` at `1` with a bound on the steps.
* `Gauge.SmallSteps.Chart.poly`: the polygon through given vertices.

## Main results

* `Gauge.SmallSteps.exists_chart`: charts exist.
* `Gauge.SmallSteps.Chart.poly_move`: small moves of the vertices.
* `Gauge.SmallSteps.Chart.loop_sample`: polygons inscribed in a path.
-/

open NormedSpace Filter Topology Set unitInterval
open scoped Matrix.Norms.L2Operator

namespace Gauge.SmallSteps

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Submonoid (Matrix n n ℂ))

/-- A logarithm near `1` on a closed group `G` of matrices of determinant `1`, with a bound `δ`
such that products of two exponentials of elements of norm at most `δ` lie in its domain `V`. -/
structure Chart where
  /-- The elements have determinant `1`. -/
  det_eq_one : ∀ g ∈ G, g.det = 1
  /-- The group contains the adjugates, the inverses, of its elements. -/
  adjugate_mem : ∀ g ∈ G, g.adjugate ∈ G
  /-- The Lie algebra. -/
  lie : Submodule ℝ (Matrix n n ℂ)
  /-- The Lie algebra is that of the group. -/
  mem_lie : ∀ X, X ∈ lie ↔ X ∈ Gauge.lieAlgebra G
  /-- The logarithm. -/
  log : Matrix n n ℂ → Matrix n n ℂ
  /-- Its values lie in the Lie algebra. -/
  log_mem : ∀ a, log a ∈ lie
  /-- Its domain. -/
  V : Set (Matrix n n ℂ)
  /-- The domain is a neighbourhood of `1`. -/
  V_mem_nhds : V ∈ 𝓝 1
  /-- On the group it is inverse to the exponential. -/
  exp_log : ∀ g ∈ V, g ∈ G → exp (log g) = g
  /-- It is differentiable on the domain. -/
  differentiableAt : ∀ g ∈ V, DifferentiableAt ℝ log g
  /-- The bound on the steps. -/
  δ : ℝ
  /-- The bound is positive. -/
  δ_pos : 0 < δ
  /-- It inverts the exponential on small elements. -/
  log_exp : ∀ X ∈ lie, ‖X‖ ≤ δ → log (exp X) = X
  /-- Two small steps stay in the domain. -/
  mul_mem_V : ∀ X Y, ‖X‖ ≤ δ → ‖Y‖ ≤ δ → exp X * exp Y ∈ V

/-- Charts exist. -/
theorem exists_chart (hc : IsClosed (G : Set (Matrix n n ℂ))) (hdet : ∀ g ∈ G, g.det = 1)
    (hi : ∀ g ∈ G, ∃ h ∈ G, g * h = 1) : Nonempty (Chart G) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  obtain ⟨𝔤, h𝔤⟩ := exists_submodule_lieAlgebra hc
  have hadj : ∀ g ∈ G, g.adjugate ∈ G := fun g hg => by
    obtain ⟨h, hh, hgh⟩ := hi g hg
    have h1 : g.adjugate * g = 1 := by rw [Matrix.adjugate_mul, hdet g hg, one_smul]
    rwa [left_inv_eq_right_inv h1 hgh]
  obtain ⟨log, hmem, -, hlog, hexp, hdiff⟩ := exists_log hc hi 𝔤 h𝔤
  have hm : Tendsto (fun p : Matrix n n ℂ × Matrix n n ℂ => exp p.1 * exp p.2) (𝓝 (0, 0))
      (𝓝 1) :=
    ((exp_continuous.comp continuous_fst).mul (exp_continuous.comp continuous_snd)).tendsto'
      ((0, 0) : Matrix n n ℂ × Matrix n n ℂ) 1 (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((hm.eventually (hexp.and hdiff)).and ((continuous_fst.tendsto _).eventually hlog))
  refine ⟨⟨hdet, hadj, 𝔤, h𝔤, log, hmem, {g | (g ∈ G → exp (log g) = g) ∧ DifferentiableAt ℝ log g},
    hexp.and hdiff, fun g hg => hg.1, fun g hg => hg.2, r / 2, half_pos hr, ?_, ?_⟩⟩
  · intro X hX hn
    exact (hball (y := (X, 0)) (by simp [Prod.dist_eq]; linarith)).2 hX
  · intro X Y hX hY
    exact (hball (y := (X, Y)) (by simp [Prod.dist_eq]; constructor <;> linarith)).1

namespace Chart

variable {G} (c : Chart G)

/-- `y` is a small step away from `x`. -/
def Step (x y : G) : Prop :=
  ∃ X ∈ c.lie, ‖X‖ ≤ c.δ ∧ (x : Matrix n n ℂ) * exp X = y

/-- The direction of a step. -/
noncomputable def dir (x y : G) : Matrix n n ℂ :=
  c.log ((x : Matrix n n ℂ).adjugate * y)

include c in
/-- The adjugate is a left inverse. -/
theorem adjugate_mul (x : G) : (x : Matrix n n ℂ).adjugate * (x : Matrix n n ℂ) = 1 := by
  rw [Matrix.adjugate_mul, c.det_eq_one _ x.2, one_smul]

include c in
/-- The adjugate is a right inverse. -/
theorem mul_adjugate (x : G) : (x : Matrix n n ℂ) * (x : Matrix n n ℂ).adjugate = 1 := by
  rw [Matrix.mul_adjugate, c.det_eq_one _ x.2, one_smul]

/-- The exponential of an element of the Lie algebra lies in the group. -/
theorem exp_mem {X : Matrix n n ℂ} (hX : X ∈ c.lie) : exp X ∈ G :=
  JonesRep.exp_mem_of_mem_lieSet ((c.mem_lie X).1 hX) (H := (G : Set (Matrix n n ℂ)))

/-- A step, by the quotient of its ends. -/
theorem step_iff {x y : G} : c.Step x y ↔ (x : Matrix n n ℂ).adjugate * y ∈
    exp '' (Metric.closedBall 0 c.δ ∩ (c.lie : Set (Matrix n n ℂ))) := by
  constructor
  · rintro ⟨X, hX, hn, h⟩
    exact ⟨X, ⟨mem_closedBall_zero_iff.2 hn, hX⟩, by rw [← h, ← mul_assoc, c.adjugate_mul, one_mul]⟩
  · rintro ⟨X, ⟨hn, hX⟩, h⟩
    exact ⟨X, hX, mem_closedBall_zero_iff.1 hn,
      by rw [h, ← mul_assoc, c.mul_adjugate, one_mul]⟩

/-- The direction of a step is its exponent. -/
theorem dir_eq {x y : G} {X : Matrix n n ℂ} (hX : X ∈ c.lie) (hn : ‖X‖ ≤ c.δ)
    (h : (x : Matrix n n ℂ) * exp X = y) : c.dir x y = X := by
  rw [dir, ← h, ← mul_assoc, c.adjugate_mul, one_mul, c.log_exp X hX hn]

/-- The direction of a step is small. -/
theorem norm_dir_le {x y : G} (h : c.Step x y) : ‖c.dir x y‖ ≤ c.δ := by
  obtain ⟨X, hX, hn, he⟩ := h
  rwa [c.dir_eq hX hn he]

/-- A step is the translate of the exponential of its direction. -/
theorem mul_exp_dir {x y : G} (h : c.Step x y) :
    (x : Matrix n n ℂ) * exp (c.dir x y) = y := by
  obtain ⟨X, hX, hn, he⟩ := h
  rwa [c.dir_eq hX hn he]

/-- Staying is a step. -/
theorem step_self (x : G) : c.Step x x :=
  ⟨0, zero_mem _, by simp [c.δ_pos.le], by simp⟩

/-- The part `t` of the direction of a step is small. -/
theorem norm_smul_dir_le {x y : G} (h : c.Step x y) (t : I) :
    ‖(t : ℝ) • c.dir x y‖ ≤ c.δ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (c.norm_dir_le h)

/-- The point of the segment from `x` towards `y`. -/
noncomputable def segPoint (x y : G) (t : ℝ) : G :=
  ⟨(x : Matrix n n ℂ) * exp (t • c.dir x y),
    mul_mem x.2 (c.exp_mem (c.lie.smul_mem t (c.log_mem _)))⟩

/-- The segment depends continuously on the parameter. -/
theorem continuous_segPoint (x y : G) : Continuous (c.segPoint x y) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  exact (continuous_const.mul (continuous_exp_smul (c.dir x y))).subtype_mk _

open Classical in
/-- The segment of a step. -/
noncomputable def seg [PathConnectedSpace G] (x y : G) : Path x y :=
  if h : c.Step x y then
    { toFun := fun t => c.segPoint x y t
      continuous_toFun := (c.continuous_segPoint x y).comp continuous_subtype_val
      source' := Subtype.ext (by simp [segPoint])
      target' := Subtype.ext (by simpa [segPoint] using c.mul_exp_dir h) }
  else PathConnectedSpace.somePath x y

/-- The points of the segment of a step. -/
theorem seg_apply [PathConnectedSpace G] {x y : G} (h : c.Step x y) (t : I) :
    c.seg x y t = c.segPoint x y t := by
  rw [seg, dif_pos h]
  rfl

/-- Two paths in one chart with the same ends are homotopic. -/
theorem homotopic_of_mem (z : G) {x y : G} (p p' : Path x y)
    (hp : ∀ t, (z : Matrix n n ℂ).adjugate * (p t : Matrix n n ℂ) ∈ c.V)
    (hp' : ∀ t, (z : Matrix n n ℂ).adjugate * (p' t : Matrix n n ℂ) ∈ c.V) :
    p.Homotopic p' := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  have hzG : ∀ w : G, exp (c.log ((z : Matrix n n ℂ).adjugate * w)) ∈ G := fun w =>
    c.exp_mem (c.log_mem _)
  have hlift : ∀ q : Path x y, (∀ t, (z : Matrix n n ℂ).adjugate * (q t : Matrix n n ℂ) ∈ c.V) →
      Continuous (fun t => c.log ((z : Matrix n n ℂ).adjugate * (q t : Matrix n n ℂ))) ∧
      ∀ t, (z : Matrix n n ℂ) * exp (c.log ((z : Matrix n n ℂ).adjugate * (q t : Matrix n n ℂ))) =
        q t := fun q hq => by
    have hc : Continuous fun t => (z : Matrix n n ℂ).adjugate * (q t : Matrix n n ℂ) :=
      continuous_const.mul (continuous_subtype_val.comp q.continuous)
    refine ⟨continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (f := fun t => (z : Matrix n n ℂ).adjugate * (q t : Matrix n n ℂ))
        (c.differentiableAt _ (hq t)).continuousAt hc.continuousAt, fun t => ?_⟩
    rw [c.exp_log _ (hq t) (mul_mem (c.adjugate_mem _ z.2) (q t).2), ← mul_assoc, c.mul_adjugate,
      one_mul]
  obtain ⟨hl, hle⟩ := hlift p hp
  obtain ⟨hl', hle'⟩ := hlift p' hp'
  let H : I × I → G := fun st => ⟨(z : Matrix n n ℂ) *
    exp ((1 - (st.1 : ℝ)) • c.log ((z : Matrix n n ℂ).adjugate * (p st.2 : Matrix n n ℂ)) +
      (st.1 : ℝ) • c.log ((z : Matrix n n ℂ).adjugate * (p' st.2 : Matrix n n ℂ))),
    mul_mem z.2 (c.exp_mem (c.lie.add_mem (c.lie.smul_mem _ (c.log_mem _))
      (c.lie.smul_mem _ (c.log_mem _))))⟩
  refine ⟨{ toFun := H, continuous_toFun := ?_, map_zero_left := fun t => ?_,
            map_one_left := fun t => ?_, prop' := fun s t ht => ?_ }⟩
  · exact (continuous_const.mul (exp_continuous.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hl.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
        (hl'.comp continuous_snd))))).subtype_mk _
  · exact Subtype.ext (by simpa [H] using hle t)
  · exact Subtype.ext (by simpa [H] using hle' t)
  · refine Subtype.ext ?_
    have he : p t = p' t := by
      rcases ht with rfl | rfl <;> simp
    simp [H, he, ← add_smul, hle' t]

variable [PathConnectedSpace G]

/-- A segment lies in the chart at its start. -/
theorem seg_mem {x y : G} (h : c.Step x y) (t : I) :
    (x : Matrix n n ℂ).adjugate * (c.seg x y t : Matrix n n ℂ) ∈ c.V := by
  have h2 := c.mul_mem_V ((t : ℝ) • c.dir x y) 0 (c.norm_smul_dir_le h t)
    (by simp [c.δ_pos.le])
  rw [exp_zero, mul_one] at h2
  rw [c.seg_apply h, segPoint]
  rwa [← mul_assoc, c.adjugate_mul, one_mul]

/-- A segment lies in the chart at a point one step before its start. -/
theorem seg_mem_of_step {z x y : G} (hz : c.Step z x) (h : c.Step x y) (t : I) :
    (z : Matrix n n ℂ).adjugate * (c.seg x y t : Matrix n n ℂ) ∈ c.V := by
  have h2 := c.mul_mem_V (c.dir z x) ((t : ℝ) • c.dir x y) (c.norm_dir_le hz)
    (c.norm_smul_dir_le h t)
  rw [c.seg_apply h, segPoint]
  simp only
  rwa [← c.mul_exp_dir hz, ← mul_assoc, ← mul_assoc, c.adjugate_mul, one_mul]

omit [PathConnectedSpace G] in
/-- A composite of two paths in a chart lies in the chart. -/
theorem trans_mem {z x y w : G} (p : Path x y) (p' : Path y w)
    (hp : ∀ t, (z : Matrix n n ℂ).adjugate * (p t : Matrix n n ℂ) ∈ c.V)
    (hp' : ∀ t, (z : Matrix n n ℂ).adjugate * (p' t : Matrix n n ℂ) ∈ c.V) (t : I) :
    (z : Matrix n n ℂ).adjugate * ((p.trans p') t : Matrix n n ℂ) ∈ c.V := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hp' _]

/-- Two steps are homotopic to the step across. -/
theorem seg_trans_seg {z x y : G} (hzx : c.Step z x) (hxy : c.Step x y) (hzy : c.Step z y) :
    ((c.seg z x).trans (c.seg x y)).Homotopic (c.seg z y) :=
  c.homotopic_of_mem z _ _ (c.trans_mem _ _ (c.seg_mem hzx) (c.seg_mem_of_step hzx hxy))
    (c.seg_mem hzy)

/-- The polygon from `1` through the vertices `v 0, …, v k`. -/
noncomputable def poly (v : ℕ → G) : (k : ℕ) → Path (1 : G) (v k)
  | 0 => c.seg 1 (v 0)
  | k + 1 => (poly v k).trans (c.seg (v k) (v (k + 1)))

/-- The closed polygon through the vertices `v 0, …, v N`. -/
noncomputable def loop (v : ℕ → G) (N : ℕ) : Path (1 : G) 1 :=
  (c.poly v N).trans (c.seg (v N) 1)

/-- Small moves of the vertices do not change the class of a polygon. -/
theorem poly_move {v w : ℕ → G} {N : ℕ} (h0 : c.Step 1 (v 0)) (h0' : c.Step 1 (w 0))
    (hv : ∀ k < N, c.Step (v k) (v (k + 1))) (hw : ∀ k < N, c.Step (w k) (w (k + 1)))
    (hvw : ∀ k ≤ N, c.Step (v k) (w k)) :
    ∀ k ≤ N, ((c.poly v k).trans (c.seg (v k) (w k))).Homotopic (c.poly w k) := by
  intro k
  induction k with
  | zero => exact fun _ => c.seg_trans_seg h0 (hvw 0 (Nat.zero_le N)) h0'
  | succ k ih =>
    intro hk
    have h := ih (by omega)
    have hsq : ((c.seg (v k) (v (k + 1))).trans (c.seg (v (k + 1)) (w (k + 1)))).Homotopic
        ((c.seg (v k) (w k)).trans (c.seg (w k) (w (k + 1)))) :=
      c.homotopic_of_mem (v k) _ _
        (c.trans_mem _ _ (c.seg_mem (hv k hk)) (c.seg_mem_of_step (hv k hk) (hvw _ hk)))
        (c.trans_mem _ _ (c.seg_mem (hvw k (by omega)))
          (c.seg_mem_of_step (hvw k (by omega)) (hw k hk)))
    simp only [poly]
    exact (Path.Homotopic.trans_assoc _ _ _).trans
      (((Path.Homotopic.refl _).hcomp hsq).trans
        ((Path.Homotopic.trans_assoc _ _ _).symm.trans (h.hcomp (Path.Homotopic.refl _))))

/-- Small moves of the vertices do not change the class of a closed polygon. -/
theorem loop_move {v w : ℕ → G} {N : ℕ} (h0 : c.Step 1 (v 0)) (h0' : c.Step 1 (w 0))
    (hv : ∀ k < N, c.Step (v k) (v (k + 1))) (hw : ∀ k < N, c.Step (w k) (w (k + 1)))
    (hvN : c.Step (v N) 1) (hwN : c.Step (w N) 1)
    (hvw : ∀ k ≤ N, c.Step (v k) (w k)) : (c.loop v N).Homotopic (c.loop w N) := by
  have h1 := c.poly_move h0 h0' hv hw hvw N le_rfl
  have h2 := c.seg_trans_seg (hvw N le_rfl) hwN hvN
  exact ((Path.Homotopic.refl _).hcomp h2.symm).trans
    ((Path.Homotopic.trans_assoc _ _ _).symm.trans (h1.hcomp (Path.Homotopic.refl _)))

/-- The polygon inscribed in a loop with small arcs is homotopic to the loop. -/
theorem loop_sample (γ : Path (1 : G) 1) (τ : ℕ → I) (v : ℕ → G) (hvτ : ∀ k, v k = γ (τ k))
    (N : ℕ) (hτ0 : τ 0 = 0) (hτN : τ N = 1)
    (hstep : ∀ k < N, c.Step (v k) (v (k + 1)))
    (harc : ∀ k < N, ∀ s ∈ uIcc (τ k) (τ (k + 1)),
      (v k : Matrix n n ℂ).adjugate * (γ s : Matrix n n ℂ) ∈ c.V) :
    (c.loop v N).Homotopic γ := by
  obtain rfl : v = fun k => γ (τ k) := funext hvτ
  have hcast : ∀ {x x' y z : G} (h : x' = x) (p : Path x y) (q : Path y z),
      (p.cast h rfl).trans q = (p.trans q).cast h rfl := by
    intro x x' y z h p q
    subst h
    rfl
  have key : ∀ k ≤ N, (c.poly (fun k => γ (τ k)) k).Homotopic
      ((γ.subpath 0 (τ k)).cast γ.source.symm rfl) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 : γ (τ 0) = 1 := by rw [hτ0, γ.source]
      refine c.homotopic_of_mem 1 _ _ (c.seg_mem ?_) fun t => ?_
      · show c.Step 1 (γ (τ 0))
        rw [h1]
        exact c.step_self 1
      · have h2 : γ.subpath 0 (τ 0) t = 1 := by simp [Path.subpath, hτ0]
        rw [Path.cast_coe, h2]
        simpa using c.seg_mem (c.step_self (1 : G)) 0
    | succ k ih =>
      intro hk
      have harc' : (c.seg (γ (τ k)) (γ (τ (k + 1)))).Homotopic (γ.subpath (τ k) (τ (k + 1))) := by
        refine c.homotopic_of_mem (γ (τ k)) _ _ (c.seg_mem (hstep k hk)) fun t => ?_
        have ht : γ.subpath (τ k) (τ (k + 1)) t ∈ γ '' uIcc (τ k) (τ (k + 1)) := by
          rw [← Path.range_subpath]
          exact mem_range_self t
        obtain ⟨s, hs, hst⟩ := ht
        rw [← hst]
        exact harc k hk s hs
      simp only [poly]
      refine ((ih (by omega)).hcomp harc').trans ?_
      rw [hcast]
      exact Path.Homotopic.pathCast ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩ _ _
  have hend : γ (τ N) = 1 := by rw [hτN, γ.target]
  have hfin : ∀ {x y z : G} (h : y = z) (p : Path x y) (q : Path y z), (∀ t, q t = y) →
      (p.trans q).Homotopic (p.cast rfl h.symm) := by
    intro x y z h p q hq
    subst h
    rw [show q = Path.refl y from Path.ext (funext hq)]
    exact Path.Homotopic.trans_refl p
  refine ((key N le_rfl).hcomp (Path.Homotopic.refl _)).trans ?_
  refine (hfin hend _ _ fun t => ?_).trans ?_
  · have hs : c.Step (γ (τ N)) 1 := by rw [hend]; exact c.step_self 1
    rw [c.seg_apply hs]
    refine Subtype.ext ?_
    have hd : c.dir (γ (τ N)) 1 = 0 :=
      c.dir_eq (zero_mem _) (by simp [c.δ_pos.le]) (by simp [hend])
    simp [segPoint, hd]
  · rw [show (((γ.subpath 0 (τ N)).cast γ.source.symm rfl).cast rfl hend.symm) = γ from
      Path.ext (funext fun t => by simp [Path.subpath, hτN])]

end Chart

end Gauge.SmallSteps
