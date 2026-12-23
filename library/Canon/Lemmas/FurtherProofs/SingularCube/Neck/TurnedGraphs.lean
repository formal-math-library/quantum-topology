/-
The metric which is turned where necks of a cube cross other surfaces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeDerivative
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Turned
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.TurnedGraphs
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Turned
import Canon.Lemmas.FurtherProofs.SingularCube.RestTimes

/-!
# Graphs in the turned metric of a cube

The turned metric of `IsTurned` exists.  In it the graph of a function over the sphere is the middle
sheet of a cylinder, if the function grows with the steps where the metric is turned.  Where the
metric is turned fully, the levels of the time are middle sheets too.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.IsSpeed.exists_stretch`: metrics in which the time has
  another speed.
* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_isTurned`: the turned metric exists.
* `FurtherProofs.SingularCube.SaddleCube.Realization.IsTurned.exists_stretch_graph`: graphs.
* `FurtherProofs.SingularCube.SaddleCube.Realization.IsTurned.exists_stretch_level`: levels.
-/

open Manifold Metric Set Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace InstantonFloer.CubeExample

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N m : ℕ} {X : SaddleCube N} {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯}

namespace SaddleCube.AreSteps

variable (hs : X.AreSteps s) {k : Fin N} {y : S3}
include hs

/-- Between zero and one the points lie in a shell. -/
theorem exists_ball_eq (h : s k y ∈ Ioo (0 : ℝ) 1) :
    ∃ q, 1 < ‖q‖ ∧ ‖q‖ < 3 / 2 ∧ X.ball k q = y := by
  obtain ⟨q, hq, rfl⟩ : y ∈ X.ball k '' Metric.ball 0 (3 / 2) := by
    by_contra h1
    exact h.1.ne' ((hs.eventually_eq_zero k).self_of_nhdsSet y h1)
  exact ⟨q, not_le.1 fun h1 => h.2.ne ((hs.eventually_eq_one k).self_of_nhdsSet _
    ⟨q, mem_closedBall_zero_iff.2 h1, rfl⟩), mem_ball_zero_iff.1 hq, rfl⟩

/-- The shells lie off the other balls. -/
theorem notMem_ball (h : s k y ∈ Ioo (0 : ℝ) 1) {l : Fin N} (hl : l ≠ k) :
    y ∉ X.ball l '' closedBall 0 2 := by
  obtain ⟨q, -, hq, rfl⟩ := hs.exists_ball_eq h
  exact disjoint_right.1 (X.disjoint hl) ⟨q, mem_closedBall_zero_iff.2 (by linarith), rfl⟩

/-- In a shell the other steps are zero. -/
theorem eventually_sum_eq (h : s k y ∈ Ioo (0 : ℝ) 1) : ∀ᶠ z in 𝓝 y, ∑ l, s l z = s k z := by
  have h1 (l : Fin N) : ∀ᶠ z in 𝓝 y, l ≠ k → s l z = 0 := by
    by_cases hl : l = k
    · exact .of_forall fun z h => absurd hl h
    · have h2 : y ∈ (X.ball l '' Metric.ball 0 (3 / 2))ᶜ := fun h3 => hs.notMem_ball h hl
        (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) h3)
      exact ((hs.eventually_eq_zero l).filter_mono (nhds_le_nhdsSet h2)).mono fun z hz _ => hz
  filter_upwards [eventually_all.2 h1] with z hz
  exact Finset.sum_eq_single k (fun l _ hl => hz l hl) fun h => absurd (Finset.mem_univ k) h

/-- In the shells nothing ever changes. -/
theorem mem_stillRegion (h : s k y ∈ Ioo (0 : ℝ) 1) (w : Fin N → Fin (m + 1)) (t : ℝ) :
    (t, y) ∈ stillRegion X.ball w := fun l hl => by
  by_cases hlk : l = k
  · subst hlk
    exact absurd ((hs.eventually_eq_one l).self_of_nhdsSet y hl) h.2.ne
  · exact absurd (image_mono (closedBall_subset_closedBall (by norm_num)) hl) (hs.notMem_ball h hlk)

/-- In the shells the steps have a derivative on the slices. -/
theorem exists_frameDeriv_ne_zero (R : X.Realization m) (v : Fin N → Fin 3) {x : (R.slice v).Space}
    (h : s k (R.homeo v x) ∈ Ioo (0 : ℝ) 1) :
    ∃ i, (R.slice v).frame.frameDeriv i (fun y => ∑ l, s l (R.homeo v y)) x ≠ 0 := by
  obtain ⟨q, hq, hq', hqx⟩ := hs.exists_ball_eq h
  have hb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (X.ball k) :=
    (X.isSaddleCube.isLocalDiffeomorph k).contMDiff
  have hc : HasDerivAt (fun t : ℝ => (1 + t) • q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const q
  have hc0 : (1 + (0 : ℝ)) • q = q := by rw [add_zero, one_smul]
  have hcq : ∀ᶠ t : ℝ in 𝓝 0, 1 < ‖(1 + t) • q‖ ∧ ‖(1 + t) • q‖ < 3 / 2 := by
    have h1 := hc.continuousAt.norm
    exact (continuousAt_const.eventually_lt h1 (by rwa [hc0])).and
      (h1.eventually_lt continuousAt_const (by rwa [hc0]))
  have hd : deriv (s k ∘ fun t : ℝ => X.ball k ((1 + t) • q)) 0 ≠ 0 := by
    have h1 : DifferentiableAt ℝ (fun q => s k (X.ball k q)) ((1 + (0 : ℝ)) • q) :=
      ((s k).contMDiff.comp hb).contDiff.differentiable (by simp) _
    have h2 := (h1.hasFDerivAt.comp_hasDerivAt 0 hc).deriv
    rw [hc0] at h2
    exact (h2.trans_lt (hs.fderiv_neg hq' (by rwa [hqx]))).ne
  obtain ⟨i, hi⟩ := (R.slice v).frame.exists_frameDeriv_ne_zero (D := R.equations.cone v)
    (R.isLocalDiffeomorphAt v x) (g := s k) (c := fun t : ℝ => X.ball k ((1 + t) • q))
    ((s k).contMDiff.mdifferentiable (by simp) _)
    ((hb.mdifferentiable (by simp) _).comp 0 hc.differentiableAt.mdifferentiableAt)
    (by rw [hc0, hqx]) (fun hz => by
      have h1 {q : EuclideanSpace ℝ (Fin 3)} (h : 1 < ‖q‖) (h' : ‖q‖ < 3 / 2) :
          X.ball k q ∈ (R.equations.cone v).zeros ↔ IsRayPoint q :=
        (X.isSaddleCube.mem_iff v k (by linarith)).trans
          (turnEquation_eq_zero_iff_ray _ (by nlinarith : 7 / 8 ≤ ‖q‖ ^ 2))
      filter_upwards [hcq, lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht ht'
      rw [h1 ht.1 ht.2, isRayPoint_smul (by linarith), ← h1 hq hq', hqx]
      exact hz) hd
  refine ⟨i, fun h1 => hi (((R.slice v).frame.frameDeriv_congr i ?_).symm.trans h1)⟩
  exact (R.homeo v).continuous.continuousAt.eventually (hs.eventually_sum_eq h)

end SaddleCube.AreSteps

/-- Where and when nothing changes, the derivatives are those in the time and on the slice. -/
theorem SaddleCube.Realization.frameDeriv_eq (R : X.Realization m) {w : Fin N → Fin (m + 1)}
    {p : ℝ × (R.slice (pictures w)).Space} (hp : (p.1, R.homeo _ p.2) ∈ stillRegion X.ball w)
    {f : ℝ × S3 → ℝ} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ f) :
    R.frame.frameDeriv 0 f (p.1, R.homeo _ p.2) = deriv (fun t => f (t, R.homeo _ p.2)) p.1 ∧
      ∀ i : Fin 3, R.frame.frameDeriv i.succ f (p.1, R.homeo _ p.2) =
        (R.slice _).frame.frameDeriv i (fun y => f (p.1, R.homeo _ y)) p.2 := by
  have h1 := (R.isStill w).toIsIdentification
  have h2 := hf.comp (ConeManifold.contMDiff_proj (D := R.equations.surface X.isSaddleCube m))
  have h3 (i : Fin 4) := h1.frameDeriv_comp (x := p) ⟨trivial, hp⟩ i
    (h2.contMDiffAt.of_le (by simp))
  obtain ⟨e, he⟩ := h1 p ⟨trivial, hp⟩
  have h4 : IsDiffFunctionAt (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun p : ℝ × (R.slice (pictures w)).Space => f (p.1, R.homeo _ p.2)) p :=
    ((h2.contMDiffAt.comp (lift p) (he.contMDiffAt he.lift_mem_source)).congr_of_eventuallyEq
      (he.comp_eventuallyEq f he.lift_mem_source)).of_le (by simp)
  exact ⟨(h3 0).symm.trans (MetricFrame.frameDeriv_cylinder_zero _ h4), fun i =>
    (h3 i.succ).symm.trans (MetricFrame.frameDeriv_cylinder_succ _ i h4)⟩

/-- Where and when nothing changes, the time has the speed one. -/
private theorem frameDeriv_time (R : X.Realization m) {w : Fin N → Fin (m + 1)} {p : ℝ × S3}
    (hp : p ∈ stillRegion X.ball w) :
    (fun i => R.frame.frameDeriv i (fun p : ℝ × S3 => p.1) p) = Pi.single 0 1 := by
  obtain ⟨t, y⟩ := p
  obtain ⟨x, rfl⟩ := (R.homeo (pictures w)).surjective y
  have h := R.frameDeriv_eq (p := (t, x)) hp contMDiff_fst
  exact funext (Fin.cases (h.1.trans (deriv_id _)) fun i =>
    (h.2 i).trans ((R.slice _).frame.frameDeriv_fun_const i t x))

/-- The time has another speed only where and when nothing changes. -/
private theorem SaddleCube.IsSpeed.exists_mem_stillRegion {κ : ℝ × S3 → ℝ} (hκ : X.IsSpeed m κ)
    {p : ℝ × S3} (hp : κ p ≠ 1) : ∃ w : Fin N → Fin (m + 2), p ∈ stillRegion X.ball w := by
  have h (k : Fin N) (hk : p.2 ∈ X.ball k '' closedBall 0 1) :
      ∃ a : Fin (m + 2), p.1 ∈ restTimes k a := by
    have h1 (j : Fin (m + 1)) : ∀ᶠ d in 𝓝 (0 : ℝ), p.1 + d ≤ eventTime k j ∨
        eventTime k j + 1 ≤ p.1 - d := by
      by_cases h2 : p.1 < eventTime k j
      · filter_upwards [eventually_le_nhds (sub_pos.2 h2)] with d hd using .inl (by linarith)
      · have h3 : eventTime k j + 1 < p.1 := by
          by_contra! h3
          exact hp (hκ.eq_one hk ⟨not_lt.1 h2, h3⟩)
        filter_upwards [eventually_le_nhds (sub_pos.2 h3)] with d hd using .inr (by linarith)
    obtain ⟨d, hd, hd0 : 0 < d⟩ := (((eventually_all.2 h1).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    obtain ⟨a, ha⟩ := exists_subset_restTimes k hd
    exact ⟨a, ha ⟨by linarith, by linarith⟩⟩
  choose! w hw using h
  exact ⟨w, hw⟩

/-- **Metrics in which the time has another speed.** -/
theorem SaddleCube.IsSpeed.exists_stretch {κ : ℝ × S3 → ℝ} (hκ : X.IsSpeed m κ)
    (R : X.Realization (m + 1)) : ∃ G : R.frame.Stretch,
      ∀ p : ℝ × S3, G.toFun p = 1 + (κ p - 1) • Matrix.single 0 0 1 :=
  have h {f : ℝ × S3 → ℝ} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ f) :=
    hf.comp (ConeManifold.contMDiff_proj (D := R.equations.surface X.isSaddleCube (m + 1)))
  R.frame.exists_stretch_speed (h hκ.contMDiff) hκ.pos (h contMDiff_fst) fun _ h =>
    let ⟨_, hw⟩ := hκ.exists_mem_stillRegion h
    frameDeriv_time R hw

/-- The derivatives of the time and of the steps in the shells. -/
private theorem frameDeriv_time_steps (R : X.Realization m) (hs : X.AreSteps s)
    (w : Fin N → Fin (m + 1)) {p : ℝ × (R.slice (pictures w)).Space} {k : Fin N}
    (h : s k (R.homeo _ p.2) ∈ Ioo (0 : ℝ) 1) :
    (fun i => R.frame.frameDeriv i (fun p : ℝ × S3 => p.1) (p.1, R.homeo _ p.2)) = Pi.single 0 1 ∧
      R.frame.frameDeriv 0 (fun p : ℝ × S3 => ∑ l, s l p.2) (p.1, R.homeo _ p.2) = 0 ∧
      ∀ i : Fin 3, R.frame.frameDeriv i.succ (fun p : ℝ × S3 => ∑ l, s l p.2) (p.1, R.homeo _ p.2) =
        (R.slice _).frame.frameDeriv i (fun y => ∑ l, s l (R.homeo _ y)) p.2 := by
  have h1 := hs.mem_stillRegion h w p.1
  have h2 := R.frameDeriv_eq h1 (f := fun p : ℝ × S3 => ∑ l, s l p.2)
    (contMDiff_finsetSum fun l _ => (s l).contMDiff.comp contMDiff_snd)
  exact ⟨frameDeriv_time R h1, h2.1.trans (deriv_const p.1 (∑ l, s l (R.homeo _ p.2))), h2.2⟩

/-- **The turned metric exists.** -/
theorem SaddleCube.Realization.exists_isTurned (R : X.Realization (m + 1)) (hs : X.AreSteps s)
    {α : ℝ} (hα : 0 < α) {κ : ℝ × S3 → ℝ} (hκ : X.IsSpeed m κ) : ∃ G φ, R.IsTurned s α κ G φ := by
  set α' := min α (1 / 4)
  have hα' : 0 < α' := lt_min hα (by norm_num)
  have hα₁ : α' ≤ 1 / 4 := min_le_right _ _
  let ρ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let σ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - α', 1 / 2 - α' / 2, by linarith, by linarith⟩
  let e (x : Fin N × Fin m) : ℝ := eventTime x.1 x.2.succ - 3
  let ψ (x : Fin N × Fin m) (p : ℝ × S3) : ℝ := ρ (p.1 - e x) * σ (s x.1 p.2)
  let φ (p : ℝ × S3) : ℝ := ∑ x, ψ x p
  have hψ (x) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (ψ x) :=
    (ρ.contDiff.contMDiff.comp (contMDiff_fst.sub contMDiff_const)).mul
      (σ.contDiff.contMDiff.comp ((s x.1).contMDiff.comp contMDiff_snd))
  have hρ {x p} (h : ψ x p ≠ 0) : |p.1 - e x| ≤ 3 / 4 ∧ |s x.1 p.2 - 1 / 2| ≤ 1 / 2 - α' / 2 := by
    have h1 : p.1 - e x ∈ support ρ := left_ne_zero_of_mul h
    have h2 : s x.1 p.2 ∈ support σ := right_ne_zero_of_mul h
    rw [ContDiffBump.support_eq, mem_ball_iff_norm] at h1 h2
    rw [sub_zero] at h1
    exact ⟨h1.le, h2.le⟩
  have he {x y : Fin N × Fin m} {t : ℝ} (hx : |t - e x| < 1) (hy : |t - e y| < 1) : x = y := by
    by_contra h
    have h1 := ten_le_abs_eventTime_sub (i := x.1) (j := x.2.succ) (i' := y.1) (j' := y.2.succ)
      fun h1 => h (Prod.ext (Prod.ext_iff.1 h1).1 (Fin.succ_injective _ (Prod.ext_iff.1 h1).2))
    have h2 := abs_sub_le (e x) t (e y)
    rw [abs_sub_comm (e x) t, sub_sub_sub_cancel_right] at h2
    linarith
  have hφx {x p} (h : |p.1 - e x| < 1) : φ p = ψ x p :=
    Finset.sum_eq_single x (fun y _ hy => not_not.1 fun h1 =>
      hy (he ((hρ h1).1.trans_lt (by norm_num)) h)) fun h => absurd (Finset.mem_univ x) h
  have hcl {p} (hp : p ∈ closure {p | φ p ≠ 0}) :
      ∃ x, |p.1 - e x| ≤ 3 / 4 ∧ |s x.1 p.2 - 1 / 2| ≤ 1 / 2 - α' / 2 := by
    have h1 : IsClosed (⋃ x, {p : ℝ × S3 | |p.1 - e x| ≤ 3 / 4 ∧
        |s x.1 p.2 - 1 / 2| ≤ 1 / 2 - α' / 2}) := isClosed_iUnion_of_finite fun x =>
      (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const).inter
        (isClosed_le (((s x.1).contMDiff.continuous.comp continuous_snd).sub
          continuous_const).abs continuous_const)
    refine mem_iUnion.1 (closure_minimal (fun p hp => ?_) h1 hp)
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact mem_iUnion.2 ⟨x, hρ hx⟩
  have hsI {u : ℝ} (h : |u - 1 / 2| ≤ 1 / 2 - α' / 2) : u ∈ Ioo (0 : ℝ) 1 := by
    have := abs_le.1 h
    constructor <;> linarith
  have hw (v : Fin N → Fin 3) (j : Fin m) : ∃ w : Fin N → Fin (m + 2), pictures w = v :=
    ⟨fun i => (v i).castLE (by have := j.pos; omega), funext fun i => Fin.cast_val_eq_self (v i)⟩
  have hp {f : ℝ × S3 → ℝ} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ f) :=
    hf.comp (ConeManifold.contMDiff_proj (D := R.equations.surface X.isSaddleCube (m + 1)))
  obtain ⟨G, hG, hG'⟩ := R.frame.exists_stretch_turn (φ := φ) (τ := fun p : ℝ × S3 => p.1)
    (g := fun p : ℝ × S3 => ∑ l, s l p.2) (hp (contMDiff_finsetSum fun x _ => hψ x))
    (hp contMDiff_fst) (hp (contMDiff_finsetSum fun l _ => (s l).contMDiff.comp contMDiff_snd))
    fun p hp => by
      obtain ⟨x, -, hx⟩ := hcl hp
      have h1 : (p.1, R.homeo (pictures (0 : Fin N → Fin (m + 2))) ((R.homeo _).symm p.2)) = p :=
        Prod.ext rfl ((R.homeo _).apply_symm_apply _)
      have h2 := hsI hx
      rw [← h1] at h2 ⊢
      obtain ⟨h3, h4, h5⟩ := frameDeriv_time_steps R hs (0 : Fin N → Fin (m + 2))
        (p := (p.1, (R.homeo _).symm p.2)) h2
      obtain ⟨i, hi⟩ := hs.exists_frameDeriv_ne_zero R _ h2
      exact ⟨h3, h4, i.succ, (h5 i).trans_ne hi⟩
  have hφ {p} (h : φ p ≠ 0) : ∃ x, φ p = ψ x p ∧ |p.1 - e x| < 1 ∧ s x.1 p.2 ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := (hρ hx).1.trans_lt (show (3 / 4 : ℝ) < 1 by norm_num)
    exact ⟨x, hφx h1, h1, hsI (hρ hx).2⟩
  obtain ⟨G', hκG⟩ := hκ.exists_stretch R
  refine ⟨G' * G, φ, hκ.pos, fun p => ?_, fun {p k j} h h' => ?_, fun {p} h => ?_, fun {p} h => ?_,
    fun v p h => ?_, fun v p h => ?_⟩
  · by_cases h : φ p = 0
    · rw [h]
      exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨x, hx, -⟩ := hφ h
      rw [hx]
      exact ⟨mul_nonneg ρ.nonneg σ.nonneg, mul_le_one₀ ρ.le_one σ.nonneg σ.le_one⟩
  · have h1 : |p.1 - e (k, j)| ≤ 1 / 2 := h
    have h2 : |s k p.2 - 1 / 2| ≤ 1 / 2 - α' := by
      have : α' ≤ α := min_le_left _ _
      exact abs_le.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [hφx (h1.trans_lt (by norm_num))]
    show ρ _ * σ _ = 1
    rw [ρ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h1),
      σ.one_of_mem_closedBall (mem_closedBall_iff_norm.2 h2), one_mul]
  · obtain ⟨x, -, hx⟩ := hφ h
    exact ⟨x.1, x.2, hx⟩
  · exact (congrArg₂ (· * ·) (hκG p) (hG p h)).trans (mul_one _)
  · obtain ⟨x, -, -, hx⟩ := hφ h
    obtain ⟨w, rfl⟩ := hw v x.2
    exact hs.exists_frameDeriv_ne_zero R _ hx
  · obtain ⟨x, -, h1, hx⟩ := hφ h
    obtain ⟨q, -, hq, h2⟩ := hs.exists_ball_eq hx
    obtain ⟨w, rfl⟩ := hw v x.2
    have h3 : G'.toFun (p.1, R.homeo _ p.2) = 1 := (hκG _).trans <| by
      rw [hκ.eq_one_of_abs_lt ⟨q, mem_ball_zero_iff.2 hq, h2⟩ h1, sub_self, zero_smul, add_zero]
    refine (congrArg₂ (· * ·) h3 (hG' _ h)).trans <| (one_mul _).trans <|
      congrArg (planeMatrix · _) (funext fun i => ?_)
    exact (frameDeriv_time_steps R hs w hx).2.2 i

variable {R : X.Realization (m + 1)} {α : ℝ} {κ : ℝ × S3 → ℝ} {G : R.frame.Stretch}
  {φ : ℝ × S3 → ℝ} {δ δ' : ℝ}

/-- **Graphs in the turned metric** of a cube.  Where the metric is turned, the function `f` grows
with the steps. -/
theorem SaddleCube.Realization.IsTurned.exists_stretch_graph (h : R.IsTurned s α κ G φ)
    (hs : X.AreSteps s) (hδ : 0 < δ) (hδ' : δ < δ') {v : Fin N → Fin (m + 2)}
    {f : C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯}
    (hv : ∀ p : ℝ × S3, |p.1 - f p.2| < δ' → p ∈ stillRegion X.ball v)
    (hf : ∀ k (j : Fin m) y, s k y ∈ Ioo (0 : ℝ) 1 → |f y - (eventTime k j.succ - 3)| < δ' + 1 →
      ∃ a b : ℝ, 0 ≤ b ∧ ∀ᶠ z in 𝓝 y, f z = a + b * s k z) :
    ∃ (A : (R.frame.stretch G).Stretch) (c : OpenPartialHomeomorph
        (ℝ × (R.slice (pictures v)).Space)
        (ConeManifold (R.equations.surface X.isSaddleCube (m + 1)))),
      c.source = Ioo (-δ) δ ×ˢ univ ∧ (∀ p, c p = (f (R.homeo _ p.2) + p.1, R.homeo _ p.2)) ∧
      (R.slice (pictures v)).bundle.cylinder.toMetricBundle.IsIdentification
        ((R.bundle.stretch G).stretch A).toMetricBundle c ∧
      (∀ p : ℝ × S3, δ' ≤ |p.1 - f p.2| → A.toFun p = 1) ∧
      ∀ p ∈ c.source, ∀ a > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, IsStraight
        ((1 + (a - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • A.toFun (c p))) :=
  Orbifold.exists_stretch_graph (R.isStill v) hδ hδ'
    (τ := fun p : ℝ × S3 => p.1 - f p.2) (g := fun y => ∑ l, s l (R.homeo _ y))
    (continuous_fst.sub (f.contMDiff.continuous.comp continuous_snd))
    (R.isSmoothFunction_comp (pictures v) f.contMDiff) (fun _ _ => rfl)
    (fun p hp => ⟨trivial, hv _ hp⟩) (fun p hp => ⟨hv p hp, trivial⟩) fun p hp => by
      by_cases h0 : φ (p.1, R.homeo _ p.2) = 0
      · exact .inl ⟨_, h.speed_pos _, h.toFun_eq_of_eq_zero h0⟩
      obtain ⟨k, j, hj, hk⟩ := h.exists_abs_lt h0
      obtain ⟨a, b, hb, hab⟩ := hf k j _ hk ((abs_sub_le _ p.1 _).trans_lt
        (add_lt_add (by rwa [abs_sub_comm]) hj))
      refine .inr ⟨_, h.mem_Icc _, b, hb, h.exists_ne_zero _ h0, fun i => ?_, h.toFun_eq _ h0⟩
      have h1 : f ∘ R.homeo _ =ᶠ[𝓝 p.2] fun y => a + b * ∑ l, s l (R.homeo _ y) := by
        filter_upwards [(R.homeo _).continuous.continuousAt.eventually
          (hab.and (hs.eventually_sum_eq hk))] with y hy using hy.1.trans (by rw [hy.2])
      have h2 := R.isSmoothFunction_comp (pictures v) (f := fun y => ∑ l, s l y)
        (contMDiff_finsetSum fun l _ => (s l).contMDiff)
      refine ((R.slice _).frame.frameDeriv_congr i h1).trans
        ((MetricFrame.frameDeriv_comp_real _ i (p := fun t => a + b * t) (by fun_prop)
          (h2.contMDiffAt.of_le (by simp))).trans (congrArg (· * _) ?_))
      simp

/-- **The early sheets of the necks in the turned metric** are levels of the time. -/
theorem SaddleCube.Realization.IsTurned.exists_stretch_level (h : R.IsTurned s α κ G φ)
    (hδ : 0 < δ) (hδ' : δ < δ') (hδ₀ : δ' ≤ 1 / 2) {k : Fin N} {j : Fin m} {β : ℝ} (hβ : α < β) :
    ∃ (v : Fin N → Fin 3) (A : (R.frame.stretch G).Stretch)
      (S' : MetricFrame (𝓡 3) (R.slice v).Space 3) (P' : QuaternionBundle S')
      (O : Set (R.slice v).Space) (c : OpenPartialHomeomorph (ℝ × (R.slice v).Space)
        (ConeManifold (R.equations.surface X.isSaddleCube (m + 1)))),
      (∀ y, s k (R.homeo _ y) ∈ Icc β (1 - β) → y ∈ O) ∧ c.source = Ioo (-δ) δ ×ˢ O ∧
      (∀ p, c p = (eventTime k j.succ - 3 - p.1, R.homeo _ p.2)) ∧
      P'.cylinder.toMetricBundle.IsIdentification
        ((R.bundle.stretch G).stretch A).toMetricBundle c ∧
      (∀ p : ℝ × S3, δ' ≤ |p.1 - (eventTime k j.succ - 3)| → A.toFun p = 1) ∧
      ∀ p ∈ c.source, ∀ a > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, IsStraight
        ((1 + (a - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • A.toFun (c p))) := by
  obtain ⟨w, hw⟩ := exists_subset_stillRegion X.ball (m := m + 1) (s := eventTime k j.succ - 3)
    (d := 1 / 2) fun i l => by
      by_cases hl : (i, l) = (k, j.succ)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
        exact .inl (by linarith)
      · exact (le_abs.1 (ten_le_abs_eventTime_sub hl)).imp (fun h1 => by linarith)
          fun h1 => by linarith
  have hw' {t : ℝ} {y : S3} (ht : |t - (eventTime k j.succ - 3)| < δ') :
      (t, y) ∈ stillRegion X.ball w := by
    have h1 := abs_lt.1 ht
    exact hw ⟨⟨by linarith, by linarith⟩, trivial⟩
  have hc (i : Fin N) : Continuous fun y : (R.slice (pictures w)).Space => s i (R.homeo _ y) :=
    (s i).contMDiff.continuous.comp (R.homeo _).continuous
  obtain ⟨A, S', P', O, c, -, hO, -, hcs, hcp, hP', hA, hA'⟩ :=
    Orbifold.exists_stretch_level (R.isStill w) hδ hδ'
    (τ := fun p : ℝ × S3 => p.1 - (eventTime k j.succ - 3)) (a := eventTime k j.succ - 3)
    (R.isSmoothFunction_comp (pictures w) (f := fun y => ∑ l, s l y)
        (contMDiff_finsetSum fun l _ => (s l).contMDiff)) (fun _ _ => rfl)
    (fun p hp => ⟨trivial, hw' hp⟩) (G := G)
    (isClosed_Icc.preimage (hc k) : IsClosed {y | s k (R.homeo _ y) ∈ Icc β (1 - β)})
    (isOpen_Ioo.preimage (hc k) : IsOpen {y | s k (R.homeo _ y) ∈ Ioo α (1 - α)})
    (fun y hy => ⟨hβ.trans_le hy.1, hy.2.trans_lt (by linarith)⟩) fun p hp hp' => by
      have h2 : φ (p.1, R.homeo _ p.2) = 1 := h.eq_one (hp.le.trans hδ₀) ⟨hp'.1.le, hp'.2.le⟩
      have h3 := h2.trans_ne one_ne_zero
      exact ⟨h.exists_ne_zero _ h3, (h.toFun_eq _ h3).trans
        (congrArg (fun u => planeMatrix _ (turnMatrix u)) h2)⟩
  exact ⟨_, A, S', P', O, c, fun y hy => hO hy, hcs, hcp, hP', hA, hA'⟩

end FurtherProofs.SingularCube
