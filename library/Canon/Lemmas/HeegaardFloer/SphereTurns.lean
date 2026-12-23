/-
Turns along disks in the Riemann sphere: classes, regions, and holomorphic disks.
-/
import Canon.Lemmas.HeegaardFloer.SphereMaslov
import Canon.Lemmas.HeegaardFloer.StandardDisk
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Turns in classes, in regions and along holomorphic disks

For Whitney disks in the Riemann sphere between the real line with `∞` and the unit circle, the
turns of the function of a point depend only on the class of the disk and on the bigon that
contains the point.  Along a holomorphic disk they are at least the number of times that the disk
meets the point, so they are not negative, and the disk misses the points with turn zero.

## Main results

* `HeegaardFloer.SphereMaslov.turns_iff_of_class_eq`: disks of one class turn equally.
* `HeegaardFloer.SphereMaslov.turns_of_sameRegion`: points of one bigon have equal turns.
* `HeegaardFloer.SphereMaslov.turns_nonneg`, `HeegaardFloer.SphereMaslov.ne_of_turns_zero`: the
  positivity for holomorphic disks.
-/

open Set Metric Complex OnePoint
open Canon.Models.RiemannSphereOnePoint

open Filter (mem_of_superset)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace HeegaardFloer

namespace ModelDisk

/-- A function that, near each of its zeros in the closed disk, is a positive power of the
distance to the zero times a continuous function without zero there turns at least as many times
as it has zeros. -/
theorem card_le_of_hasWinding {G : ℂ → ℂ} {Z : Finset ℂ}
    (hc : ContinuousOn G (closedBall 0 1))
    (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, G z = 0 ↔ z ∈ Z)
    (hfac : ∀ a ∈ Z, ‖a‖ < 1 ∧ ∃ (k : ℕ) (c : ℂ → ℂ), 0 < k ∧ ContinuousAt c a ∧ c a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, G z = (z - a) ^ k * c z)
    {n : ℤ} (hn : HasWinding G n) : (Z.card : ℤ) ≤ n := by
  induction Z using Finset.induction_on generalizing G n with
  | empty =>
    have h := hn.unique
      (hasWinding_zero_of_forall_ne_zero hc fun z hz h0 => by simpa using (hZ z hz).1 h0)
    simp [h]
  | insert a Z ha ih =>
    obtain ⟨ha1, k, c, hk, hca, hca0, heq⟩ := hfac a (Finset.mem_insert_self a Z)
    classical
    set H : ℂ → ℂ := fun z => if z = a then c a else G z / (z - a) ^ k with hH
    have hHa : H =ᶠ[𝓝 a] c := by
      filter_upwards [heq] with z hz
      by_cases h : z = a
      · simp [hH, h]
      · simp [hH, h, hz, sub_ne_zero.2 h]
    have hHc : ContinuousOn H (closedBall 0 1) := by
      intro z hz
      rcases eq_or_ne z a with rfl | hza
      · exact (hca.congr hHa.symm).continuousWithinAt
      · have hev : H =ᶠ[𝓝 z] fun z => G z / (z - a) ^ k := by
          filter_upwards [isOpen_ne.mem_nhds hza] with w hw
          simp [hH, hw]
        exact ((hc z hz).div ((by fun_prop : Continuous fun w : ℂ => (w - a) ^ k).continuousAt
          |>.continuousWithinAt) (pow_ne_zero _ (sub_ne_zero.2 hza))).congr_of_eventuallyEq
          (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
    have hGH : ∀ z, z ∈ closedBall (0 : ℂ) 1 → G z = (z - a) ^ k * H z := by
      intro z hz
      rcases eq_or_ne z a with rfl | hza
      · rw [sub_self, zero_pow hk.ne', zero_mul]
        exact (hZ _ hz).2 (Finset.mem_insert_self _ _)
      · simp [hH, hza, mul_div_cancel₀, sub_ne_zero.2 hza]
    have hHZ : ∀ z ∈ closedBall (0 : ℂ) 1, H z = 0 ↔ z ∈ Z := by
      intro z hz
      rcases eq_or_ne z a with rfl | hza
      · simp [hH, hca0, ha]
      · rw [show H z = G z / (z - a) ^ k by simp [hH, hza], div_eq_zero_iff,
          or_iff_left (pow_ne_zero _ (sub_ne_zero.2 hza)), hZ z hz, Finset.mem_insert,
          or_iff_right hza]
    have hfac' : ∀ b ∈ Z, ‖b‖ < 1 ∧ ∃ (m : ℕ) (d : ℂ → ℂ), 0 < m ∧ ContinuousAt d b ∧ d b ≠ 0 ∧
        ∀ᶠ z in 𝓝 b, H z = (z - b) ^ m * d z := by
      intro b hb
      obtain ⟨hb1, m, d, hm, hd, hd0, hdeq⟩ := hfac b (Finset.mem_insert_of_mem hb)
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      refine ⟨hb1, m, fun z => d z / (z - a) ^ k, hm,
        hd.div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hba)),
        div_ne_zero hd0 (pow_ne_zero _ (sub_ne_zero.2 hba)), ?_⟩
      filter_upwards [hdeq, isOpen_ne.mem_nhds hba] with z hz hza
      simp only [hH, hza, if_false, hz]
      ring
    obtain ⟨m, hm⟩ := exists_hasWinding (hHc.mono sphere_subset_closedBall) fun z hz h0 => by
      have h1 := (hHZ z (mem_closedBall_zero_iff.2 hz.le)).1 h0
      exact absurd hz (hfac' z h1).1.ne
    have hpow : ∀ j : ℕ, HasWinding (fun z => (z - a) ^ j) j := by
      intro j
      induction j with
      | zero => simpa using hasWinding_const one_ne_zero
      | succ j ihj =>
        have := ihj.mul (hasWinding_sub_const ha1)
        simpa [pow_succ] using this
    have h : n = (k : ℤ) + m := hn.unique (((hpow k).mul hm).congr fun z hz =>
      (hGH z (mem_closedBall_zero_iff.2 hz.le)).symm)
    have := ih hHc hHZ hfac' hm
    rw [Finset.card_insert_of_notMem ha]
    omega

end ModelDisk

namespace SphereMaslov

open ModelDisk PlaneModel SphereLift

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  powerCharted power_isManifold

/-- The complex structure of the first power of the sphere, the same for all parameters. -/
abbrev sphereJ : ℝ → ∀ x : Fin 1 → OnePoint ℂ,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  StandardDisk.smulI

variable {p q : ℂ} {x y : Fin 1 → OnePoint ℂ}
  {u v : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}

/-- Two Whitney disks in one class have the same turns at a point off the circles. -/
theorem turns_iff_of_class_eq (hr : p.im ≠ 0) (hn : ‖p‖ ≠ 1)
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u)
    (hv : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y v)
    (h : (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus.model qS realCircle) (torus.model qS unitCircle)
      x y) = Quot.mk _ ⟨v, hv⟩) (n : ℤ) : Turns p u n ↔ Turns p v n := by
  have key : ∀ a b : {u // IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle)
      x y u}, Relation.EqvGen (fun a b => ContinuousMap.HomotopicWith a.1 b.1
        (IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y)) a b →
      (Turns p a.1 n ↔ Turns p b.1 n) := by
    intro a b hab
    induction hab with
    | rel a b h => exact ⟨turns_of_homotopicWith hr hn h, turns_of_homotopicWith hr hn h.symm⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact key ⟨u, hu⟩ ⟨v, hv⟩ (Quot.eqvGen_exact h)

/-- The points `p` and `q`, off the two circles, lie in the same bigon. -/
def SameRegion (p q : ℂ) : Prop := (0 < p.im ↔ 0 < q.im) ∧ (‖p‖ < 1 ↔ ‖q‖ < 1)

/-- Every point off the circles lies in the bigon of one of the four reference points. -/
theorem exists_sameRegion (hr : p.im ≠ 0) (hn : ‖p‖ ≠ 1) :
    ∃ i, SameRegion (regionPoint i) p := by
  rcases hr.lt_or_gt with h | h <;> rcases hn.lt_or_gt with h' | h'
  · exact ⟨1, iff_of_false (by simp [regionPoint]) h.not_gt,
      iff_of_true (by norm_num [regionPoint]) h'⟩
  · exact ⟨3, iff_of_false (by simp [regionPoint]) h.not_gt,
      iff_of_false (not_lt.2 (by simp [regionPoint])) h'.not_gt⟩
  · exact ⟨0, iff_of_true (by simp [regionPoint]) h,
      iff_of_true (by norm_num [regionPoint]) h'⟩
  · exact ⟨2, iff_of_true (by simp [regionPoint]) h,
      iff_of_false (not_lt.2 (by simp [regionPoint])) h'.not_gt⟩

/-- Different reference points lie in different bigons. -/
theorem sameRegion_regionPoint_iff {i j : Fin 4} :
    SameRegion (regionPoint i) (regionPoint j) ↔ i = j := by
  fin_cases i <;> fin_cases j <;> simp [SameRegion, regionPoint] <;> norm_num

/-- Points of one bigon have equal turns along a Whitney disk. -/
theorem turns_of_sameRegion (hpr : p.im ≠ 0) (hpn : ‖p‖ ≠ 1) (hqr : q.im ≠ 0) (hqn : ‖q‖ ≠ 1)
    (hpq : SameRegion p q)
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u) {n : ℤ}
    (h : Turns p u n) : Turns q u n := by
  obtain ⟨L, hL⟩ := exists_isLift u
  have hp0 : p ≠ 0 := fun h => hpr (by simp [h])
  have hq0 : q ≠ 0 := fun h => hqr (by simp [h])
  set ρ : ℝ → ℝ := fun s => (1 - s) * ‖p‖ + s * ‖q‖ with hρ
  set φ : ℝ → ℝ := fun s => (1 - s) * arg p + s * arg q with hφ
  set γ : ℝ → ℂ := fun s => ρ s * Complex.exp (φ s * I) with hγ
  have h0 : γ 0 = p := by simp [hγ, hρ, hφ, Complex.norm_mul_exp_arg_mul_I]
  have h1 : γ 1 = q := by simp [hγ, hρ, hφ, Complex.norm_mul_exp_arg_mul_I]
  have hgood : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).im ≠ 0 ∧ ‖γ s‖ ≠ 1 := by
    intro s hs
    have e1 : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1 - s) * a + s * b := fun a b ha hb => by
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa using ha
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) ha.le) (mul_pos hs0 hb)
    have hρ0 : 0 < ρ s := e1 _ _ (norm_pos_iff.2 hp0) (norm_pos_iff.2 hq0)
    have hsin : Real.sin (φ s) ≠ 0 := by
      rcases hpr.lt_or_gt with hp | hp
      · have hq : q.im < 0 :=
          hqr.lt_or_gt.resolve_right fun h => absurd (hpq.1.2 h) hp.not_gt
        have hneg := e1 (-arg p) (-arg q) (neg_pos.2 (arg_neg_iff.2 hp))
          (neg_pos.2 (arg_neg_iff.2 hq))
        have hgt := e1 (π + arg p) (π + arg q) (by linarith [neg_pi_lt_arg p])
          (by linarith [neg_pi_lt_arg q])
        exact (Real.sin_neg_of_neg_of_neg_pi_lt (by simp only [hφ]; linarith)
          (by simp only [hφ]; linarith)).ne
      · have hq : 0 < q.im := hpq.1.1 hp
        have hpos := e1 (arg p) (arg q)
          ((arg_nonneg_iff.2 hp.le).lt_of_ne fun h => hp.ne' (arg_eq_zero_iff.1 h.symm).2)
          ((arg_nonneg_iff.2 hq.le).lt_of_ne fun h => hq.ne' (arg_eq_zero_iff.1 h.symm).2)
        have hlt := e1 (π - arg p) (π - arg q)
          (sub_pos.2 ((arg_le_pi p).lt_of_ne fun h => hp.ne' (arg_eq_pi_iff.1 h).2))
          (sub_pos.2 ((arg_le_pi q).lt_of_ne fun h => hq.ne' (arg_eq_pi_iff.1 h).2))
        exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith)).ne'
    refine ⟨?_, ?_⟩
    · simp only [hγ, im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_ne_zero hρ0.ne' hsin
    · rw [hγ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le]
      simp only [hρ]
      rcases hpn.lt_or_gt with hp | hp
      · have hq : ‖q‖ < 1 := hpq.2.1 hp
        have := e1 (1 - ‖p‖) (1 - ‖q‖) (sub_pos.2 hp) (sub_pos.2 hq)
        exact ne_of_lt (by linarith)
      · have hq : 1 < ‖q‖ :=
          hqn.lt_or_gt.resolve_left fun h => absurd (hpq.2.2 h) hp.not_gt
        have := e1 (‖p‖ - 1) (‖q‖ - 1) (sub_pos.2 hp) (sub_pos.2 hq)
        exact ne_of_gt (by linarith)
  refine ⟨L, hL, ?_⟩
  have hcont : ContinuousOn (fun s : ℝ × ℂ => pointValue (γ s.1) (L s.2))
      (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) := by
    have hLs : ContinuousOn (fun s : ℝ × ℂ => L s.2) (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) :=
      (hL.1.mono sphere_subset_closedBall).comp continuousOn_snd fun s hs => hs.2
    have hγc : Continuous γ := by
      simp only [hγ, hρ, hφ]
      fun_prop
    exact (continuous_fst.comp_continuousOn hLs).sub
      ((hγc.comp continuous_fst).continuousOn.mul (continuous_snd.comp_continuousOn hLs))
  have := MultiplicityUnique.hasWinding_of_homotopy
    (F := fun s z => pointValue (γ s) (L z)) hcont ?_ (by simpa [h0] using h.hasWinding hL)
  · simpa [h1] using this
  · intro s hs z hz
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    obtain ⟨hv, hvu⟩ := hL.2 z hz'
    exact pointValue_ne_zero (hgood s hs).1 (hgood s hs).2 hu (z := ⟨z, hz'⟩) hz hv
      (hvu.trans (by simp [diskExtension, hz']))

/-! ### Holomorphic disks -/

/-- The extension of a disk in the first power, read at the entry, is continuous on the closed
disk. -/
theorem continuousOn_entry :
    ContinuousOn (fun z => diskExtension u z 0) (closedBall 0 1) :=
  (continuous_apply 0).comp_continuousOn (MultiplicityUnique.continuousOn_diskExtension u)

/-- A holomorphic disk is complex differentiable in every chart of the sphere. -/
theorem differentiableAt_entry (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) sphereJ u) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {c : OnePoint ℂ}
    (hc : diskExtension u z 0 ∈ (chartAt ℂ c).source) :
    DifferentiableAt ℂ (fun w => chartAt ℂ c (diskExtension u w 0)) z := by
  have h := StandardDisk.differentiableAt_chartAt_comp hh hz (c := fun _ : Fin 1 => c)
    (fun k _ => by rw [Subsingleton.elim k 0]; exact hc)
  exact differentiableAt_pi.1 h 0

/-- The coordinate of a holomorphic disk in the chart at one of its values is analytic there. -/
theorem analyticAt_entry (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) sphereJ u) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ (fun w => chartAt ℂ (diskExtension u z 0) (diskExtension u w 0) -
      chartAt ℂ (diskExtension u z 0) (diskExtension u z 0)) z := by
  have hs : {w | w ∈ ball (0 : ℂ) 1 ∧
      diskExtension u w 0 ∈ (chartAt ℂ (diskExtension u z 0)).source} ∈ 𝓝 z :=
    Filter.inter_mem (isOpen_ball.mem_nhds hz)
      ((continuousOn_entry.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz)
        ball_subset_closedBall)).eventually
          ((chartAt ℂ _).open_source.mem_nhds (mem_chart_source ℂ _)))
  refine (DifferentiableOn.analyticAt (fun w hw => ?_) hs).sub analyticAt_const
  exact (differentiableAt_entry hh hw.1 hw.2).differentiableWithinAt

/-- A holomorphic disk from `x` is nowhere locally constant at a value other than `x`. -/
theorem not_eventually_eq
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) sphereJ u) {c : OnePoint ℂ} (hc : c ≠ x 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ¬ ∀ᶠ w in 𝓝 z, diskExtension u w 0 = c := by
  intro hev
  set U : Set ℂ := {w | ∀ᶠ w' in 𝓝 w, diskExtension u w' 0 = c}
  have hsub : ball (0 : ℂ) 1 ⊆ U := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
      isOpen_setOfPred_eventually_nhds ⟨z, hz, hev⟩ ?_
    rintro w ⟨hw, hwb⟩
    have hcw : ContinuousAt (fun w => diskExtension u w 0) w :=
      continuousOn_entry.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hwb)
        ball_subset_closedBall)
    have hfreq : ∃ᶠ w' in 𝓝 w, ∀ᶠ w'' in 𝓝 w', diskExtension u w'' 0 = c :=
      mem_closure_iff_frequently.1 hw
    have hwc : diskExtension u w 0 = c :=
      isClosed_singleton.mem_of_frequently_of_tendsto (hfreq.mono fun w' h => h.self_of_nhds)
        hcw
    change ∀ᶠ w' in 𝓝 w, diskExtension u w' 0 = c
    have ha := analyticAt_entry hh hwb
    rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
    · filter_upwards [h, hcw.eventually ((chartAt ℂ _).open_source.mem_nhds
        (mem_chart_source ℂ (diskExtension u w 0)))] with w' h' hs
      rw [← hwc]
      exact (chartAt ℂ _).injOn hs (mem_chart_source ℂ _) (sub_eq_zero.1 h')
    · exfalso
      rcases eq_or_ne z w with rfl | hzw
      · obtain ⟨w', h1, h2⟩ := ((h.and (hev.filter_mono nhdsWithin_le_nhds))).exists
        exact h1 (by rw [h2, hwc, sub_self])
      · have h' : ∀ᶠ w' in 𝓝 w, w' ≠ w → ¬ ∀ᶠ w'' in 𝓝 w', diskExtension u w'' 0 = c := by
          filter_upwards [eventually_nhdsWithin_iff.1 h] with w' hw' hne hc'
          exact hw' hne (by rw [hc'.self_of_nhds, hwc, sub_self])
        obtain ⟨w', h1, h2⟩ := (hfreq.and_eventually h').exists
        rcases eq_or_ne w' w with rfl | hne
        · obtain ⟨w'', h3, h4⟩ := (h.and (h1.filter_mono nhdsWithin_le_nhds)).exists
          exact h3 (by rw [h4, hwc, sub_self])
        · exact h2 hne h1
  have hI : (-I : ℂ) ∈ closure (ball (0 : ℂ) 1) := by simp [closure_ball]
  have := EqOn.of_subset_closure (f := fun w => diskExtension u w 0) (g := fun _ => c)
    (fun w hw => (hsub hw).self_of_nhds) continuousOn_entry continuousOn_const
    ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge (show (-I : ℂ) ∈ _ by simp)
  refine hc (this.symm.trans ?_)
  have hmem : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  simp only [diskExtension, dif_pos hmem]
  exact congrFun (hu.1 ⟨-I, hmem⟩ rfl) 0

/-- Near a point of the open disk sent to a value other than `x`, a holomorphic disk from `x`
covers a neighbourhood of the value. -/
theorem image_ball_mem_nhds
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) sphereJ u) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hc : diskExtension u z 0 ≠ x 0) :
    (fun w => diskExtension u w 0) '' ball 0 1 ∈ 𝓝 (diskExtension u z 0) := by
  set e := chartAt ℂ (diskExtension u z 0) with he
  have hsrc : ∀ᶠ w in 𝓝 z, w ∈ ball (0 : ℂ) 1 ∧ diskExtension u w 0 ∈ e.source :=
    (Filter.Eventually.and (isOpen_ball.mem_nhds hz)
      ((continuousOn_entry.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz)
        ball_subset_closedBall)).eventually (e.open_source.mem_nhds (mem_chart_source ℂ _))))
  have ha : AnalyticAt ℂ (fun w => e (diskExtension u w 0)) z := by
    have := (analyticAt_entry hh hz).add (analyticAt_const (v := e (diskExtension u z 0)))
    simpa [Pi.add_def, he] using this
  rcases ha.eventually_constant_or_nhds_le_map_nhds with h | h
  · refine absurd ?_ (not_eventually_eq hu hh hc hz)
    filter_upwards [h, hsrc] with w hw hs
    exact e.injOn hs.2 (mem_chart_source ℂ _) hw
  · have hmem : e '' ((fun w => diskExtension u w 0) '' ball 0 1 ∩ e.source) ∈
        𝓝 (e (diskExtension u z 0)) := by
      refine h (Filter.mem_map.2 (mem_of_superset hsrc fun w hw => ?_))
      exact ⟨_, ⟨⟨w, hw.1, rfl⟩, hw.2⟩, rfl⟩
    have := (e.continuousAt (mem_chart_source ℂ _)) hmem
    filter_upwards [this, e.open_source.mem_nhds (mem_chart_source ℂ _)] with v hv hv'
    obtain ⟨v', hv₁, hv₂⟩ := hv
    rw [← e.injOn hv₁.2 hv' hv₂]
    exact hv₁.1

/-- Along a holomorphic disk the turns at a point off the circles are not negative, and they are
positive when the disk meets the point. -/
theorem turns_nonneg
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) sphereJ u) (hr : p.im ≠ 0) {n : ℤ}
    (h : Turns p u n) :
    0 ≤ n ∧ ((∃ z ∈ closedBall (0 : ℂ) 1, diskExtension u z 0 = (p : OnePoint ℂ)) → 0 < n) := by
  obtain ⟨L, hL⟩ := exists_isLift u
  set G : ℂ → ℂ := fun z => pointValue p (L z) with hG
  have hGc : ContinuousOn G (closedBall 0 1) := (continuous_pointValue p).comp_continuousOn hL.1
  have hGn : HasWinding G n := h.hasWinding hL
  have hG0 : ∀ z ∈ closedBall (0 : ℂ) 1, G z = 0 ↔ diskExtension u z 0 = (p : OnePoint ℂ) :=
    fun z hz => by rw [hG, pointValue_eq_zero_iff (hL.2 z hz).1, (hL.2 z hz).2]
  have hpx : (p : OnePoint ℂ) ≠ x 0 := by
    intro hpx
    have hmem : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have h1 := FirstPower.mem_torus_model_iff.1 (hu.2.2.1 ⟨-I, hmem⟩ (by simp) (by simp))
    rw [hu.1 ⟨-I, hmem⟩ rfl, ← hpx] at h1
    exact hr (coe_mem_realCircle.1 h1)
  have hfac : ∀ a ∈ closedBall (0 : ℂ) 1, G a = 0 → ‖a‖ < 1 ∧ ∃ (k : ℕ) (c : ℂ → ℂ),
      0 < k ∧ ContinuousAt c a ∧ c a ≠ 0 ∧ ∀ᶠ z in 𝓝 a, G z = (z - a) ^ k * c z := by
    intro a ha ha0
    have ha1 : ‖a‖ < 1 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.1 ha) fun hn' => hGn.ne_zero hn' ha0
    have hab : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha1
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 a :=
      mem_of_superset (isOpen_ball.mem_nhds hab) ball_subset_closedBall
    have hua := (hG0 a ha).1 ha0
    have ha' := analyticAt_entry hh hab
    rw [hua, chartAt_coe, chartZero_coe] at ha'
    have hsrc : ∀ᶠ z in 𝓝 a, diskExtension u z 0 ∈ chartZero.source :=
      (continuousOn_entry.continuousAt hnhds).eventually (chartZero.open_source.mem_nhds
        (by dsimp only; rw [hua, chartZero_source]; exact mem_range_self p))
    have hne : ¬ ∀ᶠ z in 𝓝 a, chartZero (diskExtension u z 0) - p = 0 := fun h0 =>
      not_eventually_eq hu hh hpx hab <| by
        filter_upwards [h0, hsrc] with z hz hzs
        obtain ⟨v, hv⟩ := (chartZero_source ▸ hzs :)
        rw [← hv, chartZero_coe, sub_eq_zero] at hz
        rw [← hv, hz]
    obtain ⟨k, g, hg, hg0, heq⟩ := ha'.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
    have hk : 0 < k := by
      refine Nat.pos_of_ne_zero fun hk => hg0 ?_
      have := heq.self_of_nhds
      rw [hua, chartZero_coe, sub_self, hk, pow_zero, one_smul] at this
      exact this.symm
    have hL2 : ContinuousAt (fun z => (L z).2) a :=
      (continuous_snd.comp_continuousOn hL.1).continuousAt hnhds
    have h2 : (L a).2 ≠ 0 := fun h0 => OnePoint.infty_ne_coe p
      ((toSphere_of_snd_eq_zero h0).symm.trans ((hL.2 a ha).2.trans hua))
    refine ⟨ha1, k, fun z => g z * (L z).2, hk, hg.continuousAt.mul hL2, mul_ne_zero hg0 h2, ?_⟩
    filter_upwards [hnhds, heq, hL2.eventually_ne h2] with z hz hzeq hz2
    rw [← (hL.2 z hz).2, toSphere_of_snd_ne_zero hz2, chartZero_coe, smul_eq_mul] at hzeq
    simp only [hG, pointValue]
    rw [← mul_assoc, ← hzeq, sub_mul, div_mul_cancel₀ _ hz2]
  have hfin : {z | z ∈ closedBall (0 : ℂ) 1 ∧ G z = 0}.Finite := by
    set K := {z | z ∈ closedBall (0 : ℂ) 1 ∧ G z = 0}
    have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hGc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) fun z hz => hz.1
    refine hK.finite (isDiscrete_iff_discreteTopology.2 ?_)
    rw [discreteTopology_subtype_iff]
    intro a ha
    obtain ⟨-, k, c, -, hc, hc0, heq⟩ := hfac a ha.1 ha.2
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (heq.and (hc.eventually_ne hc0)),
      self_mem_nhdsWithin] with z ⟨hz, hcz⟩ hza hzK
    rw [hzK.2] at hz
    exact (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hza)) hcz) hz.symm
  have hcard := card_le_of_hasWinding hGc (Z := hfin.toFinset)
    (fun z hz => by simp [Set.Finite.mem_toFinset, mem_closedBall_zero_iff.1 hz])
    (fun a ha => hfac a (hfin.mem_toFinset.1 ha).1 (hfin.mem_toFinset.1 ha).2) hGn
  refine ⟨le_trans (by positivity) hcard, fun ⟨z, hz, hzp⟩ => lt_of_lt_of_le ?_ hcard⟩
  exact_mod_cast Finset.card_pos.2 ⟨z, hfin.mem_toFinset.2 ⟨hz, (hG0 z hz).2 hzp⟩⟩

/-- A holomorphic disk misses every point off the circles at which its turn is zero. -/
theorem ne_of_turns_zero
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) sphereJ u) (hr : p.im ≠ 0)
    (h : Turns p u 0) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension u z 0 ≠ (p : OnePoint ℂ) := fun hzp =>
  absurd ((turns_nonneg hu hh hr h).2 ⟨z, hz, hzp⟩) (lt_irrefl 0)

end SphereMaslov

end HeegaardFloer
