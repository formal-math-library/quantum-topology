/-
Completing a punctured ball to a ball of the model cone.
-/
import Canon.Lemmas.FurtherTheory.ConeManifoldChart
import Canon.Lemmas.Hyperbolic.AxisFilling.PolarPaths
import Canon.Lemmas.Hyperbolic.Branched.AxisChart

/-!
# The completion of a punctured cone

A map from a punctured ball of the cone of infinite angle that is constant on the orbits of a
rotation and otherwise keeps distances is an isometric map on a ball of the model cone without its
axis.  In a complete space it extends to the axis.

## Main results

* `Hyperbolic.exists_isometric_extension`: isometric maps extend to the closure.
* `Hyperbolic.ConeModel.hasConeChart_of_fold`: the cone chart of the completed punctured ball.
-/

open Set Metric Topology Real Filter

noncomputable section

namespace Hyperbolic

/-- An isometric map on a set extends to the closure of the set. -/
theorem exists_isometric_extension {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {f : X → Y} {D : Set X} (h : ∀ a ∈ D, ∀ b ∈ D, dist (f a) (f b) = dist a b) :
    ∃ g : X → Y, EqOn g f D ∧ ∀ a ∈ closure D, ∀ b ∈ closure D, dist (g a) (g b) = dist a b := by
  have key : ∀ a, ∃ y, (a ∈ D → y = f a) ∧ (a ∈ closure D → ∃ u : ℕ → X, (∀ n, u n ∈ D) ∧
      Tendsto u atTop (𝓝 a) ∧ Tendsto (fun n => f (u n)) atTop (𝓝 y)) := fun a => by
    by_cases ha : a ∈ D
    · exact ⟨f a, fun _ => rfl, fun _ => ⟨fun _ => a, fun _ => ha, tendsto_const_nhds,
        tendsto_const_nhds⟩⟩
    by_cases ha' : a ∈ closure D
    · obtain ⟨u, hu, hua⟩ := mem_closure_iff_seq_limit.1 ha'
      have h1 : CauchySeq fun n => f (u n) := Metric.cauchySeq_iff.2 fun ε hε => by
        obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.1 hua.cauchySeq ε hε
        exact ⟨n, fun i hi j hj => (h _ (hu i) _ (hu j)).trans_lt (hn i hi j hj)⟩
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h1
      exact ⟨y, fun h => (ha h).elim, fun _ => ⟨u, hu, hua, hy⟩⟩
    · exact ⟨f a, fun _ => rfl, fun h => (ha' h).elim⟩
  choose g hg1 hg2 using key
  refine ⟨g, fun a ha => hg1 a ha, fun a ha b hb => ?_⟩
  obtain ⟨u, hu, hua, hu'⟩ := hg2 a ha
  obtain ⟨v, hv, hvb, hv'⟩ := hg2 b hb
  exact tendsto_nhds_unique ((hu'.dist hv').congr fun n => h _ (hu n) _ (hv n)) (hua.dist hvb)

namespace ConeModel

open InfiniteCone ConeSpace

variable {α : ℝ}

/-- Polar coordinates of a point of the model cone. -/
def unroll (α : ℝ) (c : ℂ × ℝ) : InfiniteCone :=
  ofPolar ‖c.1‖ (α / (2 * π) * Complex.arg c.1) c.2 (norm_nonneg _)

/-- The point of the model cone with the polar coordinates of a point. -/
def roll (α : ℝ) (v : InfiniteCone) : ℂ × ℝ :=
  conePolar α v.rad v.ang v.height

/-- The polar coordinates of a point give back the point. -/
theorem roll_unroll (hα : 0 < α) (c : ℂ × ℝ) : roll α (unroll α c) = c := by
  refine Prod.ext ?_ rfl
  simp only [roll, unroll, ofPolar, conePolar]
  split_ifs with h
  · rw [norm_eq_zero.1 h, norm_zero, Complex.ofReal_zero, zero_mul]
  · rw [show 2 * π * (α / (2 * π) * Complex.arg c.1) / α = Complex.arg c.1 by
      field_simp [pi_pos.ne', hα.ne'], Complex.norm_mul_exp_arg_mul_I]

/-- Rotations through multiples of the cone angle do not change the point of the model cone. -/
theorem roll_shift (hα : 0 < α) (k : ℤ) (v : InfiniteCone) :
    roll α (shift (k * α) v) = roll α v := by
  rcases v.rad_nonneg.eq_or_lt with h | h
  · rw [eq_axisPt h.symm, shift_axisPt]
  · have h1 : Function.Periodic (fun θ => conePolar α v.rad θ v.height) α := fun θ =>
      conePolar_add hα.ne' _ _ _
    rw [roll, rad_shift, height_shift, ang_shift h.ne']
    exact h1.int_mul k v.ang

/-- The distance from the origin of the model cone. -/
theorem rawDist_roll_zero (v : InfiniteCone) : rawDist α (roll α v) (0, 0) = dist v (axisPt 0) := by
  refine eq_of_cosh_dist_eq (rawDist_nonneg _ _ _) dist_nonneg ?_
  rw [cosh_rawDist, coshDist_axis_right, cosh_dist_axisPt, roll, norm_conePolar_fst _ v.rad_nonneg,
    conePolar_snd]

/-- **The completed punctured ball has a cone chart.** -/
theorem hasConeChart_of_fold {Y : Type*} [MetricSpace Y] [CompleteSpace Y] {Sing : Set Y} {y : Y}
    (hα : 0 < α) {ρ : ℝ} (hρ : 0 < ρ) {fold : InfiniteCone → Y}
    (h1 : ∀ v ∈ punctured ρ, fold v ∉ Sing)
    (h2 : ∀ v ∈ punctured ρ, ∀ k : ℤ, fold (shift (k * α) v) = fold v)
    (h3 : ∀ v ∈ punctured ρ, ∀ w ∈ punctured ρ, |v.ang - w.ang| ≤ α / 2 →
      dist (fold v) (fold w) = dist v w)
    (h4 : ∀ x ∉ Sing, ∃ r > 0, ∀ v ∈ punctured ρ, r ≤ v.rad + dist (fold v) x)
    (h5 : ∀ᶠ x in 𝓝 y, x ∈ closure Singᶜ ∧ (x ∉ Sing → ∃ v ∈ punctured (ρ / 2), fold v = x))
    (hy : y ∈ Sing) : HasConeChart Y Sing α y := by
  have : Fact (0 < α) := ⟨hα⟩
  have hsh : ∀ v ∈ punctured ρ, ∀ a : ℝ, shift a v ∈ punctured ρ := fun v hv a =>
    ⟨by rw [mem_ball, dist_shift_axisPt]; exact hv.1, by rw [mem_ofPred, rad_shift]; exact hv.2⟩
  have hdist : ∀ v ∈ punctured ρ, ∀ w ∈ punctured ρ,
      dist (fold v) (fold w) = rawDist α (roll α v) (roll α w) := fun v hv w hw => by
    obtain ⟨k, hk⟩ := exists_int_abs_sub_le hα v.ang w.ang
    rw [← ang_shift hv.2.ne'] at hk
    rw [← h2 v hv k, h3 _ (hsh v hv _) w hw hk, ← roll_shift hα k,
      ← rawDist_conePolar_eq_dist hα (Or.inr (Or.inr hk)) 0, zero_add, zero_add]
    rfl
  let o : ConeSpace α := ofCoords α (0, 0)
  let f : ConeSpace α → Y := fun c => fold (unroll α c.coords)
  let D : Set (ConeSpace α) := {c | c ∉ axis α ∧ dist c o < ρ}
  have hD : ∀ c ∈ D, unroll α c.coords ∈ punctured ρ := fun c hc => by
    refine ⟨?_, norm_pos_iff.2 hc.1⟩
    rw [mem_ball, ← rawDist_roll_zero (α := α), roll_unroll hα]
    exact hc.2
  have hroll : ∀ v ∈ punctured ρ, ofCoords α (roll α v) ∈ D ∧ f (ofCoords α (roll α v)) = fold v :=
    fun v hv => by
      have h6 : ofCoords α (roll α v) ∈ D :=
        ⟨fun h => hv.2.ne' ((conePolar_fst_eq_zero_iff _ _ _ _).1 h),
          (rawDist_roll_zero v).trans_lt hv.1⟩
      refine ⟨h6, dist_eq_zero.1 ?_⟩
      rw [hdist _ (hD _ h6) _ hv, roll_unroll hα]
      exact rawDist_self _ _
  obtain ⟨g, hg1, hg2⟩ := exists_isometric_extension (f := f) (D := D) fun a ha b hb => by
    rw [hdist _ (hD a ha) _ (hD b hb), roll_unroll hα, roll_unroll hα]
    rfl
  have hnear : ∀ c ∈ axis α, dist c o < ρ → ∀ ε > 0, ∃ b ∈ D, dist c b < ε ∧
      (unroll α b.coords).rad < ε := fun c hc hcρ ε hε => by
    obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hε (sub_pos.2 hcρ))
    have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, norm_of_nonneg ht0.le]
    have h6 : dist (ofCoords α ((t : ℂ), c.coords.2)) c = t := by
      have h7 : c.coords = (0, c.coords.2) := Prod.ext hc rfl
      rw [ConeSpace.dist_eq, h7, coords_ofCoords, rawDist_axis_foot, hn]
    refine ⟨ofCoords α ((t : ℂ), c.coords.2), ⟨fun h => ht0.ne' (Complex.ofReal_eq_zero.1 h), ?_⟩,
      ?_, hn.trans_lt (ht.trans_le (min_le_left _ _))⟩
    · linarith [dist_triangle (ofCoords α ((t : ℂ), c.coords.2)) c o,
        ht.trans_le (min_le_right _ _)]
    · rw [dist_comm, h6]
      exact ht.trans_le (min_le_left _ _)
  have hcl : ∀ c, dist c o < ρ → c ∈ closure D := fun c hc => by
    by_cases h : c ∈ axis α
    · refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨b, hb, h6, -⟩ := hnear c h hc ε hε
      exact ⟨b, hb, h6⟩
    · exact subset_closure ⟨h, hc⟩
  have hS : ∀ c, dist c o < ρ → (g c ∈ Sing ↔ c ∈ axis α) := fun c hc => by
    refine ⟨fun h => by_contra fun h' => ?_, fun h => by_contra fun h' => ?_⟩
    · rw [hg1 ⟨h', hc⟩] at h
      exact h1 _ (hD c ⟨h', hc⟩) h
    · obtain ⟨r, hr, h6⟩ := h4 _ h'
      obtain ⟨b, hb, h7, h8⟩ := hnear c h hc (r / 2) (half_pos hr)
      have h9 := h6 _ (hD b hb)
      have h10 : dist (fold (unroll α b.coords)) (g c) = dist b c := by
        rw [← hg2 b (subset_closure hb) c (hcl c hc), hg1 hb]
      rw [h10, dist_comm] at h9
      linarith
  obtain ⟨r, hr, h5⟩ := Metric.eventually_nhds_iff_ball.1 h5
  have hsurj : ∀ x ∈ ball y r, ∃ c, dist c o < ρ ∧ g c = x := fun x hx => by
    obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 (h5 x hx).1
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hux.eventually (isOpen_ball.mem_nhds hx))
    have h6 : ∀ n, ∃ v ∈ punctured (ρ / 2), fold v = u (n + N) := fun n =>
      (h5 _ (hN _ (Nat.le_add_left _ _))).2 (hu _)
    choose v hv hvu using h6
    have hvρ : ∀ n, v n ∈ punctured ρ := fun n =>
      ⟨ball_subset_ball (half_le_self hρ.le) (hv n).1, (hv n).2⟩
    have h7 : ∀ n, roll α (v n) ∈ closedBall (0 : ℂ × ℝ) ρ := fun n => by
      obtain ⟨h8, h9⟩ := abs_lt_of_mem_punctured (hvρ n)
      rw [mem_closedBall_zero_iff, Prod.norm_def, roll, norm_conePolar_fst _ (v n).rad_nonneg]
      exact max_le h8.le h9.le
    obtain ⟨c, -, φ, hφ, hc⟩ := (isCompact_closedBall (0 : ℂ × ℝ) ρ).tendsto_subseq h7
    have h8 : Tendsto (fun n => dist (ofCoords α (roll α (v (φ n)))) (ofCoords α c)) atTop (𝓝 0) :=
      (FurtherTheory.tendsto_rawDist α c).comp hc
    have h9 : Tendsto (fun n => ofCoords α (roll α (v (φ n)))) atTop (𝓝 (ofCoords α c)) :=
      tendsto_iff_dist_tendsto_zero.2 h8
    have h10 : dist (ofCoords α c) o < ρ := by
      refine (le_of_tendsto (h9.dist tendsto_const_nhds)
        (Eventually.of_forall fun n => ?_)).trans_lt (half_lt_self hρ)
      exact ((rawDist_roll_zero (v (φ n))).trans_lt (hv (φ n)).1).le
    refine ⟨ofCoords α c, h10, tendsto_nhds_unique (f := fun n => u (φ n + N)) (l := atTop) ?_
      (hux.comp (tendsto_add_atTop_nat N |>.comp hφ.tendsto_atTop))⟩
    refine tendsto_iff_dist_tendsto_zero.2 (h8.congr fun n => ?_)
    obtain ⟨h11, h12⟩ := hroll _ (hvρ (φ n))
    rw [← hg2 _ (subset_closure h11) _ (hcl _ h10), hg1 h11, h12, hvu]
  obtain ⟨c, hc, rfl⟩ := hsurj y (mem_ball_self hr)
  have hr' : 0 < min r (ρ - dist c o) := lt_min hr (sub_pos.2 hc)
  have hball : ∀ b ∈ ball c (min r (ρ - dist c o)), dist b o < ρ := fun b hb => by
    linarith [dist_triangle b c o, (mem_ball.1 hb).trans_le (min_le_right _ _)]
  refine HasConeChart.of_image_ball g c hr' (fun a ha b hb => hg2 a (hcl a (hball a ha)) b
    (hcl b (hball b hb))) ?_ (fun b hb => hS b (hball b hb)) (ConeSpace.exists_cone_chart c)
  refine Subset.antisymm (image_subset_iff.2 fun a ha => ?_) fun x hx => ?_
  · rw [mem_preimage, mem_ball, hg2 a (hcl a (hball a ha)) c (hcl c hc)]
    exact ha
  · obtain ⟨b, hb, rfl⟩ := hsurj x (ball_subset_ball (min_le_left _ _) hx)
    refine ⟨b, ?_, rfl⟩
    rwa [mem_ball, hg2 b (hcl b hb) c (hcl c hc)] at hx

end ConeModel

end Hyperbolic
