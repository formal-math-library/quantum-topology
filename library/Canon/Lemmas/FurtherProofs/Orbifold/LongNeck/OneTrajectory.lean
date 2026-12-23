/-
Solutions on a four-orbifold which lose one trajectory and no other energy.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.CalmLimits
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OntoEnds
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SplitLimits

/-!
# Solutions which lose one trajectory

Solutions on a four-orbifold with cylindrical ends converge to a solution, and on one end they lose
a trajectory.  If they lose no other energy, then the orbifold and the cylinder are the halves of
longer and longer necks on which nothing is lost.

## Main result

* `FurtherProofs.Orbifold.Family.IsCylindricalAfter.eventually_surjective_of_isTrajectoryLimit`:
  the linearised problem is onto if it is onto at the limit and at the trajectory.
-/

open Set Filter Function MeasureTheory
open FurtherProofs.InstantonKnot (translate)
open FurtherProofs.PropertyP (FormSpace lateTime lateTime_lt_iff)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {k : κ} {r τ : ℝ} {A : M → FormSpace}
  {D : ℝ × (N k).Slice → FormSpace}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [Finite κ] in
/-- The halves of a connection for the neck at the end `k`: the connection itself and a connection
on the cylinder which agrees with it on the end. -/
private theorem hasHalves_endNeck (hA : F.IsConnection A)
    (hD : (N k).bundle.cylinder.IsConnection D)
    (hDA : ∀ p, 1 ≤ ε k * p.1 → D p = A ((W.endAt k).map p)) (hr : 0 < r)
    (hτ : ε k * (2 * r + 3) = τ) :
    (W.endNeck k hr).HasHalves F (N k).bundle.cylinder A A (D ∘ translate (N k).Slice τ) where
  isConnection_left := hA
  isConnection_right := hD.comp_translate τ
  eventuallyEq_left _ _ := .rfl
  eventuallyEq_right p hp := by
    subst hτ
    have h1 : 1 < ε k * (p.1 + ε k * (2 * r + 3)) := by
      have h2 := (lateTime_lt_iff (c := 2 * r) (by linarith)).1 (hp.trans_lt (sub_one_lt _))
      rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
      linarith
    have h2 : Continuous fun q : ℝ × (N k).Slice => ε k * (q.1 + ε k * (2 * r + 3)) := by fun_prop
    filter_upwards [h2.continuousAt.eventually (lt_mem_nhds h1)] with q hq
    exact hDA (q.1 + ε k * (2 * r + 3), q.2) hq.le

omit [T2Space M] [Finite κ] [FiniteDimensional ℝ Λ] in
/-- Solutions which lose a trajectory on the end `k` and no other energy converge on the cylinder
with no loss. -/
private theorem isCalmLimit_cylinder (hP : P.IsCylindricalAfter W 0) {ι : Type*} {l : Filter ι}
    {r τ S : ι → ℝ} (hr : Tendsto r l atTop) (hτ : ∀ i, ε k * (2 * r i + 3) = τ i)
    {z : ι → Λ × (M → FormSpace)}
    (hz : ∀ i, (P.problem fun _ _ => ()).IsSolution (z i)) {D : ι → ℝ × (N k).Slice → FormSpace}
    (hD : ∀ i, (N k).bundle.cylinder.IsConnection (D i))
    (hDz : ∀ i p, 1 ≤ ε k * p.1 → D i p = (z i).2 ((W.endAt k).map p)) (hS : Tendsto S l atTop)
    {s s' : (N k).CriticalClass} {B : ℝ × (N k).Slice → FormSpace}
    (hB : (N k).IsTrajectoryLimit l (fun i => D i ∘ translate (N k).Slice (τ i)) S s s' B 0)
    (hE : ∀ e > 0, ∃ R, ∀ᶠ i in l, ∫⁻ y in {y | R < W.time y ∧ ∀ p : ℝ × (N k).Slice,
      0 < ε k * p.1 → (W.endAt k).map p = y → R < |p.1 - τ i|},
        F.endDensity W.time (z i).2 y ∂T.volume ≤ ENNReal.ofReal e) {σ σ' c : ℝ}
    {V : (N k).bundle.cylinder.Ends (Sum.elim (fun _ : Fin 1 => N k) fun _ : Fin 1 => N k)
      (Sum.elim (fun _ => σ) fun _ => σ')} (hV : ((N k).family Unit).IsAdapted V)
    (hVc : ∀ p, max 0 (V.time p) = max 0 (|p.1 + -c| - 1))
    {v : ∀ j, (Sum.elim (fun _ : Fin 1 => N k) (fun _ : Fin 1 => N k) j).CriticalClass}
    (hv : B ∈ V.withLimits v) :
    V.IsCalmLimit l r (fun i => D i ∘ translate (N k).Slice (τ i)) B v
      fun p => lateTime (2 + -ε k * p.1) := by
  have hH {i} (hi : 0 < r i) :=
    hasHalves_endNeck (W := W) (hz i).isField.1 (hD i) (hDz i) hi (hτ i)
  refine QuaternionBundle.Ends.isCalmLimit_of_isClose (P := (N k).family Unit)
    (z := fun i => ((), D i ∘ translate (N k).Slice (τ i))) (z' := ((), B)) (C := fun _ _ => ()) hV
    (fun i => (hD i).comp_translate _) (fun a => ?_) hB.isSolutionOn.isConnection
    ((SliceDatum.equation_family_eq_zero_iff_isSolutionOn hB.isSolutionOn.isConnection).2
      hB.isSolutionOn) hv (fun e he => ?_) fun t δ hδ => ?_
  · -- the equation
    filter_upwards [hr.eventually_gt_atTop (|a| + 1)] with i hi p hp
    have hr : 0 < r i := by linarith [abs_nonneg a]
    exact (hH hr).swap.equation_eq_zero
      (hP.isHalfProblem_cylinder k (.id ℝ Λ) hr (π' := 0) (ϖ := 0)) (hz i).isField.1
        (l := (z i).1) (hz i).equation_eq_zero (by linarith [abs_nonneg a])
          (hp.trans (by linarith [le_abs_self a]))
  · -- the energy
    obtain ⟨R, hR⟩ := hE e he
    refine ⟨|R| + |c|, fun a => ?_⟩
    filter_upwards [hR, hr.eventually_gt_atTop (|a| + |R| + 1)] with i hR hi
    have hr : 0 < r i := by linarith [abs_nonneg a, abs_nonneg R]
    have h1 (t : ℝ) : |ε k * t| = |t| := by
      rw [abs_mul, show |ε k| = 1 from (W.toEnd k).toEnd.abs_sign, one_mul]
    let f := F.endDensity W.time (z i).2
    let H : Set M := {y | |R| < W.time y ∧ |R| < |W.time y - ε k * τ i|}
    have hW : Measurable W.time := W.isEndSystem.contMDiff.continuous.measurable
    have hHm : MeasurableSet H := (measurableSet_lt measurable_const hW).inter
      (measurableSet_lt measurable_const (hW.sub_const _).abs)
    have hf : Measurable f := QuaternionBundle.measurable_endDensity (hz i).isField.1 hW
    have hj : (N k).bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle
        (W.endNeck k hr).right := W.isEndSystem.isIdentification_neck_right k hr
      (fun c => (N k).bundle.toMetricBundle.isIdentification_translate c)
        (W.endAt k).isIdentification
    have h2 {p : ℝ × (N k).Slice} (hp : |R| + |c| < V.time p)
        (hp' : lateTime (2 + -ε k * p.1) < r i + a) : p ∈ (W.endNeck k hr).right.source ∧
          (W.endNeck k hr).right p ∈ H ∧
            (N k).bundle.cylinder.endDensity V.time (D i ∘ translate (N k).Slice (τ i)) p =
              f ((W.endNeck k hr).right p) := by
      have h3 : 0 < r i + a := by linarith [neg_abs_le a, abs_nonneg R]
      have h4 : |R| < ε k * (p.1 + ε k * (2 * r i + 3)) := by
        rw [lateTime_lt_iff h3] at hp'
        rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
        linarith [le_abs_self a]
      have h5 : W.time ((W.endNeck k hr).right p) = ε k * (p.1 + ε k * (2 * r i + 3)) :=
        W.time_map k (p := (p.1 + ε k * (2 * r i + 3), p.2)) ((abs_nonneg R).trans_lt h4)
      have h6 : |R| < |p.1| := by
        have h7 := (lt_max_iff.1 (hp.trans_le ((le_max_right 0 _).trans_eq (hVc p)))).resolve_left
          (by positivity : (0 : ℝ) ≤ |R| + |c|).not_gt
        linarith [(abs_add_le p.1 (-c)).trans_eq (congrArg _ (abs_neg c))]
      have h7 : lateTime (2 + -ε k * p.1) ≤ 2 * r i - 1 := by
        linarith [le_abs_self a, abs_nonneg R]
      have h8 : p ∈ (W.endNeck k hr).right.source := by
        rw [(W.endNeck k hr).isNeckHalf_right.source_eq]
        exact h7.trans_lt (sub_one_lt _)
      refine ⟨h8, ⟨h4.trans_eq h5.symm, ?_⟩, ?_⟩
      · rw [h5, ← mul_sub, h1, ← hτ, add_sub_cancel_right]
        exact h6
      · simp only [f, QuaternionBundle.endDensity]
        rw [if_pos ((by positivity : (0 : ℝ) ≤ |R| + |c|).trans_lt hp), if_pos (by
          rw [h5]
          exact (abs_nonneg R).trans_lt h4)]
        simp only [QuaternionBundle.curvature_congr ((hH hr).eventuallyEq_right p h7),
          QuaternionBundle.curvature_comp hj h8 ((hz i).isField.1.1.isDiffAt _)]
    calc _ ≤ ∫⁻ p in {p | |R| + |c| < V.time p ∧ lateTime (2 + -ε k * p.1) < r i + a},
          H.indicator f ((W.endNeck k hr).right p) ∂(N k).frame.cylinder.volume := by
          refine setLIntegral_mono' ((measurableSet_lt measurable_const
            V.isEndSystem.contMDiff.continuous.measurable).inter (measurableSet_lt
              (PropertyP.contDiff_lateTime.continuous.measurable.comp (by fun_prop))
                measurable_const)) fun p hp => ?_
          obtain ⟨-, h3, h4⟩ := h2 hp.1 hp.2
          rw [h4, indicator_of_mem h3]
      _ ≤ ∫⁻ p in (W.endNeck k hr).right.source,
          H.indicator f ((W.endNeck k hr).right p) ∂(N k).frame.cylinder.volume :=
        lintegral_mono_set fun p hp => (h2 hp.1 hp.2).1
      _ = ∫⁻ y in (W.endNeck k hr).right.target, H.indicator f y ∂T.volume :=
        hj.toIsIdentification.lintegral_comp (hf.indicator hHm).aemeasurable
      _ ≤ ∫⁻ y in H, f y ∂T.volume :=
        (setLIntegral_le_lintegral _ _).trans_eq (lintegral_indicator hHm _)
      _ ≤ _ := hR.trans' (lintegral_mono_set fun y hy => ⟨(le_abs_self R).trans_lt hy.1,
        fun p hp h => (le_abs_self R).trans_lt (hy.2.trans_eq (by
          rw [← h, W.time_map k hp, ← mul_sub, h1]))⟩)
  · -- the limit
    filter_upwards [hB.exists_isClose rfl hδ, hS.eventually_ge_atTop (max 0 t + |c| + 1)]
      with i ⟨A', _, hA', g, hg, hc⟩ hi
    refine ⟨A', fun p hp => hA' p ?_, g, hg, hc⟩
    have h1 := (le_max_right 0 (|p.1 + -c| - 1)).trans_eq (hVc p).symm
    have h2 := max_le_max_left 0 hp.le
    have h3 := abs_add_le (p.1 + -c) c
    rw [neg_add_cancel_right] at h3
    linarith

/-- **Solutions which lose one trajectory and no other energy**: the linearised problem is onto if
it is onto at the limit and at the trajectory. -/
theorem Family.IsCylindricalAfter.eventually_surjective_of_isTrajectoryLimit
    (hP : P.IsCylindricalAfter W 0) (hN : ∀ k, (N k).IsMorse)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {ι : Type}
    {l : Ultrafilter ι} {z : ι → Λ × (M → FormSpace)} {z' : Λ × (M → FormSpace)}
    (hz : ∀ i, (P.problem fun _ _ => ()).IsSolution (z i)) {t : ι → ℝ} (ht : Tendsto t l atTop)
    {u : ∀ k, (N k).CriticalClass}
    (h : W.IsLimitBefore (P.problem fun _ _ => ()) l z t z' u 0)
    (h' : Surjective ((P.problem fun _ _ => ()).linearization z')) {k : κ} {τ : ι → ℝ}
    (hτ : Tendsto (fun i => ε k * τ i) l atTop) {D : ι → ℝ × (N k).Slice → FormSpace}
    (hD : ∀ i, (N k).bundle.cylinder.IsConnection (D i))
    (hDz : ∀ i p, 1 ≤ ε k * p.1 → D i p = (z i).2 ((W.endAt k).map p)) {S : ι → ℝ}
    (hS : Tendsto S l atTop) {s s' : (N k).CriticalClass} {B : ℝ × (N k).Slice → FormSpace}
    (hB : (N k).IsTrajectoryLimit l (fun i => D i ∘ translate (N k).Slice (τ i)) S s s' B 0)
    (hu : u k = if 0 < ε k then s else s')
    (h'' : Surjective ((((N k).family Unit).problem fun _ _ => ()).linearization ((), B)))
    (hE : ∀ e > 0, ∃ R, ∀ᶠ i in l, ∫⁻ y in {y | R < W.time y ∧ ∀ p : ℝ × (N k).Slice,
      0 < ε k * p.1 → (W.endAt k).map p = y → R < |p.1 - τ i|},
        F.endDensity W.time (z i).2 y ∂T.volume ≤ ENNReal.ofReal e) :
    ∀ᶠ i in l, Surjective ((P.problem fun _ _ => ()).linearization (z i)) := by
  let r (i : ι) : ℝ := (ε k * τ i + -3) / 2
  have hr : Tendsto r l atTop := (tendsto_atTop_add_const_right _ (-3) hτ).atTop_div_const two_pos
  have hτr (i : ι) : ε k * (2 * r i + 3) = τ i := by
    rw [mul_div_cancel₀ _ two_ne_zero, neg_add_cancel_right, ← mul_assoc, W.sign_mul_self, one_mul]
  obtain ⟨X, l₁, hl₁, hX⟩ := LongNeck.exists_ultrafilter (hr.eventually_gt_atTop 0)
  have hψ : Tendsto (Subtype.val : X → ι) l₁ l := hl₁.le
  rw [← hl₁, eventually_map]
  have hH (i : X) := hasHalves_endNeck (W := W) (hz i).isField.1 (hD i) (hDz i) (hX i) (hτr i)
  have hBs : (((N k).family Unit).problem fun _ _ => ()).IsSolution ((), B) :=
    ⟨⟨hB.isSolutionOn.isConnection, hB.exists_norm_le⟩,
      (SliceDatum.equation_family_eq_zero_iff_isSolutionOn hB.isSolutionOn.isConnection).2
        hB.isSolutionOn, rfl⟩
  have hB' : B ∈ QuaternionBundle.Ends.withLimits (N k).cylinder
      (Sum.rec (fun _ => s) fun _ => s') := by
    refine (congrArg (QuaternionBundle.Ends.withLimits _) (funext fun j => ?_)).subset
      hB.mem_between
    rcases j with j | j <;> rfl
  -- the limit on the orbifold
  have hb {σ : ℝ} (hσ : ε k = σ) : (W.split k hσ).IsCalmLimit l r (fun i => (z i).2) z'.2
      (Sum.rec (fun _ => u k) fun j => u j)
      (lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k}) := by
    refine QuaternionBundle.Ends.isCalmLimit_of_isClose (P := P) (C := fun _ _ => ())
      (hP.isCylindrical.split hσ).isAdapted (fun i => (hz i).isField.1)
      (fun c => .of_forall fun i y _ => congrFun (hz i).equation_eq_zero y) h.isField.1
      h.equation_eq_zero ((W.withLimits_split_self hσ u).symm.subset h.mem_withLimits)
      (fun e he => ?_) fun τ' δ hδ => ?_
    · obtain ⟨R, hR⟩ := hE e he
      refine ⟨|R|, fun a => ?_⟩
      filter_upwards [hR, hr.eventually_gt_atTop (|a| + |R|)] with i hR hi
      refine hR.trans' (lintegral_mono_set fun y hy => ⟨(le_abs_self R).trans_lt hy.1, ?_⟩)
      rintro p hp rfl
      have h1 := (W.isEndSystem.lateTimeOn_map (mem_singleton k)
        (((W.endAt k).mem_source_map p).2 hp)).symm.trans_lt hy.2
      rw [lateTime_lt_iff (by linarith [neg_abs_le a, abs_nonneg R])] at h1
      have h2 : ε k * p.1 - 1 < r i + a + 2 := h1
      have h3 : |ε k * (p.1 - τ i)| = |p.1 - τ i| := by
        rw [abs_mul, show |ε k| = 1 from (W.toEnd k).toEnd.abs_sign, one_mul]
      have h4 : ε k * τ i = 2 * r i + 3 := by ring
      rw [← h3, mul_sub, h4]
      linarith [neg_le_abs (ε k * p.1 - (2 * r i + 3)), le_abs_self a, le_abs_self R]
    · filter_upwards [h.exists_isClose rfl hδ, ht.eventually_ge_atTop τ'] with i ⟨A, _, hA, g⟩ hi
      exact ⟨A, fun x hx => hA x (hx.le.trans hi), g⟩
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk
  · refine hP.eventually_surjective_of_outgoing hN hM hX (hr.comp hψ) (fun i => hz i)
      (h.tendsto_fst.comp hψ) ⟨h.isField, h.equation_eq_zero, rfl⟩ h' hH hBs h'' hk
      ((hb hk).comp hψ) ((isCalmLimit_cylinder hP hr hτr hz hD hDz hS hB hE
        ((N k).isCylindrical_laterCylinder 4).isAdapted (fun p => (N k).max_time_cylinder _)
        (v := Sum.rec (fun _ => s) fun _ => s')
        ((((N k).isShift_laterCylinder 4).withLimits_eq _).symm.subset hB')).comp hψ) ?_
    exact hu.trans (if_pos (hk ▸ one_pos))
  · refine hP.eventually_surjective_of_incoming hN hM hX (hr.comp hψ) (fun i => hz i)
      (h.tendsto_fst.comp hψ) ⟨h.isField, h.equation_eq_zero, rfl⟩ h' hH hBs h'' hk
      ((hb hk).comp hψ) ((isCalmLimit_cylinder hP hr hτr hz hD hDz hS hB hE
        ((N k).isCylindrical_laterCylinder (-4)).swap.isAdapted (fun p => (N k).max_time_cylinder _)
        (v := Sum.rec (fun _ => s') fun _ => s) ?_).comp hψ) ?_
    · rw [QuaternionBundle.Ends.withLimits_swap, ((N k).isShift_laterCylinder (-4)).withLimits_eq]
      exact hB'
    · exact hu.trans (if_neg (by rw [hk]; norm_num))

end FurtherProofs.Orbifold
