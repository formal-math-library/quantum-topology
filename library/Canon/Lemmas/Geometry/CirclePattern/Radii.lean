/-
Existence and uniqueness of the radii of a circle pattern.
-/
import Mathlib.Topology.UnitInterval
import Canon.Lemmas.Geometry.CirclePattern.Compactness

/-!
# Radii of circle patterns with prescribed angle sums

For a finite set `T` of triangles, exterior angles `θ` in `[0, π/2]`, radii `b` prescribed on a
set `B` of vertices and target angle sums `Θ` off `B`, there is exactly one system of positive
radii with these angle sums as soon as every non-empty set of free vertices has total target
strictly between `minAngle` and `maxAngle`. This is the analytic half of the theorem of Koebe,
Andreev and Thurston on circle patterns, in the form of Colin de Verdière.

The proof: a supersolution gives a solution below it and a subsolution one above it, by
compactness; hence the solvable targets are open on a segment, and they are closed by the
trichotomy of `exists_subseq_radii`.

## Main results

* `CirclePattern.existsUnique_radius`: existence and uniqueness.
-/

noncomputable section

open Real Set Filter
open scoped Topology

namespace CirclePattern

variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (V × V × V)} {θ : V → V → ℝ}
  {B : Finset V} {b Θ : V → ℝ}

/-- Every non-empty set of free vertices has total target strictly between the two bounds. -/
def IsFeasible (T : Finset (V × V × V)) (θ : V → V → ℝ) (B : Finset V) (Θ : V → ℝ) : Prop :=
  ∀ M : Finset V, M.Nonempty → Disjoint M B →
    minAngle T θ M < ∑ v ∈ M, Θ v ∧ ∑ v ∈ M, Θ v < maxAngle T θ M

/-- Under feasible targets every non-empty set of free vertices is crossed by a triangle. -/
theorem IsFeasible.exists_isCrossing (hΘ : IsFeasible T θ B Θ) {M : Finset V} (hM : M.Nonempty)
    (hB : Disjoint M B) : ∃ t ∈ T, IsCrossing M t := by
  by_contra h
  push Not at h
  have key : ∀ t ∈ T, shrinkLimit M θ t + shrinkLimit Mᶜ θ t = π := fun t ht => by
    have hall : (t.1 ∈ M ∨ t.2.1 ∈ M ∨ t.2.2 ∈ M) → t.1 ∈ M ∧ t.2.1 ∈ M ∧ t.2.2 ∈ M :=
      fun hh => by_contra fun hn => h t ht ⟨hh, hn⟩
    simp only [shrinkLimit, Finset.mem_compl]
    by_cases h1 : t.1 ∈ M ∨ t.2.1 ∈ M ∨ t.2.2 ∈ M
    · obtain ⟨u1, u2, u3⟩ := hall h1
      simp [u1, u2, u3]
    · push Not at h1
      simp [h1.1, h1.2.1, h1.2.2]
  obtain ⟨hlo, hhi⟩ := hΘ M hM hB
  refine lt_irrefl (minAngle T θ M) ((hlo.trans hhi).trans_le (le_of_eq ?_))
  rw [minAngle, eq_sub_iff_add_eq, maxAngle, maxAngle, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul, mul_comm]

omit [DecidableEq V] [Fintype V] in
/-- A non-negative function on radii has a minimising sequence. -/
theorem exists_seq_tendsto_csInf_image {S : Set (V → ℝ)} {f : (V → ℝ) → ℝ} (hS : S.Nonempty)
    (hf : ∀ r ∈ S, 0 ≤ f r) :
    ∃ rs : ℕ → V → ℝ, (∀ n, rs n ∈ S) ∧
      Tendsto (fun n => f (rs n)) atTop (𝓝 (sInf (f '' S))) := by
  have hbdd : BddBelow (f '' S) := ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact hf r hr⟩
  obtain ⟨u, -, hlim, hmem⟩ := exists_seq_tendsto_sInf (hS.image f) hbdd
  choose rs hrs heq using hmem
  exact ⟨rs, hrs, by simpa only [heq] using hlim⟩

omit [Fintype V] in
/-- Changing one radius changes the angle total at another vertex monotonically. -/
theorem angleTotal_update_le (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) {r : V → ℝ} (hr : ∀ v, 0 < r v)
    {v : V} {s : ℝ} (hs : 0 < s) (hsr : s ≤ r v) {u : V} (hu : u ≠ v) :
    angleTotal T θ (Function.update r v s) {u} ≤ angleTotal T θ r {u} := by
  refine angleTotal_le hθ (fun w => ?_) (fun w hw => ?_) fun w _ => ?_
  · by_cases hw : w = v
    · rw [hw, Function.update_self]; exact hs
    · rw [Function.update_of_ne hw]; exact hr w
  · rw [Finset.mem_singleton.1 hw, Function.update_of_ne hu]
  · by_cases hw : w = v
    · rw [hw, Function.update_self]; exact hsr
    · rw [Function.update_of_ne hw]

/-- A supersolution of feasible targets lies above a solution. -/
theorem exists_solution_le (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hΘ : IsFeasible T θ B Θ)
    {r₀ : V → ℝ} (h₀ : ∀ v, 0 < r₀ v) (h₀b : ∀ v ∈ B, r₀ v = b v)
    (hsup : ∀ v ∉ B, angleTotal T θ r₀ {v} ≤ Θ v) :
    ∃ r : V → ℝ, (∀ v, 0 < r v) ∧ (∀ v ∈ B, r v = b v) ∧
      ∀ v ∉ B, angleTotal T θ r {v} = Θ v := by
  let S := {r : V → ℝ | (∀ v, 0 < r v) ∧ (∀ v ∈ B, r v = b v) ∧ (∀ v, r v ≤ r₀ v) ∧
    ∀ v ∉ B, angleTotal T θ r {v} ≤ Θ v}
  obtain ⟨rs, hrs, hlim⟩ := exists_seq_tendsto_csInf_image (S := S) (f := fun r => ∑ v, r v)
    ⟨r₀, h₀, h₀b, fun v => le_rfl, hsup⟩ fun r hr => Finset.sum_nonneg fun v _ => (hr.1 v).le
  obtain ⟨φ, hφ, ⟨r, hr, hrb, hconv⟩ | ⟨M, hM, hMB, -, hMt⟩ | ⟨M, hM, hMB, hMt, -⟩⟩ :=
    exists_subseq_radii (T := T) hθ (fun _ => hθ) (fun _ _ => tendsto_const_nhds)
      (fun n => (hrs n).1) fun n => (hrs n).2.1
  · have hrS : r ∈ S := ⟨hr, hrb,
      fun v => le_of_tendsto' (hconv v) fun n => (hrs _).2.2.1 v,
      fun v hv => le_of_tendsto' (continuousAt_angleTotal hθ (fun _ _ => tendsto_const_nhds) hr hconv)
        fun n => (hrs _).2.2.2 v hv⟩
    have hsum : ∑ v, r v = sInf ((fun r : V → ℝ => ∑ v, r v) '' S) :=
      tendsto_nhds_unique (tendsto_finsetSum _ fun v _ => hconv v) (hlim.comp hφ.tendsto_atTop)
    refine ⟨r, hr, hrb, fun v hv => (hrS.2.2.2 v hv).antisymm (not_lt.1 fun hlt => ?_)⟩
    let s : ℕ → ℝ := fun n => r v * (1 - (1 / 2) ^ (n + 1))
    have hs : ∀ n, 0 < s n ∧ s n < r v := fun n => by
      have h1 : ((1 : ℝ) / 2) ^ (n + 1) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have h2 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
      exact ⟨mul_pos (hr v) (by linarith), mul_lt_of_lt_one_right (hr v) (by linarith)⟩
    have hsv : Tendsto s atTop (𝓝 (r v)) := by
      have := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_sub 1).const_mul (r v)
      simpa [s] using this
    have hup : ∀ w, Tendsto (fun n => Function.update r v (s n) w) atTop (𝓝 (r w)) := fun w => by
      by_cases hw : w = v
      · subst hw; simpa using hsv
      · simp [hw]
    obtain ⟨n, hn⟩ :=
      ((continuousAt_angleTotal hθ (fun _ _ => tendsto_const_nhds) hr hup).eventually (eventually_le_nhds hlt)).exists
    have hmem : Function.update r v (s n) ∈ S := by
      refine ⟨fun w => ?_, fun w hw => ?_, fun w => ?_, fun w hw => ?_⟩
      · by_cases hwv : w = v
        · subst hwv; simpa using (hs n).1
        · simpa [hwv] using hr w
      · rw [Function.update_of_ne (by rintro rfl; exact hv hw)]
        exact hrb w hw
      · by_cases hwv : w = v
        · subst hwv; simpa using (hs n).2.le.trans (hrS.2.2.1 w)
        · simpa [hwv] using hrS.2.2.1 w
      · by_cases hwv : w = v
        · subst hwv; exact hn
        · exact (angleTotal_update_le hθ hr (hs n).1 (hs n).2.le hwv).trans (hrS.2.2.2 w hw)
    have hle : sInf ((fun r : V → ℝ => ∑ v, r v) '' S) ≤ ∑ w, Function.update r v (s n) w :=
      csInf_le ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact Finset.sum_nonneg fun w _ => (hq.1 w).le⟩
        ⟨_, hmem, rfl⟩
    rw [← hsum, Finset.sum_update_of_mem (Finset.mem_univ v),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ v), Finset.sdiff_singleton_eq_erase] at hle
    linarith [(hs n).2]
  · exfalso
    refine not_lt_of_ge (le_of_tendsto' hMt fun n => ?_) (hΘ M hM hMB).2
    rw [← sum_angleTotal_singleton]
    exact Finset.sum_le_sum fun v hv => (hrs _).2.2.2 v (Finset.disjoint_left.1 hMB hv)
  · exfalso
    obtain ⟨v, hv⟩ := hM
    obtain ⟨n, hn⟩ := ((hMt.1 v hv).eventually_gt_atTop (r₀ v)).exists
    exact hn.not_ge ((hrs _).2.2.1 v)

/-- A subsolution of feasible targets lies below a solution. -/
theorem exists_solution_ge (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hΘ : IsFeasible T θ B Θ)
    {r₀ : V → ℝ} (h₀ : ∀ v, 0 < r₀ v) (h₀b : ∀ v ∈ B, r₀ v = b v)
    (hsub : ∀ v ∉ B, Θ v ≤ angleTotal T θ r₀ {v}) :
    ∃ r : V → ℝ, (∀ v, 0 < r v) ∧ (∀ v ∈ B, r v = b v) ∧
      ∀ v ∉ B, angleTotal T θ r {v} = Θ v := by
  let S := {r : V → ℝ | (∀ v, 0 < r v) ∧ (∀ v ∈ B, r v = b v) ∧ (∀ v, r₀ v ≤ r v) ∧
    ∀ v ∉ B, Θ v ≤ angleTotal T θ r {v}}
  obtain ⟨rs, hrs, hlim⟩ := exists_seq_tendsto_csInf_image (S := S)
    (f := fun r => ∑ v, (r v)⁻¹) ⟨r₀, h₀, h₀b, fun v => le_rfl, hsub⟩
    fun r hr => Finset.sum_nonneg fun v _ => (inv_pos.2 (hr.1 v)).le
  obtain ⟨φ, hφ, ⟨r, hr, hrb, hconv⟩ | ⟨M, hM, hMB, hMt, -⟩ | ⟨M, hM, hMB, -, hMt⟩⟩ :=
    exists_subseq_radii (T := T) hθ (fun _ => hθ) (fun _ _ => tendsto_const_nhds)
      (fun n => (hrs n).1) fun n => (hrs n).2.1
  · have hrS : r ∈ S := ⟨hr, hrb,
      fun v => ge_of_tendsto' (hconv v) fun n => (hrs _).2.2.1 v,
      fun v hv => ge_of_tendsto' (continuousAt_angleTotal hθ (fun _ _ => tendsto_const_nhds) hr hconv)
        fun n => (hrs _).2.2.2 v hv⟩
    have hsum : ∑ v, (r v)⁻¹ = sInf ((fun r : V → ℝ => ∑ v, (r v)⁻¹) '' S) :=
      tendsto_nhds_unique (tendsto_finsetSum _ fun v _ => (hconv v).inv₀ (hr v).ne')
        (hlim.comp hφ.tendsto_atTop)
    refine ⟨r, hr, hrb, fun v hv => Eq.symm ((hrS.2.2.2 v hv).antisymm (not_lt.1 fun hlt => ?_))⟩
    let s : ℕ → ℝ := fun n => r v * (1 + (1 / 2) ^ n)
    have hs : ∀ n, r v < s n := fun n =>
      lt_mul_of_one_lt_right (hr v) (lt_add_of_pos_right 1 (pow_pos (by norm_num) n))
    have hsv : Tendsto s atTop (𝓝 (r v)) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_add 1).const_mul (r v)
      simpa [s] using this
    have hup : ∀ w, Tendsto (fun n => Function.update r v (s n) w) atTop (𝓝 (r w)) := fun w => by
      by_cases hw : w = v
      · subst hw; simpa using hsv
      · simp [hw]
    obtain ⟨n, hn⟩ :=
      ((continuousAt_angleTotal hθ (fun _ _ => tendsto_const_nhds) hr hup).eventually (eventually_ge_nhds hlt)).exists
    have hpos : ∀ w, 0 < Function.update r v (s n) w := fun w => by
      by_cases hwv : w = v
      · subst hwv; simpa using (hr w).trans (hs n)
      · simpa [hwv] using hr w
    have hmem : Function.update r v (s n) ∈ S := by
      refine ⟨hpos, fun w hw => ?_, fun w => ?_, fun w hw => ?_⟩
      · rw [Function.update_of_ne (by rintro rfl; exact hv hw)]
        exact hrb w hw
      · by_cases hwv : w = v
        · subst hwv; simpa using (hrS.2.2.1 w).trans (hs n).le
        · simpa [hwv] using hrS.2.2.1 w
      · by_cases hwv : w = v
        · subst hwv; exact hn
        · have := angleTotal_update_le (T := T) hθ hpos (hr v) (s := r v) (v := v)
            (by simpa using (hs n).le) hwv
          rw [Function.update_idem, Function.update_eq_self] at this
          exact (hrS.2.2.2 w hw).trans this
    have hle : sInf ((fun r : V → ℝ => ∑ v, (r v)⁻¹) '' S) ≤
        ∑ w, (Function.update r v (s n) w)⁻¹ :=
      csInf_le ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact Finset.sum_nonneg fun w _ =>
        (inv_pos.2 (hq.1 w)).le⟩ ⟨_, hmem, rfl⟩
    rw [← hsum] at hle
    refine hle.not_gt (Finset.sum_lt_sum (fun w _ => ?_) ⟨v, Finset.mem_univ v, ?_⟩)
    · by_cases hwv : w = v
      · subst hwv; simpa using inv_anti₀ (hr w) (hs n).le
      · simp [hwv]
    · simpa using inv_strictAnti₀ (hr v) (hs n)
  · exfalso
    obtain ⟨v, hv⟩ := hM
    exact (h₀ v).not_ge (ge_of_tendsto' ((hMt v).1 hv) fun n => (hrs _).2.2.1 v)
  · exfalso
    refine not_lt_of_ge (ge_of_tendsto' hMt fun n => ?_) (hΘ M hM hMB).1
    rw [← sum_angleTotal_singleton]
    exact Finset.sum_le_sum fun v hv => (hrs _).2.2.2 v (Finset.disjoint_left.1 hMB hv)

/-- Feasible targets are attained. -/
theorem exists_radius (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hb : ∀ v ∈ B, 0 < b v)
    (hΘ : IsFeasible T θ B Θ) :
    ∃ r : V → ℝ, (∀ v, 0 < r v) ∧ (∀ v ∈ B, r v = b v) ∧
      ∀ v ∉ B, angleTotal T θ r {v} = Θ v := by
  let r₀ : V → ℝ := fun v => if v ∈ B then b v else 1
  have h₀ : ∀ v, 0 < r₀ v := fun v => by
    simp only [r₀]; split_ifs with h
    · exact hb v h
    · exact one_pos
  have h₀b : ∀ v ∈ B, r₀ v = b v := fun v hv => by simp [r₀, hv]
  let Θs : unitInterval → V → ℝ := fun t v =>
    (1 - (t : ℝ)) * angleTotal T θ r₀ {v} + t * Θ v
  have hΘ₀ : IsFeasible T θ B fun v => angleTotal T θ r₀ {v} := fun M hM hMB => by
    rw [sum_angleTotal_singleton]
    exact ⟨minAngle_lt_angleTotal hθ h₀ (hΘ.exists_isCrossing hM hMB),
      angleTotal_lt_maxAngle hθ h₀ (hΘ.exists_isCrossing hM hMB)⟩
  have hfeas : ∀ t, IsFeasible T θ B (Θs t) := fun t M hM hMB => by
    have hsum : ∑ v ∈ M, Θs t v =
        (1 - (t : ℝ)) * ∑ v ∈ M, angleTotal T θ r₀ {v} + t * ∑ v ∈ M, Θ v := by
      simp only [Θs, Finset.sum_add_distrib, ← Finset.mul_sum]
    obtain ⟨l0, u0⟩ := hΘ₀ M hM hMB
    obtain ⟨l1, u1⟩ := hΘ M hM hMB
    rw [hsum]
    exact convex_Ioo _ _ ⟨l0, u0⟩ ⟨l1, u1⟩ (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  let J := {t : unitInterval | ∃ r : V → ℝ, (∀ v, 0 < r v) ∧ (∀ v ∈ B, r v = b v) ∧
    ∀ v ∉ B, angleTotal T θ r {v} = Θs t v}
  have hcont : ∀ v, Continuous fun t => Θs t v := fun v => by fun_prop
  have hclosed : IsClosed J := by
    refine isSeqClosed_iff_isClosed.1 fun ts t hts htt => ?_
    choose rs hr hrb hA using hts
    obtain ⟨φ, hφ, ⟨r, hr', hrb', hconv⟩ | ⟨M, hM, hMB, -, hMt⟩ | ⟨M, hM, hMB, -, hMt⟩⟩ :=
      exists_subseq_radii (T := T) hθ (fun _ => hθ) (fun _ _ => tendsto_const_nhds) hr hrb
    · refine ⟨r, hr', hrb', fun v hv => tendsto_nhds_unique
        (continuousAt_angleTotal hθ (fun _ _ => tendsto_const_nhds) hr' hconv) ?_⟩
      exact ((((hcont v).tendsto t).comp htt).comp hφ.tendsto_atTop).congr fun n =>
        (hA _ v hv).symm
    all_goals
      exfalso
      have hMs : Tendsto (fun n => angleTotal T θ (rs (φ n)) M) atTop
          (𝓝 (∑ v ∈ M, Θs t v)) := by
        refine Tendsto.congr (fun n => sum_angleTotal_singleton (rs (φ n))) ?_
        refine tendsto_finsetSum _ fun v hv => ?_
        exact ((((hcont v).tendsto t).comp htt).comp hφ.tendsto_atTop).congr fun n =>
          (hA _ v (Finset.disjoint_left.1 hMB hv)).symm
      have := tendsto_nhds_unique hMs hMt
      first
        | exact (hfeas t M hM hMB).2.ne this
        | exact (hfeas t M hM hMB).1.ne' this
  have hopen : IsOpen J := by
    rw [isOpen_iff_eventually]
    rintro t ⟨r, hr, hrb, hA⟩
    have hev : ∀ᶠ s in 𝓝 t, IsFeasible T θ B fun v => max (Θs t v) (Θs s v) := by
      refine eventually_all.2 fun M => ?_
      by_cases hM : M.Nonempty ∧ Disjoint M B
      · have hc : Continuous fun s => ∑ v ∈ M, max (Θs t v) (Θs s v) :=
          continuous_finsetSum _ fun v _ => continuous_const.max (hcont v)
        have hval : ∑ v ∈ M, max (Θs t v) (Θs t v) = ∑ v ∈ M, Θs t v := by simp only [max_self]
        have h := hfeas t M hM.1 hM.2
        rw [← hval] at h
        filter_upwards [(hc.tendsto t).eventually (eventually_gt_nhds h.1),
          (hc.tendsto t).eventually (eventually_lt_nhds h.2)] with s h1 h2 _ _
        exact ⟨h1, h2⟩
      · exact Eventually.of_forall fun s hn hd => absurd ⟨hn, hd⟩ hM
    filter_upwards [hev] with s hs
    obtain ⟨r', hr', hrb', hA'⟩ := exists_solution_le hθ hs hr hrb fun v hv =>
      (hA v hv).le.trans (le_max_left _ _)
    exact exists_solution_ge hθ (hfeas s) hr' hrb' fun v hv =>
      (le_max_right _ _).trans (hA' v hv).ge
  have hne : J.Nonempty := ⟨0, r₀, h₀, h₀b, fun v _ => by simp [Θs]⟩
  have h1 : (1 : unitInterval) ∈ J := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne ▸ mem_univ _
  obtain ⟨r, hr, hrb, hA⟩ := h1
  exact ⟨r, hr, hrb, fun v hv => by simpa [Θs] using hA v hv⟩

/-- Two systems of radii with the same feasible angle sums and boundary values: the first is
nowhere larger. -/
theorem radius_le (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hΘ : IsFeasible T θ B Θ)
    {r r' : V → ℝ} (hr : ∀ v, 0 < r v) (hr' : ∀ v, 0 < r' v) (heq : ∀ v ∈ B, r' v = r v)
    (hA : ∀ v ∉ B, angleTotal T θ r' {v} = angleTotal T θ r {v}) (v : V) : r' v ≤ r v := by
  by_contra h
  push Not at h
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun w => r' w / r w)
    ⟨v, Finset.mem_univ v⟩
  set q := r' m / r m with hq
  have hq1 : 1 < q := lt_of_lt_of_le ((one_lt_div (hr v)).2 h) (hm v (Finset.mem_univ v))
  let M := Finset.univ.filter fun w => r' w / r w = q
  have hMne : M.Nonempty := ⟨m, by simp [M, hq]⟩
  have hMB : Disjoint M B := Finset.disjoint_left.2 fun w hw hwB => by
    have := (Finset.mem_filter.1 hw).2
    rw [heq w hwB, div_self (hr w).ne'] at this
    linarith
  have hlt := angleTotal_lt (T := T) (M := M) (r := r') (r' := fun w => q * r w) hθ hr'
    (fun w hw => (div_eq_iff (hr w).ne').1 (Finset.mem_filter.1 hw).2)
    (fun w hw => (div_lt_iff₀ (hr w)).1 ((hm w (Finset.mem_univ w)).lt_of_ne
      fun hh => hw (by simpa [M] using hh)))
    (hΘ.exists_isCrossing hMne hMB)
  rw [angleTotal_smul (one_pos.trans hq1), ← sum_angleTotal_singleton,
    ← sum_angleTotal_singleton] at hlt
  exact hlt.ne (Finset.sum_congr rfl fun w hw => hA w (Finset.disjoint_left.1 hMB hw))

/-- **Radii of circle patterns.** Feasible angle sums and positive boundary radii determine
exactly one system of positive radii. -/
theorem existsUnique_radius (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2))
    (hsymm : ∀ u v, θ u v = θ v u) (hb : ∀ v ∈ B, 0 < b v) (hΘ : IsFeasible T θ B Θ) :
    ∃! r : V → ℝ, (∀ v, 0 < r v) ∧ (∀ v ∈ B, r v = b v) ∧
      ∀ v ∉ B, CirclePacking.angleSum 0 T θ r v = Θ v := by
  obtain ⟨r, hr, hrb, hA⟩ := exists_radius hθ hb hΘ
  refine ⟨r, ⟨hr, hrb, fun v hv => (angleSum_eq_angleTotal hθ hsymm hr v).trans (hA v hv)⟩, ?_⟩
  rintro r' ⟨hr', hrb', hA'⟩
  have hA'' : ∀ v ∉ B, angleTotal T θ r' {v} = Θ v := fun v hv =>
    (angleSum_eq_angleTotal hθ hsymm hr' v).symm.trans (hA' v hv)
  exact funext fun v => le_antisymm
    (radius_le hθ hΘ hr hr' (fun w hw => (hrb' w hw).trans (hrb w hw).symm)
      (fun w hw => (hA'' w hw).trans (hA w hw).symm) v)
    (radius_le hθ hΘ hr' hr (fun w hw => (hrb w hw).trans (hrb' w hw).symm)
      (fun w hw => (hA w hw).trans (hA'' w hw).symm) v)

end CirclePattern
