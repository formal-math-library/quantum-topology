/-
The number of trajectories with a moving condition.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.GenericConditions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.OntoPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.ClockSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.RegularFamily

/-!
# Moving conditions

Trajectories of a regular datum which satisfy as many conditions as their index are counted in a
region.  Let the conditions move such that no trajectory which satisfies them comes to the border of
the region.  Then the numbers for the first and for the last conditions are the same, if no
trajectory of smaller index enters the region.  The values of the conditions are further parameters,
and almost all of them are regular.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_isTrajectoryOfIndex`: the solutions on
  the cylinder.
* `FurtherProofs.MonopoleKnot.CountedDatum.clockEntries_eq_of_ne_zero`: **the number of
  trajectories**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Module MonopoleFloer Relation

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

namespace SliceDatum

variable {D : SliceDatum} (hD : D.IsRegular)
include hD

/-- Trajectories are bounded fields. -/
theorem IsTrajectoryOfIndex.isField {s t : D.CriticalClass} {k : ℤ}
    {w : ℝ → MonopoleFloer.Field D.Slice} (h : D.IsTrajectoryOfIndex s t k w) :
    D.spinc.theory.IsField (D.pathEquiv (0, w)) :=
  let ⟨_, _, hx, hy, hw, _⟩ := h
  isField_flowLine hw (hD.isNondegenerate hx.isMonopole) (hD.isNondegenerate hy.isMonopole)

/-- **Solutions on the cylinder with conditions** are trajectories.  The dimension of a solution
gives the index of the trajectory. -/
theorem IsRegular.exists_isTrajectoryOfIndex {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {C : Λ → (ℝ × D.Slice → PairSpace) → Φ}
    (hC : D.spinc.theory.IsCondition C)
    {x : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D) k).CriticalClass} {d : ℤ}
    {u : Λ × (ℝ × D.Slice → PairSpace)} (hu : u ∈ ((D.family Λ).problem C).solutions
      (D.cylinder.ofDimension ((D.family Λ).problem C) x d)) :
    ∃ w, D.IsTrajectoryOfIndex (x (.inl ())) (x (.inr ())) (d + finrank ℝ Φ - finrank ℝ Λ) w ∧
      IsGaugeEquivalent D.metric.cylinder u.2 (D.pathEquiv (0, w)) := by
  have h0 : u.2 ∈ D.cylinder.between (fun _ => x (.inl ())) fun _ => x (.inr ()) :=
    (congrArg (fun a => u.2 ∈ withLimits D.cylinder.toEnd a)
      (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).mp hu.2.1
  obtain ⟨a, b, w, ha, hb, hw, huw⟩ := hD.exists_isFlowLine hu.1.isField hu.1.equation_eq_zero h0
  have ha' := hD.isNondegenerate ha.isMonopole
  have hb' := hD.isNondegenerate hb.isMonopole
  have h1 := dimension_eq (((D.family Λ).isGaugeInvariant_problem hC).hasDimension hu.1.isField
    (isField_flowLine hw ha' hb') huw hu.2.2)
      (hasDimension_family (l := u.1) hC ha' hb' (isAsymptotic_flowLine hw ha' hb'))
  exact ⟨w, ⟨a, b, ha, hb, hw, by linarith⟩, huw⟩

/-- **Almost all values of a condition** are regular on the trajectories from `s` to `t`, as far as
the dimension is at most one. -/
private theorem IsRegular.exists_dense_surjective {h : Unit × ℝ → (ℝ × D.Slice → PairSpace) → Φ}
    (hh : D.spinc.theory.IsCondition h) (s t : D.CriticalClass) : ∃ G : Set Φ, Dense G ∧ ∀ y ∈ G,
      let P := (D.family (Unit × ℝ)).problem fun l v => h l v - y
      ∀ z ∈ P.solutions (D.cylinder.ofDimension P (limits s t) 1),
        Function.Surjective (P.linearization z) := by
  have hC : D.spinc.theory.IsCondition fun (p : (Unit × ℝ) × Φ) v => h p.1 v - p.2 :=
    (hh.precomp contDiff_fst).comp (f := fun y => y.2 - y.1.2) (by fun_prop)
  have h1 := hD.hasRegularEnds_family (Λ := Unit) (C := fun _ _ => ())
    (D.spinc.theory.isCondition_of_contDiff contDiff_const)
  obtain ⟨G, -, hG, h2⟩ := SpincBundle.Family.exists_isGδ_constant (by simp) (P := D.family Unit)
    (W := D.cylinder) (C := fun p v => h p.1 v - p.2) (h1.comp contDiff_const hC)
  refine ⟨G, hG, fun y hy z hz => ?_⟩
  obtain ⟨L, hL, hF, hi⟩ := hz.2.2
  rw [hL.linearization_eq]
  obtain ⟨L₀, hL₀, hF₀, hi₀⟩ := (hD.hasRegularEnds_family (hC.precomp
    (f := fun p : Unit × ℝ => (p, y)) (by fun_prop))).toHasRegularSlices.hasDimension
      h1.toHasRegularSlices hz.1 hz.2.1 (d := finrank ℝ Φ) ⟨L, hL, hF, by
        simp [hi, finrank_zero_of_subsingleton (M := Unit)]⟩ ()
  refine h2 y hy z hz.1 ⟨_, hz.2.1⟩ L₀ hL₀ (hD.isRegularTo_family _ _ ((), z.2)
    ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hz.2.1⟩ L₀ hL₀ hF₀ hi₀.le)
      (fun a => ⟨(0, -a), ?_⟩) L hL hF hi.le
  have h3 (r : ℝ) : h ((z.1, y) + r • (0, -a)).1 z.2 - ((z.1, y) + r • (0, -a)).2 =
      r • a + (h z.1 z.2 - y) := by
    simp
    abel
  simp only [h3]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).add_const (h z.1 z.2 - y)

end SliceDatum

namespace CountedDatum

variable {N : CountedDatum} {s t : N.CriticalClass} {b : (ℝ × N.Slice → PairSpace) → ℝ}
  (hb : N.spinc.theory.IsCondition fun _ : Unit => b)
  (hN : ∀ {a c k l w}, ReflTransGen N.IsLower (s, finrank ℝ Φ) (a, k + l) →
    ReflTransGen N.IsLower (c, l) (t, 0) → N.IsTrajectoryOfIndex a c k w →
      b (N.pathEquiv (0, w)) ≤ 0 → finrank ℝ Φ ≤ k)
include hb hN

/-- **Limits of trajectories** which satisfy conditions in the region `b ≤ 0`. -/
private theorem exists_limit {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {C : Λ → (ℝ × N.Slice → PairSpace) → Φ}
    (hC : N.spinc.theory.IsCondition C) {K : Set Λ} (hK : IsCompact K)
    {u : ℕ → Λ × (ℝ × N.Slice → PairSpace)}
    (hu : ∀ n, u n ∈ ((N.family Λ).problem C).solutions (N.cylinder.ofDimension
      ((N.family Λ).problem C) (SliceDatum.limits s t) (finrank ℝ Λ)) ∧ (u n).1 ∈ K)
    (hub : ∀ n, b (u n).2 ≤ 0) :
    ∃ u' ∈ ((N.family Λ).problem C).solutions (N.cylinder.ofDimension
      ((N.family Λ).problem C) (SliceDatum.limits s t) (finrank ℝ Λ)), ∃ φ : ℕ → ℕ, StrictMono φ ∧
        N.spinc.TendsToPair (u ∘ φ) u' ∧ u'.1 ∈ K ∧
          Tendsto (fun n => b (u (φ n)).2) atTop (𝓝 (b u'.2)) := by
  obtain ⟨B, hB⟩ := N.isRegular.exists_isFlowBound
  have hb' : N.spinc.theory.IsCondition fun _ : Λ => b :=
    hb.precomp (f := fun _ => ()) contDiff_const
  obtain ⟨φ, hφ, u', x, d, h1, h2, -, h3, h4, ⟨f, hf, h5⟩, h6⟩ :=
    (N.isRegular.hasRegularEnds_family hC).exists_limit_of_reaches hK (B := fun _ => B)
      (Sum.rec (fun _ => hB) fun _ => hB) hu
  obtain ⟨w, hw, huw⟩ := N.isRegular.exists_isTrajectoryOfIndex hC h2
  have h7 : b u'.2 ≤ 0 := le_of_tendsto' (h6 hb') fun n => hub _
  have h8 := (h5 (.inl ()) (d + finrank ℝ Φ - finrank ℝ Λ + f (.inr ()))).1 rfl
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique] at hf
  rw [show f (.inl ()) + (d + finrank ℝ Φ - finrank ℝ Λ + f (.inr ())) = finrank ℝ Φ by
    linear_combination -hf] at h8
  have h9 := hN h8 (add_zero (f _) ▸ (h5 (.inr ()) 0).2 rfl) hw
    ((hb.eq_of_isGaugeEquivalent () h2.1.isField huw).symm.trans_le h7)
  obtain rfl : d = finrank ℝ Λ := h3.antisymm (by linarith)
  obtain ⟨rfl, h10⟩ := h4 rfl
  exact ⟨u', h2, φ, hφ, ⟨h1, h10⟩,
    hK.isClosed.mem_of_tendsto h1 (.of_forall fun n => (hu (φ n)).2), h6 hb'⟩

/-- **Moving conditions.**  The numbers of trajectories from `s` to `t` in the region `b < 0` which
satisfy the conditions `h 0` and `h 1` are the same, if no trajectory on the border of the region
satisfies one of the conditions `h l` on the way. -/
theorem clockEntries_eq_of_ne_zero {h : ℝ → (ℝ × N.Slice → PairSpace) → Φ}
    (hh : N.spinc.theory.IsCondition h)
    (h0 : ∀ l ∈ Icc (0 : ℝ) 1, ∀ {w}, N.IsTrajectoryOfIndex s t (finrank ℝ Φ) w →
      b (N.pathEquiv (0, w)) = 0 → h l (N.pathEquiv (0, w)) ≠ 0)
    (hr : ∀ l ∈ ({0, 1} : Set ℝ), ∀ {w}, N.IsTrajectoryOfIndex s t (finrank ℝ Φ) w →
      b (N.pathEquiv (0, w)) < 0 → h l (N.pathEquiv (0, w)) = 0 →
        ((N.family Unit).problem fun _ => h l).IsRegular ((), N.pathEquiv (0, w))) :
    N.clockEntries (h 0) b s t = N.clockEntries (h 1) b s t := by
  obtain ⟨_, _, _, σ, hσ⟩ := N.exists_signSystem (Φ := Φ)
  have hhl (l : ℝ) := hh.precomp (f := fun _ : Unit => l) contDiff_const
  -- The conditions are constant near the ends of the path, and their value is a further parameter.
  let τ (r : ℝ) : ℝ := Real.smoothTransition (r + 1 / 2)
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hτ0 {r : ℝ} (hr : r ≤ -1 / 2) : τ r = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hτ1 {r : ℝ} (hr : 1 / 2 ≤ r) : τ r = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hτh := hh.precomp (f := fun p : Unit × ℝ => τ p.2) (by fun_prop)
  let C (p : Unit × ℝ × Φ) (v : ℝ × N.Slice → PairSpace) : Φ := h (τ p.2.1) v - p.2.2
  have hC : N.spinc.theory.IsCondition C := (hh.precomp (f := fun p : Unit × ℝ × Φ => τ p.2.1)
    (hτ.comp (by fun_prop))).comp (f := fun y => y.2 - y.1.2.2) (by fun_prop)
  let P := (N.family (Unit × ℝ × Φ)).problem C
  have hd : (finrank ℝ Φ : ℤ) + 1 = finrank ℝ (Unit × ℝ × Φ) := by
    simp [finrank_zero_of_subsingleton (M := Unit)]
    ring
  let K := P.solutions (N.cylinder.ofDimension P (SliceDatum.limits s t) (finrank ℝ Φ + 1))
  have h1 {u} (hu : u ∈ K) (hl : u.1.2.2 = 0) : ∃ w, N.IsTrajectoryOfIndex s t (finrank ℝ Φ) w ∧
      IsGaugeEquivalent N.metric.cylinder u.2 (N.pathEquiv (0, w)) ∧
        h (τ u.1.2.1) (N.pathEquiv (0, w)) = 0 ∧ b (N.pathEquiv (0, w)) = b u.2 := by
    obtain ⟨w, hw, huw⟩ := N.isRegular.exists_isTrajectoryOfIndex hC hu
    rw [hd, add_sub_cancel_left] at hw
    exact ⟨w, hw, huw, (hh.eq_of_isGaugeEquivalent _ hu.1.isField huw).symm.trans
      ((sub_eq_zero.1 hu.1.condition_eq_zero).trans hl),
        (hb.eq_of_isGaugeEquivalent () hu.1.isField huw).symm⟩
  have h2 {ρ : ℝ} {u : ℕ → (Unit × ℝ × Φ) × (ℝ × N.Slice → PairSpace)} (hu : ∀ n, u n ∈ K ∧
      (u n).1.2.1 ∈ Icc (-1) 1 ∧ ‖(u n).1.2.2‖ ≤ ρ) (hub : ∀ n, b (u n).2 ≤ 0) :
      ∃ u' ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ N.spinc.TendsToPair (u ∘ φ) u' ∧
        u'.1.2.1 ∈ Icc (-1) 1 ∧ ‖u'.1.2.2‖ ≤ ρ ∧
          Tendsto (fun n => b (u (φ n)).2) atTop (𝓝 (b u'.2)) := by
    have h2 := exists_limit hb hN hC
      (isCompact_univ.prod (isCompact_Icc.prod (isCompact_closedBall 0 ρ))) (u := u)
        (fun n => ⟨hd ▸ (hu n).1, mem_univ _, (hu n).2.1, mem_closedBall_zero_iff.2 (hu n).2.2⟩) hub
    rw [← hd] at h2
    obtain ⟨u', hu', φ, hφ, h3, h4, h5⟩ := h2
    exact ⟨u', hu', φ, hφ, h3, h4.2.1, mem_closedBall_zero_iff.1 h4.2.2, h5⟩
  -- For small values of the conditions the solutions stay away from the border.
  obtain ⟨ρ, hρ, h3⟩ : ∃ ρ > 0, ∀ u ∈ K, u.1.2.1 ∈ Icc (-1) 1 → ‖u.1.2.2‖ ≤ ρ → b u.2 ≠ 0 := by
    by_contra! h3
    choose u hu hs hl hub using fun n : ℕ => h3 (1 / (n + 1)) (by positivity)
    obtain ⟨u', hu', φ, hφ, h4, -, -, h5⟩ := h2 (ρ := 1)
      (fun n => ⟨hu n, hs n, (hl n).trans ((div_le_one₀ (by positivity)).2 (by simp))⟩)
        fun n => (hub n).le
    obtain ⟨w, hw, -, h6, h7⟩ := h1 hu' (tendsto_nhds_unique h4.1.snd_nhds.snd_nhds
      (squeeze_zero_norm (fun n => hl (φ n))
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)))
    refine h0 _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ hw
      (h7.trans (tendsto_nhds_unique h5 ?_)) h6
    simp only [hub, tendsto_const_nhds]
  obtain ⟨G, hG, h4⟩ := N.isRegular.exists_dense_surjective hτh s t
  have h5 := σ.number_eq_of_frequently_surjective (by simp)
    (N.isRegular.hasRegularEnds_family hC).toHasRegularSlices (b := fun _ => b)
    (hb.precomp (f := fun _ => ()) contDiff_const) (x := SliceDatum.limits s t) hρ
    (fun u hu => ?_) ((mem_closure_iff_frequently.1 (hG 0)).mono fun y hy z hz _ _ => h4 y hy z hz)
    (fun u hu hs hl hub => ?_) (F := fun _ => N.family Unit)
    (fun _ => SliceDatum.isCylindrical_family) (c := fun i => h (τ i)) (b' := fun _ => b)
    fun i => ?_
  · rw [hτ1 (by norm_num), hτ0 (by norm_num), ← hσ (hhl 1), ← hσ (hhl 0)] at h5
    exact h5.symm
  · obtain ⟨u', hu', φ, hφ, h6, h7, h8, h9⟩ := h2 (fun n => ⟨(hu n).1, (hu n).2.1, (hu n).2.2.1⟩)
      fun n => (hu n).2.2.2.le
    exact ⟨u', hu', (le_of_tendsto' h9 fun n => (hu _).2.2.2.le).lt_of_ne (h3 u' hu' h7 h8), φ, hφ,
      h6⟩
  · obtain ⟨w, hw, huw, h6, h7⟩ := h1 hu hl
    obtain ⟨⟨⟨⟩, r, y⟩, v⟩ := u
    obtain rfl : y = 0 := hl
    have h8 : τ r ∈ ({0, 1} : Set ℝ) := (sq_eq_one_iff.1 hs).elim
      (fun h => .inr (hτ1 (le_of_le_of_eq (by norm_num) h.symm)))
      fun h => .inl (hτ0 (le_of_eq_of_le h (by norm_num)))
    have h9 := ((N.family Unit).isGaugeInvariant_problem (hhl (τ r))).isRegular
      (hw.isField N.isRegular) hu.1.isField ((equivalence_isGaugeEquivalent _).symm huw)
        (hr _ h8 hw (h7.trans_lt hub) h6)
    have h10 : C ((), r, 0) = h (τ r) := funext fun v => sub_zero _
    rwa [← SpincBundle.Ends.comp_problem_of_eq (R := N.family (Unit × ℝ × Φ)) (C := C) ⟨rfl, rfl⟩
      h10] at h9
  · have h6 : ∀ᶠ r in 𝓝 ((i : ℤ) : ℝ), τ r = τ i := by
      rcases Int.units_eq_one_or i with rfl | rfl
      · filter_upwards [le_mem_nhds (show (1 / 2 : ℝ) < ((1 : ℤˣ) : ℤ) by norm_num)] with r hr
        rw [hτ1 hr, hτ1 (by norm_num)]
      · filter_upwards [ge_mem_nhds (show (((-1 : ℤˣ) : ℤ) : ℝ) < -1 / 2 by norm_num)] with r hr
        rw [hτ0 hr, hτ0 (by norm_num)]
    exact h6.mono fun r hr => ⟨⟨rfl, rfl⟩, funext fun v => (sub_zero _).trans (by rw [hr]), rfl⟩

end CountedDatum

end FurtherProofs.MonopoleKnot
