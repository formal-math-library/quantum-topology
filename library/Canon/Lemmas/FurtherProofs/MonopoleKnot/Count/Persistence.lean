/-
The number of monopoles for nearby metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.SmallerDimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.CompactPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularEnds

/-!
# Monopoles persist

A family with one parameter changes the metric and the perturbation of a four-manifold with ends.
If for one value of the parameter the monopoles of dimension zero are regular, then for nearby
values they are so too, and their number is the same.  There may be monopoles of very small negative
dimension, which never break into monopoles of dimension zero and trajectories on the ends.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem.number_eq_of_path`: paths on which the
  number does not change.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.eventually_number_eq`: nearby values.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {Λ Λ' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P : S.Family Λ} {P' : S.Family Λ'}

variable [I.Boundaryless] [T2Space M]

private theorem isInvariant (hP : P.HasRegularSlices W fun _ _ => ()) (x : ∀ k, (N k).CriticalClass)
    (d : ℤ) :
    (P.problem fun _ _ => ()).IsInvariant (W.ofDimension (P.problem fun _ _ => ()) x d) := by
  have h := W.isInvariant_ofDimension hP.isCondition (P := P) x d univ
  simpa only [mem_univ, and_true, ofPred_mem_eq] using h

variable [SigmaCompactSpace M] [Fintype κ]

private theorem hasSecondSlices [FiniteDimensional ℝ Λ] (hP : P.HasRegularSlices W fun _ _ => ())
    (x : ∀ k, (N k).CriticalClass) (d : ℤ) :
    HasSecondSlices (P.problem fun _ _ => ()) (W.ofDimension (P.problem fun _ _ => ()) x d) := by
  simpa only [mem_univ, and_true, ofPred_mem_eq] using hP.hasSecondSlices x d isOpen_univ

section Agree

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ'] {Φ : Type*} [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {C : Λ → (M → PairSpace) → Φ} {l : Λ} {l' : Λ'}
  {v : M → PairSpace} {x : ∀ k, (N k).CriticalClass} {d d' : ℤ}

/-- **The same monopoles in another family** with other conditions. -/
theorem mem_solutions_of_eq_zero {Φ' : Type*} [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
    [FiniteDimensional ℝ Φ'] {C' : Λ' → (M → PairSpace) → Φ'} (hP : P.HasRegularSlices W C)
    (hP' : P'.HasRegularSlices W C') (h : P.AgreesAt l P' l')
    (hv : (l, v) ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d))
    (hd : d - finrank ℝ Λ + finrank ℝ Φ = d' - finrank ℝ Λ' + finrank ℝ Φ') (hC : C' l' v = 0) :
    (l', v) ∈ (P'.problem C').solutions (W.ofDimension (P'.problem C') x d') := by
  have h1 := hP.hasDimension hP' hv.1 hv.2.1 (d := d - finrank ℝ Λ + finrank ℝ Φ)
    (by rw [add_right_comm, add_sub_cancel_right, sub_add_cancel]; exact hv.2.2) l'
  rw [hd, add_right_comm, add_sub_cancel_right, sub_add_cancel] at h1
  refine ⟨⟨hv.1.isField, ?_, hC⟩, hv.2.1, h1⟩
  rw [← hv.1.equation_eq_zero]
  funext y
  exact congrArg₂ (fun m t => S.theory.equation m v y + t v y) h.1.symm h.2.symm

/-- **The same monopoles in another family.** -/
theorem mem_solutions_of_agreesAt {C' : Λ' → (M → PairSpace) → Φ} (hP : P.HasRegularSlices W C)
    (hP' : P'.HasRegularSlices W C') (h : P.AgreesAt l P' l')
    (hv : (l, v) ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d))
    (hd : d - finrank ℝ Λ = d' - finrank ℝ Λ') (hC : C l v = C' l' v := by rfl) :
    (l', v) ∈ (P'.problem C').solutions (W.ofDimension (P'.problem C') x d') :=
  mem_solutions_of_eq_zero hP hP' h hv (congrArg (· + (finrank ℝ Φ : ℤ)) hd)
    (hC.symm.trans hv.1.condition_eq_zero)

end Agree

-- The flow of trajectories which are lost at the end `k` is at most `B k`.
variable {B : κ → ℕ} (hB : ∀ k, (N k).IsFlowBound (B k)) {R : S.Family (Unit × ℝ)}
  {x : ∀ k, (N k).CriticalClass}
include hB

/-- **Monopoles near regular ones** are regular. -/
private theorem eventually_isRegularAt (hE : finrank ℝ E = 4)
    (hR : R.HasRegularEnds W fun _ _ => ()) {t : ℝ}
    (h1 : ∀ s d, 1 - ∑ k, (B k : ℤ) ≤ d → d < 1 → ∀ v, (((), t), v) ∉
      (R.problem fun _ _ => ()).solutions (W.ofDimension (R.problem fun _ _ => ()) s d))
    (h0 : ∀ v, (((), t), v) ∈ (R.problem fun _ _ => ()).solutions
      (W.ofDimension (R.problem fun _ _ => ()) x 1) →
        (R.problem fun _ _ => ()).IsRegularAt (((), t), v)) :
    ∀ᶠ t' in 𝓝 t, ∀ v, (((), t'), v) ∈ (R.problem fun _ _ => ()).solutions
      (W.ofDimension (R.problem fun _ _ => ()) x 1) →
        (R.problem fun _ _ => ()).IsRegularAt (((), t'), v) := by
  set P := R.problem fun _ _ => ()
  set K := W.ofDimension P x 1
  have hR' := hR.toHasRegularSlices
  have : P.IsInvariant K := isInvariant hR' x 1
  have hs := hasSecondSlices hR' x 1
  have h2 {t' : ℝ} {v w : M → PairSpace} (hv : S.theory.IsField v) (hw : S.theory.IsField w)
      (h : IsGaugeEquivalent T v w) (hr : P.IsRegularAt (((), t'), v)) :
      P.IsRegularAt (((), t'), w) :=
    ((R.comp (f := fun l : Unit => (l, t')) (by fun_prop)).isGaugeInvariant_problem
      (S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)).isRegular hv hw h hr
  have h3 := (hasSlices_problem hE hR' hs).eventually_nonempty_equiv (w₀ := t)
    (fun z hz z' hz' h h' hr => ?_) (fun y hy => ?_) fun z hz hzt => ?_
  · filter_upwards [h3] with t' ht' v hv
    obtain ⟨w, hw, hwb⟩ := W.exists_isBounded hR' hv.1
    have hwf : S.theory.IsField w := ⟨hwb.isSmooth, hwb.exists_bound.imp fun C hC x => (hC x).1⟩
    have h4 := Problem.IsInvariant.mem_solutions (K := K) hv hwf hw
    exact h2 hwf hv.1.isField ((equivalence_isGaugeEquivalent T).symm hw)
      (ht'.1 (((), t'), w) ⟨h4.1, h4.2, hwb⟩ rfl)
  · obtain ⟨⟨⟨⟩, t'⟩, v⟩ := z
    obtain ⟨⟨⟨⟩, s⟩, w⟩ := z'
    obtain rfl : t' = s := congrArg Prod.snd h
    exact h2 hz.1.isField hz'.1.isField h' hr
  · have hy' : Tendsto (fun n => (boundedPair (y n)).1) atTop (𝓝 ((), t)) :=
      tendsto_const_nhds.prodMk_nhds hy
    obtain ⟨φ, hφ, ⟨l, v⟩, s, d, hl, hv, hd, hd', h4⟩ := hR.exists_limit hy'.isCompact_insert_range
      hB (z := fun n => boundedPair (y n)) fun n =>
        ⟨⟨(y n).1.isSolution, (y n).1.mem⟩, .inr ⟨n, rfl⟩⟩
    obtain rfl : l = ((), t) := tendsto_nhds_unique hl (hy'.comp hφ.tendsto_atTop)
    obtain rfl : d = 1 := hd'.antisymm (not_lt.1 fun h => h1 s d hd h v hv)
    obtain ⟨rfl, h4⟩ := h4 rfl
    obtain ⟨z, g, hg⟩ := exists_tendsto_boundedPair (K := K) (y := y ∘ φ) hE hR' hs hv hl h4
    exact ⟨z, φ, g, hφ, hg⟩
  · obtain ⟨⟨⟨⟩, t'⟩, v⟩ := z
    obtain rfl : t' = t := hzt
    exact h0 v ⟨hz.1, hz.2.1⟩

/-- **The number of monopoles does not change on a path** if those of dimension zero are always
regular and if there are none of slightly smaller dimensions. -/
theorem SignSystem.number_eq_of_path (hE : finrank ℝ E = 4)
    (hR : R.HasRegularEnds W fun _ _ => ()) {F : ℤˣ → S.Family Unit}
    (hF : ∀ i, (F i).IsCylindrical W)
    (hRF : ∀ i : ℤˣ, ∀ᶠ l in 𝓝 ((i : ℤ) : ℝ), R.AgreesAt ((), l) (F i) ())
    (h1 : ∀ s d, 1 - ∑ k, (B k : ℤ) ≤ d → d < 1 → ∀ z, z ∉
      (R.problem fun _ _ => ()).solutions (W.ofDimension (R.problem fun _ _ => ()) s d))
    (h0 : ∀ z ∈ (R.problem fun _ _ => ()).solutions
      (W.ofDimension (R.problem fun _ _ => ()) x 1), (R.problem fun _ _ => ()).IsRegularAt z)
    {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
    (σ : W.SignSystem r d o₀) : σ.number (hF 1) univ x = σ.number (hF (-1)) univ x := by
  refine σ.number_eq_of_isCompact hE hR.toHasRegularSlices hF hRF (fun z hz => ?_)
    (fun z hz _ y => ?_) fun z hz _ => h0 z hz
  · obtain ⟨φ, hφ, z', s, d, hl, hz', hd, hd', h3⟩ := hR.exists_limit
      (isCompact_univ.prod isCompact_Icc) hB fun n => ⟨(hz n).1, mem_univ _, (hz n).2⟩
    obtain rfl : d = 1 := hd'.antisymm (not_lt.1 fun h => h1 s d hd h z' hz')
    obtain ⟨rfl, h4⟩ := h3 rfl
    exact ⟨z', hz', φ, hφ, hl, h4⟩
  · obtain ⟨L, hL, -⟩ := hz.2.2
    obtain ⟨e, he⟩ := (Problem.isRegularAt_iff hL).1 (h0 z hz)
    rw [hL.linearization_eq]
    exact ⟨_, (DFunLike.congr_fun he _).symm.trans (e.apply_symm_apply y)⟩

/-- **The number of monopoles for nearby values** of a parameter is the same, if for the value `t`
those of dimension zero are regular and if there are none of slightly smaller dimensions. -/
theorem eventually_number_eq (hE : finrank ℝ E = 4) (hR : R.HasRegularEnds W fun _ _ => ())
    {P : S.Family Unit} (hP : P.HasRegularEnds W fun _ _ => ()) {t : ℝ}
    (hRP : R.AgreesAt ((), t) P ())
    (h1 : ∀ x d, -2 * ∑ k, (B k : ℤ) ≤ d → d < 0 → ∀ z, z ∉
      (P.problem fun _ _ => ()).solutions (W.ofDimension (P.problem fun _ _ => ()) x d))
    (h0 : ∀ x, ∀ z ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x 0), (P.problem fun _ _ => ()).IsRegular z) :
    ∀ᶠ t' in 𝓝 t, ∀ {P' : S.Family Unit} (hP' : P'.IsCylindrical W), R.AgreesAt ((), t') P' () →
      ∀ {r d o₀} (σ : W.SignSystem r d o₀) x,
        σ.number hP' univ x = σ.number hP.toIsCylindrical univ x := by
  have h2 {s d v} (hv : (((), t), v) ∈ (R.problem fun _ _ => ()).solutions
      (W.ofDimension (R.problem fun _ _ => ()) s d)) : ((), v) ∈
        (P.problem fun _ _ => ()).solutions (W.ofDimension (P.problem fun _ _ => ()) s (d - 1)) :=
    mem_solutions_of_agreesAt hR.toHasRegularSlices hP.toHasRegularSlices hRP hv
      (by simp [finrank_zero_of_subsingleton (M := Unit)])
  -- there are no monopoles of slightly negative dimension for nearby values
  have h3 : ∀ᶠ l in 𝓝 ((), t), ∀ s d, 1 - ∑ k, (B k : ℤ) ≤ d → d ≤ 0 → ∀ v, (l, v) ∉
      (R.problem fun _ _ => ()).solutions (W.ofDimension (R.problem fun _ _ => ()) s d) :=
    hR.eventually_notMem_solutions hB fun s d hd hd' v hv =>
      h1 s (d - 1) (by linarith) (by linarith) _ (h2 hv)
  -- the monopoles of dimension zero for nearby values are regular
  have h4 (x) : ∀ᶠ t' in 𝓝 t, ∀ v, (((), t'), v) ∈ (R.problem fun _ _ => ()).solutions
      (W.ofDimension (R.problem fun _ _ => ()) x 1) →
        (R.problem fun _ _ => ()).IsRegularAt (((), t'), v) := by
    refine eventually_isRegularAt hB hE hR
      (fun s d hd hd' v hv => h1 s (d - 1) (by linarith) (by linarith) _ (h2 hv)) fun v hv => ?_
    have h5 := h0 x _ (h2 hv)
    rwa [← comp_problem hRP] at h5
  have hκ (k : κ) := (hR.isRegular k).finite_criticalClass
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff_ball.1
    ((((Continuous.prodMk_right ()).tendsto t).eventually h3).and (eventually_all.2 h4))
  filter_upwards [Metric.ball_mem_nhds t hδ] with t' ht' P' hP' hRP' r d o₀ σ x
  -- a path between the two values
  let g (s : ℝ) : ℝ := t + (t' - t) * Real.smoothTransition (s + 1 / 2)
  have hg : ContDiff ℝ ∞ fun p : Unit × ℝ => ((), g p.2) := contDiff_const.prodMk
    (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))))
  have hgδ (s) : g s ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq] at ht' ⊢
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt ht'
  have hRg : (R.comp hg).HasRegularEnds W fun _ _ => () :=
    hR.comp hg (S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
  have h6 {s d z} (hz : z ∈ ((R.comp hg).problem fun _ _ => ()).solutions
      (W.ofDimension ((R.comp hg).problem fun _ _ => ()) s d)) : (((), g z.1.2), z.2) ∈
        (R.problem fun _ _ => ()).solutions (W.ofDimension (R.problem fun _ _ => ()) s d) :=
    mem_solutions_of_agreesAt hRg.toHasRegularSlices hR.toHasRegularSlices (R.agreesAt_comp hg z.1)
      hz rfl
  let F (i : ℤˣ) : S.Family Unit := if i = 1 then P' else P
  have hF (i : ℤˣ) : (F i).IsCylindrical W := by
    change (if i = 1 then P' else P).IsCylindrical W
    split_ifs
    exacts [hP', hP.toIsCylindrical]
  refine σ.number_eq_of_path hB hE hRg (F := F) hF (fun i => ?_)
    (fun s d hd hd' z hz => (h5 _ (hgδ z.1.2)).1 s d hd (by linarith) _ (h6 hz))
      fun z hz => (h5 _ (hgδ z.1.2)).2 x z.2 (h6 hz)
  rcases Int.units_eq_one_or i with rfl | rfl
  · filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < (((1 : ℤˣ) : ℤ) : ℝ) by norm_num)] with m hm
    have h7 : g m = t' := by
      simp only [g]
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]
    exact (R.agreesAt_comp hg ((), m)).trans (h7 ▸ hRP')
  · filter_upwards [gt_mem_nhds (show (((-1 : ℤˣ) : ℤ) : ℝ) < -1 / 2 by norm_num)] with m hm
    have h7 : g m = t := by
      simp only [g]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
    exact (R.agreesAt_comp hg ((), m)).trans (h7 ▸ hRP)

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
