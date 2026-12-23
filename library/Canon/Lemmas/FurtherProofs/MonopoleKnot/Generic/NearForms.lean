/-
Regular equations near equations with necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.FormSums
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.ExistsRegular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Persistence

/-!
# Small forms which make equations with necks regular

Let the monopoles of dimension zero on a four-manifold with ends be regular, and let there be none
of slightly negative dimension.  Small self-dual forms with support in a given compact set make the
monopoles of all dimensions regular, and they do not change the numbers of those of dimension zero.
This is also true for the monopoles in a region, if none of them lies on its border.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.IsForm.eventually_norm_smul_le`
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasNecks.exists_frequently_isRegularTo`
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasNecks.exists_isForm_number_eq`
-/

open scoped ContDiff Topology
open Set Filter Function Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
/-- Small multiples of a self-dual form are small at all points. -/
theorem IsForm.eventually_norm_smul_le {η : M → PairSpace} (hη : S.IsForm η) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x, ‖(c • η) x‖ ≤ δ := by
  obtain ⟨C, hC⟩ := hη.hasCompactSupport.norm.exists_bound_of_continuous
    hη.isSmooth.continuous_norm
  have h : Tendsto (fun c : ℝ => ‖c‖ * C) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using tendsto_norm_zero.mul_const C
  filter_upwards [h.eventually_le_const hδ] with c hc x
  exact (norm_smul_le _ _).trans
    ((mul_le_mul_of_nonneg_left ((norm_norm _).symm.trans_le (hC x)) (norm_nonneg c)).trans hc)

namespace Family

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
/-- A multiple of a self-dual form is added to the equations. -/
private theorem term_addForm_const_smul {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : S.Family Λ} {η : M → PairSpace} (hη : S.IsForm η) (c : ℝ) :
    (P.addForm (b := fun _ => 1) contDiff_const (hη.const_smul c)).term =
      (P.addForm (b := fun _ => c) contDiff_const hη).term := by
  funext l v x
  rw [addForm_term, addForm_term, one_smul, Pi.smul_apply]

section Multiples

variable {K : Set M} (hK : IsCompact K)
  (hKU : ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty) {A : Set (M → PairSpace)}
  (hA : ∀ η, S.IsForm η → tsupport η ⊆ K → ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ A)

include hK hKU hA in
/-- **Small multiples of a self-dual form make a family with necks regular.**  All the multiples
`β c • η` are in a set `A` that contains the small multiples of each form, and with the forms in `A`
the solutions keep the allowed pairs. -/
theorem HasNecks.exists_frequently_isRegularTo {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : S.Family Λ} (hP : P.HasNecks W) (hN : ∀ k, (N k).IsRegular)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
    (hKP : ∀ m, Disjoint K (P.neckTerm m).support)
    (hA' : ∀ {η : M → PairSpace} (hη : S.IsForm η), tsupport η ⊆ K → η ∈ A →
      (P.addForm (b := fun _ => 1) contDiff_const hη).KeepsAllowed W) (k : ℤ) :
    ∃ (η : M → PairSpace) (hη : S.IsForm η) (β : ℝ → ℝ), tsupport η ⊆ K ∧ ContDiff ℝ ∞ β ∧
      β 0 = 0 ∧ (∀ c, β c • η ∈ A) ∧
      (∀ c, (P.addForm (b := fun _ => β c) contDiff_const hη).KeepsAllowed W) ∧
      ∃ᶠ c in 𝓝 0, ∀ x, ((P.addForm (b := fun _ => β c) contDiff_const hη).problem
        fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} k := by
  obtain ⟨η, hη, hηK, hr⟩ := hP.exists_isForm hN hM (f := fun _ => ()) contDiff_const
    (fun _ _ _ => ⟨0, rfl⟩) (k := k) hK hKP hKU
  obtain ⟨ρ, hρ, hρA⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hA η hη hηK)
  let β (c : ℝ) : ℝ := ρ * Real.sin (c / ρ)
  have hβ (c : ℝ) : β c • η ∈ A := hρA (mem_closedBall_zero_iff.2 (by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (Real.abs_sin_le_one _)))
  refine ⟨η, hη, β, hηK, by fun_prop, by simp [β], hβ, fun c l v x hv => hA' (hη.const_smul (β c))
    ((closure_mono (support_const_smul_subset _ _)).trans hηK) (hβ c) l v x
      (by rwa [problem, term_addForm_const_smul]), ?_⟩
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h3 : Tendsto (fun n : ℕ => ρ * Real.arcsin (((n : ℝ) + 1)⁻¹ / ρ)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_arcsin.tendsto _).comp (h2.div_const ρ)).const_mul ρ
  refine h3.frequently ((h2.eventually_le_const hρ).mono fun n hn x => ?_).frequently
  have h4 : ((n : ℝ) + 1)⁻¹ / ρ ≤ 1 := (div_le_one hρ).2 hn
  have h5 : -1 ≤ ((n : ℝ) + 1)⁻¹ / ρ := by linarith [show 0 ≤ ((n : ℝ) + 1)⁻¹ / ρ by positivity]
  have h6 : β (ρ * Real.arcsin (((n : ℝ) + 1)⁻¹ / ρ)) = ((n : ℝ) + 1)⁻¹ := by
    simp only [β]
    rw [mul_div_cancel_left₀ _ hρ.ne', Real.sin_arcsin h5 h4, mul_div_cancel₀ _ hρ.ne']
  rw [h6]
  exact hr n x

end Multiples

variable (hE : finrank ℝ E = 4) {P : S.Family Unit} (hP : P.HasNecks W)
  (hPW : P.HasRegularEnds W fun _ _ => ()) {B : κ → ℕ} (hB : ∀ j, (N j).IsFlowBound (B j))
  {b : (M → PairSpace) → ℝ} (hb : S.theory.IsCondition fun _ : Unit => b)
  (h0 : ∀ x d, -2 * ∑ j, (B j : ℤ) ≤ d → d ≤ 0 → ∀ z ∈ (P.problem fun _ _ => ()).solutions
    (W.ofDimension (P.problem fun _ _ => ()) x d), b z.2 ≤ 0 →
      d = 0 ∧ b z.2 < 0 ∧ (P.problem fun _ _ => ()).IsRegular z)
include hE hP hB hb h0

/-- Small multiples of a self-dual form do not change the numbers of monopoles in a region. -/
private theorem HasNecks.eventually_number_eq {η : M → PairSpace} (hη : S.IsForm η) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβ0 : β 0 = 0)
    (hA : ∀ c, (P.addForm (b := fun _ => β c) contDiff_const hη).KeepsAllowed W) :
    ∀ᶠ c : ℝ in 𝓝 0, ∀ {η' : M → PairSpace} (hη' : S.IsForm η'), (∀ x, η' x = β c • η x) →
      let Q := P.addForm (b := fun _ => 1) contDiff_const hη'
      ∀ (h : Q.IsCylindrical W) {r d o₀} (σ : W.SignSystem r d o₀) x,
        (Q.problem fun _ _ => ()).number {z | z.2 ∈ withLimits W.toEnd x ∧ b z.2 < 0}
          (σ.signs h x).sgn = (P.problem fun _ _ => ()).number
            {z | z.2 ∈ withLimits W.toEnd x ∧ b z.2 < 0} (σ.signs hPW.toIsCylindrical x).sgn := by
  let R := (P.comp (f := fun l : Unit × ℝ => l.1) contDiff_fst).addForm (b := fun l => β l.2)
    (hβ.comp contDiff_snd) hη
  have hR : R.HasNecks W := (hP.comp contDiff_fst).addForm (hβ.comp contDiff_snd) hη
  have hRt (l : Unit × ℝ) (v : M → PairSpace) (x : M) :
      R.term l v x = P.term () v x + β l.2 • η x :=
    ((P.comp _).addForm_term _ hη l v x).trans
      (congrArg (· + _) (congrFun (congrFun (P.agreesAt_comp contDiff_fst l).2 v) x))
  have hRW : R.HasRegularEnds W fun _ _ => () := ⟨⟨hR.toIsCylindrical, hPW.isRegular,
    hPW.exists_lt_time, S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const⟩,
    fun l v x hv => hA l.2 () v x ⟨hv.isField, hv.equation_eq_zero, rfl⟩⟩
  filter_upwards [Ends.eventually_number_eq_of_condition hB hE hRW hPW
    ⟨rfl, funext₂ fun v x => by rw [hRt, hβ0, zero_smul, add_zero]⟩ hb h0] with c hc η' hη' h2 Q h
  exact hc h ⟨rfl, funext₂ fun v x => by rw [hRt, addForm_term, one_smul, h2]⟩

/-- **Small self-dual forms make equations with necks regular** without a change of the numbers of
monopoles in the region `b < 0`, if those of dimension zero in the region `b ≤ 0` are regular and do
not lie on its border, and if there are none of slightly negative dimension there.  The flow of
trajectories which are lost at the end `j` is at most `B j`.  The form may be taken from any set `A`
that contains the small multiples of each such form, if with the forms in `A` the solutions keep the
allowed pairs. -/
theorem HasNecks.exists_isForm_number_eq {K : Set M} (hK : IsCompact K)
    (hKP : ∀ m, Disjoint K (P.neckTerm m).support)
    (hKU : ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty)
    {A : Set (M → PairSpace)}
    (hA : ∀ η, S.IsForm η → tsupport η ⊆ K → ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ A)
    (hA' : ∀ {η : M → PairSpace} (hη : S.IsForm η), tsupport η ⊆ K → η ∈ A →
      (P.addForm (b := fun _ => 1) contDiff_const hη).KeepsAllowed W)
    (k : ℤ) : ∃ (η : M → PairSpace) (hη : S.IsForm η), tsupport η ⊆ K ∧ η ∈ A ∧
      let Q := P.addForm (b := fun _ => 1) contDiff_const hη
      (∀ x, (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} k) ∧
      ∀ (h : Q.IsCylindrical W) {r d o₀} (σ : W.SignSystem r d o₀) x,
        (Q.problem fun _ _ => ()).number {z | z.2 ∈ withLimits W.toEnd x ∧ b z.2 < 0}
          (σ.signs h x).sgn = (P.problem fun _ _ => ()).number
            {z | z.2 ∈ withLimits W.toEnd x ∧ b z.2 < 0} (σ.signs hPW.toIsCylindrical x).sgn := by
  obtain ⟨η, hη, β, hηK, hβ, hβ0, hβA, hβA', hr⟩ := hP.exists_frequently_isRegularTo hK hKU hA
    hPW.isRegular (hPW.exists_lt_time 0) hKP hA' k
  obtain ⟨c, hc, hn⟩ :=
    (hr.and_eventually (hP.eventually_number_eq hE hPW hB hb h0 hη hβ hβ0 hβA')).exists
  refine ⟨_, hη.const_smul (β c), (closure_mono (support_const_smul_subset _ _)).trans hηK, hβA c,
    fun x => ?_, hn _ fun _ => rfl⟩
  rw [problem, term_addForm_const_smul]
  exact hc x

end Family

end FurtherProofs.MonopoleKnot.SpincBundle
