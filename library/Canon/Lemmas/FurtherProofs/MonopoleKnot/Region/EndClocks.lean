/-
A clock in the middle of a cobordism and one at its end.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Clock
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.EndRegion
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.MovingClock

/-!
# Clocks on a cobordism and at its end

Monopoles on a four-manifold with two ends are counted in a region near a point of a curve.  They
are followed by functions which may be read at any time.  Read at late times they are functions of
the trajectories of the second end.  So the number is that of the composite of two maps: the number
of monopoles and the number of trajectories with a clock.

## Main definitions

* `FurtherProofs.MonopoleKnot.jointRegion b e`: the intersection of two regions.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRoom P V`: small forms may be added to the
  equations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.FollowsIn V F s t f x c W e`: the solutions
  in a region follow curves.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsRegion.clockEntries_eq_mul`: the number
  is that of a composite.
-/

open scoped Manifold ContDiff Topology
open Set Filter Finsupp Manifold MeasureTheory Module
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A smooth function that is negative where both arguments are so. -/
def jointRegion (b e : ℝ) : ℝ :=
  expNegInvGlue b + expNegInvGlue e - expNegInvGlue (-b) * expNegInvGlue (-e)

theorem contDiff_jointRegion : ContDiff ℝ ∞ fun y : ℝ × ℝ => jointRegion y.1 y.2 :=
  ((expNegInvGlue.contDiff.comp contDiff_fst).add (expNegInvGlue.contDiff.comp contDiff_snd)).sub
    ((expNegInvGlue.contDiff.comp contDiff_fst.neg).mul
      (expNegInvGlue.contDiff.comp contDiff_snd.neg))

theorem jointRegion_neg_iff {b e : ℝ} : jointRegion b e < 0 ↔ b < 0 ∧ e < 0 := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · simpa using ((add_nonneg (expNegInvGlue.nonneg b) (expNegInvGlue.nonneg e)).trans_lt
      (sub_neg.1 h)).ne'
  · rw [jointRegion, expNegInvGlue.zero_of_nonpos h1.le, expNegInvGlue.zero_of_nonpos h2.le,
      add_zero, zero_sub, neg_neg_iff_pos]
    exact mul_pos (expNegInvGlue.pos_of_pos (neg_pos.2 h1))
      (expNegInvGlue.pos_of_pos (neg_pos.2 h2))

theorem nonpos_of_jointRegion_nonpos {b e : ℝ} (h : jointRegion b e ≤ 0) :
    b ≤ 0 ∧ e ≤ 0 := by
  have hb := expNegInvGlue.nonneg b
  have he := expNegInvGlue.nonneg e
  refine ⟨not_lt.1 fun h1 => ?_, not_lt.1 fun h1 => ?_⟩
  · rw [jointRegion, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 h1.le)] at h
    linarith [expNegInvGlue.pos_of_pos h1]
  · rw [jointRegion, expNegInvGlue.zero_of_nonpos (x := -e) (neg_nonpos.2 h1.le)] at h
    linarith [expNegInvGlue.pos_of_pos h1]

/-- The equations have necks. Allowed monopoles at the ends are kept if a small form is added that
has its support in a compact set off the necks, which meets all components. -/
structure SpincBundle.Family.HasRoom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {S : SpincBundle T} {κ : Type} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} (P : S.Family Unit)
    (W : S.Ends N ε) : Prop extends P.HasNecks W where
  exists_isCompact : ∃ K : Set M, IsCompact K ∧ (∀ m, Disjoint K (P.neckTerm m).support) ∧
    (∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty) ∧
    ∀ η, S.IsForm η → tsupport η ⊆ K → ∀ᶠ c in 𝓝 (0 : ℝ), ∀ h : S.IsForm (c • η),
      (P.addForm (b := fun _ => 1) contDiff_const h).KeepsAllowed W

namespace SpincBundle.Continuation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum}
  {V : S.Continuation N N'} {F : S.Family Unit} {κ Q : Type*}

variable (V F) in
/-- The solutions in the region `e ≤ 0` that may be left of solutions of dimension one from `s` to
`t` stay near one of the points `x i`, or they have the dimension one and follow one of the curves
`c q`, up to `W`.  None of them is on the border of the region. -/
def FollowsIn (s : N.CriticalClass) (t : N'.CriticalClass) (f : ℝ → (M → PairSpace) → κ → ℝ)
    (x : Fin 2 → κ → ℝ) (c : Q → ℝ → κ → ℝ) (W : Set ((κ → ℝ) × (κ → ℝ)))
    (e : (M → PairSpace) → ℝ) : Prop :=
  ∀ {a a' d v}, IsLeft s t (1 - d) a a' → ((), v) ∈ (F.problem fun _ _ => ()).solutions
      (Ends.ofDimension V (F.problem fun _ _ => ()) (limits a a') d) → e v ≤ 0 →
    e v < 0 ∧ ((∃ i, ∀ τ, (x i, f τ v) ∈ W) ∨ d = 1 ∧ ∃ q σ, ∀ τ, (c q τ, f (σ + τ) v) ∈ W)

/-- Sums of squares are conditions. -/
private theorem isCondition_sum {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {f : Λ → (M → PairSpace) → κ → ℝ} (hf : ∀ j, S.theory.IsCondition fun l v => f l v j)
    {r : Λ → ℝ} (hr : ContDiff ℝ ∞ r) (J : Finset κ) (a : κ → ℝ) :
    S.theory.IsCondition fun l v => ∑ j ∈ J, (f l v j - a j) ^ 2 - r l := by
  simp only [← Finset.sum_coe_sort J]
  exact (Theory.IsCondition.sum fun j : J => (hf j).comp
    (f := fun y => (y.2 - a j) ^ 2) (by fun_prop)).comp (f := fun y => y.2 - r y.1) (by fun_prop)

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- **A clock on a cobordism and a clock at its end** count the same. -/
theorem IsRegion.clockEntries_eq_mul (hE : finrank ℝ E = 4) {e : (M → PairSpace) → ℝ}
    (he : V.IsRegion F e) (hF : F.HasRoom V) {f : ℝ → (M → PairSpace) → κ → ℝ}
    (hf : ∀ {φ : Unit × ℝ → ℝ}, ContDiff ℝ ∞ φ → Bornology.IsBounded (range φ) → ∀ j,
      S.theory.IsCondition fun l v => f (φ l) v j)
    {g : (ℝ × N'.Slice → PairSpace) → κ → ℝ} {J : Finset κ} {k : κ}
    (hfg : ∀ τ > 0, ∀ v u, (∀ p : ℝ × N'.Slice, 0 ≤ p.1 →
      v ((Ends.toEnd V (.inr ())).map (p.1 + τ, p.2)) = u p) → ∀ j ∈ insert k (J : Set κ),
        f τ v j = g u j)
    {δ : κ → κ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ} {W : Set ((κ → ℝ) × (κ → ℝ))} {q : Q}
    {r ν : ℝ} (hp : ∀ h r', |h - c q 0 k| < ν → |r' - r| < ν →
      IsPassage δ (range x) c W q k h fun y => ∑ j ∈ J, (y j - c q 0 j) ^ 2 - r')
    {s : N.CriticalClass} {t : N'.CriticalClass} {β : ℝ}
    (hs : ∀ θ ∈ Icc (0 : ℝ) 1, V.FollowsIn F s t f x c W fun v => e v - θ * β)
    {h h₀ r' τ₀ : ℝ} (hh : |h - c q 0 k| < ν) (hh₀ : |h₀ - c q 0 k| < ν) (hr' : |r' - r| < ν)
    (hN : N'.IsClock (fun u => g u k - h) fun u => ∑ j ∈ J, (g u j - c q 0 j) ^ 2 - r')
    (hr : let b₀ v := jointRegion (∑ j ∈ J, (f τ₀ v j - c q 0 j) ^ 2 - r) (e v - β)
      ∀ v, ((), v) ∈ (F.problem fun _ v => f τ₀ v k - h₀).solutions
        (Ends.ofDimension V (F.problem fun _ v => f τ₀ v k - h₀) (limits s t) 0) → b₀ v < 0 →
          (F.problem fun _ v => f τ₀ v k - h₀).IsRegular ((), v)) :
    let hP := he.isRegularOver.hasRegularEnds.toIsCylindrical
    V.clockEntries hP (fun v => f τ₀ v k - h₀)
        (fun v => jointRegion (∑ j ∈ J, (f τ₀ v j - c q 0 j) ^ 2 - r) (e v - β)) s t =
      lateClockSign * mapOfMatrix (N'.clockEntries (fun u => g u k - h)
        fun u => ∑ j ∈ J, (g u j - c q 0 j) ^ 2 - r')
          (mapOfMatrix (V.clockEntries hP (fun _ => ()) e) (single s 1)) t := by
  intro hP
  have h1 := he.isRegularOver.hasRegularEnds
  obtain ⟨K, hK, hKF, hKU, hA⟩ := hF.exists_isCompact
  have hf' (τ : ℝ) (j : κ) : S.theory.IsCondition fun (_ : Unit) v => f τ v j :=
    (hf (φ := fun _ => τ) contDiff_const (by simp) j).precomp (f := fun _ => 0) contDiff_const
  -- far out on the end
  obtain ⟨τ, h2, h3⟩ := (he.eventually_clockEntries_eq_inr hE hN (h' := fun τ v => f τ v k - h)
    (b' := fun τ v => ∑ j ∈ J, (f τ v j - c q 0 j) ^ 2 - r')
    (c := fun τ v => jointRegion (∑ j ∈ J, (f τ v j - c q 0 j) ^ 2 - r') (e v))
    (fun τ _ => (hf' τ k).comp (f := fun y => y.2 - h) (by fun_prop))
    (fun τ _ => isCondition_sum (hf' τ) (r := fun _ => r') contDiff_const J _)
    (fun τ hτ v u hu => by
      have h2 := hfg τ hτ v u hu
      exact ⟨congrArg (· - h) (h2 k (mem_insert _ _)), congrArg (· - r') (Finset.sum_congr rfl
        fun j hj => by rw [h2 j (mem_insert_of_mem _ hj)])⟩)
    fun τ _ v => jointRegion_neg_iff).exists
  have := N'.isRegular.finite_criticalClass
  have h4 := DFunLike.congr_fun (DFunLike.congr_fun h3 (single s 1)) t
  rw [mapOfMatrix_single_apply, one_mul] at h4
  refine Eq.trans ?_ h4
  -- the path to this time
  let clock (a : ℝ) (v : M → PairSpace) : ℝ := f (τ₀ + a * (τ - τ₀)) v k - (h₀ + a * (h - h₀))
  let region (a : ℝ) (v : M → PairSpace) : ℝ :=
    jointRegion (∑ j ∈ J, (f (τ₀ + a * (τ - τ₀)) v j - c q 0 j) ^ 2 - (r + a * (r' - r)))
      (e v - (1 - a) * β)
  let φ (l : Unit × ℝ) : ℝ := Real.smoothTransition (l.2 + 1 / 2)
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hφ' := hf (φ := fun l => τ₀ + φ l * (τ - τ₀)) (by fun_prop) <|
    (isCompact_Icc.image (f := fun a : ℝ => τ₀ + a * (τ - τ₀)) (by fun_prop)).isBounded.subset
      (range_subset_iff.2 fun l => mem_image_of_mem _
        ⟨Real.smoothTransition.nonneg (l.2 + 1 / 2), Real.smoothTransition.le_one _⟩)
  have h5 : S.theory.IsCondition fun l => clock (φ l) :=
    (hφ' k).comp (f := fun y => y.2 - (h₀ + φ y.1 * (h - h₀))) (by fun_prop)
  have h6 : S.theory.IsCondition fun l => region (φ l) :=
    ((isCondition_sum hφ' (r := fun l => r + φ l * (r' - r)) (by fun_prop) J _).prodMk
      (he.isCondition.precomp (f := fun _ => ()) contDiff_const)).comp
        (f := fun y => jointRegion y.2.1 (y.2.2 - (1 - φ y.1) * β))
          (contDiff_jointRegion.comp (f := fun y : (Unit × ℝ) × ℝ × ℝ =>
            (y.2.1, y.2.2 - (1 - φ y.1) * β)) (by fun_prop))
  have h7 : ∀ i : ℤˣ, ∀ᶠ l in 𝓝 ((i : ℤ) : ℝ), φ ((), l) = if i = 1 then 1 else 0 := by
    intro i
    rcases Int.units_eq_one_or i with rfl | rfl
    · filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < ((1 : ℤˣ) : ℤ) by norm_num)] with l hl
      exact Real.smoothTransition.one_of_one_le (by linarith)
    · filter_upwards [gt_mem_nhds (show (((-1 : ℤˣ) : ℤ) : ℝ) < -1 / 2 by norm_num)] with l hl
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have h8 : (F.constant (Unit × ℝ)).HasRegularEnds V fun l => clock (φ l) :=
    h1.comp contDiff_const h5
  have h9 : clock 0 = fun v => f τ₀ v k - h₀ := by simp [clock]
  have h10 : clock 1 = fun v => f τ v k - h := by simp [clock]
  have h11 : region 0 = fun v =>
      jointRegion (∑ j ∈ J, (f τ₀ v j - c q 0 j) ^ 2 - r) (e v - β) := by simp [region]
  have h12 : region 1 = fun v => jointRegion (∑ j ∈ J, (f τ v j - c q 0 j) ^ 2 - r') (e v) := by
    simp [region]
  have h13 := clockEntries_eq_of_isConfined (s := s) (t := t) hE
    (hF.toHasNecks.comp (contDiff_const (c := ()))) h8 h6 (fun l hl {a a' d v} ha hv hb => ?_) hK
    hKF hKU (A := {η | ∀ h : S.IsForm η,
      (F.addForm (b := fun _ => 1) contDiff_const h).KeepsAllowed V}) hA
    (fun hη h2 h3 l v x hv => h3 hη () v x ⟨hv.isField, hv.equation_eq_zero, rfl⟩)
    (F := fun _ => F) (fun _ => hP)
    (h' := fun i => clock (if i = 1 then 1 else 0)) (b' := fun i => region (if i = 1 then 1 else 0))
    (fun i => (h7 i).mono fun l hl => ⟨F.agreesAt_comp _ _, by rw [hl], by rw [hl]⟩)
    fun i v hv hb => ?_
  · rw [if_pos rfl, if_neg (by decide), h9, h10, h11, h12] at h13
    exact h13.symm
  · have h14 : φ ((), l) ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    obtain ⟨h15, h16⟩ := nonpos_of_jointRegion_nonpos hb
    obtain ⟨h17, h18⟩ := hs (1 - φ ((), l)) (Icc.mem_iff_one_sub_mem.1 h14) ha
      (Ends.mem_solutions_of_eq_zero h8.toHasRegularSlices h1.toHasRegularSlices
        (F.agreesAt_comp _ _) hv (by simp [finrank_zero_of_subsingleton (M := Unit)]) rfl) h16
    have h19 := hp _ _ ((convex_ball (c q 0 k) ν).add_smul_sub_mem hh₀ hh h14)
      ((convex_ball r ν).add_smul_sub_mem
        (Metric.mem_ball_self ((abs_nonneg _).trans_lt hr')) hr' h14)
    have h20 := sub_eq_zero.1 hv.1.condition_eq_zero
    rcases h18 with ⟨i, h18⟩ | ⟨rfl, q', σ, h18⟩
    · exact (h19.notMem h20 h15 _ ⟨i, rfl⟩ (h18 _)).elim
    · have h21 := h18 (τ₀ + φ ((), l) * (τ - τ₀) - σ)
      rw [add_sub_cancel] at h21
      exact ⟨rfl, jointRegion_neg_iff.2 ⟨(h19.eq_and_neg h20 h15 h21).2.1, h17⟩⟩
  · rcases Int.units_eq_one_or i with rfl | rfl
    · simp only [if_true, h10, h12] at hv hb ⊢
      exact h2 _ v hv hb
    · simp only [show (-1 : ℤˣ) ≠ 1 by decide, if_false, h9, h11] at hv hb ⊢
      exact hr v hv hb

end SpincBundle.Continuation

end FurtherProofs.MonopoleKnot
