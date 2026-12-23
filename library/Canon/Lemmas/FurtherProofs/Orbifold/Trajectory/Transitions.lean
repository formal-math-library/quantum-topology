/-
Functions of the slices along the trajectories of index one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ClockShift
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.TrajectoryLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.RegularDegrees
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Number

/-!
# Transitions along trajectories

A function which tells the critical classes apart is constant along the trajectories between two
classes, apart from a bounded time.  For trajectories of index one the bound is the same for all
trajectories, as these do not break.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.rigidTrajectories_self`: no trajectory of index one joins a
  class to itself.
* `FurtherProofs.Orbifold.SliceDatum.exists_forall_isTransition`: the bound.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal Topology
open Set Manifold Module MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem IsTransition.mono {r r' u v : ℝ} {f : ℝ → ℝ} (h : IsTransition r u v f)
    (hr : r ≤ r') : IsTransition r' u v f where
  continuous := h.continuous
  abs_le t := (h.abs_le t).trans hr
  exists_eq := h.exists_eq.imp fun _ hs =>
    ⟨fun t ht => hs.1 t (by linarith), fun t ht => hs.2 t (by linarith)⟩

private theorem IsTransition.comp_add {r u v : ℝ} {f : ℝ → ℝ} (h : IsTransition r u v f) (c : ℝ) :
    IsTransition r u v fun t => f (t + c) where
  continuous := h.continuous.comp (continuous_id.add continuous_const)
  abs_le t := h.abs_le _
  exists_eq := by
    obtain ⟨s, hs, hs'⟩ := h.exists_eq
    exact ⟨s - c, fun t ht => hs _ (by linarith), fun t ht => hs' _ (by linarith)⟩

/-- Clocks show each small value at some translate of a function which goes from one to zero. -/
private theorem IsTransition.exists_clock_eq {r : ℝ} {f : ℝ → ℝ} (h : IsTransition r 1 0 f)
    {ρ R x : ℝ} (hρ : 1 ≤ ρ) (hx : 0 ≤ x) (hx' : x ≤ 2 * (ρ - 1)) :
    ∃ τ, clock ρ R (fun t => f (t + τ)) = x := by
  obtain ⟨hf, -, s, h1, h0⟩ := h
  have hc : Continuous fun τ => clock ρ R fun t => f (t + τ) := by
    have h2 : (fun τ => clock ρ R fun t => f (t + τ)) =
        fun τ => ∫ t in Icc (R - ρ) (R + ρ), window ρ (t - R) * f (t + τ) := by
      refine funext fun τ => (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
      rw [window_eq_zero, zero_mul]
      by_contra! h
      have h := abs_lt.1 h
      exact ht ⟨by linarith, by linarith⟩
    rw [h2]
    refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
    have hw : Continuous (window ρ) := contDiff_window.continuous
    show Continuous fun p : ℝ × ℝ => window ρ (p.2 - R) * f (p.2 + p.1)
    fun_prop
  refine mem_range_of_exists_le_of_exists_ge hc ⟨s + r - (R - ρ), ?_⟩ ⟨s - r - (R + ρ), ?_⟩
  · exact (clock_eq_zero fun t ht => h0 _ (by linarith)).trans_le hx
  · exact hx'.trans (le_clock hρ fun t _ ht => h1 _ (by linarith))

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot
  (IsTransition clock clock_eq_zero le_clock norm_tailForm_le pathForm tendsto_mul_exp)

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {X Y : {B // N.term.IsCritical B}}

/-- **Trajectories from a class to itself** do not have the index one. -/
private theorem index_operator_ne_one (hE : finrank ℝ E = 3) (hM : N.IsMorse)
    (hXY : (⟦X⟧ : N.CriticalClass) = ⟦Y⟧) (ha : N.term.IsTrajectory X.1 Y.1 a) :
    (N.operator (pathForm a)).toLinearMap.index ≠ 1 := by
  intro h1
  have := hM.connectedSpace
  have hN (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hM.isRegular
  have hC (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  obtain ⟨-, c, -, hc, hca, -⟩ := N.cylinder.exists_hasIndices hN (N.isAdapted_family Unit)
    (Q := fun k => (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).perturbation)
    fun k => (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).isAdapted_family Unit
  obtain ⟨δ, hδ⟩ := exists_isDegree hM.isRegular (hc (.inl 0)) N.hasIndexStep (by norm_num)
    (hca (.inl 0))
  have hf := N.bundle.cylinder.theory.isCondition_of_contDiff (f := fun _ : Unit => (0 : ℝ))
    contDiff_const
  obtain ⟨⟨hA, he, -⟩, -⟩ := pathForm_mem_solutions hE ha
  obtain ⟨d, hd, h2⟩ := (hc (.inl 0)).exists_hasDimension (P := N.family Unit) (f := fun _ _ => 0)
    (z := ((), pathForm a)) hN (N.isAdapted_family Unit) hf (fun _ => .one) hA he
    (pathForm_mem_withLimits hE ha)
  have h3 := QuaternionBundle.Ends.hasDimension_eq hd (hasDimension_pathForm hE hM hf ha)
  rw [h3, h1, finrank_zero_of_subsingleton, finrank_self] at h2
  push_cast at h2
  replace h2 := (eq_add_of_sub_eq h2.symm).trans (zero_add _)
  have h4 := hδ (B := pathForm a) (d := 1) (s := ⟦X⟧) (t := ⟦Y⟧)
    ((equation_family_eq_zero_iff_isSolutionOn hA.1).1 he)
    ((between_eq (N := N) ⟦X⟧ ⟦Y⟧).symm ▸ pathForm_mem_withLimits hE ha)
    ((add_zero _).symm.trans (h2.trans Nat.cast_one.symm))
  rw [hXY, sub_self] at h4
  exact absurd h4 (by decide)

/-- **No trajectory of index one** joins a class to itself. -/
theorem rigidTrajectories_self (hE : finrank ℝ E = 3) (hM : N.IsMorse)
    (X : {B // N.term.IsCritical B}) : N.rigidTrajectories X ⟦X⟧ = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨h1, _, hY, ha⟩ => index_operator_ne_one hE hM hY.symm ha h1

/-- **Trajectories are near their limits** before and after some time. -/
private theorem eventually_forall_norm_sub_le (hE : finrank ℝ E = 3)
    {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : N.term.IsTrajectory X Y a) {δ : ℝ}
    (hδ : 0 < δ) : (∀ᶠ τ in atBot, ∀ y, ‖a τ y - X y‖ ≤ δ) ∧
      ∀ᶠ τ in atTop, ∀ y, ‖a τ y - Y y‖ ≤ δ := by
  have key {Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {l : Filter ℝ} {φ : ℝ → ℝ}
      (hφ : Tendsto φ l atTop) (h : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × N.Slice,
        N.bundle.forms.cylinder.orderSize m (fun p => a p.1 p.2 - Z p.2) p ≤
          C * ENNReal.ofReal (Real.exp (-δ * max (φ p.1) 0))) :
      ∀ᶠ τ in l, ∀ y, ‖a τ y - Z y‖ ≤ δ := by
    obtain ⟨η, hη, h⟩ := h
    obtain ⟨C, hC⟩ := h 0
    filter_upwards [((tendsto_mul_exp hη C).comp hφ).eventually_le_const hδ,
      hφ.eventually_ge_atTop 0] with τ h1 h2 y
    have h3 := hC (τ, y)
    rw [MetricBundle.orderSize_zero, max_eq_left h2, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg, ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    exact h3.trans h1
  exact ⟨key tendsto_neg_atBot_atTop (ha.exists_orderSize_sub_left_le hE),
    key tendsto_id (ha.exists_orderSize_sub_right_le hE)⟩

private theorem abs_indicator_le {α : Type*} (Z : Set α) (x : α) :
    |Z.indicator (1 : α → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ Z <;> simp [h]

variable {S : SliceTerm N.bundle} {Z : Set N.CriticalClass}

omit [J.Boundaryless] in
private theorem continuous_function {b : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : N.bundle.IsConnectionPath b) : Continuous fun τ => S.function (b τ) :=
  continuous_iff_continuousAt.2 fun t => (S.hasDerivAt_function t hb).continuousAt

/-- **Functions along the paths which are close** to a given trajectory. -/
private theorem exists_forall_isTransition_of_close (hE : finrank ℝ E = 3)
    (ha : N.term.IsTrajectory X.1 Y.1 a) (hS : IsIndicator S Z) : ∃ δ > 0, ∃ r : ℝ,
      ∀ b, N.bundle.IsConnectionPath b → ∀ g ∈ N.bundle.cylinder.gaugeGroup,
        (∀ p, ‖N.bundle.cylinder.gaugeTransform g (pathForm b) p - pathForm a p‖ ≤ δ) →
          IsTransition r (Z.indicator 1 ⟦X⟧) (Z.indicator 1 ⟦Y⟧) fun τ => S.function (b τ) := by
  obtain ⟨δ, hδ, h⟩ := hS
  have hc := ha.isFlowLine.isConnectionPath
  obtain ⟨h1, h2⟩ := eventually_forall_norm_sub_le hE ha (half_pos hδ)
  obtain ⟨R, hR⟩ := eventually_atBot.1 h1
  obtain ⟨R', hR'⟩ := eventually_atTop.1 h2
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc R R')
    (continuous_function (S := S) hc).continuousOn
  refine ⟨δ / 2, half_pos hδ, max (max (-R) R') (max 1 (B + S.bound * (δ / 2) *
    N.frame.volume.real univ)), fun b hb g hg hgb => ?_⟩
  have h3 (τ : ℝ) (y : N.Slice) :
      ‖N.bundle.gaugeTransform (fun y => g (τ, y)) (b τ) y - a τ y‖ ≤ δ / 2 := by
    refine le_trans (le_of_eq_of_le (congrArg norm ?_) (norm_tailForm_le _)) (hgb (τ, y))
    rw [map_sub]
    exact congrArg (· - a τ y) (congrFun (timeSlice_gaugeTransform hg.1 (pathForm b) τ).symm y)
  have hg' (τ : ℝ) := QuaternionBundle.slice_mem_gaugeGroup hg τ
  have h4 {τ : ℝ} {X : {B // N.term.IsCritical B}} (hX : ∀ y, ‖a τ y - X.1 y‖ ≤ δ / 2) :
      S.function (b τ) = Z.indicator 1 (⟦X⟧ : N.CriticalClass) :=
    h _ (hb.isConnection τ) _ ⟨X, rfl, _, hg' τ, fun y =>
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (h3 τ y) (hX y)).trans_eq
        (add_halves δ))⟩
  have h5 := le_max_left (max (-R) R') (max 1 (B + S.bound * (δ / 2) * N.frame.volume.real univ))
  have h6 := le_max_right (max (-R) R') (max 1 (B + S.bound * (δ / 2) * N.frame.volume.real univ))
  refine ⟨continuous_function hb, fun τ => ?_, 0, fun τ hτ => h4 (hR τ ?_),
    fun τ hτ => h4 (hR' τ ?_)⟩
  · rcases le_total τ R with h7 | h7
    · exact (congrArg abs (h4 (hR τ h7))).trans_le ((abs_indicator_le _ _).trans
        ((le_max_left _ _).trans h6))
    rcases le_total R' τ with h8 | h8
    · exact (congrArg abs (h4 (hR' τ h8))).trans_le ((abs_indicator_le _ _).trans
        ((le_max_left _ _).trans h6))
    have h9 := SliceTerm.abs_function_sub_le (S := S) (hc.isConnection τ)
      (((hb.isConnection τ).gaugeTransform (hg' τ)).sub (hc.isConnection τ)) (h3 τ)
    rw [add_sub_cancel, S.function_gaugeTransform (hb.isConnection τ) (hg' τ)] at h9
    have h10 : |S.function (a τ)| ≤ B := hB τ ⟨h7, h8⟩
    have h11 := abs_sub_abs_le_abs_sub (S.function (b τ)) (S.function (a τ))
    linarith [(le_max_right _ _).trans h6]
  · linarith [(le_max_left _ _).trans h5]
  · linarith [(le_max_right _ _).trans h5]

omit [J.Boundaryless] in
/-- The clock of a path. -/
private theorem clock_pathForm (S : SliceTerm N.bundle) (ρ R : ℝ)
    (b : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    N.cylinder.clock (k := .inr 0) S ρ R (pathForm b) =
      clock ρ R fun t => S.function (b (1 * t + 1)) := rfl

/-- The function at critical connections. -/
private theorem IsIndicator.function_eq (hS : IsIndicator S Z) (X : {B // N.term.IsCritical B}) :
    S.function X.1 = Z.indicator 1 (⟦X⟧ : N.CriticalClass) := by
  obtain ⟨δ, hδ, h⟩ := hS
  refine h _ X.2.1 _ ⟨X, rfl, 1, one_mem _, fun y => ?_⟩
  rw [QuaternionBundle.gaugeTransform_one, sub_self, norm_zero]
  exact hδ.le

/-- Clocks do not show three at trajectories of index at most zero. -/
private theorem IsIndicator.clock_ne_three (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) (hS : IsIndicator S Z)
    (ha : N.term.IsTrajectory X.1 Y.1 a) (h0 : (N.operator (pathForm a)).toLinearMap.index ≤ 0) :
    N.cylinder.clock (k := .inr 0) S 3 4 (pathForm a) ≠ 3 := by
  refine (clock_pathForm S 3 4 a).trans_ne ?_
  simp only [eq_of_index_operator_nonpos hE hN ha h0, hS.function_eq]
  rcases indicator_eq_zero_or_self Z (1 : N.CriticalClass → ℝ) ⟦X⟧ with h1 | h1
  · rw [clock_eq_zero fun _ _ => h1]
    norm_num
  · intro h2
    linarith [le_clock (ρ := 3) (R := 4) (by norm_num) fun _ _ _ => h1]

private theorem isCondition_clock (S : SliceTerm N.bundle) :
    N.bundle.cylinder.theory.IsCondition fun (_ : Unit) A =>
      N.cylinder.clock (k := .inr 0) S 3 4 A - 3 :=
  (N.cylinder.isCondition_clock (k := .inr 0) S (by norm_num) Unit).comp
    (f := fun p => p.2 - 3) (contDiff_snd.sub contDiff_const)

/-- **The trajectories at which a clock shows three** are regular. -/
private theorem isRegularOn_clock (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) (hS : IsIndicator S Z) :
    (N.family Unit).IsRegularOn N.cylinder
      (fun _ A => N.cylinder.clock (k := .inr 0) S 3 4 A - 3) univ (-1) where
  isCylindrical := hN.isCylindrical
  isCondition := isCondition_clock S
  isCompact := isCompact_univ
  isRegularTo x z hz L hL _ hi := by
    have hM : N.IsMorse := hN.isMorse (.inl 0)
    obtain ⟨s, t', rfl⟩ : ∃ s t', x = limits s t' := ⟨x (.inl 0), x (.inr 0), funext fun k => by
      rcases k with k | k <;> rw [Subsingleton.elim k 0] <;> rfl⟩
    obtain ⟨X, rfl⟩ := Quotient.exists_rep s
    obtain ⟨Y, a, -, ha, -, h1, L', hL', -, h2⟩ := exists_isTrajectory_of_mem hE hM
      (isCondition_clock S) ⟨hz.1, hz.2.1⟩
    rw [hL.eq hL', h2] at hi
    exact absurd (sub_eq_zero.1 h1) (hS.clock_ne_three hE hN ha (by linarith))
  isRegularTo_neg x z hz L hL hF hi :=
    hN.isRegularTo x z ⟨hz.1, hz.2.1⟩ L hL hF (hi.trans (by norm_num))

/-- Trajectories at which a clock shows three have dimension zero. -/
private theorem mem_solutions_ofDimension (hE : finrank ℝ E = 3) (hM : N.IsMorse)
    {s t : N.CriticalClass} (hX : ⟦X⟧ = s) (hY : ⟦Y⟧ = t) (ha : N.term.IsTrajectory X.1 Y.1 a)
    (h1 : (N.operator (pathForm a)).toLinearMap.index = 1)
    (h3 : N.cylinder.clock (k := .inr 0) S 3 4 (pathForm a) = 3) :
    ((), pathForm a) ∈ ((N.family Unit).problem fun _ A =>
      N.cylinder.clock (k := .inr 0) S 3 4 A - 3).solutions (N.cylinder.ofDimension
        ((N.family Unit).problem fun _ A => N.cylinder.clock (k := .inr 0) S 3 4 A - 3)
          (limits s t) 0) := by
  subst hX hY
  have h4 := (pathForm_mem_solutions hE ha).1
  have h5 := hasDimension_pathForm hE hM (isCondition_clock S) ha
  rw [h1, sub_self] at h5
  exact ⟨⟨h4.isField, h4.equation_eq_zero, sub_eq_zero.2 h3⟩, pathForm_mem_withLimits hE ha, h5⟩

/-- **Trajectories at which a clock shows three** are close to one of them, after gauge
transformations and for a subsequence. -/
private theorem exists_subsequence (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) (hS : IsIndicator S Z)
    {a : ℕ → ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s t : N.CriticalClass}
    (ha : ∀ n, ((), pathForm (a n)) ∈ ((N.family Unit).problem fun _ A =>
      N.cylinder.clock (k := .inr 0) S 3 4 A - 3).solutions (N.cylinder.ofDimension
        ((N.family Unit).problem fun _ A => N.cylinder.clock (k := .inr 0) S 3 4 A - 3)
          (limits s t) 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (X Y : {B // N.term.IsCritical B}) (b : _), ⟦X⟧ = s ∧ ⟦Y⟧ = t ∧
      N.term.IsTrajectory X.1 Y.1 b ∧ ∀ δ > 0, ∀ᶠ n in atTop, ∃ g ∈ N.bundle.cylinder.gaugeGroup,
        ∀ p, ‖N.bundle.cylinder.gaugeTransform g (pathForm (a (φ n))) p - pathForm b p‖ ≤ δ := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  have := hM.connectedSpace
  obtain ⟨X, rfl⟩ := Quotient.exists_rep s
  obtain ⟨φ, hφ, z, hz, -, -, hc⟩ := (isRegularOn_clock hE hN hS).exists_tendsto le_rfl
    (fun k => by rcases k with k | k <;> exact hM) N.hasIndexStep.prod
    N.exists_time_pos (by rw [finrank_self]; norm_num) fun n => ⟨ha n, mem_univ _⟩
  obtain ⟨Y, b, hY, hb, ⟨u, hu, hub⟩, -⟩ := exists_isTrajectory_of_mem hE hM (isCondition_clock S)
    ⟨hz.1, hz.2.1⟩
  refine ⟨φ, hφ, X, Y, b, rfl, hY, hb, fun δ hδ => ?_⟩
  filter_upwards [hc (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)] with n ⟨g, hg, hn⟩
  refine ⟨g * u, mul_mem hg hu, fun p => ?_⟩
  rw [QuaternionBundle.gaugeTransform_mul hg hu, ← hub,
    QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hu.2 p)]
  have h1 := hn.enorm_le p (notMem_empty p)
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ.le] at h1

/-- **Transitions along trajectories** of index at most one take a bounded time. -/
theorem exists_forall_isTransition (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) {S₀ : SliceTerm N.bundle}
    {s t : N.CriticalClass} (hS₀ : N.IsClock S₀ t) (hS : IsIndicator S Z) :
    ∃ r : ℝ, ∀ (X Y : {B // N.term.IsCritical B}) a, ⟦X⟧ = s → ⟦Y⟧ = t →
      N.term.IsTrajectory X.1 Y.1 a → (N.operator (pathForm a)).toLinearMap.index ≤ 1 →
        IsTransition r (Z.indicator 1 s) (Z.indicator 1 t) fun τ => S.function (a τ) := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  have := hM.connectedSpace
  by_contra! h
  choose X Y a hX hY ha h1 h using fun n : ℕ => h n
  by_cases hst : s = t
  · have h2 := (h1 1).lt_of_ne (index_operator_ne_one hE hM ((hX 1).trans (hst.trans (hY 1).symm))
      (ha 1))
    have h3 (τ : ℝ) : S.function (a 1 τ) = Z.indicator 1 s := by
      rw [eq_of_index_operator_nonpos hE hN (ha 1) (Int.lt_add_one_iff.1 h2), hS.function_eq, hX]
    refine h 1 ?_
    simp only [h3, ← hst]
    refine ⟨continuous_const, fun _ => ?_, 0, fun _ _ => rfl, fun _ _ => rfl⟩
    simpa using abs_indicator_le Z s
  have h2 (n : ℕ) := index_operator_eq_one hE hN (ha n)
    (fun h0 => hst ((hX n).symm.trans (h0.trans (hY n)))) (h1 n)
  have h3 (n : ℕ) : ∃ τ, N.cylinder.clock (k := .inr 0) S₀ 3 4
      (pathForm fun θ => a n (θ + τ)) = 3 := by
    obtain ⟨δ, hδ, r, hr⟩ := exists_forall_isTransition_of_close hE (ha n) hS₀.isIndicator
    have h3 := hr (a n) (ha n).isFlowLine.isConnectionPath 1 (one_mem _) fun p => by
      rw [QuaternionBundle.gaugeTransform_one, sub_self, norm_zero]
      exact hδ.le
    rw [hX, hY, indicator_of_mem (show s ∈ ({t}ᶜ : Set N.CriticalClass) from hst),
      indicator_of_notMem (by simp)] at h3
    obtain ⟨τ, hτ⟩ := h3.exists_clock_eq (ρ := 3) (R := 4) (x := 3) (by norm_num) (by norm_num)
      (by norm_num)
    refine ⟨τ - 1, (clock_pathForm S₀ 3 4 _).trans (Eq.trans ?_ hτ)⟩
    exact congrArg (clock 3 4) (funext fun t => congrArg (fun t => S₀.function (a n t)) (by ring))
  choose τ hτ using h3
  obtain ⟨φ, hφ, X', Y', b, hX', hY', hb, hc⟩ := exists_subsequence hE hN hS₀.isIndicator fun n =>
    mem_solutions_ofDimension hE hM (hX n) (hY n) ((ha n).comp_add (τ n))
      ((index_operator_translate hE hM.isRegular (ha n) (τ n)).trans (h2 n)) (hτ n)
  obtain ⟨δ, hδ, r, hr⟩ := exists_forall_isTransition_of_close hE hb hS
  obtain ⟨n, ⟨g, hg, hn⟩, hn'⟩ := ((hc δ hδ).and ((tendsto_natCast_atTop_atTop.comp
    hφ.tendsto_atTop).eventually_ge_atTop r)).exists
  have h4 := ((hr _ ((ha (φ n)).comp_add (τ (φ n))).isFlowLine.isConnectionPath g hg hn).comp_add
    (-τ (φ n))).mono (r' := φ n) hn'
  rw [hX', hY'] at h4
  exact h (φ n) (by simpa only [neg_add_cancel_right] using h4)

end SliceDatum

end FurtherProofs.Orbifold
