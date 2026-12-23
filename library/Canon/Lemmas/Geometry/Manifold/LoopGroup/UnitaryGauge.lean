/-
Gauge fixing of Sobolev connections on the circle with skew-adjoint values.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.UnitaryEquation
import Canon.Lemmas.Analysis.SobolevCircle.ValuedRegularity

/-!
# Connections on the circle are gauge equivalent to constants

Let `A` be a finite-dimensional C⋆-algebra and `s > 1/2`.  A connection of class `H^(s-1)` with
skew-adjoint values is the transform of a constant skew-adjoint `ξ`, of norm at most `2 π / T`,
under a unitary gauge transformation `g` of class `H^s`: `g' = g ξ - a g`.  The parallel transport
`g 0 * exp (t ξ) * g(t)⁻¹` does not depend on the choice of `(g, ξ)`.

The equation being linear, interpolation bounds the norm of `g` by that of `a`; the solutions for
the truncations of `a`, given by the classical equation, so have a convergent subsequence.

## Main definitions

* `LoopGauge.IsConstantGauge`: the equation `g' = g ξ - a g`.

## Main results

* `LoopGauge.exists_isConstantGauge`: existence.
* `LoopGauge.exists_subseq_isConstantGauge`: compactness.
* `LoopGauge.star_mul_eq`, `LoopGauge.transport_eq`: uniqueness.
-/

open Filter Function Topology NormedSpace SobolevCircle
open scoped ContDiff Real

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {T : ℝ} [hT : Fact (0 < T)]
  {r s : ℝ}

/-- An order above one half bounds itself. -/
theorem abs_self_le (hs : 1 / 2 < s) : |s| ≤ s :=
  abs_le.2 ⟨by linarith, le_rfl⟩

/-- An order above one half bounds the preceding one. -/
theorem abs_sub_one_le (hs : 1 / 2 < s) : |s - 1| ≤ s :=
  abs_le.2 ⟨by linarith, by linarith⟩

variable (A) in
/-- The multiplication as a bilinear map. -/
abbrev mulMap : A →L[ℝ] A →L[ℝ] A :=
  ContinuousLinearMap.mul ℝ A

variable (A) in
/-- The star as a real linear map. -/
def starMap : A →L[ℝ] A :=
  (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap

omit [FiniteDimensional ℝ A] in
/-- The star map is the star. -/
@[simp] theorem starMap_apply (x : A) : starMap A x = star x := rfl

/-- The gauge transformation `g` takes the constant connection `ξ` to `a`. -/
def IsConstantGauge (T : ℝ) [Fact (0 < T)] (hs : 1 / 2 < s) (g : Vec A s) (ξ : A)
    (a : Vec A (s - 1)) : Prop :=
  Vec.deriv T g =
    Vec.incl (sub_le_self s zero_le_one)
        (Vec.bilin (mulMap A) hs (abs_self_le hs) g (Vec.const T ξ)) -
      Vec.bilin (mulMap A).flip hs (abs_sub_one_le hs) g a

/-- The equation in a lower order. -/
theorem incl_rhs_eq (hr : 1 / 2 < r) (hs : 1 / 2 < s) (h : r ≤ s) (h1 : s - 1 ≤ r)
    (h1' : |s - 1| ≤ r) (g : Vec A s) (ξ : A) (a : Vec A (s - 1)) :
    Vec.incl (sub_le_self s zero_le_one)
        (Vec.bilin (mulMap A) hs (abs_self_le hs) g (Vec.const T ξ)) -
      Vec.bilin (mulMap A).flip hs (abs_sub_one_le hs) g a =
    Vec.incl h1 (Vec.bilin (mulMap A) hr (abs_self_le hr) (Vec.incl h g)
        (Vec.const T ξ)) -
      Vec.bilin (mulMap A).flip hr h1' (Vec.incl h g) a := by
  have hrs : |r| ≤ s := (abs_self_le hr).trans h
  rw [Vec.bilin_incl _ hs hr (abs_sub_one_le hs) h1', Vec.bilin_incl _ hs hr hrs,
    ← Vec.incl_const T h, ← Vec.incl_bilin _ hs hrs (abs_self_le hs) h, Vec.incl_incl]

/-- The values of the truncations of a connection with skew-adjoint values are skew-adjoint. -/
theorem star_vals_truncate (hr : 1 / 2 < r) {a : Vec A s} (ha : Vec.map (starMap A) a = -a)
    (N : ℕ) (x : AddCircle T) : star (Vec.vals hr (Vec.truncate N a : Vec A r) x) =
      -Vec.vals hr (Vec.truncate N a : Vec A r) x := by
  have hc : Vec.map (starMap A) (Vec.truncate N a : Vec A r) =
      -(Vec.truncate N a : Vec A r) := by
    rw [Vec.map_truncate, ha, map_neg]
  have h := congrArg (fun c : Vec A r => Vec.vals (T := T) hr c x) hc
  simpa using h

/-- Gauge fixing of a smooth connection to a prescribed constant with the same monodromy. -/
theorem exists_isConstantGauge_of_exp_eq (hs : 1 / 2 < s) (hsr : s ≤ r) (h1 : 1 / 2 < r - 1)
    (b : Vec A (r - 1)) (hfd : ContDiff ℝ ∞ fun t : ℝ => Vec.vals (T := T) h1 b t)
    (hskew : ∀ x : AddCircle T, star (Vec.vals h1 b x) = -Vec.vals h1 b x) {h : ℝ → A}
    (hh0 : h 0 = 1) (hhu : ∀ t, h t ∈ unitary A)
    (hhd : ∀ t, HasDerivAt h (h t * Vec.vals h1 b (t : AddCircle T)) t) {ξ : A}
    (hξ : star ξ = -ξ) (hξT : exp (T • ξ) = h T) :
    ∃ g : Vec A s, (∀ x : AddCircle T, Vec.vals hs g x ∈ unitary A) ∧
      Vec.vals hs g (0 : AddCircle T) = 1 ∧
      IsConstantGauge T hs g ξ (Vec.incl (sub_le_sub_right hsr 1) b) ∧
      ∀ t : ℝ, exp (t • ξ) * star (Vec.vals hs g (t : AddCircle T)) = h t := by
  have hr : 1 / 2 < r := by linarith
  set f : ℝ → A := fun t => Vec.vals (T := T) h1 b t with hf
  have hh : ContDiff ℝ ∞ h := by
    refine contDiff_infty.2 fun k => ?_
    induction k with
    | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hhd t).continuousAt)
    | succ k ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hhd t).differentiableAt, by simp, ?_⟩
      rw [funext fun t => (hhd t).deriv]
      exact ih.mul (contDiff_infty.1 hfd k)
  have hperh : ∀ t, h (t + T) = h T * h t := by
    have hd : ∀ u, HasDerivAt (fun v => star (h T) * h (v + T) * star (h v)) 0 u := fun u => by
      refine ((((hhd (u + T)).comp_add_const u T).const_mul (star (h T))).mul
        (hhd u).star).congr_deriv ?_
      simp [hskew, mul_assoc]
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv) t 0
    simp only [zero_add, hh0, star_one, mul_one, (Unitary.mem_iff.1 (hhu T)).1] at hconst
    calc h (t + T) = h T * (star (h T) * h (t + T) * star (h t)) * h t := by
          simp only [mul_assoc, (Unitary.mem_iff.1 (hhu t)).1, mul_one]
          rw [← mul_assoc, (Unitary.mem_iff.1 (hhu T)).2, one_mul]
      _ = h T * h t := by rw [hconst, mul_one]
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  set q : ℝ → A := fun t => star (h t) * exp (t • ξ) with hq
  have hqd : ContDiff ℝ ∞ q := ((starL' ℝ : A ≃L[ℝ] A).contDiff.comp hh).mul
    ((contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt).comp
      (contDiff_id.smul contDiff_const))
  have hqper : Periodic q T := fun t => by
    simp only [hq]
    rw [hperh, star_mul, mul_assoc, add_comm t, add_smul,
      exp_add_of_commute (((Commute.refl ξ).smul_left T).smul_right t), hξT,
      ← mul_assoc (star (h T)),
      (Unitary.mem_iff.1 (hhu T)).1, one_mul]
  obtain ⟨g, hg⟩ := Vec.exists_vals_eq hqd hqper hr
  have hqu : ∀ t, q t ∈ unitary A := fun t => by
    refine mul_mem (Unitary.star_mem (hhu t)) (UnitaryEquation.mem_unitary_of_mul_star_eq_one ?_)
    rw [UnitaryEquation.star_exp_mul_exp hξ, ← exp_add_of_commute
      (((Commute.refl ξ).smul_left t).smul_right (-t)), ← add_smul, add_neg_cancel, zero_smul,
      exp_zero]
  have hval : ∀ t : ℝ, Vec.vals hs (Vec.incl hsr g) (t : AddCircle T) = q t := fun t => by
    rw [Vec.vals_incl hs hr, hg]
  have hgu : ∀ x : AddCircle T, Vec.vals hs (Vec.incl hsr g) x ∈ unitary A := fun x =>
    QuotientAddGroup.induction_on x fun t => by rw [hval t]; exact hqu t
  refine ⟨Vec.incl hsr g, hgu, (hval 0).trans (by simp [hq, hh0]), ?_, fun t => ?_⟩
  rotate_left
  · rw [hval, hq, star_mul, star_star, UnitaryEquation.star_exp_mul_exp hξ, ← mul_assoc,
      ← exp_add_of_commute (((Commute.refl ξ).smul_left t).smul_right (-t)), ← add_smul,
      add_neg_cancel, zero_smul, exp_zero, one_mul]
  have key : Vec.deriv T g =
      Vec.incl (sub_le_self r zero_le_one)
          (Vec.bilin (mulMap A) hr (abs_self_le hr) g (Vec.const T ξ)) -
        Vec.bilin (mulMap A).flip hr (abs_sub_one_le hr) g b :=
    Vec.ext_vals (T := T) h1 fun x => QuotientAddGroup.induction_on x fun t => by
      have hd : HasDerivAt q (q t * ξ - f t * q t) t := by
        refine ((hhd t).star.mul (hasDerivAt_exp_smul_const ξ t)).congr_deriv ?_
        simp [hq, hf, hskew, mul_assoc]
        abel
      rw [map_sub, ContinuousMap.sub_apply, Vec.vals_incl h1 hr, Vec.vals_bilin _ _ _ hr,
        Vec.vals_bilin _ _ _ h1, Vec.vals_const]
      simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, hg]
      exact (Vec.hasDerivAt_vals h1 hr g t).unique (hd.congr_of_eventuallyEq
        (Eventually.of_forall hg))
  have hsr1 : |s - 1| ≤ r := (abs_sub_one_le hs).trans hsr
  have hs2 : |s| ≤ r := (abs_self_le hs).trans hsr
  have h := congrArg (Vec.incl (sub_le_sub_right hsr 1)) key
  rw [← Vec.deriv_incl T hsr, map_sub, Vec.incl_incl,
    Vec.incl_bilin _ hr hsr1 (abs_sub_one_le hr)] at h
  unfold IsConstantGauge
  rw [h, Vec.bilin_incl _ hr hs hs2, Vec.bilin_incl _ hr hs hsr1,
    ← Vec.incl_const T hsr, ← Vec.incl_bilin _ hr hs2 (abs_self_le hr) hsr, Vec.incl_incl]

/-- **Smooth connections.** A connection with smooth skew-adjoint values, for which `h` solves
`h' = h a`, is gauge equivalent to a constant of norm at most `2 π / T`, and `h` is the transport
of the gauge transformation. -/
theorem exists_isConstantGauge_of_solution (hs : 1 / 2 < s) (hsr : s ≤ r) (h1 : 1 / 2 < r - 1)
    (b : Vec A (r - 1)) (hfd : ContDiff ℝ ∞ fun t : ℝ => Vec.vals (T := T) h1 b t)
    (hskew : ∀ x : AddCircle T, star (Vec.vals h1 b x) = -Vec.vals h1 b x) {h : ℝ → A}
    (hh0 : h 0 = 1) (hhu : ∀ t, h t ∈ unitary A)
    (hhd : ∀ t, HasDerivAt h (h t * Vec.vals h1 b (t : AddCircle T)) t) :
    ∃ (g : Vec A s) (ξ : A), star ξ = -ξ ∧ ‖ξ‖ ≤ 2 * π / T ∧
      (∀ x : AddCircle T, Vec.vals hs g x ∈ unitary A) ∧
      Vec.vals hs g (0 : AddCircle T) = 1 ∧
      IsConstantGauge T hs g ξ (Vec.incl (sub_le_sub_right hsr 1) b) ∧
      ∀ t : ℝ, exp (t • ξ) * star (Vec.vals hs g (t : AddCircle T)) = h t := by
  obtain ⟨X, hX, hXn, hXe⟩ := UnitaryEquation.exists_exp_eq (hhu T)
  have hξ : star (T⁻¹ • X) = -(T⁻¹ • X) := by rw [star_smul, hX, star_trivial, smul_neg]
  obtain ⟨g, hg⟩ := exists_isConstantGauge_of_exp_eq hs hsr h1 b hfd hskew hh0 hhu hhd hξ
    (by rw [smul_smul, mul_inv_cancel₀ hT.out.ne', one_smul, hXe])
  refine ⟨g, T⁻¹ • X, hξ, ?_, hg⟩
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hT.out.le, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hXn hT.out.le

/-- **A priori bound.** A unitary gauge transformation to a bounded constant is bounded. -/
theorem exists_norm_le (hs : 1 / 2 < s) (R : ℝ) :
    ∃ B, ∀ (g : Vec A s) (ξ : A) (a : Vec A (s - 1)), ‖a‖ ≤ R → ‖ξ‖ ≤ R →
      (∀ x : AddCircle T, Vec.vals hs g x ∈ unitary A) → IsConstantGauge T hs g ξ a →
      ‖g‖ ≤ B := by
  obtain ⟨r, hr, h1, hrs⟩ : ∃ r, 1 / 2 < r ∧ |s - 1| ≤ r ∧ r < s := by
    have hlt : max (1 / 2) |s - 1| < s := max_lt hs (abs_lt.2 ⟨by linarith, by linarith⟩)
    exact ⟨(max (1 / 2) |s - 1| + s) / 2, by linarith [le_max_left (1 / 2) |s - 1|],
      by linarith [le_max_right (1 / 2) |s - 1|], by linarith⟩
  have h1' : s - 1 ≤ r := (le_abs_self _).trans h1
  have hs0 : (0 : ℝ) ≤ s := by linarith
  set i₁ : Vec A r →L[ℝ] Vec A (s - 1) := Vec.incl h1'
  set B₁ : Vec A r →L[ℝ] Vec A r →L[ℝ] Vec A r :=
    Vec.bilin (mulMap A) hr (abs_self_le hr)
  set B₂ : Vec A r →L[ℝ] Vec A (s - 1) →L[ℝ] Vec A (s - 1) :=
    Vec.bilin (mulMap A).flip hr h1
  set c : A →L[ℝ] Vec A r := Vec.const T
  set K := ‖i₁‖ * (‖B₁‖ * (‖c‖ * |R|)) + ‖B₂‖ * |R|
  obtain ⟨C, hC, hnorm⟩ := Vec.exists_norm_le_deriv (V := A) T hs0
  obtain ⟨C₀, hC₀, hzero⟩ := Vec.exists_norm_incl_zero_le (V := A) (T := T) hs
  have hK : 0 ≤ K := by positivity
  obtain ⟨Ce, hCe, hint⟩ := Vec.exists_norm_incl_le (V := A) hrs hs0
    (ε := 1 / (2 * (C * K + 1))) (by positivity)
  refine ⟨2 * (C * (K * (Ce * C₀) + C₀)), fun g ξ a ha hξ hu heq => ?_⟩
  have hv : ‖Vec.vals (T := T) hs g‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
    obtain hA | hA := subsingleton_or_nontrivial A
    · simp [Subsingleton.elim (Vec.vals hs g x) 0]
    · exact (CStarRing.norm_of_mem_unitary (hu x)).le
  have hg0 : ‖Vec.incl hs0 g‖ ≤ C₀ :=
    (hzero g).trans (mul_le_of_le_one_right hC₀ hv)
  have hd : ‖Vec.deriv T g‖ ≤ K * ‖Vec.incl hrs.le g‖ := by
    rw [heq, incl_rhs_eq hr hs hrs.le h1' h1, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (i₁.le_opNorm _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((B₁.le_opNorm₂ _ _).trans ?_) (norm_nonneg _)
      rw [mul_assoc, mul_assoc ‖B₁‖]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B₁)
      rw [mul_comm ‖Vec.incl hrs.le g‖]
      refine mul_le_mul_of_nonneg_right ((c.le_opNorm ξ).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (hξ.trans (le_abs_self R)) (norm_nonneg c)
    · refine (B₂.le_opNorm₂ _ _).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha.trans (le_abs_self R)) (norm_nonneg B₂)) (norm_nonneg _)
  have hε : C * K * (1 / (2 * (C * K + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hC hK]
  have h := hnorm g
  have h' : ‖g‖ ≤ C * (K * (1 / (2 * (C * K + 1)) * ‖g‖ + Ce * C₀) + C₀) := by
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add (hd.trans (mul_le_mul_of_nonneg_left
      ((hint g).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg0 hCe))) hK)) hg0) hC)
  nlinarith [mul_le_mul_of_nonneg_right hε (norm_nonneg g)]

/-- The right hand side of the equation is continuous. -/
theorem continuous_rhs (hr : 1 / 2 < r) (h1 : |s - 1| ≤ r) (h1' : s - 1 ≤ r) :
    Continuous fun z : (Vec A r × A) × Vec A (s - 1) =>
      Vec.incl h1' (Vec.bilin (mulMap A) hr (abs_self_le hr) z.1.1
        (Vec.const T z.1.2)) -
        Vec.bilin (mulMap A).flip hr h1 z.1.1 z.2 := by
  refine Continuous.sub ((Vec.incl h1').continuous.comp (Continuous.clm_apply ?_ ?_))
    (Continuous.clm_apply ?_ continuous_snd)
  · exact (Vec.bilin (mulMap A) hr (abs_self_le hr)).continuous.comp
      (continuous_fst.comp continuous_fst)
  · exact (Vec.const (V := A) (s := r) T).continuous.comp (continuous_snd.comp continuous_fst)
  · exact (Vec.bilin (mulMap A).flip hr h1).continuous.comp
      (continuous_fst.comp continuous_fst)

/-- **Compactness.** Unitary gauge transformations to bounded constants of a convergent sequence
of connections have a subsequence whose values converge to those of one for the limit. -/
theorem exists_subseq_isConstantGauge (hs : 1 / 2 < s) {R : ℝ} {g : ℕ → Vec A s} {ξ : ℕ → A}
    {a : ℕ → Vec A (s - 1)} {a₀ : Vec A (s - 1)} (hξ : ∀ N, ‖ξ N‖ ≤ R)
    (hu : ∀ N (x : AddCircle T), Vec.vals hs (g N) x ∈ unitary A)
    (heq : ∀ N, IsConstantGauge T hs (g N) (ξ N) (a N)) (hlim : Tendsto a atTop (𝓝 a₀)) :
    ∃ (φ : ℕ → ℕ) (b : Vec A s) (ξ₀ : A), StrictMono φ ∧ ‖ξ₀‖ ≤ R ∧
      Tendsto (ξ ∘ φ) atTop (𝓝 ξ₀) ∧ IsConstantGauge T hs b ξ₀ a₀ ∧
      ∀ x : AddCircle T,
        Tendsto (fun N => Vec.vals hs (g (φ N)) x) atTop (𝓝 (Vec.vals hs b x)) := by
  obtain ⟨Ra, hRa⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_norm_le
  obtain ⟨B, hB⟩ := exists_norm_le (A := A) (T := T) hs (max Ra R)
  have hgB : ∀ N, ‖g N‖ ≤ B := fun N => hB _ _ _
    ((hRa _ ⟨N, rfl⟩).trans (le_max_left _ _)) ((hξ N).trans (le_max_right _ _)) (hu N) (heq N)
  obtain ⟨r, hr, h1, hrs⟩ : ∃ r, 1 / 2 < r ∧ |s - 1| ≤ r ∧ r < s := by
    have hlt : max (1 / 2) |s - 1| < s := max_lt hs (abs_lt.2 ⟨by linarith, by linarith⟩)
    exact ⟨(max (1 / 2) |s - 1| + s) / 2, by linarith [le_max_left (1 / 2) |s - 1|],
      by linarith [le_max_right (1 / 2) |s - 1|], by linarith⟩
  have h1' : s - 1 ≤ r := (le_abs_self _).trans h1
  obtain ⟨g', φ, hφ, hgφ⟩ := Vec.exists_tendsto_incl (a := g) hrs hgB
  have : ProperSpace A := FiniteDimensional.proper ℝ A
  obtain ⟨ξ', hξ', ψ, hψ, hξψ⟩ :=
    (isCompact_closedBall (0 : A) R).tendsto_subseq (x := ξ ∘ φ)
      fun N => mem_closedBall_zero_iff.2 (hξ _)
  have hgψ := hgφ.comp hψ.tendsto_atTop
  have hsub := hlim.comp (hφ.comp hψ).tendsto_atTop
  set c := Vec.incl h1' (Vec.bilin (mulMap A) hr (abs_self_le hr) g'
    (Vec.const T ξ')) - Vec.bilin (mulMap A).flip hr h1 g' a₀ with hc
  have hrhs := ((continuous_rhs (T := T) hr h1 h1').tendsto ((g', ξ'), a₀)).comp
    ((hgψ.prodMk_nhds hξψ).prodMk_nhds hsub)
  have heq' : Vec.deriv T g' = Vec.incl (sub_le_sub_right hrs.le 1) c := by
    refine tendsto_nhds_unique (((Vec.deriv T).continuous.tendsto g').comp hgψ) ?_
    refine (((Vec.incl (sub_le_sub_right hrs.le 1)).continuous.tendsto c).comp hrhs).congr
      fun N => ?_
    simp only [Function.comp_apply]
    rw [Vec.deriv_incl, heq, incl_rhs_eq hr hs hrs.le h1' h1]
  obtain ⟨b, hb⟩ := Vec.exists_incl_eq T hrs.le g' c heq'
  refine ⟨φ ∘ ψ, b, ξ', hφ.comp hψ, mem_closedBall_zero_iff.1 hξ', hξψ, ?_, fun x => ?_⟩
  · refine Vec.incl_injective (sub_le_sub_right hrs.le 1) ?_
    rw [← Vec.deriv_incl T hrs.le, hb, heq', incl_rhs_eq hr hs hrs.le h1' h1, hb]
  · rw [← Vec.vals_incl hr hs hrs.le, hb]
    refine ((((continuous_eval_const x).comp (Vec.vals hr).continuous).tendsto g').comp hgψ).congr
      fun N => ?_
    exact Vec.vals_incl hr hs hrs.le _ x

/-- **Gauge fixing.** A connection of class `H^(s-1)` with skew-adjoint values is gauge equivalent
to a constant of norm at most `2 π / T` by a unitary gauge transformation of class `H^s` that is
one at zero. -/
theorem exists_isConstantGauge (hs : 1 / 2 < s) (a : Vec A (s - 1))
    (ha : Vec.map (starMap A) a = -a) :
    ∃ (g : Vec A s) (ξ : A), star ξ = -ξ ∧ ‖ξ‖ ≤ 2 * π / T ∧
      (∀ x : AddCircle T, Vec.vals hs g x ∈ unitary A) ∧
      Vec.vals hs g (0 : AddCircle T) = 1 ∧ IsConstantGauge T hs g ξ a := by
  have h1 : 1 / 2 < max s 2 - 1 := by linarith [le_max_right s 2]
  have hN : ∀ N, ∃ (g : Vec A s) (ξ : A), star ξ = -ξ ∧ ‖ξ‖ ≤ 2 * π / T ∧
      (∀ x : AddCircle T, Vec.vals hs g x ∈ unitary A) ∧
      Vec.vals hs g (0 : AddCircle T) = 1 ∧ IsConstantGauge T hs g ξ (Vec.truncate N a) :=
    fun N => by
    have hfd := Vec.contDiff_vals_truncate (T := T) h1 N a
    obtain ⟨h, hh0, hhu, hhd⟩ := UnitaryEquation.exists_solution hfd.continuous
      (fun t => star_vals_truncate h1 ha N (t : AddCircle T))
    obtain ⟨g, ξ, hξ, hξn, hu, hg0, heq, -⟩ := exists_isConstantGauge_of_solution hs
      (le_max_left s 2) h1 _ hfd (star_vals_truncate h1 ha N) hh0 hhu hhd
    rw [Vec.incl_truncate] at heq
    exact ⟨g, ξ, hξ, hξn, hu, hg0, heq⟩
  choose g ξ hξ hξn hu hg0 heq using hN
  obtain ⟨φ, b, ξ', -, hξ', hξφ, heq', hval⟩ :=
    exists_subseq_isConstantGauge hs hξn hu heq (Vec.tendsto_truncate a)
  refine ⟨b, ξ', ?_, hξ', fun x => ?_, ?_, heq'⟩
  · exact tendsto_nhds_unique ((continuous_star.tendsto ξ').comp hξφ)
      (hξφ.neg.congr fun N => (hξ _).symm)
  · exact UnitaryEquation.mem_unitary_of_mul_star_eq_one (tendsto_nhds_unique
      ((hval x).mul (hval x).star)
      (tendsto_const_nhds.congr fun N => (Unitary.mem_iff.1 (hu _ x)).2.symm))
  · exact tendsto_nhds_unique (hval 0) (tendsto_const_nhds.congr fun N => (hg0 _).symm)

/-- **Comparison of two gauge fixings.** If `g₁`, `g₂` take the constants `ξ₁`, `ξ₂` to the same
connection then `g₂⋆ g₁` solves the classical equation between the constants. -/
theorem star_mul_eq (hs : 1 / 2 < s) {g₁ g₂ : Vec A s} {ξ₁ ξ₂ : A} {a : Vec A (s - 1)}
    (ha : Vec.map (starMap A) a = -a) (hξ₂ : star ξ₂ = -ξ₂)
    (h₁ : IsConstantGauge T hs g₁ ξ₁ a) (h₂ : IsConstantGauge T hs g₂ ξ₂ a) (t : ℝ) :
    star (Vec.vals hs g₂ (t : AddCircle T)) * Vec.vals hs g₁ (t : AddCircle T) =
      exp ((-t) • ξ₂) * (star (Vec.vals hs g₂ (0 : AddCircle T)) *
        Vec.vals hs g₁ (0 : AddCircle T)) * exp (t • ξ₁) := by
  set M := mulMap A with hM
  set h := abs_self_le hs
  set h1 := abs_sub_one_le hs
  set u := Vec.map (starMap A) g₂ with hu
  set k := Vec.bilin M hs h u g₁ with hk
  set c := Vec.bilin M hs h u (Vec.bilin M hs h g₁ (Vec.const T ξ₁)) +
    Vec.bilin M.flip hs h g₁ (Vec.map (starMap A) (Vec.bilin M hs h g₂ (Vec.const T ξ₂))) with hc
  have hderiv : Vec.deriv T k = Vec.incl (sub_le_self s zero_le_one) c := by
    have hs2 : Vec.deriv T u = Vec.incl (sub_le_self s zero_le_one)
        (Vec.map (starMap A) (Vec.bilin M hs h g₂ (Vec.const T ξ₂))) + Vec.bilin M hs h1 u a := by
      rw [hu, Vec.deriv_map, h₂, map_sub, ← Vec.incl_map,
        Vec.map_bilin (B := M.flip) (B' := M) (P := starMap A) (Q := starMap A)
          (fun v w => by simp [hM]), ha,
        map_neg, sub_neg_eq_add]
    rw [hk, Vec.deriv_bilin T M hs h h1, h₁, hs2, map_sub, map_add,
      ← Vec.incl_bilin M hs h1 h, ← Vec.incl_bilin M.flip hs h1 h,
      Vec.bilin_bilin_comm (B := M.flip) (C := M) (B' := M) (C' := M.flip)
        (fun v w x => by simp [hM, mul_assoc]) hs h1 u g₁ a, hc, map_add]
    abel
  have hd : ∀ y : ℝ, HasDerivAt
      (fun z : ℝ => star (Vec.vals hs g₂ (z : AddCircle T)) * Vec.vals hs g₁ (z : AddCircle T))
      (star (Vec.vals hs g₂ (y : AddCircle T)) * Vec.vals hs g₁ (y : AddCircle T) * ξ₁ -
        ξ₂ * (star (Vec.vals hs g₂ (y : AddCircle T)) * Vec.vals hs g₁ (y : AddCircle T))) y := by
    intro y
    refine ((Vec.hasDerivAt_vals_of_deriv_eq_incl hs hderiv y).congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [hk, hu, hM])).congr_deriv ?_
    simp [hc, hu, hM, hξ₂, mul_assoc]
    abel
  exact UnitaryEquation.eq_exp_mul_mul_exp hd t

/-- **Parallel transport does not depend on the gauge fixing.** -/
theorem transport_eq (hs : 1 / 2 < s) {g₁ g₂ : Vec A s} {ξ₁ ξ₂ : A} {a : Vec A (s - 1)}
    (ha : Vec.map (starMap A) a = -a) (hξ₁ : star ξ₁ = -ξ₁) (hξ₂ : star ξ₂ = -ξ₂)
    (hu₁ : ∀ x : AddCircle T, Vec.vals hs g₁ x ∈ unitary A)
    (hu₂ : ∀ x : AddCircle T, Vec.vals hs g₂ x ∈ unitary A)
    (h₁ : IsConstantGauge T hs g₁ ξ₁ a) (h₂ : IsConstantGauge T hs g₂ ξ₂ a) (t : ℝ) :
    Vec.vals hs g₁ (0 : AddCircle T) * exp (t • ξ₁) * star (Vec.vals hs g₁ (t : AddCircle T)) =
      Vec.vals hs g₂ (0 : AddCircle T) * exp (t • ξ₂) *
        star (Vec.vals hs g₂ (t : AddCircle T)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hk := star_mul_eq hs ha hξ₂ h₁ h₂ t
  have h21 : Vec.vals hs g₁ (t : AddCircle T) = Vec.vals hs g₂ (t : AddCircle T) *
      (star (Vec.vals hs g₂ (t : AddCircle T)) * Vec.vals hs g₁ (t : AddCircle T)) := by
    rw [← mul_assoc, (Unitary.mem_iff.1 (hu₂ _)).2, one_mul]
  have hinv : exp (t • ξ₁) * exp ((-t) • ξ₁) = 1 := by
    rw [← exp_add_of_commute (((Commute.refl ξ₁).smul_left t).smul_right (-t)), ← add_smul,
      add_neg_cancel, zero_smul, exp_zero]
  rw [h21, hk]
  simp only [star_mul, star_star, UnitaryEquation.star_exp_mul_exp hξ₁,
    UnitaryEquation.star_exp_mul_exp hξ₂, neg_neg, ← mul_assoc]
  rw [mul_assoc (Vec.vals hs g₁ (0 : AddCircle T)), hinv, mul_one,
    (Unitary.mem_iff.1 (hu₁ _)).2, one_mul]

end LoopGauge
