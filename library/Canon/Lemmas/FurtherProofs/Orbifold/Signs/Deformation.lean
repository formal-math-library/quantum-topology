/-
Operators over a bordism which are deformed to complex linear ones.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Weight
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndFields
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RelativeOperators
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.TimeProducts
import Canon.Lemmas.FurtherProofs.SingularSigns.SwitchedLines

/-!
# Deformations to complex linear operators

An operator on the forms over a four-orbifold changes to another one along a function.  If this
function changes in time, far out on an end, then the operator is glued from an operator over the
cylinder over this end and from one of the two.  With a self-dual two-form an operator is deformed
in this way to its complex linear part.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.withWeight`: operators with an exponential weight.
* `FurtherProofs.Orbifold.QuaternionBundle.switch`: operators which change along a function.
* `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.deform`: the deformation along a function.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsClock`: functions which are the time on the
  ends.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.line_transition_mem`: the limits over a cylinder.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.withWeight_mem`,
  `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.withWeight_mem`: the limits with a weight.
* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.switch_mem`: the limits of an operator which
  changes.
* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.isSplitting_switch_left`,
  `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.isSplitting_switch_right`: operators which
  change far out are glued.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm IsSplitting core imaginarySymbol)
open SingularInstanton (endTransition)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
/-- Constant functions are cut-offs. -/
theorem isBoundedCutoff_const (T : MetricFrame I M 4) (q : ℝ) : T.IsBoundedCutoff fun _ => q :=
  ⟨isSmoothFunction_const q, |q|, fun x => ⟨le_rfl, fun i => by
    rw [T.frameDeriv_fun_const, abs_zero]
    exact abs_nonneg q⟩⟩

/-- The transition is a step. -/
private theorem endTransition_eq : endTransition = PropertyP.stepCutoff (-1) := funext fun t => by
  rw [PropertyP.stepCutoff, neg_add_cancel, zero_sub, endTransition]

private theorem abs_endTransition_le (t : ℝ) : |endTransition t| ≤ 1 :=
  endTransition_eq ▸ PropertyP.abs_stepCutoff_le_one (-1) t

/-- The transition has a bounded derivative. -/
private theorem exists_deriv_endTransition_le : ∃ D, 1 ≤ D ∧ ∀ t, |deriv endTransition t| ≤ D := by
  obtain ⟨D, -, hD⟩ := PropertyP.exists_bound_deriv_stepCutoff
  exact ⟨max D 1, le_max_right _ _, fun t => endTransition_eq ▸ (hD (-1) t).trans (le_max_left _ _)⟩

theorem contDiff_endTransition : ContDiff ℝ ∞ endTransition :=
  endTransition_eq ▸ PropertyP.contDiff_stepCutoff (-1)

/-- The limits of a vector which changes in time. -/
theorem tendsto_transition {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {b : ℝ → A}
    {x y : A} (hb : ∀ t, b t = (1 - endTransition t) • x + endTransition t • y) :
    Tendsto b atBot (𝓝 y) ∧ Tendsto b atTop (𝓝 x) := by
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_le_atBot (-1)] with t ht
    rw [hb, endTransition, Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_smul,
      zero_add, one_smul]
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hb, endTransition, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, zero_smul,
      add_zero, one_smul]

/-- The limits of an operator over the cylinder whose term changes in time, with a weight. -/
theorem SliceDatum.line_transition_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J} {b : ℝ →ᵇ N.ZeroTerm}
    {β γ : N.ZeroTerm} (hb : ∀ t, b t = (1 - endTransition t) • β + endTransition t • γ) (δ : ℝ) :
    N.line (b - .const ℝ (δ • .id ℝ _)) ∈ N.lines (-1) (β - δ • .id ℝ _) (γ - δ • .id ℝ _) ∧
      N.line (b - .const ℝ (δ • .id ℝ _)) ∈ N.lines 1 (γ - δ • .id ℝ _) (β - δ • .id ℝ _) := by
  have h1 := tendsto_transition hb
  constructor
  · refine ⟨_, ?_, ?_, rfl⟩ <;> simp only [neg_one_mul]
    exacts [(h1.2.comp tendsto_neg_atBot_atTop).sub tendsto_const_nhds,
      (h1.1.comp tendsto_neg_atTop_atBot).sub tendsto_const_nhds]
  · refine ⟨_, ?_, ?_, rfl⟩ <;> simp only [one_mul]
    exacts [h1.1.sub tendsto_const_nhds, h1.2.sub tendsto_const_nhds]

namespace QuaternionBundle

variable (F) in
/-- The operator `exp φ L exp (-φ)` for an operator `L` with the principal part of the linearised
equations. -/
def withWeight {φ : M → ℝ} (hφ : T.IsExponent φ)
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  L - T.weightTerm imaginarySymbol hφ ∘L F.imaginaryForms.jetValue

omit [I.Boundaryless] in
/-- The weight one changes nothing. -/
theorem withWeight_zero {φ : M → ℝ} (hφ : T.IsExponent φ)
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    F.withWeight (hφ.const_mul 0) L = L := by
  refine ContinuousLinearMap.ext fun J => sub_eq_self.2 (Lp.ext ?_)
  filter_upwards [T.coeFn_weightTerm imaginarySymbol (hφ.const_mul 0) (F.imaginaryForms.jetValue J),
    Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h1 h2
  refine h1.trans (.trans (Finset.sum_eq_zero fun i _ => ?_) h2.symm)
  rw [hφ.frameDeriv_const_mul, zero_mul, zero_smul]

variable (F) in
/-- The operator which **changes along the function** `θ`: it is `L` where `θ = 0`, and `C` where
`θ = 1`. -/
def switch {θ : M → ℝ} (hθ : T.IsBoundedCutoff θ)
    (L C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  L - lpSmul (ImaginaryForm 4) hθ ∘L (L - C)

omit [I.Boundaryless] in
/-- An operator which changes in time depends continuously on the time. -/
theorem continuous_switch {τ : M → ℝ} (h : ∀ a : ℝ,
    T.IsBoundedCutoff fun x => endTransition (τ x + a))
    (L C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    Continuous fun a => F.switch (h a) L C := by
  obtain ⟨D, hD1, hD⟩ := exists_deriv_endTransition_le
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have h1 (s t : ℝ) : |endTransition s - endTransition t| ≤ D * |s - t| :=
    Convex.norm_image_sub_le_of_norm_deriv_le (f := endTransition) (s := univ)
      (fun t _ => (contDiff_endTransition.differentiable (by simp)).differentiableAt)
      (fun t _ => hD t) convex_univ (mem_univ t) (mem_univ s)
  have h2 : LipschitzWith D.toNNReal fun a => lpSmul (ImaginaryForm 4) (h a) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_eq_norm, Real.coe_toNNReal D hD0, Real.dist_eq]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f =>
        Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub (lpSmul (ImaginaryForm 4) (h a) f)
        (lpSmul (ImaginaryForm 4) (h b) f), coeFn_lpSmul (h a) f, coeFn_lpSmul (h b) f]
        with x e1 e2 e3
      rw [sub_apply, e1, Pi.sub_apply, e2, e3, ← sub_smul, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((h1 _ _).trans_eq ?_) (norm_nonneg _)
      rw [add_sub_add_left_eq_sub]
  exact continuous_const.sub (h2.continuous.clm_comp continuous_const)

/-- **The deformation** of an operator along the function `θ`: it is the operator where `θ = 0`, and
its complex linear part where `θ = 1`. -/
def TwoForm.deform (w : F.TwoForm) {θ : M → ℝ} (hθ : T.IsBoundedCutoff θ)
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  L - lpSmul (ImaginaryForm 4) hθ ∘L (L - w.complexPart L)

namespace Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
  {τ : M → ℝ} {c : κ → ℝ}

/-- The smooth function `τ` is the time on the ends, up to the constants `c`. -/
structure IsClock (τ : M → ℝ) (c : κ → ℝ) : Prop where
  contMDiff : IsSmoothFunction I τ
  apply_map (k : κ) (p : ℝ × (N k).Slice) : 0 < ε k * p.1 → τ ((W.endAt k).map p) = p.1 + c k

variable {W}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives of a function which is affine in the time far out on an end. -/
theorem frameDeriv_map {φ : M → ℝ} (hφ : IsSmoothFunction I φ) {k : κ} {a c R : ℝ}
    (h : ∀ p : ℝ × (N k).Slice, R < ε k * p.1 → φ ((W.endAt k).map p) = a * p.1 + c)
    {p : ℝ × (N k).Slice} (hR : R < ε k * p.1) (hp : p ∈ (W.endAt k).map.source) (i : Fin 4) :
    T.frameDeriv i φ ((W.endAt k).map p) = a * (Fin.cons 1 0 : Fin 4 → ℝ) i := by
  have h1 : φ ∘ (W.endAt k).map =ᶠ[𝓝 p] fun q => a * q.1 + c := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds hR]
      with q hq
    exact h q hq
  have h2 : IsDiffFunctionAt (𝓘(ℝ, ℝ).prod J) (fun q : ℝ × (N k).Slice => a * q.1 + c) p :=
    (contMDiffAt_const.mul contMDiffAt_fst).add contMDiffAt_const
  rw [← (W.endAt k).isIdentification.toIsIdentification.frameDeriv_comp hp i
    (hφ.isDiffFunctionAt _), (N k).frame.cylinder.frameDeriv_congr i h1]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [(N k).frame.frameDeriv_cylinder_zero h2]
    simp
  · rw [Fin.cons_succ, Pi.zero_apply, mul_zero]
    exact ((N k).frame.frameDeriv_cylinder_succ i h2).trans
      ((N k).frame.frameDeriv_fun_const i (a * p.1 + c) p.2)

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives of the time. -/
theorem IsClock.frameDeriv_map (h : W.IsClock τ c) (k : κ) {p : ℝ × (N k).Slice}
    (hp : p ∈ (W.endAt k).map.source) (i : Fin 4) :
    T.frameDeriv i τ ((W.endAt k).map p) = (Fin.cons 1 0 : Fin 4 → ℝ) i :=
  (Ends.frameDeriv_map h.contMDiff (fun q hq => by rw [h.apply_map k q hq, one_mul])
    (((W.endAt k).mem_source_map p).1 hp) hp i).trans (one_mul _)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The time is an exponent of a weight. -/
theorem IsClock.isExponent (h : W.IsClock τ c) : T.IsExponent τ := by
  obtain ⟨B, hB⟩ := (MetricBundle.isSmooth_trivial (T := T).2 h.contMDiff).exists_norm_deriv_le
    (W.isEndSystem.isCompact_le 0)
  refine ⟨h.contMDiff, max B 1, fun x i => ?_⟩
  rcases le_or_gt (W.time x) 0 with hx | hx
  · have h1 := hB x hx i
    rw [MetricBundle.deriv_trivial] at h1
    exact h1.trans (le_max_left _ _)
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    refine (congrArg abs (h.frameDeriv_map k hp i)).trans_le (le_trans ?_ (le_max_right _ _))
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The transitions in time are cut-offs. -/
theorem IsClock.isBoundedCutoff (h : W.IsClock τ c) (a : ℝ) :
    T.IsBoundedCutoff fun x => endTransition (τ x + a) := by
  obtain ⟨B, hB⟩ := h.isExponent.exists_bound
  obtain ⟨D, hD1, hD⟩ := exists_deriv_endTransition_le
  have hψ : ContDiff ℝ ∞ fun t => endTransition (t + a) :=
    contDiff_endTransition.comp (contDiff_id.add contDiff_const)
  refine ⟨hψ.comp_contMDiff h.contMDiff, max 1 (D * B), fun x =>
    ⟨(abs_endTransition_le _).trans (le_max_left _ _), fun i => ?_⟩⟩
  rw [T.frameDeriv_fun_comp h.contMDiff ((hψ.differentiable (by simp)) _) i, abs_mul,
    deriv_comp_add_const]
  exact (mul_le_mul (hD _) (hB x i) (abs_nonneg _) (zero_le_one.trans hD1)).trans
    (le_max_right _ _)

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
/-- Off an end the time is bounded in the direction of the end. -/
private theorem IsClock.exists_mul_le [Fintype κ] (h : W.IsClock τ c) {k : κ}
    (hk : ∀ l ≠ k, ε l = -ε k) : ∃ B, ∀ x ∉ (W.endAt k).map.target, ε k * τ x ≤ B := by
  obtain ⟨B, hB⟩ := (W.isEndSystem.isCompact_le 0).exists_bound_of_continuousOn
    h.contMDiff.continuous.continuousOn
  refine ⟨max |B| (∑ l, |c l|), fun x hx => ?_⟩
  have h0 : |ε k| = 1 := ((W.endAt k).toEnd (W.sign_mul_self k)).toEnd.abs_sign
  rcases le_or_gt (W.time x) 0 with h1 | h1
  · refine (le_abs_self _).trans (le_trans ?_ (le_max_left _ _))
    rw [abs_mul, h0, one_mul]
    exact (hB x h1).trans (le_abs_self B)
  · obtain ⟨l, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq h1
    have hl : l ≠ k := by
      rintro rfl
      exact hx ((W.endAt l).map.map_source hp)
    have h2 : 0 < ε l * p.1 := ((W.endAt l).mem_source_map p).1 hp
    have h3 : τ ((W.endAt l).map p) = p.1 + c l := h.apply_map l p h2
    refine le_trans ?_ ((Finset.single_le_sum (f := fun l => |c l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans (le_max_right _ _))
    change ε k * τ ((W.endAt l).map p) ≤ |c l|
    have h4 := (le_abs_self (ε k * c l)).trans_eq (by rw [abs_mul, h0, one_mul])
    have h5 : ε k * p.1 = -(ε l * p.1) := by linear_combination p.1 * hk l hl
    rw [h3, mul_add, h5]
    linarith

end Ends

/-! ### The equation over the cylinder -/

section Line

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : SliceDatum J} {χ : ℝ → ℝ}

/-- The product with a function of the time, as an operator of order zero. -/
private theorem valueTerm_eq_lpSmul (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ t, |χ t| ≤ C ∧ |deriv χ t| ≤ C) {b : ℝ →ᵇ N.ZeroTerm}
    (hb : ∀ t, b t = χ t • .id ℝ _) :
    N.valueTerm b = lpSmul (ImaginaryForm 4) (isBoundedCutoff_fst N.frame hχ hC) := by
  set h := isBoundedCutoff_fst N.frame hχ hC
  refine ContinuousLinearMap.ext fun f => (toPairs N.frame).injective ?_
  have h1 : toPairs N.frame (lpSmul (ImaginaryForm 4) h f) =ᵐ[N.frame.cylinder.volume]
      fun p => χ p.1 • toPairs N.frame f p := by
    filter_upwards [coeFn_toPairs (lpSmul (ImaginaryForm 4) h f), coeFn_toPairs f,
      coeFn_lpSmul h f] with p e1 e2 e3
    rw [e1, e2, e3, map_smul]
  have h2 : N.bundle.imaginaryPairs.sliceTerm b (toPairs N.frame f) =
      toPairs N.frame (lpSmul (ImaginaryForm 4) h f) := by
    refine N.bundle.imaginaryPairs.sliceEquiv.injective (Lp.ext ?_)
    filter_upwards [N.bundle.imaginaryPairs.coeFn_sliceEquiv_sliceTerm b (toPairs N.frame f),
      coeFn_sliceEquiv_smul (F := N.bundle.imaginaryPairs) hχ (fun t => (hC t).1) h1]
      with t e1 e2
    exact e1.trans ((DFunLike.congr_fun (hb t) _).trans e2.symm)
  exact ((toPairs N.frame).apply_symm_apply _).trans h2

private theorem smul_add_smul_sub {A : Type*} [AddCommGroup A] [Module ℝ A] (c : ℝ) (x y : A) :
    (1 - c) • x + c • y - x = c • (y - x) := by module

/-- An operator whose term is changed in time. -/
private theorem line_eq_sub (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ t, |χ t| ≤ C ∧ |deriv χ t| ≤ C) {b : ℝ →ᵇ N.ZeroTerm} {β γ : N.ZeroTerm}
    (hb : ∀ t, b t = (1 - χ t) • β + χ t • γ) :
    N.line b = N.line (.const ℝ β) -
      lpSmul (ImaginaryForm 4) (isBoundedCutoff_fst N.frame hχ hC) ∘L
        (N.line (.const ℝ β) - N.line (.const ℝ γ)) := by
  have h0 := hχ.continuous
  let s : ℝ →ᵇ N.ZeroTerm := .ofNormedAddCommGroup (fun t => χ t • .id ℝ _) (by fun_prop) C
    fun t => by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC t).1
  let d : ℝ →ᵇ N.ZeroTerm := b - .const ℝ β
  have h1 : (.const ℝ β + .const ℝ (γ - β) : ℝ →ᵇ N.ZeroTerm) = .const ℝ γ :=
    BoundedContinuousFunction.ext fun _ => add_sub_cancel β γ
  have h2 : .const ℝ β + d = b := BoundedContinuousFunction.ext fun t => add_sub_cancel β (b t)
  have h3 : N.valueTerm d = N.valueTerm s ∘L N.valueTerm (.const ℝ (γ - β)) :=
    SliceDatum.valueTerm_comp (N := N) fun t =>
      (congrArg (· - β) (hb t)).trans (smul_add_smul_sub (χ t) β γ)
  have h4 := (congrArg N.line h1).symm.trans (SliceDatum.line_add (N := N) _ _)
  have h5 := (congrArg N.line h2).symm.trans (SliceDatum.line_add (N := N) _ _)
  rw [h5, h4, h3, valueTerm_eq_lpSmul (N := N) hχ hC (b := s) fun _ => rfl,
    sub_add_cancel_left, ContinuousLinearMap.comp_neg, sub_neg_eq_add]
  rfl

/-- An operator over the cylinder with a weight. -/
private theorem line_sub_smul (b : ℝ →ᵇ N.ZeroTerm) (δ : ℝ) :
    N.line (b - .const ℝ (δ • .id ℝ _)) =
      N.line b - fieldMulL _ (fun _ => δ • ContinuousLinearMap.id ℝ (ImaginaryForm 4))
        (memLp_top_const _) ∘L N.bundle.cylinder.imaginaryForms.jetValue := by
  let d : ℝ →ᵇ N.ZeroTerm := (-δ) • 1
  have h1 : b + d = b - .const ℝ (δ • .id ℝ _) := BoundedContinuousFunction.ext fun t =>
    (congrArg (b t + ·) (neg_smul δ (.id ℝ _ : N.ZeroTerm))).trans (sub_eq_add_neg _ _).symm
  have h2 := (congrArg N.line h1).symm.trans (SliceDatum.line_add (N := N) _ _)
  have h3 : fieldMulL N.frame.cylinder.volume (fun _ => δ • ContinuousLinearMap.id ℝ
      (ImaginaryForm 4)) (memLp_top_const _) = δ • .id ℝ _ := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [coeFn_fieldMulL (memLp_top_const (μ := N.frame.cylinder.volume)
      (δ • ContinuousLinearMap.id ℝ (ImaginaryForm 4))) f, Lp.coeFn_smul δ f] with p h6 h7
    exact h6.trans h7.symm
  rw [h2, h3, SliceDatum.valueTerm_smul, SliceDatum.valueTerm_one]
  ext K : 1
  simp [sub_eq_add_neg]

end Line

omit [I.Boundaryless] in
/-- Changes by a constant. -/
private theorem switch_const {q : ℝ} (hq : T.IsBoundedCutoff fun _ => q)
    (L C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    F.switch hq L C = L - q • (L - C) := by
  refine ContinuousLinearMap.ext fun K => congrArg (L K - ·) (Lp.ext ?_)
  filter_upwards [coeFn_lpSmul hq ((L - C) K), Lp.coeFn_smul q ((L - C) K)] with x h1 h2
  exact h1.trans h2.symm

omit [I.Boundaryless] in
/-- The end of the change. -/
theorem switch_one (h : T.IsBoundedCutoff fun _ => 1)
    (L C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) : F.switch h L C = C := by
  rw [switch_const, one_smul, sub_sub_cancel]

omit [I.Boundaryless] in
/-- **The end of the deformation** is the complex linear part. -/
theorem TwoForm.deform_one (w : F.TwoForm) (h : T.IsBoundedCutoff fun _ => 1)
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    w.deform h L = w.complexPart L := switch_one h L _

namespace Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} [T2Space M] {β γ : ∀ k, (N k).ZeroTerm}
  {L C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (hL : L ∈ W.operators β)

section Switch

variable (hC : C ∈ W.operators γ)
include hL hC

/-- Changes along functions which are given far out on an end. -/
private theorem isSplitting_switch (k : κ) {θ : Ioi (0 : ℝ) → M → ℝ} {θ₁ : M → ℝ} {χ : ℝ → ℝ}
    (hθ : ∀ r, T.IsBoundedCutoff (θ r)) (hθ' : ∀ r x, |θ r x| ≤ 1) (hθ₁ : T.IsBoundedCutoff θ₁)
    (hχ : ContDiff ℝ ∞ χ) {D : ℝ} (hD : ∀ t, |χ t| ≤ D ∧ |deriv χ t| ≤ D)
    (h₁ : ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ x,
      (∀ p, (W.endAt k).map p = x → ε k * p.1 ≤ 3 / 2 * r + 3) → θ₁ x = θ r x)
    (h₂ : ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ p : ℝ × (N k).Slice, r / 2 < ε k * p.1 →
      χ (p.1 - ε k * (2 * r + 3)) = θ r ((W.endAt k).map p)) {b : ℝ →ᵇ (N k).ZeroTerm}
    (hb : ∀ t, b t = (1 - χ t) • β k + χ t • γ k) :
    IsSplitting atTop (W.pieces k) (fun r => F.switch (hθ r) L C)
      ((F.switch hθ₁ L C).prodMap ((N k).line b)) := by
  have h3 : IsSplitting atTop (W.pieces k) (fun _ => L) (L.prodMap ((N k).line (.const ℝ (β k)))) :=
    hL.2 k
  have h4 := h3.sub (W.isEndSystem.isSplitting_lpSmul _ _ (h3.sub (hC.2 k)) hθ
    hθ₁ (isBoundedCutoff_fst (N k).frame hχ hD) hθ' h₁ h₂)
  rw [line_eq_sub hχ hD hb]
  exact h4

/-- Changes which move out on an end. -/
private theorem isSplitting_switch_clock {τ : M → ℝ} {c : κ → ℝ} (hτ : W.IsClock τ c) {k : κ}
    (hk : ∀ l ≠ k, ε l = -ε k) {q : ℝ} (hq : ∀ t, ε k * t ≤ -1 → endTransition t = q)
    {a : Ioi (0 : ℝ) → ℝ} (ha : ∀ r, a r = -(ε k * (2 * r + 3) + c k)) {b : ℝ →ᵇ (N k).ZeroTerm}
    (hb : ∀ t, b t = (1 - endTransition t) • β k + endTransition t • γ k) :
    IsSplitting atTop (W.pieces k) (fun r => F.switch (hτ.isBoundedCutoff (a r)) L C)
      ((L - q • (L - C)).prodMap ((N k).line b)) := by
  obtain ⟨D, hD1, hD⟩ := exists_deriv_endTransition_le
  obtain ⟨B, hB⟩ := hτ.exists_mul_le hk
  have hε := W.sign_mul_self k
  rw [← switch_const (isBoundedCutoff_const T q)]
  refine isSplitting_switch hL hC k _ (fun _ _ => abs_endTransition_le _) _ contDiff_endTransition
    (fun t => ⟨(abs_endTransition_le t).trans hD1, hD t⟩) ?_ (.of_forall fun r p hp => ?_) hb
  · filter_upwards [eventually_ge_atTop (⟨max 2 (B + |c k|), by simp⟩ : Ioi (0 : ℝ))] with r hr x hx
    have h1 : 2 ≤ r.1 := (le_max_left _ _).trans hr
    have h2 : B + |c k| ≤ r.1 := (le_max_right _ _).trans hr
    refine (hq _ ?_).symm
    have h3 : ε k * (τ x + a r) = ε k * τ x - (2 * r + 3) - ε k * c k := by
      rw [ha]
      linear_combination -(2 * r.1 + 3) * hε
    rw [h3]
    by_cases hxk : x ∈ (W.endAt k).map.target
    · have h4 := (W.endAt k).map.map_target hxk
      have h5 := (W.endAt k).map.right_inv hxk
      have h6 := hτ.apply_map k _ (((W.endAt k).mem_source_map _).1 h4)
      rw [h5] at h6
      have h7 := hx _ h5
      rw [h6, mul_add]
      linarith
    · have h4 := hB x hxk
      have h5 : |ε k| = 1 := ((W.endAt k).toEnd hε).toEnd.abs_sign
      have h6 := (neg_abs_le (ε k * c k))
      rw [abs_mul, h5, one_mul] at h6
      linarith
  · have h1 : 0 < ε k * p.1 := (half_pos r.2).trans hp
    rw [hτ.apply_map k p h1, ha]
    congr 1
    ring

/-- Changes at a fixed time. -/
private theorem isSplitting_switch_fixed {τ : M → ℝ} {c : κ → ℝ} (hτ : W.IsClock τ c) {k : κ}
    {q a : ℝ} (hq : ∀ t, 1 ≤ ε k * t → endTransition t = q) {b : ℝ →ᵇ (N k).ZeroTerm}
    (hb : ∀ t, b t = (1 - q) • β k + q • γ k) :
    IsSplitting atTop (W.pieces k) (fun _ => F.switch (hτ.isBoundedCutoff a) L C)
      ((F.switch (hτ.isBoundedCutoff a) L C).prodMap ((N k).line b)) := by
  have h0 : |ε k| = 1 := ((W.endAt k).toEnd (W.sign_mul_self k)).toEnd.abs_sign
  refine isSplitting_switch hL hC k (θ := fun _ x => endTransition (τ x + a)) (χ := fun _ => q)
    (fun _ => hτ.isBoundedCutoff a) (fun _ _ => abs_endTransition_le _) (hτ.isBoundedCutoff a)
    contDiff_const (D := |q|) (fun t => ⟨le_rfl, by simp⟩) (.of_forall fun _ _ _ => rfl) ?_ hb
  filter_upwards [eventually_ge_atTop (⟨max 2 (2 * (1 + |c k + a|)),
    mem_Ioi.2 (lt_max_of_lt_left two_pos)⟩ : Ioi (0 : ℝ))]
    with r hr p hp
  have h1 : 2 * (1 + |c k + a|) ≤ r.1 := (le_max_right _ _).trans hr
  rw [hτ.apply_map k p ((half_pos r.2).trans hp)]
  refine (hq _ ?_).symm
  have h2 := (neg_abs_le (ε k * (c k + a)))
  rw [abs_mul, h0, one_mul] at h2
  have h3 : ε k * (p.1 + c k + a) = ε k * p.1 + ε k * (c k + a) := by ring
  rw [h3]
  linarith

end Switch

include hL

omit hL [Fintype κ] in
/-- **Operators with a weight** whose exponent is affine in the time far out on an end. -/
theorem isSplitting_withWeight {φ : M → ℝ} (hφ : T.IsExponent φ) {k : κ} {a c R : ℝ}
    (h : ∀ p : ℝ × (N k).Slice, R < ε k * p.1 → φ ((W.endAt k).map p) = a * p.1 + c)
    {D : Ioi (0 : ℝ) → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {b : ℝ →ᵇ (N k).ZeroTerm} (hD : IsSplitting atTop (W.pieces k) D (L.prodMap ((N k).line b))) :
    IsSplitting atTop (W.pieces k) (fun r => F.withWeight hφ (D r))
      ((F.withWeight hφ L).prodMap ((N k).line (b - .const ℝ (a • .id ℝ _)))) := by
  have hY := hφ.memLp_symbolAt imaginarySymbol
  have h1 (p : ℝ × (N k).Slice) (hR : R < ε k * p.1) (hp : 0 < ε k * p.1) :
      a • ContinuousLinearMap.id ℝ _ = T.symbolAt imaginarySymbol φ ((W.endAt k).map p) := by
    ext b : 1
    simp [MetricFrame.symbolAt, Fin.sum_univ_succ, InstantonKnot.imaginarySymbol_zero,
      frameDeriv_map hφ.contMDiff h hR (((W.endAt k).mem_source_map p).2 hp)]
  have h2 := hD.sub (W.isEndSystem.isSplitting_fieldMulL (k := k) _ _
    (W.isEndSystem.isSplitting_jetValue _ _)
    (Y₂ := fun _ => a • ContinuousLinearMap.id ℝ (ImaginaryForm 4)) (fun _ => hY) hY
    (memLp_top_const _) (fun _ => le_rfl) (.of_forall fun _ _ _ => rfl) (by
      filter_upwards [eventually_ge_atTop (⟨max 1 (2 * R), by simp⟩ : Ioi (0 : ℝ))] with r hr p hp
      have h3 : 2 * R ≤ r.1 := (le_max_right _ _).trans hr
      have h4 : r.1 / 2 < ε k * p.1 := hp
      exact h1 p (by linarith) ((half_pos r.2).trans hp)))
  rw [line_sub_smul]
  exact h2

/-- **The limits with a weight** whose exponent is affine in the time far out on each end. -/
theorem withWeight_mem {φ : M → ℝ} (hφ : T.IsExponent φ) {a c : κ → ℝ} {R : ℝ}
    (h : ∀ k (p : ℝ × (N k).Slice), R < ε k * p.1 → φ ((W.endAt k).map p) = a k * p.1 + c k) :
    F.withWeight hφ L ∈ W.operators fun k => β k - a k • .id ℝ _ := by
  refine ⟨?_, fun k => ?_⟩
  · filter_upwards [hL.1] with r h1
    have h2 : (F.withWeight hφ L - F.principalPart) ∘L core W.pieces r =
        (L - F.principalPart) ∘L core W.pieces r -
          (T.weightTerm imaginarySymbol hφ ∘L F.imaginaryForms.jetValue) ∘L core W.pieces r := by
      ext K : 1
      simp only [withWeight, ContinuousLinearMap.comp_apply, sub_apply]
      abel
    rw [h2]
    exact sub_mem h1 (W.isEndSystem.comp_core_mem _ _ _ r)
  · have h1 : (.const ℝ (β k) - .const ℝ (a k • .id ℝ _) : ℝ →ᵇ (N k).ZeroTerm) =
        .const ℝ (β k - a k • .id ℝ _) := BoundedContinuousFunction.ext fun _ => rfl
    have h2 := isSplitting_withWeight (D := fun _ => L) hφ (h k) (b := .const ℝ (β k)) (hL.2 k)
    rwa [h1] at h2

end Ends

private theorem eq_smul_add_smul {A : Type*} [AddCommGroup A] [Module ℝ A] {x y : A} :
    y = (1 - 1 : ℝ) • x + (1 : ℝ) • y ∧ x = (1 - 0 : ℝ) • x + (0 : ℝ) • y := by simp

namespace Cobordism

variable [T2Space M] {N₁ N₀ : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {τ : M → ℝ} {c : Fin 1 ⊕ Fin 1 → ℝ}
  (hτ : Ends.IsClock W τ c) {β₁ : N₁.ZeroTerm} {β₀ : N₀.ZeroTerm}
  {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (hL : L ∈ W.operators β₁ β₀)

include hL

/-- **The limits with a weight.** -/
theorem withWeight_mem (ε : ℝ) : F.withWeight (hτ.isExponent.const_mul ε) L ∈
    W.operators (β₁ - ε • .id ℝ _) (β₀ - ε • .id ℝ _) := by
  have h1 := Ends.withWeight_mem hL (hτ.isExponent.const_mul ε) (a := fun _ => ε)
    (c := fun k => ε * c k) (R := 0) fun k p hp => by rw [hτ.apply_map k p hp, mul_add]
  refine (congrArg (_ ∈ Ends.operators W ·) (funext ?_)).mp h1
  rintro (k | k) <;> rfl

section Switch

variable {C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} {γ₁ : N₁.ZeroTerm}
  {γ₀ : N₀.ZeroTerm} (hC : C ∈ W.operators γ₁ γ₀)
include hC

/-- **The limits of an operator which changes in time.** -/
theorem switch_mem (a : ℝ) : F.switch (hτ.isBoundedCutoff a) L C ∈ W.operators γ₁ β₀ := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hL.1, hC.1] with r h1 h2
    have h3 : (F.switch (hτ.isBoundedCutoff a) L C - F.principalPart) ∘L
        core W.pieces r = (L - F.principalPart) ∘L core W.pieces r -
          lpSmul (ImaginaryForm 4) (hτ.isBoundedCutoff a) ∘L
            ((L - F.principalPart) ∘L core W.pieces r -
              (C - F.principalPart) ∘L core W.pieces r) := by
      ext K : 1
      simp only [switch, ContinuousLinearMap.comp_apply, sub_apply, map_sub]
      abel
    rw [h3]
    exact sub_mem h1 (PropertyP.comp_mem_approximable _ (sub_mem h1 h2))
  · rintro (k | k)
    · exact Ends.isSplitting_switch_fixed hL hC hτ (k := .inl k) (q := 1)
        (b := .const ℝ γ₁) (fun t ht => Real.smoothTransition.one_of_one_le
          (by simp at ht; linarith)) fun _ => eq_smul_add_smul.1
    · exact Ends.isSplitting_switch_fixed hL hC hτ (k := .inr k) (q := 0)
        (b := .const ℝ β₀) (fun t ht => Real.smoothTransition.zero_of_nonpos
          (by simp at ht; linarith)) fun _ => eq_smul_add_smul.2

/-- **A change far out on the incoming end** is glued from the operator `L` and the equation over
the cylinder whose term changes. -/
theorem isSplitting_switch_left {b : ℝ →ᵇ N₁.ZeroTerm}
    (hb : ∀ t, b t = (1 - endTransition t) • β₁ + endTransition t • γ₁) :
    IsSplitting atTop (W.pieces (.inl 0))
      (fun r => F.switch (hτ.isBoundedCutoff (2 * r + 3 - c (.inl 0))) L C)
      (L.prodMap (N₁.line b)) := by
  have h1 := Ends.isSplitting_switch_clock hL hC hτ (k := .inl 0) (q := 0) ?_ ?_
    (a := fun r => 2 * r + 3 - c (.inl 0)) ?_ (b := b) hb
  · rwa [zero_smul, sub_zero] at h1
  · rintro (l | l) hl
    · exact absurd (congrArg Sum.inl (Subsingleton.elim l 0)) hl
    · simp
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos (by simp at ht; linarith)
  · intro r
    simp
    ring

/-- **A change far out on the outgoing end** is glued from the operator `C` and the equation over
the cylinder whose term changes. -/
theorem isSplitting_switch_right {b : ℝ →ᵇ N₀.ZeroTerm}
    (hb : ∀ t, b t = (1 - endTransition t) • β₀ + endTransition t • γ₀) :
    IsSplitting atTop (W.pieces (.inr 0))
      (fun r => F.switch (hτ.isBoundedCutoff (-(2 * r + 3 + c (.inr 0)))) L C)
      (C.prodMap (N₀.line b)) := by
  have h1 := Ends.isSplitting_switch_clock hL hC hτ (k := .inr 0) (q := 1) ?_ ?_
    (a := fun r => -(2 * r + 3 + c (.inr 0))) ?_ (b := b) hb
  · rwa [one_smul, sub_sub_cancel] at h1
  · rintro (l | l) hl
    · simp
    · exact absurd (congrArg Sum.inr (Subsingleton.elim l 0)) hl
  · intro t ht
    exact Real.smoothTransition.one_of_one_le (by simp at ht; linarith)
  · intro r
    simp

end Switch

/-- The limits of the complex linear part. -/
theorem complexPart_mem {w : F.TwoForm} {v₁ : N₁.UnitForm} {v₀ : N₀.UnitForm}
    (hw : Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w) :
    w.complexPart L ∈ W.operators (v₁.complexPart β₁) (v₀.complexPart β₀) := by
  refine (congrArg (_ ∈ Ends.operators W ·) (funext ?_)).mp (hw.complexPart_mem hL)
  rintro (k | k) <;> rfl

end Cobordism

end QuaternionBundle

end FurtherProofs.Orbifold
