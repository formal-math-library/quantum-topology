/-
Solutions of the linearised equation of anti-self-duality decay on a cylindrical end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.Good.FourthPower
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.TrajectoryEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.VariationDecay
import Canon.Lemmas.FurtherProofs.Orbifold.PointIndex.FarOut

/-!
# Solutions of the linearised equation decay on an end

On a cylindrical end of a four-orbifold let a connection tend exponentially to a non-degenerate one.
The square integrable solutions of the linearised equation with gauge fixing decay exponentially
there with all their derivatives if the right side does.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.End.exists_orderSize_le`: the decay.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set MeasureTheory Filter
open FurtherProofs.InstantonKnot (headForm norm_headForm timeSlice)
open FurtherProofs.PropertyP (FormSpace contDiff_stepCutoff stepCutoff stepCutoff_eq_one
  stepCutoff_eq_zero stepCutoff_le_one stepCutoff_nonneg)

noncomputable section

namespace FurtherProofs.Orbifold

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N] {n : ℕ}
  {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {G : MetricBundle T.cylinder V} {z : ℝ × N → V}

/-- A section over the cylinder which vanishes early and decays exponentially late. -/
private theorem exists_orderSize_le_abs (hz : G.IsSmooth z) {σ δ r : ℝ} (hσ : |σ| = 1)
    (hδ : 0 < δ) {m : ℕ} (h0 : ∀ p : ℝ × N, σ * p.1 < 1 → z =ᶠ[𝓝 p] 0)
    (h : ∃ C : ℝ≥0, ∀ p : ℝ × N, r < σ * p.1 →
      G.orderSize m z p ≤ C * ENNReal.ofReal (Real.exp (-δ * (σ * p.1)))) :
    ∃ C : ℝ≥0, ∀ p, G.orderSize m z p ≤ C * ENNReal.ofReal (Real.exp (-δ * |p.1|)) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := hz.exists_orderSize_le_of_isCompact
    ((isCompact_Icc (a := -max r 0) (b := max r 0)).prod isCompact_univ) m
  refine ⟨max C (D * (Real.exp (δ * max r 0)).toNNReal), fun p => ?_⟩
  have h1 : |σ * p.1| = |p.1| := by rw [abs_mul, hσ, one_mul]
  rcases lt_or_ge (σ * p.1) 1 with hp | hp
  · exact (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
      (notMem_tsupport_iff_eventuallyEq.2 (h0 p hp))).trans_le zero_le
  rw [← h1, abs_of_pos (one_pos.trans_le hp)]
  rcases lt_or_ge r (σ * p.1) with hr | hr
  · exact (hC p hr).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_left _ _)) le_rfl)
  · refine (hD p ⟨abs_le.1 ?_, mem_univ _⟩).trans (le_trans ?_
      (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right _ _)) le_rfl))
    · rw [← h1, abs_of_pos (one_pos.trans_le hp)]
      exact hr.trans (le_max_left _ _)
    · rw [ENNReal.coe_mul, mul_assoc, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      refine le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
      have := hr.trans (le_max_left r 0)
      nlinarith

end Cylinder

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- A function which vanishes at small times and is one at large times. -/
private def late (τ : M → ℝ) (x : M) : ℝ := 1 - stepCutoff 1 (τ x)

variable {e : F.End J} {τ : M → ℝ} (hτ : IsSmoothFunction I τ)
  (hτe : ∀ p ∈ e.toEnd.map.source, τ (e.toEnd.map p) = e.toEnd.sign * p.1)

include hτ in
omit [I.Boundaryless] [T2Space M] in
private theorem isSmoothFunction_late : IsSmoothFunction I (late τ) :=
  (contDiff_const.sub (contDiff_stepCutoff 1)).contMDiff.comp hτ

include hτe

omit [I.Boundaryless] [J.Boundaryless] [T2Space M] in
private theorem late_smul_eq_zero (a : M → FormSpace) {p : ℝ × e.toEnd.Slice}
    (hp : p ∈ e.toEnd.map.source) (h : e.toEnd.sign * p.1 ≤ 1) :
    late τ (e.toEnd.map p) • a (e.toEnd.map p) = 0 := by
  rw [late, hτe p hp, stepCutoff_eq_one h, sub_self, zero_smul]

omit [I.Boundaryless] [J.Boundaryless] [T2Space M] in
/-- At large times nothing is cut off. -/
private theorem pull_late (a : M → FormSpace) {p : ℝ × e.toEnd.Slice}
    (hp : 2 < e.toEnd.sign * p.1) :
    e.toEnd.pull (fun x => late τ x • a x) =ᶠ[𝓝 p] a ∘ e.toEnd.map := by
  have h1 : Continuous fun q : ℝ × e.toEnd.Slice => e.toEnd.sign * q.1 := by fun_prop
  filter_upwards [(isOpen_Ioi.preimage h1).mem_nhds hp] with q hq
  have hq' := (e.toEnd.mem_source_map q).2 (two_pos.trans hq)
  rw [MetricFrame.End.pull_apply _ hq', Function.comp_apply, late, hτe q hq',
    stepCutoff_eq_zero (le_of_eq_of_le (by norm_num) (le_of_lt hq)), sub_zero, one_smul]

include hτ

omit [T2Space M] in
/-- A connection on an end, cut off at small times, over the cylinder. -/
private theorem isConnection_pull {a : M → FormSpace} (ha : F.IsConnection a) :
    e.bundle.cylinder.IsConnection (e.toEnd.pull fun x => late τ x • a x) := by
  have h1 : F.IsConnection fun x => late τ x • a x := ha.smul (isSmoothFunction_late hτ)
  refine ⟨MetricFrame.End.isSmooth_pull e.isIdentification.forms h1.1 one_pos
    fun p hp h => late_smul_eq_zero hτe a hp h, fun p i => ?_⟩
  by_cases hp : p ∈ e.toEnd.map.source
  · rw [MetricFrame.End.pull_apply _ hp]
    exact h1.2 _ i
  · rw [MetricFrame.End.pull, indicator_of_notMem hp]
    rfl

omit [T2Space M] in
/-- Connections which decay exponentially, over the cylinder. -/
private theorem exists_orderSize_pull_le {a : M → FormSpace} (ha : F.IsConnection a) {δ : ℝ}
    (hδ : 0 < δ) {m : ℕ} (h : ∃ C : ℝ≥0, ∀ x, F.forms.orderSize m a x ≤
      C * ENNReal.ofReal (Real.exp (-δ * τ x))) :
    ∃ C : ℝ≥0, ∀ p, e.bundle.cylinder.forms.orderSize m (e.toEnd.pull fun x => late τ x • a x) p ≤
      C * ENNReal.ofReal (Real.exp (-δ * |p.1|)) := by
  obtain ⟨C, hC⟩ := h
  refine exists_orderSize_le_abs (isConnection_pull hτ hτe ha).1 e.toEnd.abs_sign (r := 2) hδ
    (fun p hp => MetricFrame.End.pull_eventuallyEq_zero
      (fun q hq h => late_smul_eq_zero hτe a hq h) hp) ⟨C, fun p hp => ?_⟩
  have hp' := (e.toEnd.mem_source_map p).2 (two_pos.trans hp)
  rw [← hτe p hp']
  exact ((MetricBundle.orderSize_congr_of_eventuallyEq m (pull_late hτe a hp)).trans
    (e.isIdentification.forms.orderSize_comp m hp' (ha.1.isSmoothAt _))).trans_le (hC _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Perturbation F}
  {A A₁ w f : M → FormSpace} {B : e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {R : ℝ}

omit [T2Space M] in
/-- **Solutions of the linearised equation** decay exponentially on an end if the right side and
the difference of the connection from a non-degenerate one do. -/
theorem QuaternionBundle.End.exists_orderSize_le (hP : e.IsSliceTermAfter P.toFun R)
    (hB : e.bundle.IsConnection B) (hreg : ∀ v, e.term.hessian hB v = 0 → v = 0)
    (hA : F.IsConnection A) (hA₁ : F.IsConnection A₁)
    (hA₁B : ∀ t y, R < e.toEnd.sign * t → A₁ (e.toEnd.map (t, y)) = liftForm (B y))
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ m, ∃ C : ℝ≥0, ∀ x, F.forms.orderSize m (A - A₁) x ≤
      C * ENNReal.ofReal (Real.exp (-δ * τ x)))
    (hw : F.IsConnection w) (hw2 : MemLp w 2 T.volume)
    (hwm : ∀ᵐ x ∂T.volume, P.majorant.toFun (fun y => ‖w y‖ₑ) x ≠ ⊤)
    (hwf : ∀ x, F.deformation A w x + P.deriv A w x = f x) (hf : F.values.IsSmooth f)
    (hfd : ∀ m, ∃ C : ℝ≥0, ∀ x, F.values.orderSize m f x ≤
      C * ENNReal.ofReal (Real.exp (-δ * τ x))) :
    ∃ δ' > 0, ∀ m, ∃ (C : ℝ≥0) (r : ℝ), ∀ p : ℝ × e.toEnd.Slice, r ≤ e.toEnd.sign * p.1 →
      F.forms.orderSize m w (e.toEnd.map p) ≤
        C * ENNReal.ofReal (Real.exp (-δ' * (e.toEnd.sign * p.1))) := by
  set D : ℝ × e.toEnd.Slice → FormSpace :=
    (fun p => headForm 3 ℍ[ℝ] (B p.2)) + e.toEnd.pull fun x => late τ x • (A - A₁) x with hD
  set b : ℝ × e.toEnd.Slice → FormSpace := e.toEnd.pull fun x => late τ x • w x with hb
  have hbc : e.bundle.cylinder.IsConnection b := isConnection_pull hτ hτe hw
  have hDn : e.term.HasNondegenerateEnds D := by
    refine .add ⟨hB.path.isConnection_pathForm, fun m => ?_, fun _ _ => ⟨B, hB, hreg, fun η hη =>
      ⟨0, fun p _ => ?_⟩⟩⟩ (isConnection_pull hτ hτe (hA.sub hA₁)) fun m =>
        ⟨δ, hδ, exists_orderSize_pull_le hτ hτe (hA.sub hA₁) hδ (hd m)⟩
    · obtain ⟨K, hK⟩ := hB.1.exists_orderSize_le m
      exact ⟨K, fun p => (e.bundle.toMetricBundle.isParallel_headForm.orderSize_le
        (fun b => (norm_headForm b).le) m hB.1.comp_snd p).trans
          ((e.bundle.forms.orderSize_cylinder m hB.1 p).trans_le (hK p.2))⟩
    · rw [sub_self, norm_zero]
      exact hη.le
  have hb2 : MemLp b 2 e.toEnd.frame.cylinder.volume := by
    refine e.toEnd.isIdentification.memLp_indicator_comp (hw2.mono
      (hw.smul (isSmoothFunction_late hτ)).1.stronglyMeasurable.aestronglyMeasurable
        (.of_forall fun x => ?_))
    have h1 : ‖late τ x‖ ≤ 1 := abs_le.2
      ⟨by linarith [stepCutoff_le_one 1 (τ x), show late τ x = 1 - stepCutoff 1 (τ x) from rfl],
        sub_le_self _ (stepCutoff_nonneg _ _)⟩
    exact (norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) h1)
  have hg (p : ℝ × e.toEnd.Slice) : e.bundle.cylinder.values.IsSmoothAt (fun p =>
      e.bundle.cylinder.deformation D b p + e.term.line.deriv D b p) p :=
    (QuaternionBundle.isSmoothAt_deformation (hDn.isConnection.1.isSmoothAt p)
      (hbc.1.isSmoothAt p)).add ((e.term.line.isSmooth_deriv hDn.isConnection hbc).isSmoothAt p)
  have hb0 {p : ℝ × e.toEnd.Slice} (hp : e.toEnd.sign * p.1 < 1) : b =ᶠ[𝓝 p] 0 :=
    MetricFrame.End.pull_eventuallyEq_zero (fun q hq h => late_smul_eq_zero hτe w hq h) hp
  have hO (r : ℝ) : IsOpen {p : ℝ × e.toEnd.Slice | r < e.toEnd.sign * p.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  have hs {p : ℝ × e.toEnd.Slice} (hp : max R 2 < e.toEnd.sign * p.1) : p ∈ e.toEnd.map.source :=
    (e.toEnd.mem_source_map p).2 (two_pos.trans ((le_max_right _ _).trans_lt hp))
  have hDA {p : ℝ × e.toEnd.Slice} (hp : max R 2 < e.toEnd.sign * p.1) :
      D p = A (e.toEnd.map p) := by
    have h1 := (pull_late hτe (A - A₁) ((le_max_right _ _).trans_lt hp)).self_of_nhds
    have h2 : A₁ (e.toEnd.map p) = headForm 3 ℍ[ℝ] (B p.2) :=
      hA₁B p.1 p.2 ((le_max_left _ _).trans_lt hp)
    rw [hD, Pi.add_apply, h1, Function.comp_apply, Pi.sub_apply, h2, add_sub_cancel]
  have hgf : EqOn (fun p => e.bundle.cylinder.deformation D b p + e.term.line.deriv D b p)
      (f ∘ e.toEnd.map) {p | max R 2 < e.toEnd.sign * p.1} := by
    refine MetricBundle.eqOn_of_ae_eq (hO _) (fun p _ => hg p) (fun p hp =>
      (e.isIdentification.values.isSmoothAt_comp_iff (hs hp)).2 (hf.isSmoothAt _)) ?_
    filter_upwards [e.toEnd.isIdentification.ae_comp hwm] with p h1 hp
    have h2 : e.bundle.cylinder.deformation D b p = F.deformation A w (e.toEnd.map p) := by
      refine (QuaternionBundle.deformation_congr (B := A ∘ e.toEnd.map) (hDA hp)
        (pull_late hτe w ((le_max_right _ _).trans_lt hp))).trans ?_
      rw [QuaternionBundle.deformation_eq, QuaternionBundle.deformation_eq]
      exact congrArg (· + _) (Finset.sum_congr rfl fun k _ => congrArg _
        (e.isIdentification.forms.deriv_comp (hs hp) (hw.1.isDiffAt _) k))
    have h3 : e.term.line.deriv D b p = P.deriv A w (e.toEnd.map p) := by
      have h4 : timeSlice D p.1 = e.slice A p.1 := funext fun z =>
        congrArg (fun v : FormSpace => WithLp.toLp 2 fun i : Fin 3 => v i.succ)
          (hDA (p := (p.1, z)) hp)
      have h5 : timeSlice b p.1 = e.slice w p.1 := funext fun z =>
        congrArg (fun v : FormSpace => WithLp.toLp 2 fun i : Fin 3 => v i.succ)
          (pull_late hτe w (p := (p.1, z)) ((le_max_right _ _).trans_lt hp)).self_of_nhds
      rw [SliceTerm.line_deriv, h4, h5]
      exact (QuaternionBundle.End.IsSliceTermAfter.deriv_eq (R := max R 2)
        (fun A hA t y ht => hP A hA t y ((le_max_left _ _).trans_lt ht))
          (two_pos.le.trans (le_max_right _ _)) hA hw hp (h1 (hs hp))).symm
    rw [Function.comp_apply, ← hwf, h2, h3]
  obtain ⟨δ', hδ', h⟩ := hDn.exists_orderSize_le hbc hb2 hδ fun m => by
    refine exists_orderSize_le_abs (MetricBundle.isSmooth_iff.2 hg) e.toEnd.abs_sign
      (r := max R 2) hδ (fun p hp => ?_) ((hfd m).imp fun C hC p hp => ?_)
    · filter_upwards [(isOpen_lt (continuous_const.mul continuous_fst) continuous_const).mem_nhds
        hp] with q hq
      rw [QuaternionBundle.deformation_eq_zero _ (hb0 hq), SliceTerm.line_deriv_eq_zero
        hDn.isConnection hbc fun y => (hb0 (p := (q.1, y)) hq).self_of_nhds]
      exact add_zero _
    · rw [← hτe p (hs hp)]
      exact ((MetricBundle.orderSize_congr_of_eventuallyEq m
        (hgf.eventuallyEq_of_mem ((hO _).mem_nhds hp))).trans
          (e.isIdentification.values.orderSize_comp m (hs hp) (hf.isSmoothAt _))).trans_le (hC _)
  refine ⟨δ', hδ', fun m => (h m).imp fun C hC => ⟨3, fun p hp => ?_⟩⟩
  have hp2 : 2 < e.toEnd.sign * p.1 := by linarith
  have h1 := hC p
  rw [← one_mul |p.1|, ← e.toEnd.abs_sign, ← abs_mul, abs_of_pos (two_pos.trans hp2)] at h1
  exact ((MetricBundle.orderSize_congr_of_eventuallyEq m (pull_late hτe w hp2)).trans
    (e.isIdentification.forms.orderSize_comp m ((e.toEnd.mem_source_map p).2 (two_pos.trans hp2))
      (hw.1.isSmoothAt _))).symm.trans_le h1

end FurtherProofs.Orbifold
