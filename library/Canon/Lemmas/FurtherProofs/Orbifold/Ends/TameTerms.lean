/-
Terms of order zero over four-orbifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingOperator

/-!
# Terms of order zero over orbifolds with ends

On a four-orbifold with cylindrical ends let a connection tend exponentially to constant ones.  Then
it is bounded with all its derivatives.  The derivative of a perturbation at this connection is
bounded in the Sobolev norms of all orders, and it keeps exponential decay.

## Main results

* `FurtherProofs.Orbifold.IsParallelPairing.exists_orderSize_le_mul`: products with bounded
  sections.
* `FurtherProofs.Orbifold.Perturbation.exists_eLpNorm_orderSize_deriv_le_of_le`: the derivative of
  a perturbation in Sobolev norms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_orderSize_le_of_static`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_orderSize_le_of_sub_mem`: bounded sections.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.deriv_mem_decayingValues`: exponential decay.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set MeasureTheory
open FurtherProofs.InstantonKnot (headForm imaginaryPart norm_headForm norm_tailForm_le timeSlice
  toForm_imaginaryPart translate)
open FurtherProofs.PropertyP (FormSpace contDiff_stepCutoff stepCutoff stepCutoff_eq_one
  stepCutoff_eq_zero)

noncomputable section

namespace FurtherProofs.Orbifold

universe u

/-- The product with a section which is bounded with its derivatives. -/
theorem IsParallelPairing.exists_orderSize_le_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V V' V'' : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
    [FiniteDimensional ℝ V''] {F : MetricBundle T V} {F' : MetricBundle T V'}
    {F'' : MetricBundle T V''} {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
    (m : ℕ) (C : ℝ≥0) : ∃ K : ℝ≥0, ∀ f g x, F.IsSmooth f → F'.IsSmooth g → F.orderSize m f x ≤ C →
      F''.orderSize m (fun y => B (f y) (g y)) x ≤ K * F'.orderSize m g x := by
  obtain ⟨D, hD⟩ := hB.exists_orderSize_le m
  refine ⟨D * C, fun f g x hf hg h => (hD f g hf hg x 1 C _ le_rfl (fun i hi => ?_)
    fun i hi => ?_).trans_eq (by rw [one_pow, mul_one, ENNReal.coe_mul])⟩
  · rw [one_pow, mul_one]
    exact (MetricBundle.orderSize_le_orderSize hi).trans h
  · rw [one_pow, mul_one]
    exact MetricBundle.orderSize_le_orderSize hi

/-- The derivative of a slice term is bounded on each slice. -/
private theorem SliceTerm.exists_orderSize_line_deriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
    [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    [SecondCountableTopology N] {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)
    (m : ℕ) (K : ℝ≥0) : ∃ C : ℝ≥0, ∀ (A b : ℝ × N → FormSpace) (t : ℝ) (B : ℝ≥0),
      F.cylinder.IsConnection A → F.cylinder.IsConnection b →
      (∀ y, F.cylinder.forms.orderSize m A (t, y) ≤ K) →
      (∀ y, F.cylinder.forms.orderSize m b (t, y) ≤ B) →
        ∀ y, F.cylinder.values.orderSize m (S.line.deriv A b) (t, y) ≤ C * B := by
  obtain ⟨D, hD⟩ := S.orderSize_deriv_le m
  set R := max 1 (K * S.bound)
  have hP : IsParallel F.forms.cylinder F.cylinder.values (headForm 3 ℍ[ℝ]) :=
    F.toMetricBundle.cylinder_values ▸ F.toMetricBundle.isParallel_headForm
  refine ⟨D * S.bound * R ^ m, fun A b t B hA hb hK hB y => ?_⟩
  have hA' := hA.isConnectionPath_timeSlice
  have hb' := hb.isConnectionPath_timeSlice
  have h3 := (S.isConnectionPath_deriv hA' hb').isSmooth
  have h5 := hD (timeSlice A) (timeSlice b) t y R (B * S.bound) hA' hb' (le_max_left _ _)
    (fun i h1 hi => ?_) fun i hi => ?_
  · rw [funext (S.line_deriv (A := A) (a := b))]
    refine ((hP.orderSize_le (fun v => (norm_headForm v).le) m h3 (t, y)).trans h5).trans_eq ?_
    push_cast
    ring
  · refine (S.majorant_le (c := K) (fun z => (F.toMetricBundle.isParallel_tailForm.orderSize_le
      norm_tailForm_le i hA.1 (t, z)).trans ((MetricBundle.orderSize_le_orderSize hi).trans
        (hK z))) y).trans ?_
    rw [← ENNReal.coe_mul, ← ENNReal.coe_pow, ENNReal.coe_le_coe]
    exact (le_max_right _ _).trans (le_self_pow (le_max_left _ _) (by omega))
  · refine (S.majorant_le (c := B) (fun z => (F.toMetricBundle.isParallel_tailForm.orderSize_le
      norm_tailForm_le i hb.1 (t, z)).trans ((MetricBundle.orderSize_le_orderSize hi).trans
        (hB z))) y).trans ?_
    rw [← ENNReal.coe_mul, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact le_mul_of_one_le_right' (one_le_pow₀ (le_max_left _ _))

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

/-- **Sections which do not depend on the time** far out on the ends are bounded with all their
derivatives. -/
theorem exists_orderSize_le_of_static (W : F.Ends N ε) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle T V} {z : M → V}
    (hz : G.IsSmooth z) {G' : ∀ k, MetricBundle (N k).frame.cylinder V}
    (hG : ∀ k, (G' k).IsIdentification G (W.endAt k).map)
    (hG' : ∀ k c, (G' k).IsIdentification (G' k) (translate _ c))
    (h : ∃ R, ∀ k y s t, R < ε k * s → R < ε k * t →
      z ((W.endAt k).map (s, y)) = z ((W.endAt k).map (t, y))) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ x, G.orderSize m z x ≤ C := by
  obtain ⟨R, hR⟩ := h
  set r := max R 0 + 1
  have hr : R < r := (le_max_left R 0).trans_lt (lt_add_one _)
  have hr0 : 0 < r := (le_max_right R 0).trans_lt (lt_add_one _)
  obtain ⟨C, hC⟩ := hz.exists_orderSize_le_of_isCompact (W.isEndSystem.isCompact_le r) m
  have key (k : κ) (t : ℝ) (y : (N k).Slice) (ht : r < ε k * t) :
      G.orderSize m z ((W.endAt k).map (t, y)) ≤ C := by
    have hs : ε k * (ε k * r) = r := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    have hp := ((W.endAt k).mem_source_map (t, y)).2 (hr0.trans ht)
    have hp' := ((W.endAt k).mem_source_map (ε k * r, y)).2 (hr0.trans_eq hs.symm)
    have h1 : (z ∘ (W.endAt k).map) ∘ translate _ (t - ε k * r) =ᶠ[𝓝 (ε k * r, y)]
        z ∘ (W.endAt k).map := by
      have h2 : Continuous fun q : ℝ × (N k).Slice => ε k * q.1 := by fun_prop
      have h3 : Continuous fun q : ℝ × (N k).Slice => ε k * (q.1 + (t - ε k * r)) := by fun_prop
      filter_upwards [(isOpen_Ioi.preimage h2).mem_nhds (hr.trans_eq hs.symm),
        (isOpen_Ioi.preimage h3).mem_nhds (x := (ε k * r, y)) (by simpa using hr.trans ht)]
        with q h4 h5
      exact hR k q.2 _ _ h5 h4
    have h2 : translate (N k).Slice (t - ε k * r) (ε k * r, y) = (t, y) :=
      Prod.ext (add_sub_cancel _ _) rfl
    rw [← (hG k).orderSize_comp m hp (hz.isSmoothAt _), ← h2, ← (hG' k _).orderSize_comp m
      (mem_univ _) (h2 ▸ ((hG k).isSmoothAt_comp_iff hp).2 (hz.isSmoothAt _)),
      MetricBundle.orderSize_congr_of_eventuallyEq m h1,
      (hG k).orderSize_comp m hp' (hz.isSmoothAt _)]
    exact hC _ ((W.isEndSystem.apply_map k _ hp').trans hs).le
  refine ⟨C, fun x => (le_or_gt (W.time x) r).elim (hC x) fun hx => ?_⟩
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hr0.trans hx)
  exact key k p.1 p.2 (hx.trans_eq (W.isEndSystem.apply_map k _ hp))

variable {W : F.Ends N ε} {R : ℝ} {A A₁ : M → FormSpace}
  {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA₁ : F.IsConnection A₁)
  (hA₁B : ∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B k y))
  (hd : A - A₁ ∈ W.decayingForms)

include hA₁ hA₁B hd

/-- **A connection which tends exponentially to constant ones** at the ends is bounded with all its
derivatives. -/
theorem exists_orderSize_le_of_sub_mem (m : ℕ) : ∃ C : ℝ≥0, ∀ x, F.forms.orderSize m A x ≤ C := by
  obtain ⟨C, hC⟩ := W.exists_orderSize_le_of_static hA₁.1
    (G' := fun k => (N k).bundle.toMetricBundle.cylinder.forms)
    (fun k => (W.endAt k).isIdentification.forms)
    (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms)
    ⟨R, fun k y s t hs ht => (hA₁B k s y hs).trans (hA₁B k t y ht).symm⟩ m
  obtain ⟨c, hc⟩ := ((W.isEndSystem.isCompact_le 0).image
    W.isEndSystem.contMDiff.continuous).bddBelow
  have hc' (x : M) : min c 0 ≤ W.time x := (le_or_gt (W.time x) 0).elim
    (fun hx => (min_le_left _ _).trans (hc ⟨x, hx, rfl⟩)) fun hx => (min_le_right _ _).trans hx.le
  obtain ⟨hd, δ, hδ, h⟩ := hd
  obtain ⟨D, hD⟩ := h m
  refine ⟨C + D * (Real.exp (-δ * min c 0)).toNNReal, fun x => ?_⟩
  rw [← add_sub_cancel A₁ A]
  refine (MetricBundle.orderSize_add_le m hA₁.1 hd.1 x).trans ?_
  rw [ENNReal.coe_add, ENNReal.coe_mul]
  refine add_le_add (hC x) ((hD x).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 ?_))))
  nlinarith [hc' x]

end QuaternionBundle.Ends

/-- At late times a connection on an end is one over the cylinder. -/
private theorem exists_isConnection_cylinder {e : F.End J} {τ : M → ℝ} (hτ : IsSmoothFunction I τ)
    (hτe : ∀ p ∈ e.toEnd.map.source, τ (e.toEnd.map p) = e.toEnd.sign * p.1) {a : M → FormSpace}
    (ha : F.IsConnection a) : ∃ b, e.bundle.cylinder.IsConnection b ∧
      ∀ p : ℝ × e.toEnd.Slice, 2 < e.toEnd.sign * p.1 → b =ᶠ[𝓝 p] a ∘ e.toEnd.map := by
  have hφ : IsSmoothFunction I fun x => 1 - stepCutoff 1 (τ x) :=
    (contDiff_const.sub (contDiff_stepCutoff 1)).contMDiff.comp hτ
  refine ⟨e.toEnd.pull fun x => (1 - stepCutoff 1 (τ x)) • a x,
    ⟨MetricFrame.End.isSmooth_pull e.isIdentification.forms (ha.smul hφ).1 one_pos
      fun p hp h => ?_, fun p i => ?_⟩, fun p hp => ?_⟩
  · rw [hτe p hp, stepCutoff_eq_one h, sub_self, zero_smul]
  · by_cases hp : p ∈ e.toEnd.map.source
    · rw [MetricFrame.End.pull_apply _ hp]
      exact (ha.smul hφ).2 _ i
    · rw [MetricFrame.End.pull, indicator_of_notMem hp]
      rfl
  · have h1 : Continuous fun q : ℝ × e.toEnd.Slice => e.toEnd.sign * q.1 := by fun_prop
    filter_upwards [(isOpen_Ioi.preimage h1).mem_nhds hp] with q hq
    have hq' := (e.toEnd.mem_source_map q).2 (two_pos.trans hq)
    refine (MetricFrame.End.pull_apply _ hq').trans ?_
    rw [Function.comp_apply, hτe q hq', stepCutoff_eq_zero (le_of_eq_of_le (by norm_num)
      (le_of_lt hq)), sub_zero, one_smul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Perturbation F}
  {R : ℝ} {A : M → FormSpace}

/-- The derivative of a perturbation is bounded on each slice of an end. -/
private theorem exists_orderSize_deriv_le {e : F.End J} {τ : M → ℝ} (hτ : IsSmoothFunction I τ)
    (hτe : ∀ p ∈ e.toEnd.map.source, τ (e.toEnd.map p) = e.toEnd.sign * p.1)
    (hP : e.IsSliceTermAfter P.toFun R) (hA : F.IsConnection A) {m : ℕ} {K : ℝ≥0}
    (hK : ∀ x, F.forms.orderSize m A x ≤ K) : ∃ C : ℝ≥0, ∀ w, F.IsConnection w →
      (∀ᵐ x ∂T.volume, P.majorant.toFun (fun y => ‖w y‖ₑ) x ≠ ⊤) →
      ∀ t, max R 2 < e.toEnd.sign * t → ∀ B : ℝ≥0,
        (∀ y, F.forms.orderSize m w (e.toEnd.map (t, y)) ≤ B) →
          ∀ y, F.values.orderSize m (P.deriv A w) (e.toEnd.map (t, y)) ≤ C * B := by
  obtain ⟨D, hD, hDA⟩ := exists_isConnection_cylinder hτ hτe hA
  obtain ⟨C, hC⟩ := e.term.exists_orderSize_line_deriv_le m K
  refine ⟨C, fun w hw hwm t ht B hB y => ?_⟩
  obtain ⟨b, hb, hbw⟩ := exists_isConnection_cylinder hτ hτe hw
  have h2 {p : ℝ × e.toEnd.Slice} (hp : max R 2 < e.toEnd.sign * p.1) : 2 < e.toEnd.sign * p.1 :=
    (le_max_right _ _).trans_lt hp
  have hs {p : ℝ × e.toEnd.Slice} (hp : max R 2 < e.toEnd.sign * p.1) : p ∈ e.toEnd.map.source :=
    (e.toEnd.mem_source_map p).2 (two_pos.trans (h2 hp))
  have hO : IsOpen {p : ℝ × e.toEnd.Slice | max R 2 < e.toEnd.sign * p.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  have hd := P.isSmooth_deriv hA hw
  have h3 : EqOn (e.term.line.deriv D b) (P.deriv A w ∘ e.toEnd.map)
      {p | max R 2 < e.toEnd.sign * p.1} := by
    refine MetricBundle.eqOn_of_ae_eq hO
      (fun p _ => (e.term.line.isSmooth_deriv hD hb).isSmoothAt p)
      (fun p hp => (e.isIdentification.values.isSmoothAt_comp_iff (hs hp)).2 (hd.isSmoothAt _)) ?_
    filter_upwards [e.toEnd.isIdentification.ae_comp hwm] with p h1 hp
    have h4 {a : M → FormSpace} {d : ℝ × e.toEnd.Slice → FormSpace} (h : ∀ p : ℝ × e.toEnd.Slice,
        2 < e.toEnd.sign * p.1 → d =ᶠ[𝓝 p] a ∘ e.toEnd.map) :
        timeSlice d p.1 = e.slice a p.1 := funext fun z =>
      congrArg (fun v : FormSpace => WithLp.toLp 2 fun i : Fin 3 => v i.succ)
        (h (p.1, z) (h2 hp)).self_of_nhds
    rw [SliceTerm.line_deriv, h4 hDA, h4 hbw]
    exact (QuaternionBundle.End.IsSliceTermAfter.deriv_eq (R := max R 2)
      (fun A hA t y ht => hP A hA t y ((le_max_left _ _).trans_lt ht))
        (two_pos.le.trans (le_max_right _ _)) hA hw hp (h1 (hs hp))).symm
  have h4 {a : M → FormSpace} {d : ℝ × e.toEnd.Slice → FormSpace} (ha : F.forms.IsSmooth a)
      (h : ∀ p : ℝ × e.toEnd.Slice, 2 < e.toEnd.sign * p.1 → d =ᶠ[𝓝 p] a ∘ e.toEnd.map)
      (y : e.toEnd.Slice) :
      e.bundle.cylinder.forms.orderSize m d (t, y) = F.forms.orderSize m a (e.toEnd.map (t, y)) :=
    (MetricBundle.orderSize_congr_of_eventuallyEq m (h _ (h2 ht))).trans
      (e.isIdentification.forms.orderSize_comp m (hs ht) (ha.isSmoothAt _))
  rw [← e.isIdentification.values.orderSize_comp m (hs ht) (hd.isSmoothAt _),
    ← MetricBundle.orderSize_congr_of_eventuallyEq m (h3.eventuallyEq_of_mem (hO.mem_nhds ht))]
  exact hC D b t B hD hb (fun z => (h4 hA.1 hDA z).trans_le (hK _))
    (fun z => (h4 hw.1 hbw z).trans_le (hB z)) y

/-- **The derivative of a perturbation is bounded** in the norms of the covariant derivatives, at a
connection which is bounded with its derivatives. -/
theorem Perturbation.exists_eLpNorm_orderSize_deriv_le_of_le (P : Perturbation F)
    (hA : F.IsConnection A) {m : ℕ} {K : ℝ≥0} (hK : ∀ x, F.forms.orderSize m A x ≤ K) :
    ∃ C : ℝ≥0, ∀ a, F.IsConnection a → eLpNorm (F.values.orderSize m (P.deriv A a)) 2 T.volume ≤
      C * eLpNorm (F.forms.orderSize m a) 2 T.volume := by
  obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
  set R : ℝ≥0 := max 1 (P.majorant.bound * K)
  have hR : 1 ≤ R := le_max_left _ _
  have h1 : eLpNormEssSup (F.forms.orderSize m A) T.volume ≤ K :=
    essSup_le_of_ae_le _ (.of_forall hK)
  have h2 : ∀ᵐ x ∂T.volume, P.majorant.toFun (F.forms.orderSize m A) x ≤ P.majorant.bound * K := by
    have h3 := P.majorant.eLpNorm_le (MetricBundle.measurable_orderSize m hA.1) le_top
    rw [eLpNorm_exponent_top, eLpNorm_exponent_top] at h3
    filter_upwards [enorm_ae_le_eLpNormEssSup (P.majorant.toFun (F.forms.orderSize m A)) T.volume]
      with x hx
    exact hx.trans (h3.trans (mul_le_mul_right h1 _))
  refine ⟨(C + 1) * R ^ m * P.majorant.bound, fun a ha => ?_⟩
  have h3 : ∀ᵐ x ∂T.volume, F.values.orderSize m (P.deriv A a) x ≤
      ((C + 1) * R ^ m : ℝ≥0) * P.majorant.toFun (F.forms.orderSize m a) x := by
    filter_upwards [h2] with x hx
    obtain h0 | h0 := eq_or_ne (P.majorant.toFun (F.forms.orderSize m a) x) ⊤
    · rw [h0, ENNReal.mul_top (by positivity)]
      exact le_top
    obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, (B : ℝ≥0∞) = P.majorant.toFun (F.forms.orderSize m a) x :=
      ⟨_, ENNReal.coe_toNNReal h0⟩
    refine (hC A a x R B hA ha hR (fun i hi him => ?_) fun i him => ?_).trans ?_
    · refine (P.majorant.mono (fun y => MetricBundle.orderSize_le_orderSize him) x).trans
        (hx.trans ?_)
      rw [← ENNReal.coe_mul, ← ENNReal.coe_pow]
      exact ENNReal.coe_le_coe.2 ((le_max_right 1 _).trans (le_self_pow₀ hR (by omega)))
    · refine (P.majorant.mono (fun y => MetricBundle.orderSize_le_orderSize him) x).trans ?_
      rw [← hB]
      exact le_mul_of_one_le_right zero_le (one_le_pow₀ (ENNReal.one_le_coe_iff.2 hR))
    · rw [← hB]
      norm_cast
      rw [mul_right_comm]
      gcongr
      exact le_self_add
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := (C + 1) * R ^ m)
    (g := P.majorant.toFun (F.forms.orderSize m a)) h3 2).trans ?_
  rw [ENNReal.coe_mul ((C + 1) * R ^ m), mul_assoc]
  exact mul_le_mul_right (P.majorant.eLpNorm_le (MetricBundle.measurable_orderSize m ha.1)
    one_le_two) _

/-- **The derivative of a perturbation** keeps exponential decay. -/
theorem QuaternionBundle.Ends.deriv_mem_decayingValues [T2Space M] [Finite κ] {W : F.Ends N ε}
    {A₁ : M → FormSpace} {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hA₁ : F.IsConnection A₁)
    (hA₁B : ∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B k y))
    (hA : F.IsConnection A) (hd : A - A₁ ∈ W.decayingForms) {w : M → FormSpace}
    (hw : w ∈ W.decayingForms) : P.deriv A w ∈ W.decayingValues := by
  obtain ⟨hw, δ, hδ, h⟩ := hw
  have hs := P.isSmooth_deriv hA hw
  obtain ⟨C, hC⟩ := h 1
  have h1 := Perturbation.ae_majorant_ne_top (P := P) hw.1 (exists_isJet_of_exp hw.1 hδ hC).1.2.ne
  refine ⟨hs, fun x k => ?_, (exists_orderSize_le_exp_iff hs).2 fun k => ⟨δ, hδ, fun m => ?_⟩⟩
  · have h2 : IsParallel F.values F.imaginaryValues (imaginaryPart (n := 4)) :=
      MetricBundle.isParallel_projection (F.isInvariant_imaginary.tensor T.values)
    have h3 := QuaternionBundle.isParallel_toForm_values.isSmooth (h2.isSmooth hs)
    rw [MetricBundle.eqOn_of_ae_eq isOpen_univ (fun x _ => hs.isSmoothAt x)
      (fun x _ => h3.isSmoothAt x) (by
        filter_upwards [h1] with x hx _
        exact (toForm_imaginaryPart (Perturbation.re_deriv hA hw x hx)).symm) (mem_univ x)]
    exact InstantonKnot.re_toForm _ k
  · obtain ⟨K, hK⟩ := QuaternionBundle.Ends.exists_orderSize_le_of_sub_mem hA₁ hA₁B hd m
    obtain ⟨C, hC⟩ := exists_orderSize_deriv_le (e := W.toEnd k) W.isEndSystem.contMDiff
      (W.isEndSystem.apply_map k) (hP k) hA hK
    obtain ⟨D, hD⟩ := h m
    refine ⟨C * D, max R 2 + 1, fun p hp => ?_⟩
    have hp' : max R 2 < ε k * p.1 := by linarith
    refine (hC w hw h1 p.1 hp' (D * (Real.exp (-δ * (ε k * p.1))).toNNReal) (fun y => ?_)
      p.2).trans_eq ?_
    · refine (hD _).trans_eq ?_
      have h2 : W.time ((W.endAt k).map (p.1, y)) = ε k * p.1 := W.isEndSystem.apply_map k _
        (((W.endAt k).mem_source_map _).2 (two_pos.trans ((le_max_right _ _).trans_lt hp')))
      rw [ENNReal.coe_mul]
      exact congrArg (fun t => D * ENNReal.ofReal (Real.exp (-δ * t))) h2
    · rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc]
      rfl

end FurtherProofs.Orbifold
