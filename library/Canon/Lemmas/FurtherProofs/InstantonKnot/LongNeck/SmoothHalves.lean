/-
Solutions on long necks converge with all derivatives on the halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.SmoothTransforms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.NearbySolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.WedgeForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EventualTangent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SquareLimits

/-!
# Solutions on long necks converge on the halves

On manifolds with longer and longer necks let solutions be sums of connections, which on the left
half are a given solution, and of small forms in the slice.  Then they converge on the left half
with all derivatives, and so do solutions of the linearised equations.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.hasSmoothLimit_add_toForm`: the solutions.
* `FurtherProofs.InstantonKnot.LongNeck.HasSmoothLimit.tangent`: solutions of the linearised
  equations.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open MeasureTheory Set Filter Manifold Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {s : L → ℝ}
  {s' : R → ℝ} {F' : QuaternionBundle T'} {P' : Perturbation F'} {a : L → FormSpace}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {P : ∀ i, Perturbation (F i)} (hP : ∀ i, (X i).IsHalfTerm (P i) P') (hr : Tendsto r l atTop)
  {G : ∀ i, M i → FormSpace} {w : ∀ i, M i → ImaginaryForm 4}
  {J : ∀ i, (F i).imaginaryForms.jets}

omit [∀ i, BoundarylessManifold I (M i)] in
/-- Smooth forms on the left halves. -/
private theorem exists_isJet_leftJets (hF : ∀ i, F'.imaginaryForms.IsIdentification
      (F i).imaginaryForms (X i).left) (hJ : ∀ i, (F i).imaginaryForms.IsJet (J i).1 (w i)) :
    ∃ b : ι → L → ImaginaryForm 4, ∀ i, F'.imaginaryForms.IsJet
      ((X i).leftJets (hF i) (J i)).1 (b i) ∧
        ∀ x, s x < 7 / 4 * r i → b i x = w i ((X i).left x) := by
  refine ⟨_, fun i => ⟨((X i).isSharedCutoff_edge (a := 13 / 16) (by norm_num)).isJet_cutJets
    (hF i) (hJ i), fun y hy => ?_⟩⟩
  rw [edge_eq_one, one_smul]
  rw [sub_le_iff_le_add, div_le_iff₀ (X i).pos]
  linarith

include hP hr in
/-- Small forms in the slice converge to zero with all derivatives on the left halves. -/
private theorem isSmoothLimit_zero (hE : finrank ℝ E' = 4) {C : ℝ≥0}
    (hC : F'.imaginaryForms.IsEmbedded C) (ha : F'.IsSolution P'.toFun a)
    (hG : ∀ i, (F i).IsConnection (G i))
    (hGa : ∀ᶠ i in l, ∀ x, s x < r i / 2 → G i ((X i).left x) = a x)
    (hJ : ∀ i, (F i).imaginaryForms.IsJet (J i).1 (w i)) (hJ0 : Tendsto (fun i => ‖J i‖) l (𝓝 0))
    (h0 : ∀ᶠ i in l, ∀ y, (P i).equation (G i + fun y => toForm (w i y)) y = 0)
    (hc : ∀ᶠ i in l, ∀ y, (F i).deformation (G i) (fun y => toForm (w i y)) y 0 = 0)
    {b : ι → L → ImaginaryForm 4} (hb : ∀ i, F'.imaginaryForms.IsJet
      ((X i).leftJets (hP i).isIdentification_imaginaryForms (J i)).1 (b i) ∧
        ∀ x, s x < 7 / 4 * r i → b i x = w i ((X i).left x)) :
    F'.forms.IsSmoothLimit l (fun i x => toForm (b i x)) 0 := by
  have hbc (i : ι) := F'.isConnection_toForm (hb i).1.isSmooth
  have hwc (i : ι) := (F i).isConnection_toForm (hJ i).isSmooth
  refine Perturbation.isSmoothLimit_zero (P := P') hE ha.isConnection (P'.isSmooth ha.isConnection)
    hbc ?_ fun K hK => ?_
  · have h1 : Tendsto (fun i => ENNReal.ofReal (2 * ‖J i‖)) l (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hJ0.const_mul 2)
    have h2 := ENNReal.Tendsto.const_mul h1 (.inr (ENNReal.coe_ne_top (r := C)))
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hr.eventually_ge_atTop (8 * neckSlope)] with i hi
    refine (Problem.eLpNorm_toForm_le hC (hb i).1).2.trans (mul_le_mul_right ?_ _)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((X i).norm_leftJets_le _ hi _)
  · rcases l.eq_or_neBot with rfl | hl
    · exact eventually_bot
    have hs : Continuous s := (X hl.nonempty.some).isNeckTime_left.contMDiff.continuous
    filter_upwards [hr.eventually_gt_atTop 0, eventually_lt_of_isCompact hr hs hK one_half_pos, hGa,
      h0, hc] with i hi hiK hi1 hi2 hi3 x hx
    have h1 (y : L) (hy : s y < r i / 2) : b i y = w i ((X i).left y) := (hb i).2 y (by linarith)
    have hxr : s x < r i / 2 := by linarith [hiK x hx]
    refine Perturbation.deformation_eq_of_equation ha (hbc i) ?_ ?_
    · rw [← QuaternionBundle.deformation_comp (F := F i) (A := G i) (a := fun y => toForm (w i y))
        (hP i).isIdentification ?_ ((hwc i).1.isSmoothAt _).isDiffAt (hi1 x hxr).symm ?_]
      · exact hi3 _
      · rw [(X i).isNeckHalf_left.source_eq]
        exact hxr.trans_le (by linarith)
      · filter_upwards [(isOpen_lt hs continuous_const).mem_nhds hxr] with y hy
        exact congrArg toForm (h1 y hy)
    · rw [← (hP i).equation_eq ((hG i).add (hwc i)) (ha.isConnection.add (hbc i)) (half_pos hi)
        (by linarith) (fun y hy => ?_) hxr]
      · exact hi2 _
      · exact congrArg₂ (· + ·) (hi1 y hy) (congrArg toForm (h1 y hy).symm)

include hP hr in
/-- **Solutions in the slice of glued connections** on long necks converge with all derivatives on
the left halves. -/
theorem hasSmoothLimit_add_toForm (hE : finrank ℝ E' = 4) {C : ℝ≥0}
    (hC : F'.imaginaryForms.IsEmbedded C) (ha : F'.IsSolution P'.toFun a)
    (hG : ∀ i, (F i).IsConnection (G i))
    (hGa : ∀ᶠ i in l, ∀ x, s x < r i / 2 → G i ((X i).left x) = a x)
    (hJ : ∀ i, (F i).imaginaryForms.IsJet (J i).1 (w i)) (hJ0 : Tendsto (fun i => ‖J i‖) l (𝓝 0))
    (h0 : ∀ᶠ i in l, ∀ y, (P i).equation (G i + fun y => toForm (w i y)) y = 0)
    (hc : ∀ᶠ i in l, ∀ y, (F i).deformation (G i) (fun y => toForm (w i y)) y 0 = 0) :
    HasSmoothLimit l X F' (fun i => G i + fun y => toForm (w i y)) a := by
  obtain ⟨b, hb⟩ := exists_isJet_leftJets (fun i => (hP i).isIdentification_imaginaryForms) hJ
  have h1 := isSmoothLimit_zero hP hr hE hC ha hG hGa hJ hJ0 h0 hc hb
  refine ⟨fun i => a + fun x => toForm (b i x), fun i => ha.isConnection.add
    (F'.isConnection_toForm (hb i).1.isSmooth), ?_, fun K hK m ε hε => ?_⟩
  · filter_upwards [hr.eventually_gt_atTop 0, hGa] with i hi h2 x hx
    exact congrArg₂ (· + ·) (h2 x hx) (congrArg toForm ((hb i).2 x (by linarith)).symm)
  · simpa only [sub_zero, add_sub_cancel_left] using h1 K hK m ε hε

include hP hr in
/-- **Solutions of the linearised equations** on long necks which converge in the mean on the left
halves converge there with all derivatives. -/
theorem HasSmoothLimit.tangent {C : ℝ≥0} (hC : F'.imaginaryForms.IsEmbedded C)
    {A : ∀ i, M i → FormSpace} (hAa : HasSmoothLimit l X F' A a)
    (hA : ∀ i, (F i).IsConnection (A i)) (ha : F'.IsConnection a)
    (hJ : ∀ i, (F i).imaginaryForms.IsJet (J i).1 (w i))
    (h0 : ∀ᶠ i in l, ∀ y, (F i).deformation (A i) (fun y => toForm (w i y)) y +
      (P i).deriv (A i) (fun y => toForm (w i y)) y = 0)
    {J' : F'.imaginaryForms.jets} {w' : L → ImaginaryForm 4} (hJ' : F'.imaginaryForms.IsJet J'.1 w')
    (hJJ' : Tendsto (fun i => (X i).leftJets (hP i).isIdentification_imaginaryForms (J i)) l
      (𝓝 J')) :
    HasSmoothLimit l X F' (fun i y => toForm (w i y)) fun x => toForm (w' x) := by
  obtain ⟨b, hb⟩ := exists_isJet_leftJets (fun i => (hP i).isIdentification_imaginaryForms) hJ
  obtain ⟨a', ha', hAa, hlim⟩ := hAa
  have hbc (i : ι) := F'.isConnection_toForm (hb i).1.isSmooth
  have hwc (i : ι) := (F i).isConnection_toForm (hJ i).isSmooth
  refine ⟨fun i x => toForm (b i x), hbc, (hr.eventually_gt_atTop 0).mono fun i hi x hx =>
    congrArg _ ((hb i).2 x (by linarith)).symm, MetricBundle.isSmoothLimit_of_eLpNorm
      (fun i => (hbc i).1) (F'.isConnection_toForm hJ'.isSmooth).1 (fun m K hK => ?_) fun K hK =>
        ?_⟩
  · refine Perturbation.exists_eventually_orderSize_tangent_le (P := P') ha' (fun m K hK => ?_) hbc
      (fun K hK => ?_) (fun K hK => ?_) m hK
    · obtain ⟨D, hD⟩ := ha.1.exists_orderSize_le_of_isCompact hK m
      refine ⟨1 + D, (hlim K hK m 1 one_pos).mono fun i hi x hx => ?_⟩
      have h1 := MetricBundle.orderSize_add_le m ((ha' i).sub ha).1 ha.1 x
      simp only [Pi.sub_apply, sub_add_cancel] at h1
      rw [ENNReal.coe_add, ENNReal.coe_one]
      exact h1.trans (add_le_add (hi x hx) (hD x hx))
    · refine ⟨‖J'‖₊ + 1, (hJJ'.nnnorm.eventually_le_const (lt_add_one _)).mono fun i hi => ?_⟩
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((Problem.eLpNorm_toForm_le hC (hb i).1).1.trans (ENNReal.coe_le_coe.2 hi))
    · rcases l.eq_or_neBot with rfl | hl
      · exact eventually_bot
      have hs : Continuous s := (X hl.nonempty.some).isNeckTime_left.contMDiff.continuous
      filter_upwards [hr.eventually_gt_atTop 0, eventually_lt_of_isCompact hr hs hK one_half_pos,
        hAa, h0] with i hi hiK hi1 hi2 x hx
      have h1 (y : L) (hy : s y < r i / 2) : b i y = w i ((X i).left y) := (hb i).2 y (by linarith)
      have hxr : s x < r i / 2 := by linarith [hiK x hx]
      rw [← QuaternionBundle.deformation_comp (F := F i) (A := A i) (a := fun y => toForm (w i y))
        (hP i).isIdentification ?_ ((hwc i).1.isSmoothAt _).isDiffAt (hi1 x hxr).symm ?_,
        ← (hP i).deriv_eq (hA i) (ha' i) (half_pos hi) (by linarith) hi1 (hwc i) (hbc i) ?_ ?_
          (fun y hy => congrArg toForm (h1 y hy).symm) hxr]
      · exact hi2 _
      · exact (toForm.toContinuousLinearMap.comp_memLp'
          ((memLp_congr_ae (hJ i).fst_ae_eq).1 (Lp.memLp (J i).1.fst))).eLpNorm_ne_top
      · exact (toForm.toContinuousLinearMap.comp_memLp'
          ((memLp_congr_ae (hb i).1.fst_ae_eq).1 (Lp.memLp _))).eLpNorm_ne_top
      · rw [(X i).isNeckHalf_left.source_eq]
        exact hxr.trans_le (by linarith)
      · filter_upwards [(isOpen_lt hs continuous_const).mem_nhds hxr] with y hy
        exact congrArg toForm (h1 y hy)
  · have h1 : Tendsto (fun i => ‖(X i).leftJets (hP i).isIdentification_imaginaryForms (J i) -
        J'‖ₑ) l (𝓝 0) := by
      simpa using (tendsto_iff_enorm_sub_tendsto_zero).1 hJJ'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun i => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have h2 := (Problem.eLpNorm_toForm_le
      (J := (X i).leftJets (hP i).isIdentification_imaginaryForms (J i) - J') hC
        ((hb i).1.sub hJ')).1
    simp only [map_sub] at h2
    exact h2

end FurtherProofs.InstantonKnot.LongNeck
