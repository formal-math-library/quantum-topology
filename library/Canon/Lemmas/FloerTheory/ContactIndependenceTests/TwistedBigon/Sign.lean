/-
A strip of a family with the sign minus one between two different generators.
-/
import Canon.Lemmas.FloerTheory.ContactIndependenceTests.TwistedBigon.Orientation
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StripModel

/-!
# The sign of the twisted bigon

Along the disk the operator of the family and that of the standard path are one normal form of
index zero, and it is injective, hence invertible.  The families cut off at successive times are
continuous tamed fields, so the disk has a sign in every coherent orientation; changing the
orientation at the starting crossing reverses it.  So both `1` and `-1` occur as signs of a strip
of a family that varies, between two different generators.

## Main results

* `FloerTheory.ContactIndependence.TwistedBigon.exists_hasStripSign`: every system gives a sign.
* `FloerTheory.ContactIndependence.TwistedBigon.exists_orientation_hasStripSign`: some system gives
  `-1`, some `1`.
-/

open Set Filter HeegaardFloer SingularInstanton
open FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence (HasStripSign emptyBorder cutPath cutFamily cutClock sweepTime
  cutClock_le cutClock_of_le le_cutClock)
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerTheory.ContactIndependence.TwistedBigon

/-- The operator of the linearisation. -/
def stripMap₄ : StripW 2 →L[ℝ] StripE 2 :=
  TR.linOperator (fun _ => Gauge.mulI 2) linearRep.potential

theorem sum_floor_endAngle (σ : ℤˣ) : ∑ k, ⌊endAngle σ k / π⌋ = -1 := by
  have e : π / 2 / π = (1 / 2 : ℝ) := by field_simp
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [Fin.sum_univ_two, endAngle, neg_div] <;> rw [e] <;> norm_num

/-- **The linearisation is invertible.** -/
theorem isFraming_emptyBorder : (emptyBorder 2).IsFraming (modelOperator linearRep.potential)
    (stripSections 2) (stripTargets 2) (stripForms 2) := by
  have hR := realises_modelOperator two_lt_four four_ne_top (isGeneric_endAngle (-1))
    (isGeneric_endAngle 1) isPotential_linearRep
  obtain ⟨hF, hindex⟩ := isFredholm_index_modelOperator (p := 4) two_lt_four four_ne_top
    (isGeneric_endAngle (-1)) (isGeneric_endAngle 1) isPotential_linearRep
  have hb : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < couplingWeight (s, 0) := fun s hs => by
    have hp : (s, (0 : ℝ)) ∈ HeegaardFloer.strip := mem_strip (Ioo_subset_Icc_self hs)
    simp only [couplingWeight, bump_zero, (re_bigonStrip hp).1 rfl, mul_one]
    exact mul_pos (mul_pos (by norm_num) (Complex.normSq_pos.2 (bigonFrame_ne_zero hp)))
      (velocity_pos 0)
  have hinj : Function.Injective stripMap₄ := by
    refine (injective_iff_map_eq_zero stripMap₄).2 fun w hw => ?_
    obtain ⟨u, rfl⟩ := hR.regular w 0 (by rw [map_zero]; exact hw)
    have h0 : (stripRealisation two_lt_four four_ne_top).tgt
        ⟨modelOperator linearRep.potential u, hR.mapsTo u⟩ = 0 := (hR.comm u).symm.trans hw
    rw [← map_zero (stripRealisation (d := 2) two_lt_four four_ne_top).tgt] at h0
    have hu : modelOperator linearRep.potential u = 0 :=
      congrArg Subtype.val ((stripRealisation two_lt_four four_ne_top).tgt_injective h0)
    have := eq_zero_of_operator_eq_zero contDiffOn_couplingWeight.continuousOn
      (fun p _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (bump_mem_Icc _).1)
        (bump_mem_Icc _).1) (Complex.normSq_nonneg _)) (velocity_pos _).le) hb
      (fun p hp => (bigonFrame_bounds hp).1.le)
      (fun s hs => (bigonFrame_bounds (mem_strip (Ioo_subset_Icc_self hs))).1) u.2 hu
    rw [show u = 0 from Subtype.ext this, map_zero]
  have hsurj : Function.Surjective stripMap₄ := by
    have hi : stripMap₄.toLinearMap.index = 0 :=
      hindex.trans (by rw [sum_floor_endAngle, sum_floor_endAngle, sub_self])
    rw [LinearMap.index_of_injective hinj, neg_eq_zero, Int.natCast_eq_zero] at hi
    have : Module.Finite ℝ (StripE 2 ⧸ stripMap₄.toLinearMap.range) := hF.finite_coker
    exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1
      (Module.finrank_zero_iff.1 hi))
  have : IsEmpty (Fin (emptyBorder 2).m) := ⟨fun j => j.elim0⟩
  refine ((stripRealisation two_lt_four four_ne_top).isFraming_iff hR hF (emptyBorder 2)
    (fun j => j.elim0) (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0).2 ⟨?_, ?_⟩
  · intro x y h
    rw [bordered_apply, bordered_apply] at h
    refine Prod.ext (hinj ?_) (funext fun j => j.elim0)
    have h1 := congrArg Prod.fst h
    simp only [Fintype.sum_empty, add_zero] at h1
    exact h1
  · intro z
    obtain ⟨w, hw⟩ := hsurj z.1
    refine ⟨(w, fun j => j.elim0), Prod.ext ?_ (funext fun i => i.elim0)⟩
    rw [bordered_apply, Fintype.sum_empty, add_zero]
    exact hw

/-- A member of the family read in the frame. -/
theorem lead_linearRep (t : ℝ) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    lead linearRep (fun s => family s t) p =
      sheared (weight p.1 t (inFirst (bigonStrip p)) * Complex.normSq (bigonFrame p)) := by
  have hF := bigonFrame_ne_zero hp
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  simp only [lead, GLUB.flatPath, linearRep, rep_coframe, rep_frame, rep_map, family,
    ContinuousLinearMap.comp_apply, mulPair_apply, sheared_apply]
  fin_cases k <;> simp [framePair, ← Complex.mul_conj]
  · field_simp
  · field_simp

theorem familyOperator_family :
    familyOperator linearRep family = modelOperator linearRep.potential := by
  funext ξ p
  by_cases hp : p ∈ HeegaardFloer.strip
  · show linearRep.operator (fun s => family s p.2) ξ p = _
    refine (congrFun (congrFun (operator_eq_fieldOperator linearRep _) ξ) p).trans ?_
    rw [fieldOperator_apply _ _ _ hp,
      show modelOperator linearRep.potential ξ p = _ from fieldOperator_apply _ _ _ hp,
      lead_linearRep _ hp]
    simp [weight, sheared_zero]
  · simp [familyOperator, StripRep.operator, fieldOperator_of_notMem _ _ _ hp, hp]

theorem operator_standardPath :
    linearRep.operator standardPath = modelOperator linearRep.potential := by
  funext ξ p
  by_cases hp : p ∈ HeegaardFloer.strip
  · refine (congrFun (congrFun (operator_eq_fieldOperator linearRep _) ξ) p).trans ?_
    rw [fieldOperator_apply _ _ _ hp,
      show modelOperator linearRep.potential ξ p = _ from fieldOperator_apply _ _ _ hp,
      show standardPath = fun s => family s 1 from funext fun s => (family_of_le s (by simp)).symm,
      lead_linearRep _ hp]
    simp [weight, bump_of_le (show (3 : ℝ) / 4 ≤ |1| by norm_num), sheared_zero]
  · simp [StripRep.operator, fieldOperator_of_notMem _ _ _ hp, hp]

/-- The operators of the cut families are those of the cut fields. -/
theorem familyOperator_cutPath (τ : ℝ) : familyOperator linearRep (cutPath family 1 τ) =
    fieldOperator (cutLead (sweepTime 1 τ)) linearRep.potential := by
  funext ξ p
  by_cases hp : p ∈ HeegaardFloer.strip
  · show linearRep.operator (fun s => family s (cutClock (sweepTime 1 τ) p.2)) ξ p = _
    refine (congrFun (congrFun (operator_eq_fieldOperator linearRep _) ξ) p).trans ?_
    rw [fieldOperator_apply _ _ _ hp, fieldOperator_apply _ _ _ hp,
      lead_linearRep _ hp]
    rfl
  · simp [familyOperator, StripRep.operator, fieldOperator_of_notMem _ _ _ hp, hp]

/-- At the two ends of the cut path the operator is the linearisation. -/
theorem familyOperator_cutPath_ends {τ : ℝ} (hτ : τ = 0 ∨ τ = 1) :
    familyOperator linearRep (cutPath family 1 τ) = modelOperator linearRep.potential := by
  rw [familyOperator_cutPath]
  funext ξ p
  by_cases hp : p ∈ HeegaardFloer.strip
  · rw [fieldOperator_apply _ _ _ hp,
      show modelOperator linearRep.potential ξ p = _ from fieldOperator_apply _ _ _ hp]
    have hz : cutCoefficient (sweepTime 1 τ) p = 0 := by
      rcases hτ with rfl | rfl
      · have h := cutClock_le (sweepTime 1 0) p.2
        have : (3 : ℝ) / 4 ≤ |cutClock (sweepTime 1 0) p.2| := by
          refine le_trans ?_ (neg_le_abs _)
          norm_num [sweepTime] at h ⊢
          linarith
        simp [cutCoefficient, weight, bump_of_le this]
      · rcases le_total p.2 (sweepTime 1 1) with h | h
        · simp [cutCoefficient, weight, cutClock_of_le h]
        · have h' := le_cutClock h
          have : (3 : ℝ) / 4 ≤ |cutClock (sweepTime 1 1) p.2| := by
            refine le_trans ?_ (le_abs_self _)
            norm_num [sweepTime] at h' ⊢
            linarith
          simp [cutCoefficient, weight, bump_of_le this]
    simp [cutLead, hz, sheared_zero]
  · simp [fieldOperator_of_notMem _ _ _ hp]

theorem norm_sheared_sub_le (a b : ℝ) : ‖sheared a - sheared b‖ ≤ |a - b| * ‖shear‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [show (sheared a - sheared b) v = (a - b) • shear v by simp [sheared, sub_smul],
    norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (shear.le_opNorm v) (abs_nonneg _)

/-- The cut fields depend continuously on the time of the cut, uniformly on the strip. -/
theorem isSupContinuous_cutLead :
    IsSupContinuous (fun τ => cutLead (sweepTime 1 τ)) (Icc (0 : ℝ) 1) := by
  intro τ₀ hτ₀ ε hε
  set S : Set (ℝ × (ℝ × ℝ)) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2)
  have hc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => cutCoefficient (sweepTime 1 q.1) q.2) S :=
    ContinuousOn.comp (g := fun q : ℝ × (ℝ × ℝ) => cutCoefficient q.1 q.2)
      (f := fun q : ℝ × (ℝ × ℝ) => (sweepTime 1 q.1, q.2)) continuousOn_cutCoefficient
      ((Continuous.prodMk ((by unfold sweepTime; fun_prop : Continuous (sweepTime 1)).comp
        continuous_fst) continuous_snd).continuousOn)
      fun q hq => ⟨mem_univ _, hq.2.1, mem_univ _⟩
  have hu :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous hc
  obtain ⟨η, hη, hclose⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / (‖shear‖ + 1)) (by positivity)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds τ₀ hη), self_mem_nhdsWithin]
    with τ hd hτ p hp
  have hb : |cutCoefficient (sweepTime 1 τ) p - cutCoefficient (sweepTime 1 τ₀) p| ≤
      ε / (‖shear‖ + 1) := by
    rcases le_or_gt 2 |p.2| with h | h
    · rw [cutCoefficient_of_le _ hp h, cutCoefficient_of_le _ hp h, sub_self, abs_zero]
      positivity
    · refine (hclose (τ, p) ⟨hτ, hp.1, abs_le.1 h.le⟩ (τ₀, p) ⟨hτ₀, hp.1, abs_le.1 h.le⟩ ?_).le
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨hd, hη⟩
  refine (norm_sheared_sub_le _ _).trans ?_
  calc _ ≤ ε / (‖shear‖ + 1) * (‖shear‖ + 1) :=
        mul_le_mul hb (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- **The cuts transport the empty border.** -/
theorem exists_transportSign : ∃ σ : ℤ,
    TransportSign (fun τ => familyOperator linearRep (cutPath family 1 τ))
      (stripSections 2) (stripTargets 2) (stripForms 2) (emptyBorder 2) (emptyBorder 2) σ := by
  have hB := isPotential_linearRep.hasUniformDerivBounds
  have hAd : ∀ c, HasUniformDerivBounds ⊤ (fun _ : Unit => cutLead c) HeegaardFloer.strip :=
    fun c => (hasBoundedDeriv_of_ends (contDiffOn_cutLead c)
      (hasBoundedDeriv_endRegion (R₀ := 0) (R₁ := 1) (fun p hp => contDiffOn_cutLead c p hp.1)
        contDiffOn_const (convergesAtEnd_cutLead c 1) one_pos)
      (hasBoundedDeriv_endRegion (R₀ := 0) (R₁ := 1) (fun p hp => contDiffOn_cutLead c p hp.1)
        contDiffOn_const (convergesAtEnd_cutLead c (-1)) one_pos)).uniform
  have hF : ∀ c, (TR.linOperator (cutLead c) linearRep.potential :
      StripW 2 →L[ℝ] StripE 2).IsFredholm := fun c =>
    (isTamedField_cutLead c).isFredholm two_lt_four four_ne_top (isGeneric_endAngle (-1))
      (isGeneric_endAngle 1) isPotential_linearRep
  have hR : ∀ c, (realisation 2).Realises (fieldOperator (cutLead c) linearRep.potential)
      (TR.linOperator (cutLead c) linearRep.potential) := fun c => by
    obtain ⟨k, hk⟩ := (isTamedField_cutLead c).exists_edge_bound
    exact realises_fieldOperator two_lt_four four_ne_top (hAd c) hB
      (fun _ _ v => sheared_sheared _ v) hk (hF c)
  have hc : ContinuousOn (fun τ => (TR.linOperator (cutLead (sweepTime 1 τ)) linearRep.potential :
      StripW 2 →L[ℝ] StripE 2)) (Icc (0 : ℝ) 1) := by
    refine continuousOn_linOperator_of_isSupContinuous
      (A := fun τ => cutLead (sweepTime 1 τ)) (B := fun _ => linearRep.potential)
      (fun τ _ => (contDiffOn_cutLead _).continuousOn)
      (fun _ _ => isPotential_linearRep.contDiffOn.continuousOn) (fun τ _ => ?_)
      isSupContinuous_cutLead fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le
    obtain ⟨C, -, hC⟩ := (hAd (sweepTime 1 τ)).exists_norm_le
    obtain ⟨C', -, hC'⟩ := hB.exists_norm_le
    exact ⟨max C C', fun q hq => ⟨(hC () q hq).trans (le_max_left _ _),
      (hC' () q hq).trans (le_max_right _ _)⟩⟩
  obtain ⟨σ, hσ⟩ := (realisation 2).exists_transportSign (fun τ _ => hR (sweepTime 1 τ))
    (fun τ _ => hF (sweepTime 1 τ)) hc (emptyBorder 2) (emptyBorder 2)
  exact ⟨σ, transportSign_congr (fun τ _ v _ => by rw [familyOperator_cutPath]) hσ⟩

theorem hasFDerivAt_weight {p : ℝ × ℝ} :
    HasFDerivAt (fun z : Fin 2 → ℂ => weight p.1 p.2 z)
      ((1 / 4 * bump p.2 * bump (bigonStrip p).re) •
        Complex.reCLM.comp (ContinuousLinearMap.proj 0)) (inFirst (bigonStrip p)) := by
  have h1 : HasFDerivAt (fun z : Fin 2 → ℂ => (z 0).re)
      (Complex.reCLM.comp (ContinuousLinearMap.proj 0)) (inFirst (bigonStrip p)) :=
    (Complex.reCLM.comp (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℝ] ℂ)).hasFDerivAt
  have h2 := ((contDiff_bump.differentiable (by simp)) ((bigonStrip p).re)).hasDerivAt
    |>.comp_hasFDerivAt (x := inFirst (bigonStrip p)) (f := fun z : Fin 2 → ℂ => (z 0).re) h1
  refine ((h2.const_mul (1 / 4 * bump p.2)).mul
    (h1.sub_const (bigonStrip p).re)).congr_fderiv ?_
  simp [mul_smul]

theorem isFamilyLinearization_linearRep : IsFamilyLinearization linearRep family := by
  intro ξ hξ p hp
  have hps : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hn : HeegaardFloer.strip ∈ 𝓝 p :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hξd : DifferentiableAt ℝ ξ p :=
    ((hξ.1.2.1.differentiableOn (by simp)) p hps).differentiableAt hn
  have hξk : ∀ k, HasFDerivAt (fun q => ξ q k)
      ((ContinuousLinearMap.proj k).comp (fderiv ℝ ξ p)) p := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) k).hasFDerivAt.comp p
      hξd.hasFDerivAt
  obtain ⟨hFd, hode⟩ := bigonFrame_equation hps
  have hF := bigonFrame_ne_zero hps
  have hg0 := hFd.hasFDerivAt.mul (hξk 0)
  set ga := fderiv ℝ bigonFrame p
  have hinv : HasFDerivAt (fun q => (bigonFrame q)⁻¹) ((-(bigonFrame p ^ 2)⁻¹) • ga) p :=
    (((hasDerivAt_inv hF).hasFDerivAt.restrictScalars ℝ).comp p hFd.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [ga, mul_comm])
  have hg1 := hinv.mul (hξk 1)
  have hgd : HasFDerivAt (fun q => mulPair (framePair q) (ξ q))
      (ContinuousLinearMap.pi (![bigonFrame p • (ContinuousLinearMap.proj 0).comp (fderiv ℝ ξ p) +
          ξ p 0 • ga,
        (bigonFrame p)⁻¹ • (ContinuousLinearMap.proj 1).comp (fderiv ℝ ξ p) +
          ξ p 1 • ((-(bigonFrame p ^ 2)⁻¹) • ga)] : Fin 2 → (ℝ × ℝ →L[ℝ] ℂ))) p := by
    refine hasFDerivAt_pi.2 fun k => ?_
    fin_cases k
    · exact hg0
    · exact hg1
  have hmapd : fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin 2 → ℂ) (linearRep.map p) (linearRep.map q))
      p (0, 1) = inFirst (bigonSpeed (endCoord p)) := by
    rw [show (fun q => extChartAt 𝓘(ℝ, Fin 2 → ℂ) (linearRep.map p) (linearRep.map q)) =
      fun q => inFirst (bigonStrip q) from funext fun q => by simp [chartAt_self_eq, linearRep]]
    refine (DFunLike.congr_fun (inFirst.hasFDerivAt.comp p (hasFDerivAt_bigonStrip hps)).fderiv
      ((0 : ℝ), (1 : ℝ))).trans ?_
    simp
  have hz : fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin 2 → ℂ) (fun s => family s p.2)
      (linearRep.map p) (p.1, z))
        (extChartAt 𝓘(ℝ, Fin 2 → ℂ) (linearRep.map p) (linearRep.map p)) =
      (((1 / 4 * bump p.2 * bump (bigonStrip p).re) •
        Complex.reCLM.comp (ContinuousLinearMap.proj 0)).smulRight shear) := by
    rw [show (fun z => pathInChart 𝓘(ℝ, Fin 2 → ℂ) (fun s => family s p.2) (linearRep.map p)
        (p.1, z)) = fun z => Gauge.mulI 2 + weight p.1 p.2 z • shear from
      funext fun z => ContinuousLinearMap.ext fun v => by
        simp [pathInChart, chartAt_self_eq, family, sheared]
        rfl,
      show extChartAt 𝓘(ℝ, Fin 2 → ℂ) (linearRep.map p) (linearRep.map p) =
        inFirst (bigonStrip p) by simp [chartAt_self_eq, linearRep]]
    exact ((hasFDerivAt_weight.smul_const shear).const_add _).fderiv
  have hK : family p.1 p.2 (linearRep.map p) = Gauge.mulI 2 := by
    simp [linearRep, family, weight, sheared_zero]
    rfl
  have hop : familyOperator linearRep family ξ p = fderiv ℝ ξ p (1, 0) +
      Gauge.mulI 2 (fderiv ℝ ξ p (0, 1)) + linearRep.potential p (ξ p) := by
    rw [familyOperator_family]
    exact (fieldOperator_apply _ _ _ hps).trans (by rw [fderivWithin_of_mem_nhds hn])
  have hfr : (fun q => linearRep.frameInChart (linearRep.map p) q (ξ q)) =
      fun q => mulPair (framePair q) (ξ q) := by
    rw [frameInChart_eq_frame]
    rfl
  rw [hop, hmapd, hz, hfr, hgd.fderiv, hK]
  show mulPair (framePair p) (_ : Fin 2 → ℂ) =
    (_ : Fin 2 → ℂ) + Gauge.mulI 2 (_ : Fin 2 → ℂ) + (_ : Fin 2 → ℂ)
  funext k
  have hC : (Real.cosh (π / 2 * p.2) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  fin_cases k <;>
    simp [linearRep, framePair, potentialWith, diagonalPair, Gauge.mulI, Complex.real_smul]
  · linear_combination -(ξ p 0) * hode
  · have hsp : bigonSpeed (endCoord p) = bigonFrame p * (velocity p.2 : ℂ) := by
      rw [bigonFrame, velocity, Complex.ofReal_inv, mul_assoc, mul_inv_cancel₀ hC, mul_one]
    rw [hsp]
    simp [couplingWeight, map_mul, ← Complex.mul_conj]
    field_simp
    linear_combination (4 * ξ p 1) * hode

/-- **A sign between two different generators.**  In every system of orientations whose set of
paths contains the standard one the disk has a sign, and it is `1` or `-1`. -/
theorem exists_hasStripSign {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ))}
    (o : CoherentOrientation 𝒥 realPlane twistedCylinder) (hJ : standardPath ∈ 𝒥) :
    ∃ ε, HasStripSign (x := startPoint) (y := endPoint) o standardPath family 1 discClass disk ε ∧
      (ε = 1 ∨ ε = -1) := by
  obtain ⟨σ, hσ⟩ := exists_transportSign
  have he := isFraming_emptyBorder
  have hf : (emptyBorder 2).IsFraming (linearRep.operator standardPath) (stripSections 2)
      (stripTargets 2) (stripForms 2) := operator_standardPath ▸ he
  refine ⟨_, ⟨hJ, disk_mem_continuationModuli, linearRep, emptyBorder 2, σ, isOver_linearRep,
    fun p hp => (diskExtension_disk_stripPoint hp).symm, isFamilyLinearization_linearRep,
    familyOperator_family ▸ he, hf, hσ, rfl⟩, ?_⟩
  have hlin : ∀ τ ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun v : sectionSubmodule 2 =>
      familyOperator linearRep (cutPath family 1 τ) v := fun τ _ => by
    rw [familyOperator_cutPath]
    exact isLinearMap_fieldOperator _ _
  have hu : IsUnit σ := TransportSign.isUnit (U0 := sectionSubmodule 2) (T0 := targetSubmodule 2)
    hlin hσ (familyOperator_cutPath_ends (Or.inl rfl) ▸ he)
    (familyOperator_cutPath_ends (Or.inr rfl) ▸ he)
  rcases Int.isUnit_iff.1 hu with rfl | rfl <;>
    rcases o.sign_eq_one_or discClass standardPath linearRep _ hJ isOver_linearRep hf
      with h | h <;> simp [h]

/-- **Both values occur.**  For a family equal to the standard path away from the times of
modulus less than one, some system of orientations gives the strip between the two different
generators the sign `-1`, and some gives it `1`. -/
theorem exists_orientation_hasStripSign (ε : ℤˣ) :
    ∃ o : CoherentOrientation ({standardPath} : Set (EndomorphismPath 𝓘(ℝ, Fin 2 → ℂ)
        (Fin 2 → ℂ))) realPlane twistedCylinder,
      HasStripSign (x := startPoint) (y := endPoint) o standardPath family 1 discClass disk ε := by
  classical
  obtain ⟨o⟩ := nonempty_coherentOrientation_standardPath
  obtain ⟨ε₀, ⟨hJ, hu, r, f, σ, h1, h2, h3, h4, h5, h6, rfl⟩, hε₀⟩ :=
    exists_hasStripSign o (mem_singleton _)
  obtain ⟨η, hη⟩ : ∃ η : ℤˣ, (ε : ℤ) = η * (σ * o.sign discClass standardPath r f) := by
    rcases hε₀ with h | h <;> [exact ⟨ε, by rw [h, mul_one]⟩; exact ⟨-ε, by rw [h]; simp⟩]
  set g : ↥(realPlane ∩ twistedCylinder) → ℤˣ := fun x => if x = startPoint then η else 1
  refine ⟨changeAtGenerators o g, hJ, hu, r, f, σ, h1, h2, h3, h4, h5, h6, ?_⟩
  show _ = σ * (((g startPoint * g endPoint : ℤˣ) : ℤ) * o.sign discClass standardPath r f)
  rw [hη]
  simp [g, startPoint_ne_endPoint.symm]
  ring

end FloerTheory.ContactIndependence.TwistedBigon
