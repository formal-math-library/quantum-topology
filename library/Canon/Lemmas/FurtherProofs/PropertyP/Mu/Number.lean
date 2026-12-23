/-
The sign and the number of solutions with insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.SliceFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Gauge
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedGauge

/-!
# Signs and numbers with insertions

The sign of a regular solution of the equation and of the conditions of insertions does not depend
on the extension of the linearised conditions from the kernel of the linearised equation, and it is
gauge invariant.  So the number of solutions is a sum over representatives of the classes.

## Main results

* `FurtherProofs.PropertyP.exists_isKernelValue_of_isLinearization`: the elements of the kernel
  are smooth in the regions.
* `FurtherProofs.PropertyP.insertionSign_eq`: the sign in terms of any extension.
* `FurtherProofs.PropertyP.insertionSign_eq_of_isGaugeEquivalent`: the sign is gauge invariant.
* `FurtherProofs.PropertyP.insertionCount_eq_sum`: the number as a sum over representatives.
* `FurtherProofs.PropertyP.insertionCount_eq_of_inClass`: it depends on the class of `A₀`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q}
  {A A₀ B : Fin 4 → M → ℍ[ℝ]} {K₀ : ℝ≥0} (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

include ht hA hm hK₀ hd in
/-- **The elements of the kernel of the linearised equation** are smooth where the perturbation
vanishes. -/
theorem exists_isKernelValue_of_isLinearization
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hD : IsLinearization he P A D)
    {O : Set M} (hO : IsOpen O) (hP : Disjoint O P.support)
    {J : TwistedJets (twistForm q) imaginaryForms he} (hJ : D J = 0) :
    ∃ w, IsKernelValue he A O J w := by
  refine exists_isKernelValue hA ht hm hO ?_
  have h1 : deformationOperator ht hA hm J + perturbationDeriv P hA hK₀ ht hd 0 J = 0 := by
    rw [← hJ, hD.eq hd (isLinearization_sliceDeriv ht hA hm hK₀ hd)]
    simp [sliceDeriv]
  have h2 := congrArg Subtype.val h1
  filter_upwards [ae_perturbationDeriv_eq_zero hA hK₀ ht hd hO hP 0 J,
    Lp.coeFn_add (deformationOperator ht hA hm J).1 (perturbationDeriv P hA hK₀ ht hd 0 J).1,
    Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h3 h4 h5 hx
  have h6 := h4.symm.trans ((congrArg (fun f : Lp FormSpace 2 (frameVolume e) => f x) h2).trans h5)
  rwa [Pi.add_apply, h3 hx, add_zero] at h6

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] in
/-- The smooth values of elements of the kernel are their values. -/
theorem IsKernelValue.hasValueOn {O U : Set M} {J : TwistedJets (twistForm q) imaginaryForms he}
    {w : M → FormSpace} (h : IsKernelValue he A O J w) (hU : IsOpen U) (hUO : U ⊆ O) :
    HasValueOn J U w :=
  ⟨h.contMDiffOn.continuousOn.mono hUO, (ae_restrict_iff' hU.measurableSet).2
    (h.ae_eq.mono fun _ hx hxU => congrArg Prod.fst (hx (hUO hxU)))⟩

variable {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} (hC : C.IsAdmissible P) {x : ι → M}
  {D D' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {l l' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}

omit [Fintype ι] [Fintype κ] in
include ht hA hm hK₀ hd hC in
/-- The elements of the kernel have continuous values in the regions. -/
theorem exists_hasValueOn (hD : IsLinearization he P A D)
    {J : TwistedJets (twistForm q) imaginaryForms he} (hJ : D J = 0) :
    ∃ w, ∀ i, HasValueOn J (C.region i) w := by
  obtain ⟨w, hw⟩ := exists_isKernelValue_of_isLinearization ht hA hm hK₀ hd hD
    (isOpen_iUnion hC.isOpen_region) (disjoint_iUnion_left.2 hC.disjoint_support) hJ
  exact ⟨w, fun i => hw.hasValueOn (hC.isOpen_region i) (subset_iUnion C.region i)⟩

omit [Fintype ι] in
include ht hA hm hK₀ hd hC in
/-- The linearised conditions are determined on the kernel. -/
theorem IsInsertionLinearization.eq (h : IsInsertionLinearization P C A x D l)
    (h' : IsInsertionLinearization P C A x D' l') :
    D = D' ∧ ∀ J, D J = 0 → l' J = l J := by
  have hDD := h.isLinearization.eq hd h'.isLinearization
  refine ⟨hDD, fun J hJ => ?_⟩
  obtain ⟨w, hw⟩ := exists_hasValueOn ht hA hm hK₀ hd hC h.isLinearization hJ
  rw [h.eq_derivForm hJ hw, h'.eq_derivForm (hDD ▸ hJ) hw]

section Sign

variable [FiniteDimensional ℂ Φ] {s : M → ℍ[ℝ]} (hs : IsComplexField he G s)

include hA hm hK₀ hd hC in
/-- **The sign in terms of any extension of the linearised conditions.** -/
theorem insertionSign_eq (h : IsInsertionLinearization P C A x D l)
    (hinv : (border D l (C.derivPoints q A x)).IsInvertible)
    (hD : IsAlmostComplex (leftJets ht hs) (leftLp q hs) D) :
    insertionSign P C A x ht hs = complexSign ((leftJets ht hs).prodMap (pointLeft ι))
      ((leftLp q hs).prodMap (valueLeft ι Φ)) (border D l (C.derivPoints q A x)) := by
  have hreg : IsRegularInsertion he P C A x := ⟨(D, l), h, hinv⟩
  obtain ⟨h1, h2⟩ := h.eq ht hA hm hK₀ hd hC hreg.choose_spec.1
  rw [insertionSign, dif_pos hreg, ← h1]
  exact complexSign_border_congr (leftJets_comp_self ht hs) (leftLp_comp_self q hs)
    (pointLeft_comp_self ι) (valueLeft_comp_self ι Φ) hinv hD h2

end Sign

section Gauge

variable {v : M → ℍ[ℝ]} (hv : v ∈ gaugeGroup I q)
  (hb : ∃ C, ∀ i x, ‖frameDeriv e i (fun y => (v y)⁻¹) x‖ ≤ C)
  (hm' : MemLp (deformationPotential he (gaugeTransform e v A)) ∞ (frameVolume e))

omit [SigmaCompactSpace M] [Fintype G] in
private theorem isInvertible_conjugateJets :
    (conjugateJets he (inv_mem_gaugeGroup hv) hb ht).IsInvertible := by
  have hu := inv_mem_gaugeGroup hv
  exact isInvertible_twistedJetMul he ht _ _
    (isBoundedField_twistForm (inv_mem_gaugeGroup hu) (exists_norm_frameDeriv_inv_le hu hb))
    (isTwistedField_twistForm (inv_mem_gaugeGroup hu))
    (twistForm_twistForm_inv (ne_zero_of_mem_gaugeGroup hu))
    (twistForm_inv_twistForm (ne_zero_of_mem_gaugeGroup hu))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] in
private theorem isInvertible_conjugateLp : (conjugateLp (q := q) (inv_mem_gaugeGroup hv)
    hb).IsInvertible := by
  have hu := inv_mem_gaugeGroup hv
  exact isInvertible_twistedField _ _
    (isBoundedField_twistForm (inv_mem_gaugeGroup hu)
      (exists_norm_frameDeriv_inv_le hu hb)).memLp_top
    (isTwistedField_twistForm (inv_mem_gaugeGroup hu))
    (twistForm_twistForm_inv (ne_zero_of_mem_gaugeGroup hu))
    (twistForm_inv_twistForm (ne_zero_of_mem_gaugeGroup hu))

omit [Fintype ι] in
include hA hm hK₀ hd hC hm' in
/-- **A gauge transformation carries the linearised equation and conditions along.** -/
theorem IsInsertionLinearization.gaugeTransform (h : IsInsertionLinearization P C A x D l) :
    IsInsertionLinearization P C (gaugeTransform e v A) x
      (conjugateLp (inv_mem_gaugeGroup hv) hb ∘L D ∘L
        (conjugateJets he (inv_mem_gaugeGroup hv) hb ht).inverse)
      (conditionTurn Φ (fun i => (v (x i))⁻¹) (fun i => v (C.base i)) ∘L l ∘L
        (conjugateJets he (inv_mem_gaugeGroup hv) hb ht).inverse) := by
  have hu := inv_mem_gaugeGroup hv
  have hB := hA.gaugeTransform ht he hv
  have hU := isInvertible_conjugateJets (he := he) ht hv hb
  have h1 : sliceDeriv P ht hB hm' hK₀ hd 0 ∘L conjugateJets he hu hb ht =
      conjugateLp hu hb ∘L D := by
    have h1 := sliceDeriv_conjugateJets (P := P) ht hA hm hK₀ hd hu hb
    rw [h.isLinearization.eq hd (isLinearization_sliceDeriv ht hA hm hK₀ hd)]
    simp only [inv_inv] at h1
    exact h1 hB hm'
  have h2 : conjugateLp hu hb ∘L D ∘L (conjugateJets he hu hb ht).inverse =
      sliceDeriv P ht hB hm' hK₀ hd 0 := by
    rw [← ContinuousLinearMap.comp_assoc, ← h1, ContinuousLinearMap.comp_assoc]
    ext1 J
    simp [hU]
  constructor
  · rw [h2]
    exact isLinearization_sliceDeriv ht hB hm' hK₀ hd
  · intro J w hJ hw
    set U := conjugateJets he hu hb ht
    have h3 : D (U.inverse J) = 0 := (injective_iff_map_eq_zero _).1
      (isInvertible_conjugateLp (e := e) (q := q) hv hb).injective _ hJ
    have h4 : ∀ i, HasValueOn (U.inverse J) (C.region i) fun y => twistForm v y (w y) := fun i => by
      refine ⟨(contMDiff_twistForm hv).continuous.continuousOn.clm_apply (hw i).1, ?_⟩
      filter_upwards [(hw i).2, ae_restrict_of_ae (coeFn_conjugateJets hu hb ht (U.inverse J))]
        with y h5 h6
      rw [hU.self_apply_inverse] at h6
      rw [← h5, h6]
      exact (twistForm_twistForm_inv (ne_zero_of_mem_gaugeGroup hv) y _).symm
    have h5 := hC.derivForm_gaugeTransform ht he hA hv x (components fun y => twistForm v y (w y))
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.eq_derivForm h3 h4, ← h5]
    congr 1
    funext i y
    simp [components, mul_assoc, ne_zero_of_mem_gaugeGroup hv y]

variable [FiniteDimensional ℂ Φ] {s : M → ℍ[ℝ]} (hs : IsComplexField he G s)
  (hP : P.HasCompactDomain) {τ : M → ℝ} (hτ : IsExhaustion e τ)

include hA hm hK₀ hd hC hm' hP hτ hv hb in
private theorem insertionSign_gaugeTransform (hx : C.value q A x = 0)
    (h : IsRegularInsertion he P C A x) :
    IsRegularInsertion he P C (gaugeTransform e v A) x ∧
      insertionSign P C (gaugeTransform e v A) x ht hs = insertionSign P C A x ht hs := by
  have hu := inv_mem_gaugeGroup hv
  have hB := hA.gaugeTransform ht he hv
  obtain ⟨⟨D, l⟩, hl, hinv⟩ := h
  dsimp only at hl hinv
  have hl' := hl.gaugeTransform ht hA hm hK₀ hd hC hv hb hm'
  set U := conjugateJets he hu hb ht
  set U' := conjugateLp (q := q) hu hb
  have hU := isComplexIso_conjugateJets (he := he) hu hb ht hs
  have hU' := isComplexIso_conjugateLp hu hb hs
  set B := conditionTurn Φ (fun i => (v (x i))⁻¹) fun i => v (C.base i)
  have hBi : B.IsInvertible := isInvertible_conditionTurn
    (fun i => inv_ne_zero (ne_zero_of_mem_gaugeGroup hv _)) fun i => ne_zero_of_mem_gaugeGroup hv _
  have hBd : 0 < LinearMap.det B.toLinearMap :=
    det_conditionTurn_pos (fun i => by rw [norm_inv, hv.2.1, inv_one]) fun i => hv.2.1 _
  have hD : IsAlmostComplex (leftJets ht hs) (leftLp q hs) D := by
    rw [hl.isLinearization.eq hd (isLinearization_sliceDeriv ht hA hm hK₀ hd)]
    exact isAlmostComplex_sliceDeriv hA ht hK₀ hd hP hτ hs hm 0
  have hD' := (hD.comp_right hU.inverse.comm).comp_left hU'.comm
  have hb1 : border (U' ∘L D ∘L U.inverse) (B ∘L l ∘L U.inverse)
      (C.derivPoints q (gaugeTransform e v A) x) = U'.prodMap (.id ℝ _) ∘L
        border D (B ∘L l) (B ∘L C.derivPoints q A x) ∘L U.inverse.prodMap (.id ℝ _) := by
    rw [hC.derivPoints_gaugeTransform ht he hA hv x hx]
    exact ContinuousLinearMap.ext fun y => rfl
  have hb2 : border D (B ∘L l) (B ∘L C.derivPoints q A x) =
      ContinuousLinearMap.prodMap (.id ℝ _) B ∘L border D l (C.derivPoints q A x) :=
    ContinuousLinearMap.ext fun y => by simp
  have hinv2 : (border D (B ∘L l) (B ∘L C.derivPoints q A x)).IsInvertible := by
    rw [hb2]
    exact ((isComplexIso_id (leftLp q hs)).isInvertible.prodMap hBi).comp hinv
  have hinv1 := (hU'.isInvertible.prodMap (isComplexIso_id (valueLeft ι Φ)).isInvertible).comp
    (hinv2.comp (hU.inverse.isInvertible.prodMap (isComplexIso_id (pointLeft ι)).isInvertible))
  rw [← hb1] at hinv1
  refine ⟨⟨(_, _), hl', hinv1⟩, ?_⟩
  have hJ := leftJets_comp_self ht hs
  have hJ' := leftLp_comp_self q hs
  have hK := pointLeft_comp_self ι
  have hK' := valueLeft_comp_self ι Φ
  rw [insertionSign_eq ht hB hm' hK₀ hd hC hs hl' hinv1 hD',
    insertionSign_eq ht hA hm hK₀ hd hC hs hl hinv hD, hb1,
    complexSign_comp (prodMap_comp_self hJ hK) (prodMap_comp_self hJ' hK')
      (hU'.prodMap (isComplexIso_id _)) (hU.inverse.prodMap (isComplexIso_id _)) hinv2
      (hD.border _ _ _ _), complexSign_border_comp hJ hJ' hK hK' hinv hD hBi, sign_pos hBd]
  simp

variable {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)

omit hA in
include hK₀ hd hC hP hτ hN in
/-- **The sign with insertions is gauge invariant.** -/
theorem insertionSign_eq_of_isGaugeEquivalent (hA : IsConnection I q A)
    (hb : ∃ C, ∀ i x, ‖A i x‖ ≤ C) (hb' : ∃ C, ∀ i x, ‖B i x‖ ≤ C)
    (h : IsGaugeEquivalent e q A B) (hx : C.value q A x = 0) :
    insertionSign P C A x ht hs = insertionSign P C B x ht hs := by
  have key : ∀ {A B : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → (∃ C, ∀ i x, ‖A i x‖ ≤ C) →
      (∃ C, ∀ i x, ‖B i x‖ ≤ C) → IsGaugeEquivalent e q A B → C.value q A x = 0 →
      IsRegularInsertion he P C A x → IsRegularInsertion he P C B x ∧
        insertionSign P C B x ht hs = insertionSign P C A x ht hs := by
    rintro A _ hA ⟨a, ha⟩ ⟨b, hb⟩ ⟨v, hv, rfl⟩ hx hreg
    have hB := hA.gaugeTransform ht he hv
    refine insertionSign_gaugeTransform ht hA
      (memLp_top_deformationPotential (fun i => (hA i).1.continuous) hN ha) hK₀ hd hC hv
      (exists_norm_frameDeriv_inv_le hv ⟨b + a, fun i x => ?_⟩)
      (memLp_top_deformationPotential (fun i => (hB i).1.continuous) hN hb) hs hP hτ hx hreg
    rw [frameDeriv_eq_of_gaugeTransform (ne_zero_of_mem_gaugeGroup hv x)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hv.2.1, one_mul, mul_one]
    exact add_le_add (hb i x) (ha i x)
  by_cases hreg : IsRegularInsertion he P C A x
  · exact (key hA hb hb' h hx hreg).2.symm
  · have hreg' : ¬IsRegularInsertion he P C B x := fun h' => by
      obtain ⟨v, hv, rfl⟩ := h
      refine hreg (key (hA.gaugeTransform ht he hv) hb' hb (.symm ⟨v, hv, rfl⟩) ?_ h').1
      rw [hC.value_gaugeTransform ht he hA hv, hx, map_zero]
    rw [insertionSign, dif_neg hreg, insertionSign, dif_neg hreg']

variable (hA₀ : ∃ C, ∀ i x, ‖A₀ i x‖ ≤ C)

omit hA in
include hK₀ hd hC hP hτ hN hA₀ in
/-- **The number of solutions with insertions as a sum over representatives** of the classes. -/
theorem insertionCount_eq_sum {α : Type*} {R : Finset α} {f : α → (Fin 4 → M → ℍ[ℝ]) × (ι → M)}
    (hf : ∀ k ∈ R, f k ∈ insertionsNear he P C A₀)
    (hR : ∀ z ∈ insertionsNear he P C A₀, ∃! k, k ∈ R ∧ IsGaugeEquivalent e q z.1 (f k).1 ∧
      z.2 = (f k).2) :
    insertionCount P C A₀ ht hs = ∑ k ∈ R, insertionSign P C (f k).1 (f k).2 ht hs := by
  let φ : R → Quotient (insertionSetoid he P C A₀) := fun k => ⟦⟨f k, hf k k.2⟩⟧
  have hφ : Function.Bijective φ := by
    refine ⟨fun k l hkl => ?_, fun c => ?_⟩
    · have h1 : IsGaugeEquivalent e q (f k).1 (f l).1 ∧ (f k).2 = (f l).2 := Quotient.exact hkl
      exact Subtype.ext ((hR _ (hf k k.2)).unique ⟨k.2, .refl _, rfl⟩ ⟨l.2, h1⟩)
    · obtain ⟨z, rfl⟩ := c.exists_rep
      obtain ⟨k, hk, -⟩ := hR z.1 z.2
      exact ⟨⟨k, hk.1⟩, Quotient.sound ⟨hk.2.1.symm, hk.2.2.symm⟩⟩
  have h : ∑ᶠ k : R, insertionSign P C (f k).1 (f k).2 ht hs = insertionCount P C A₀ ht hs :=
    finsum_eq_of_bijective φ hφ fun k => by
      have h1 : IsGaugeEquivalent e q (φ k).out.1.1 (f k).1 ∧ (φ k).out.1.2 = (f k).2 :=
        Quotient.mk_out (s := insertionSetoid he P C A₀) _
      have h2 := (φ k).out.2
      rw [← h1.2]
      exact (insertionSign_eq_of_isGaugeEquivalent ht hK₀ hd hC hs hP hτ hN h2.1.1.isConnection
        (h2.1.2.exists_norm_le_of_bounded hA₀) ((hf k k.2).1.2.exists_norm_le_of_bounded hA₀) h1.1
          h2.2.2).symm
  rw [← h, finsum_eq_sum_of_fintype,
    Finset.sum_coe_sort R fun k => insertionSign P C (f k).1 (f k).2 ht hs]

omit hA in
include hK₀ hd hC hP hτ hN hA₀ in
/-- **The number of solutions with insertions only depends on the class of the connection.** -/
theorem insertionCount_eq_of_inClass (hB : ∃ C, ∀ i x, ‖B i x‖ ≤ C) (h : InClass e q A₀ B) :
    insertionCount P C B ht hs = insertionCount P C A₀ ht hs := by
  obtain ⟨v, hv, h⟩ := h
  have hw := inv_mem_gaugeGroup hv
  have h0 : IsNear e (gaugeTransform e (fun x => (v x)⁻¹) A₀) B := by
    have h1 := (h.gaugeTransform hw).symm
    rwa [← gaugeTransform_mul (hv.1.mdifferentiable (by simp)) (hw.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hv), show (v * fun x => (v x)⁻¹) = 1 from
        funext fun x => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hv x), gaugeTransform_one] at h1
  have hval : ∀ {u : M → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} {x : ι → M}, u ∈ gaugeGroup I q →
      IsConnection I q A → C.value q A x = 0 → C.value q (gaugeTransform e u A) x = 0 :=
    fun hu hA hx => by rw [hC.value_gaugeTransform ht he hA hu, hx, map_zero]
  let φ : Quotient (insertionSetoid he P C B) → Quotient (insertionSetoid he P C A₀) := fun c =>
    ⟦⟨(gaugeTransform e v c.out.1.1, c.out.1.2), ⟨c.out.2.1.1.gaugeTransform hv ht,
      (c.out.2.1.2.gaugeTransform hv).trans h⟩, c.out.2.2.1,
        hval hv c.out.2.1.1.isConnection c.out.2.2.2⟩⟧
  have hφ : ∀ c, IsGaugeEquivalent e q c.out.1.1 (φ c).out.1.1 ∧ c.out.1.2 = (φ c).out.1.2 :=
    fun c => by
      have h1 := Quotient.mk_out (s := insertionSetoid he P C A₀)
        ⟨(gaugeTransform e v c.out.1.1, c.out.1.2), ⟨c.out.2.1.1.gaugeTransform hv ht,
          (c.out.2.1.2.gaugeTransform hv).trans h⟩, c.out.2.2.1,
            hval hv c.out.2.1.1.isConnection c.out.2.2.2⟩
      exact ⟨.trans ⟨v, hv, rfl⟩ (.symm h1.1), h1.2.symm⟩
  refine finsum_eq_of_bijective φ ⟨fun c d hcd => ?_, fun d => ?_⟩ fun c => ?_
  · have h1 := hφ c
    rw [hcd] at h1
    exact Quotient.out_equiv_out.1 ⟨h1.1.trans (hφ d).1.symm, h1.2.trans (hφ d).2.symm⟩
  · let D : insertionsNear he P C B := ⟨(gaugeTransform e (fun x => (v x)⁻¹) d.out.1.1, d.out.1.2),
      ⟨d.out.2.1.1.gaugeTransform hw ht, (d.out.2.1.2.gaugeTransform hw).trans h0⟩, d.out.2.2.1,
        hval hw d.out.2.1.1.isConnection d.out.2.2.2⟩
    have h1 := Quotient.mk_out (s := insertionSetoid he P C B) D
    exact ⟨⟦D⟧, Quotient.out_equiv_out.1 ⟨(hφ _).1.symm.trans (.trans h1.1 (.symm ⟨_, hw, rfl⟩)),
      (hφ _).2.symm.trans h1.2⟩⟩
  · rw [← (hφ c).2]
    exact insertionSign_eq_of_isGaugeEquivalent ht hK₀ hd hC hs hP hτ hN c.out.2.1.1.isConnection
      (c.out.2.1.2.exists_norm_le_of_bounded hB) ((φ c).out.2.1.2.exists_norm_le_of_bounded hA₀)
        (hφ c).1 c.out.2.2.2

end Gauge

end FurtherProofs.PropertyP
