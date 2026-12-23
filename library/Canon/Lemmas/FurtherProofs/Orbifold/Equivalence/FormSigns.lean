/-
Orientations which belong to a two-form under equivalences of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CoherentSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MetricStructures

/-!
# Two-forms and equivalences over orbifolds

Let two orbifolds with ends be equivalent, by a homeomorphism which is the identity far out on the
ends, and let a family of metrics and perturbations correspond to another one.  The orientations
which belong to a two-form are carried to those which belong to its pull-back, although the
equivalence turns the metrics and so the self-dual parts.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.isMultiple_carried_of_inr`:
  signs which correspond for complex linear limits.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.exists_isOrientedBy`: **the
  orientations of the image**.
-/

open scoped Manifold Quaternion Matrix
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot
  (BorderFunction ImaginaryForm IsMultiple Pieces carried changeForm comp_comp_mem_endClass core
  corner corner_carried endClass endSigns fieldForm formMap formMap_apply isInvertible_carried
  isMultiple_complexSigns productMatrix structureMatrix structureMatrix_mul
  structureMatrix_mul_valueTurn structureMatrix_of_norm_eq_one structureMatrix_smul
  sum_smul_sum_smul toForm toForm_changeForm)
open OrbifoldSpace (lift lift_mem_regular_iff regular)
open PropertyP (approximable valueTurn)

/-- Off the ends only the symbol of an operator matters. -/
theorem mem_endClass_of_mem {ι κ E F : Type*} {l : Filter ι} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ] {E₀ F₀ : κ → Type*}
    [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)]
    [∀ k, NormedSpace ℝ (F₀ k)] {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
    {T D D' : E →L[ℝ] F} {K : ∀ k, E₀ k →L[ℝ] F₀ k} (hT : T ∈ endClass l P D K)
    (h : ∀ᶠ i in l, (D - D') ∘L core P i ∈ approximable E F) : T ∈ endClass l P D' K := by
  refine ⟨?_, hT.2⟩
  filter_upwards [hT.1, h] with i h1 h2
  have h3 := add_mem h1 h2
  rwa [← ContinuousLinearMap.add_comp, sub_add_sub_cancel] at h3

/-- Linear maps of the values commute with changes of the components. -/
private theorem apply_changeForm {A Z Z' : Matrix (Fin 4) (Fin 4) ℝ} (h : Z' * A = A * Z)
    {u : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {v : ImaginaryForm 4 → ImaginaryForm 4}
    (hv : ∀ a, toForm (v a) = formMap A u (toForm a)) (a : ImaginaryForm 4) :
    v (changeForm Z a) = changeForm Z' (v a) := by
  refine toForm.injective (PiLp.ext fun i => ?_)
  have h1 (B : Matrix (Fin 4) (Fin 4) ℝ) := sum_smul_sum_smul B (a := fun l => u (toForm a l))
  simp only [hv, toForm_changeForm, formMap_apply, map_sum, map_smul, h1, h]

/-- The complex structures of two-forms which correspond, in frames which correspond. -/
private theorem structureMatrix_turn {A G G' R a b : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (h : R * G = G' * A) (hG : 0 < G.det)
    (hG' : 0 < G'.det) (ha : aᵀ = -a) {c : ℝ} (hc : 0 < c) (hb : b = c • (A * a * Aᵀ)) :
    (G'⁻¹ * structureMatrix (G' * b * G'ᵀ) * G') * A =
        A * (G⁻¹ * structureMatrix (G * a * Gᵀ) * G) ∧
      structureMatrix (G' * b * G'ᵀ) * valueTurn R =
        valueTurn R * structureMatrix (G * a * Gᵀ) := by
  have h1 : G' * b * G'ᵀ = c • (R * (G * a * Gᵀ) * Rᵀ) := by
    calc _ = c • ((G' * A) * a * (G' * A)ᵀ) := by
          rw [hb, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← h, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
  have h2 : (G * a * Gᵀ)ᵀ = -(G * a * Gᵀ) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ha, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  have h3 : G'⁻¹ * R = A * G⁻¹ := by
    calc _ = G'⁻¹ * (R * G) * G⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc _ G, Matrix.mul_nonsing_inv _ hG.ne'.isUnit,
            Matrix.mul_one]
      _ = _ := by
          rw [h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG'.ne'.isUnit, Matrix.one_mul]
  rw [h1, structureMatrix_smul hc]
  refine ⟨?_, structureMatrix_mul_valueTurn hR h2⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc _ R, structureMatrix_mul hR h2,
    Matrix.mul_assoc R, ← Matrix.mul_assoc, h3]
  simp only [Matrix.mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T₀ : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {M' : Type*}
  [TopologicalSpace M'] [OrbifoldSpace I' M'] [T2Space M'] {T' : MetricFrame I' M' 4}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph M' M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {K : Set M'} {h : F'.IsEquivalence F j U K}

/-- The pull-back of a two-form along an equivalence. -/
private theorem QuaternionBundle.IsEquivalence.isPulledBackAt (h : F'.IsEquivalence F j U K)
    (a : M → Matrix (Fin 4) (Fin 4) ℝ) (x : M') :
    IsPulledBackAt T' T j a x (h.matrix x * a (j x) * (h.matrix x)ᵀ) := by
  obtain ⟨e, W, C, c, he⟩ := h.isBundleMap.exists_lift (h.mem_source x)
  have h1 := QuaternionBundle.derivMatrix_eq_of_isBundleMap he.isBundleMap he.lift_mem_source
  have h2 := (he.apply_eq he.lift_mem_source (mem_insert _ _)).2.1
  rw [OrbifoldSpace.proj_lift] at h2
  refine ⟨e, he.toIsLift, 1, one_pos, ?_⟩
  simp only [h1, h2, one_smul]

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace M'] [BorelSpace M']

omit [T2Space M'] in
/-- The complex structure of the self-dual part of a two-form which is pulled back. -/
private theorem QuaternionBundle.TwoForm.IsPartOf.structureMatrix_eq {w : F'.TwoForm}
    {a : M → Matrix (Fin 4) (Fin 4) ℝ} (hw : w.IsPartOf T j a) (hj : T'.IsPositive T j)
    (ha : T.IsOrientingForm a) {x : M'} (hx : x ∈ j.source) {b : Matrix (Fin 4) (Fin 4) ℝ}
    (hb : IsPulledBackAt T' T j a x b) :
    structureMatrix b = -productMatrix (fieldForm (w.toFun x)) := by
  obtain ⟨b', hb', h1⟩ := hw x hx
  obtain ⟨c, hc, rfl⟩ := hb'.exists_eq_smul hb hj ha
  rw [structureMatrix_smul hc, structureMatrix_of_norm_eq_one (w.norm_eq_one x) h1]

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  {P' : Family F' Λ} (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()))

/-- **Equivalences are complex linear** for the complex structures of two-forms which correspond. -/
private theorem apply_areStructures {l l₀ : Λ}
    (hl : ∀ x, lift (I := I') x ∈ regular →
      h.turn (P'.metric l₀) (P.metric l₀) x = h.turn (P'.metric l) (P.metric l) x)
    {G : T.Metric} {G' : T'.Metric} (hG : P.metric l = G.toStretch)
    (hG' : P'.metric l = G'.toStretch) {a : M → Matrix (Fin 4) (Fin 4) ℝ} (ha : ∀ x, (a x)ᵀ = -a x)
    {b : M' → Matrix (Fin 4) (Fin 4) ℝ}
    (hb : ∀ x, ∃ c > (0 : ℝ), b x = c • (h.matrix x * a (j x) * (h.matrix x)ᵀ))
    {A : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets}
    {B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hA : F.AreStructures a G A B) {A' : F'.imaginaryForms.jets →L[ℝ] F'.imaginaryForms.jets}
    {B' : Lp (ImaginaryForm 4) 2 T'.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume}
    (hA' : F'.AreStructures b G' A' B') :
    (∀ L, hP.ofFamilies.jets (A L) = A' (hP.ofFamilies.jets L)) ∧
      ∀ f, hP.ofFamilies.values l₀ (B f) = B' (hP.ofFamilies.values l₀ f) := by
  have h1 (x) : h.turn (P'.metric l) (P.metric l) x * G.toFun (j x) = G'.toFun x * h.matrix x := by
    rw [← hG, ← hG']
    exact h.turn_mul _ _ x
  have h2 (x) := (hb x).elim fun c hc => structureMatrix_turn (hP.turn_mem l x) (h1 x)
    (G.det_pos (j x)) (G'.det_pos x) (ha (j x)) hc.1 hc.2
  refine ⟨fun L => F'.imaginaryForms.injective_jetValue (Lp.ext ?_), fun f => Lp.ext ?_⟩
  · filter_upwards [hP.jetValue_jets P.continuous_metric P'.continuous_metric (A L),
      hP.jetValue_jets P.continuous_metric P'.continuous_metric L,
      hA'.jetValue_apply (hP.ofFamilies.jets L), (h.ae_iff _).2 (hA.jetValue_apply L)]
      with x h3 h4 h5 h6
    rw [h3, h5, h4, h6]
    exact apply_changeForm (h2 x).1 (h.toForm_variation x) _
  · have h3 : ∀ᵐ x ∂T'.volume, lift (I := I') x ∈ regular := by
      refine T'.ae_volume_iff.2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 T'.volume_cover_compl_regular] with y hy
      exact lift_mem_regular_iff.2 (not_not.1 hy)
    filter_upwards [hP.coeFn_values P.continuous_metric P'.continuous_metric l₀ (B f),
      hP.coeFn_values P.continuous_metric P'.continuous_metric l₀ f,
      hA'.apply (hP.ofFamilies.values l₀ f), (h.ae_iff _).2 (hA.apply f), h3] with x h4 h5 h6 h7 h8
    rw [h4, h6, h5, h7]
    refine apply_changeForm (h2 x).2 (u := ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (fun a => ?_) _
    show _ = formMap (valueTurn (h.turn (P'.metric l) (P.metric l) x)) _ _
    rw [← hl x h8]
    exact hP.toForm_value l₀ x a

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {W' : F'.Ends N ε} {R : ℝ} [FiniteDimensional ℝ Λ]
  (hPW : P.IsCylindrical W) (hPW' : P'.IsCylindrical W')
  (hl : ∀ l l' x, lift (I := I') x ∈ regular →
    h.turn (P'.metric l) (P.metric l) x = h.turn (P'.metric l') (P.metric l') x)
  (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
include hl hj

/-- Operators with given limits correspond. -/
theorem QuaternionBundle.IsEquivalence.IsImage.comp_comp_mem_labelClass {v : ∀ k, (N k).UnitForm}
    {x : ∀ k, SliceDatum.Label (v k)} {l l₀ : Λ}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hL : L ∈ W.labelClass x (hPW.metricAt l)) :
    (hP.ofFamilies.values l₀).toContinuousLinearMap ∘L L ∘L
      hP.ofFamilies.jets.symm.toContinuousLinearMap ∈ W'.labelClass x (hPW'.metricAt l) := by
  obtain ⟨r, hr⟩ := h.exists_carry_map_eq hj
  have h0 : F.theory.IsField 0 := ⟨F.isConnection_zero, 0, by simp⟩
  have h1 := hPW.operator_mem_endClass (l := l) (A := 0) (A₀ := 0) (B := fun k => 0)
    (fun k => (N k).bundle.isConnection_zero) h0 F.isConnection_zero (.refl _ _) (R := 0)
    fun k t y _ => PiLp.ext (Fin.cases rfl fun _ => rfl)
  have h2 := hPW'.operator_mem_endClass (l := l) (A := h.carry 0) (A₀ := h.carry 0)
    (B := fun k => 0) (fun k => (N k).bundle.isConnection_zero) (h.isField_carry.2 h0)
    (h.isConnection_carry.2 F.isConnection_zero) (.refl _ _) (R := r)
    fun k t y ht => (hr 0 k t y ht).trans (PiLp.ext (Fin.cases rfl fun _ => rfl))
  have h3 : (hP.ofFamilies.values l₀).toContinuousLinearMap ∘L P.operator l 0 ∘L
      hP.ofFamilies.jets.symm.toContinuousLinearMap = P'.operator l (h.carry 0) :=
    ContinuousLinearMap.ext fun K => by
      have h4 := (hP.isMatching_symm (W := W) (W' := W') hj hl l₀).fieldOperator_apply
        (l, h.carry 0) K
      rw [h.carry.symm_apply_apply] at h4
      exact (hP.ofFamilies.values l₀).eq_symm_apply.1 h4
  have h4 := comp_comp_mem_endClass (D' := P'.operator l (h.carry 0))
    (mem_endClass_of_mem (D' := P.operator l 0) hL (h1.1.mono fun a ha => ?_))
    (hP.eventually_isCarried hj P.continuous_metric P'.continuous_metric l₀)
    (.of_forall fun a => ?_)
  · exact mem_endClass_of_mem h4 h2.1
  · have h5 := neg_mem ha
    rwa [← ContinuousLinearMap.neg_comp, neg_sub] at h5
  · refine (congrArg (· ∈ approximable _ _) ?_).mpr (zero_mem _)
    exact (congrArg (· ∘L core W'.pieces a) (sub_eq_zero.2 h3)).trans
      (ContinuousLinearMap.zero_comp _)

variable [DecidableEq κ] {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ}

/-- **Signs which belong to two-forms** correspond for all limits if they do so for complex linear
ones. -/
theorem QuaternionBundle.IsEquivalence.IsImage.isMultiple_carried_of_inr
    (hN : ∀ k, (N k).term.IsRegular) {w : F.TwoForm}
    {w' : F'.TwoForm} {σ : (∀ k, SliceDatum.Label (D k).unitForm) → T.Metric →
      BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hσ : W.AreFormSigns D r w σ) {σ' : (∀ k, SliceDatum.Label (D k).unitForm) → T'.Metric →
      BorderFunction F'.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T'.volume)}
    (hσ' : W'.AreFormSigns D r w' σ') {l l₀ : Λ} {C : ∀ k, SliceDatum.ComplexTerm (D k).unitForm}
    (hC : IsMultiple 1 (W.labelClass (fun k => .inr (C k)) (hPW.metricAt l))
      (σ (fun k => .inr (C k)) (hPW.metricAt l)) ((σ' (fun k => .inr (C k))
        (hPW'.metricAt l)).carried hP.ofFamilies.jets.symm (hP.ofFamilies.values l₀).symm))
    (x : ∀ k, SliceDatum.Label (D k).unitForm) :
    IsMultiple 1 (W.labelClass x (hPW.metricAt l)) (σ x (hPW.metricAt l))
      ((σ' x (hPW'.metricAt l)).carried hP.ofFamilies.jets.symm
        (hP.ofFamilies.values l₀).symm) := by
  have h1 := hσ.areLabelSigns
  have h2 := hσ'.areLabelSigns
  obtain ⟨c, hc, h3⟩ := ((W.hasEnds_isMoving (v := fun k => (D k).unitForm) hN).1
    (hPW.metricAt l)).exists_isMultiple_carried (g := fun k => id)
    (𝒟' := fun x => W'.labelClass x (hPW'.metricAt l)) (σ' := fun x => σ' x (hPW'.metricAt l))
    (𝒟₀' := fun k s t => (N k).lines (ε k) s.term t.term)
    (σ₀' := fun k => endSigns (ε k) (D k).signs) h1.orients h1.mul_self
    (fun x => (h1.orientsMoving x).orients _) (fun x k t => h1.multiplies x k t _)
    (fun x => (h2.orientsMoving x).isOperatorClass (hPW'.metricAt l))
    (fun x => (h2.orientsMoving x).orients _) (fun x k t => h2.multiplies x k t _)
    (hP.eventually_isCarried hj P.continuous_metric P'.continuous_metric l₀)
    (fun x T hT => hP.comp_comp_mem_labelClass hPW hPW' hl hj hT) (fun k s t T hT => hT)
    (fun k s t p q S _ _ => (congrArg _ (ContinuousLinearMap.ext fun _ => rfl)).trans
      (one_mul _).symm) fun x k t => rfl
  obtain ⟨p, q, S, hS, i⟩ := ((h1.orientsMoving fun k => .inr (C k)).isOperatorClass
    (hPW.metricAt l)).exists_isInvertible
  have h4 := ((h1.orientsMoving fun k => .inr (C k)).orients (hPW.metricAt l)).mul_self hS i
  have h5 := (h3 (fun k => .inr (C k)) S hS i).symm.trans (hC S hS i)
  have h6 : c = 1 := by
    linear_combination σ (fun k => .inr (C k)) (hPW.metricAt l) S * h5 - (c - 1) * h4
  exact h6 ▸ h3 x

/-- **Signs which belong to a two-form** and to its pull-back correspond. -/
private theorem isMultiple_carried (hN : ∀ k, (N k).term.IsRegular)
    {b : M → Matrix (Fin 4) (Fin 4) ℝ} (hb : T.IsOrientingForm b)
    {b' : M' → Matrix (Fin 4) (Fin 4) ℝ} (hb' : T'.IsOrientingForm b')
    (hbb : ∀ x, ∃ c > (0 : ℝ), b' x = c • (h.matrix x * b (j x) * (h.matrix x)ᵀ))
    {w : F.TwoForm} (hw : ∀ x, structureMatrix (b x) = -productMatrix (fieldForm (w.toFun x)))
    (hwW : W.IsAtEnds (fun k => (D k).unitForm) w) {w' : F'.TwoForm}
    (hw' : ∀ x, structureMatrix (b' x) = -productMatrix (fieldForm (w'.toFun x)))
    (hwW' : W'.IsAtEnds (fun k => (D k).unitForm) w')
    {σ : (∀ k, SliceDatum.Label (D k).unitForm) → T.Metric →
      BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hσ : W.AreFormSigns D r w σ) {σ' : (∀ k, SliceDatum.Label (D k).unitForm) → T'.Metric →
      BorderFunction F'.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T'.volume)}
    (hσ' : W'.AreFormSigns D r w' σ') (l l₀ : Λ) (x : ∀ k, SliceDatum.Label (D k).unitForm) :
    IsMultiple 1 (W.labelClass x (hPW.metricAt l)) (σ x (hPW.metricAt l))
      ((σ' x (hPW'.metricAt l)).carried hP.ofFamilies.jets.symm
        (hP.ofFamilies.values l₀).symm) := by
  let C : ∀ k, SliceDatum.ComplexTerm (D k).unitForm := fun _ => Classical.arbitrary _
  obtain ⟨A, B, hAB, hL⟩ := hwW.exists_areStructures hb hw (hPW.metricAt l)
  obtain ⟨A', B', hAB', -⟩ := hwW'.exists_areStructures hb' hw' (hPW'.metricAt l)
  obtain ⟨h1, h2⟩ := apply_areStructures hP (l := l) (l₀ := l₀) (hl l₀ l) rfl rfl hb.transpose_eq
    hbb hAB hAB'
  refine hP.isMultiple_carried_of_inr hPW hPW' hl hj hN hσ hσ' (C := C) (fun p q S hS i => ?_) x
  have h3 := isMultiple_complexSigns (hAB.comp_self hb).1 (hAB.comp_self hb).2 h1 h2 (hL C) S hS i
  have h4 := hσ.isMultiple_of_areStructures hb hw hwW hAB C S hS i
  have h5 := hσ'.isMultiple_of_areStructures hb' hw' hwW' hAB' C
    (carried hP.ofFamilies.jets (hP.ofFamilies.values l₀) S)
    (corner_carried (a := hP.ofFamilies.jets) (b := hP.ofFamilies.values l₀) S ▸
      hP.comp_comp_mem_labelClass hPW hPW' hl hj hS) (isInvertible_carried i)
  exact (h5.trans (one_mul _)).symm.trans (h3.trans (congrArg _ (h4.trans (one_mul _))))

variable {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

include hP hPW hPW' in
/-- **Orientations which belong to a two-form** are carried to those which belong to its pull-back,
and count the same solutions.  The metrics need not correspond. -/
theorem QuaternionBundle.IsEquivalence.IsImage.exists_isOrientedBy
    (hN : ∀ k, (N k).term.IsRegular) (hr : ∀ j k, ε j = ε k → r j = r k → j = k)
    {a : M → Matrix (Fin 4) (Fin 4) ℝ} (ha : T₀.IsOrientingForm a)
    (hT : T.IsPositive T₀ (.refl M)) {w : F.TwoForm} (hw : w.IsPartOf T₀ (.refl M) a)
    (hwW : W.IsAtEnds (fun k => (D k).unitForm) w) {w' : F'.TwoForm} (hw' : w'.IsPartOf T₀ j a)
    (hwW' : W'.IsAtEnds (fun k => (D k).unitForm) w') {o : ∀ x, P.Signs (W.withLimits x)}
    (ho : W.IsCoherent r d o₀ P o) (hoD : W.IsOrientedBy D r w o) :
    ∃ o' : ∀ x, P'.Signs (W'.withLimits x), W'.IsCoherent r d o₀ P' o' ∧
      W'.IsOrientedBy D r w' o' ∧ ∀ x (V : Set Λ),
        (P'.problem fun _ _ => ()).number {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ V} (o' x).sgn =
          (P.problem fun _ _ => ()).number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} (o x).sgn := by
  obtain ⟨σ, hσ, hσo⟩ := hoD
  obtain ⟨σ', hσ'⟩ := hwW'.exists_areFormSigns (r := r) hN hr
  obtain ⟨b, hb, hba⟩ := hT.exists_isPulledBackAt rfl ha
  obtain ⟨b', hb', hbb⟩ := h.isPositive.exists_isPulledBackAt h.source_eq hb
  have hM := hP.isMatching_symm (W := W) (W' := W') hj hl 0
  refine ⟨hM.signs o, hM.isCoherent_signs ho,
    ⟨σ', hσ', fun l G hG B A hA hB p q L hL hi => ?_⟩, hP.number_signs hj hl ho 0⟩
  have h1 := isMultiple_carried hP hPW hPW' hl hj hN hb hb'
    (fun x => (h.isPulledBackAt b x).exists_eq_smul (hbb x) h.isPositive hb)
    (fun x => hw.structureMatrix_eq hT ha (mem_univ x) (hba x)) hwW
    (fun x => hw'.structureMatrix_eq (j.trans_refl ▸ h.isPositive.trans hT) ha (h.mem_source x)
      (j.trans_refl ▸ (hbb x).trans (hba (j x)))) hwW' hσ hσ' l 0 fun k => .inl (B k)
  obtain rfl : hPW'.metricAt l = G := (MetricFrame.Metric.mk.injEq ..).mpr hG
  have h2 := hM.isField hA
  have h3 := hM.mem_near hB
  have h4 : corner (carried hP.ofFamilies.jets.symm (hP.ofFamilies.values 0).symm L) =
      P.operator l (h.carry.symm A) :=
    InstantonKnot.Orientation.corner_carried_eq (hM.fieldOperator_apply (l, A)) hL
  have h5 := isInvertible_carried (a := hP.ofFamilies.jets.symm)
    (b := (hP.ofFamilies.values 0).symm) hi
  have h6 := hσo l (hPW.metricAt l) rfl B h2 h3 _ h4 h5
  have h7 := h1 _ (h4 ▸ hPW.operator_mem_labelClass h2 h3) h5
  have h8 : carried hP.ofFamilies.jets.symm.symm (hP.ofFamilies.values 0).symm.symm
      (carried hP.ofFamilies.jets.symm (hP.ofFamilies.values 0).symm L) = L :=
    InstantonKnot.carried_symm_carried L
  exact ((congrArg _ h8).symm.trans (h7.trans (one_mul _))).trans h6

end FurtherProofs.Orbifold
