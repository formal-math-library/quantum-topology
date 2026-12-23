/-
The value of a form on the tangent space does not depend on the solution in an orbit.
-/
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SolutionSigns

/-!
# The value of a form on the tangent space

A form of top degree has one value on the positive orthonormal bases of an oriented space.  So the
values of a basic form at gauge equivalent solutions agree.

## Main definition

* `FurtherProofs.InstantonKnot.Perturbation.IsFrameChange P A g R`: the rotation between the
  orthonormal bases at a connection and at its gauge transform.

## Main results

* `FurtherProofs.InstantonKnot.Orientation.signOf_prodMap_comp`: the signs for other conditions.
* `FurtherProofs.InstantonKnot.Perturbation.exists_isFrameChange`: the rotation exists.
* `FurtherProofs.InstantonKnot.Perturbation.IsFrameChange.sgn_eq`: the signs at a gauge transform.
* `FurtherProofs.InstantonKnot.Perturbation.value_gaugeTransform`: the value at a gauge transform.
-/

open scoped Manifold ContDiff NNReal ENNReal RealInnerProductSpace Topology Quaternion
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP in
/-- **Changes of the conditions** multiply the sign by that of their determinant. -/
theorem Orientation.signOf_prodMap_comp {E F Λ Φ Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] [TopologicalSpace Z] {D : Z → E →L[ℝ] F}
    (o : Orientation D) {z : Z} {A : Λ × E →L[ℝ] F × Φ}
    (hz : .fst ℝ F Φ ∘L A ∘L .inr ℝ Λ E = D z) (hA : A.IsInvertible) (β : Φ ≃L[ℝ] Φ) :
    o.signOf z ((ContinuousLinearMap.id ℝ F).prodMap (β : Φ →L[ℝ] Φ) ∘L A) =
      SignType.sign (LinearMap.det β.toLinearMap) * o.signOf z A := by
  have hβ : (β : Φ →L[ℝ] Φ).IsInvertible := ⟨β, rfl⟩
  have h1 : (β : Φ →L[ℝ] Φ) - .id ℝ Φ ∈ approximable Φ Φ :=
    mem_approximable_of_finiteDimensional _ (.inl inferInstance)
  have h2 : (ContinuousLinearMap.id ℝ F) - .id ℝ F ∈ approximable F F := by
    rw [sub_self]
    exact zero_mem _
  have hB := (isInvertible_id F).prodMap hβ
  have h3 := relSign_prodMap (isInvertible_id F) (isInvertible_id F) h2 (isInvertible_id Φ) hβ h1
  have h4 := relSign_comp_right (S := .id ℝ (F × Φ)) (isInvertible_id _) hB
    (prodMap_mem_approximable h2 h1) hA
  rw [relSign_self, one_mul, relSign_id_eq hβ] at h3
  rw [ContinuousLinearMap.id_comp] at h4
  rw [o.signOf_eq_mul_relSign hz hA (hB.comp hA) fun x => rfl, h4, mul_comm]
  exact congrArg (· * _) h3

section Frames

variable {X V : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {k : ℕ} {e e' : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] X} {j : X →ₗ[ℝ] V}

/-- Isometric parametrisations of one space differ by a rotation. -/
private theorem exists_isometry_eq (h : e'.range = e.range) (he : ∀ v, ‖j (e v)‖ = ‖v‖)
    (he' : ∀ v, ‖j (e' v)‖ = ‖v‖) :
    ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k), ∀ v, e' v = e (R v) := by
  have key {f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] X} (hf : ∀ v, ‖j (f v)‖ = ‖v‖) : Injective f :=
    (injective_iff_map_eq_zero f).2 fun v hv => by
      rw [← norm_eq_zero, ← hf, hv, map_zero, norm_zero]
  let R := ((LinearEquiv.ofInjective e' (key he')).trans (.ofEq _ _ h)).trans
    (LinearEquiv.ofInjective e (key he)).symm
  have hR (v) : e' v = e (R v) :=
    (congrArg Subtype.val ((LinearEquiv.ofInjective e (key he)).apply_symm_apply
      (LinearEquiv.ofEq _ _ h (LinearEquiv.ofInjective e' (key he') v)))).symm
  exact ⟨⟨R, fun v => by rw [← he, ← hR, he']⟩, hR⟩

/-- The images of vectors in coordinates. -/
private theorem apply_eq_sum {b : Fin k → X}
    (he : ∀ i, e (EuclideanSpace.basisFun (Fin k) ℝ i) = b i) (v : EuclideanSpace ℝ (Fin k)) :
    e v = ∑ i, v i • b i := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr v]
  simp [← he]

/-- The value of a form of top degree on the images of the standard basis under a rotation. -/
private theorem alternatingMap_isometry_eq (e : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] X)
    (R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) (Ω : X [⋀^Fin k]→ₗ[ℝ] ℝ) :
    (Ω fun i => e (R (EuclideanSpace.basisFun (Fin k) ℝ i))) =
      LinearMap.det R.toLinearEquiv.toLinearMap *
        Ω fun i => e (EuclideanSpace.basisFun (Fin k) ℝ i) := by
  have h1 := alternatingMap_apply_comp_basis (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    (Ω.compLinearMap e) R.toLinearEquiv.toLinearMap
  rw [OrthonormalBasis.coe_toBasis] at h1
  exact h1

end Frames

namespace Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}
  {k : ℕ} {C : ℝ≥0}

omit [SigmaCompactSpace M] in
/-- Gauge transforms of regular connections are regular. -/
theorem IsRegularPoint.gaugeTransform (h : P.IsRegularPoint k A) (hA : F.theory.IsField A)
    (g : F.boundedGaugeGroup) :
    P.IsRegularPoint k (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) := by
  obtain ⟨L, hL, hF, hi, hs⟩ := h
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_equiv_comp hF (Problem.conjugateVariation Unit g).symm
    (Problem.conjugateValue Unit g.1)
  exact ⟨_, hL.gaugeTransform ((P.family Unit).isGaugeInvariant_problem
    (F.theory.isCondition_of_contDiff (contDiff_const (c := ())))) hA g, h1, h2.trans hi,
      (Problem.conjugateValue Unit g.1).surjective.comp
        (hs.comp (Problem.conjugateVariation Unit g).symm.surjective)⟩

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The coordinates of variations. -/
theorem framedLinearization_apply (v : Unit × F.imaginaryForms.jets) :
    P.problem.framedLinearization ((), A) k v = ((P.problem.linearization ((), A) v).1, ((),
      WithLp.toLp 2 fun i => ⟪P.frameValue k A i, F.imaginaryForms.jetValue v.2⟫)) := by
  refine Prod.ext rfl (Prod.ext rfl (PiLp.ext fun i => ?_))
  show ⟪toEuclidean (P.problem.frameAt ((), A) k i).1, toEuclidean v.1⟫ +
    ⟪P.frameValue k A i, F.imaginaryForms.jetValue v.2⟫ = _
  rw [show v.1 = 0 from rfl, map_zero, inner_zero_right, zero_add]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem fst_comp_framedLinearization (h : P.IsRegularPoint k A) (hA : F.theory.IsField A) :
    .fst ℝ _ _ ∘L P.problem.framedLinearization ((), A) k ∘L .inr ℝ Unit F.imaginaryForms.jets =
      P.problem.fieldOperator ((), A) := by
  obtain ⟨L, hL, -⟩ := h
  rw [hL.fieldOperator_eq hA, ← hL.linearization_eq]
  rfl

/-- The linearised equation with the coordinates in the tangent space is invertible. -/
theorem IsRegularPoint.isInvertible (h : P.IsRegularPoint k A) (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) :
    (P.problem.framedLinearization ((), A) k).IsInvertible := by
  have h1 := h.orthonormal hA hC
  have h2 := h.span_frameValue hA hC
  obtain ⟨L, hL, hs⟩ : ∃ L : Unit × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × Unit, P.problem.IsLinearization ((), A) L ∧ Surjective L :=
    h.imp fun L hL => ⟨hL.1, hL.2.2.2⟩
  rw [hL.linearization_eq] at h2
  have h3 (v : Unit × F.imaginaryForms.jets) : P.problem.framedLinearization ((), A) k v =
      ((L v).1, ((), innerCoordinates (P.frameValue k A) (F.imaginaryForms.jetValue v.2))) := by
    rw [framedLinearization_apply, hL.linearization_eq, innerCoordinates_apply]
    rfl
  have h4 : Injective (P.problem.framedLinearization ((), A) k) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      rw [h3] at hv
      refine Prod.ext rfl (F.imaginaryForms.injective_jetValue ?_)
      refine (eq_zero_of_innerCoordinates (u := P.frameValue k A) ?_
        (congrArg (fun p => p.2.2) hv)).trans (map_zero F.imaginaryForms.jetValue).symm
      rw [h2]
      exact ⟨v, (Prod.ext (congrArg Prod.fst hv :) rfl : L v = 0), rfl⟩
  have h5 : Surjective (P.problem.framedLinearization ((), A) k) := by
    rintro ⟨f, ⟨⟩, c⟩
    obtain ⟨v, hv⟩ : ∃ v : Unit × F.imaginaryForms.jets, L v = (f, ()) := hs _
    let c' := c - innerCoordinates (P.frameValue k A) (F.imaginaryForms.jetValue v.2)
    have h6 : ∑ i, c' i • P.frameValue k A i ∈ Submodule.span ℝ (range (P.frameValue k A)) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [h2] at h6
    obtain ⟨u, hu, hu'⟩ : ∃ u : Unit × F.imaginaryForms.jets, _ := h6
    refine ⟨v + u, ?_⟩
    have h7 : F.imaginaryForms.jetValue u.2 = ∑ i, c' i • P.frameValue k A i := hu'
    have h8 : innerCoordinates (P.frameValue k A) (F.imaginaryForms.jetValue u.2) = c' := by
      rw [h7, innerCoordinates_apply]
      ext i
      exact h1.inner_right_fintype c' i
    have h9 : L (v + u) = (f, ()) := (map_add L v u).trans ((congrArg _ hu).trans
      ((add_zero _).trans hv))
    rw [h3, h9, Prod.snd_add, map_add, map_add, h8]
    exact Prod.ext rfl (Prod.ext rfl (add_sub_cancel _ _))
  exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 h4) (LinearMap.range_eq_top.2 h5),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

omit [SigmaCompactSpace M] in
/-- Gauge transformations act on the values of jets. -/
theorem jetValue_conjugateJets (g : F.boundedGaugeGroup) (J : F.imaginaryForms.jets) :
    F.imaginaryForms.jetValue (QuaternionBundle.conjugateJets g J) =
      QuaternionBundle.conjugateLp g.1 (F.imaginaryForms.jetValue J) := by
  refine MetricBundle.jets_induction (P := fun J => F.imaginaryForms.jetValue
    (QuaternionBundle.conjugateJets g J) = QuaternionBundle.conjugateLp g.1
      (F.imaginaryForms.jetValue J)) (isClosed_eq ?_ ?_) (fun J w _ hJ => Lp.ext ?_) J
  · exact F.imaginaryForms.jetValue.continuous.comp (QuaternionBundle.conjugateJets g).continuous
  · exact (QuaternionBundle.conjugateLp g.1).continuous.comp F.imaginaryForms.jetValue.continuous
  · filter_upwards [(QuaternionBundle.isJet_conjugateJets g hJ).fst_ae_eq, hJ.fst_ae_eq,
      QuaternionBundle.coeFn_conjugateLp g.1 (F.imaginaryForms.jetValue J)] with x h2 h3 h4
    exact h2.trans ((congrArg _ h3.symm).trans h4.symm)

/-- Conjugates of smooth variations. -/
private def conjugateSections (g : F.boundedGaugeGroup) :
    F.imaginaryForms.smoothSections →ₗ[ℝ] F.imaginaryForms.smoothSections where
  toFun w := ⟨fun x => conjugate g.1.1 x (w.1 x), _,
    QuaternionBundle.isJet_conjugateJets g (MetricBundle.isJet_smoothJet w)⟩
  map_add' w v := Subtype.ext (funext fun x => (conjugate g.1.1 x).map_add (w.1 x) (v.1 x))
  map_smul' c w := Subtype.ext (funext fun x => (conjugate g.1.1 x).map_smul c (w.1 x))

omit [SigmaCompactSpace M] in
private theorem smoothJet_conjugateSections (g : F.boundedGaugeGroup)
    (w : F.imaginaryForms.smoothSections) : F.imaginaryForms.smoothJet (conjugateSections g w) =
      QuaternionBundle.conjugateJets g (F.imaginaryForms.smoothJet w) :=
  Subtype.ext ((MetricBundle.isJet_smoothJet (conjugateSections g w)).eq
    (QuaternionBundle.isJet_conjugateJets g (MetricBundle.isJet_smoothJet w) :))

omit [SigmaCompactSpace M] in
/-- The tangent space at a gauge transform. -/
private theorem tangentSpace_gaugeTransform (h : P.IsRegularPoint k A) (hA : F.theory.IsField A)
    (g : F.boundedGaugeGroup) :
    P.problem.tangentSpace ((), F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) =
      (P.problem.tangentSpace ((), A)).map (LinearMap.id.prodMap (conjugateSections g)) := by
  obtain ⟨L, hL, -⟩ := h
  have hgL := hL.gaugeTransform ((P.family Unit).isGaugeInvariant_problem
    (F.theory.isCondition_of_contDiff (contDiff_const (c := ())))) hA g
  have h1 (w : F.imaginaryForms.smoothSections) :
      ((), conjugateSections g w) ∈ P.problem.tangentSpace ((), F.gaugeTransform
        (fun x => (g.1.1 x)⁻¹) A) ↔ ((), w) ∈ P.problem.tangentSpace ((), A) := by
    show P.problem.linearization _ ((), F.imaginaryForms.smoothJet (conjugateSections g w)) = 0 ↔
      P.problem.linearization _ ((), F.imaginaryForms.smoothJet w) = 0
    rw [hgL.linearization_eq, hL.linearization_eq, smoothJet_conjugateSections]
    have h2 := (Problem.conjugateVariation Unit g).symm_apply_apply
      ((), F.imaginaryForms.smoothJet w)
    exact ((Problem.conjugateValue Unit g.1).map_eq_zero_iff).trans
      (Eq.congr_left (congrArg L h2))
  refine Submodule.ext fun y => ⟨fun hy => ?_, ?_⟩
  · have h2 : conjugateSections g (conjugateSections g⁻¹ y.2) = y.2 :=
      Subtype.ext (funext fun x => conjugate_conjugate_inv
        (QuaternionBundle.ne_zero_of_mem_gaugeGroup g.1.2) _)
    refine ⟨((), conjugateSections g⁻¹ y.2), (h1 _).1 ?_, Prod.ext rfl h2⟩
    rw [h2]
    exact hy
  · rintro ⟨v, hv, rfl⟩
    exact (h1 v.2).2 hv

/-- The rotation `R` compares the orthonormal bases of the tangent spaces at the connection `A` and
at its transform under `g`. -/
structure IsFrameChange (P : Perturbation F) (A : M → FormSpace) (g : F.boundedGaugeGroup) {k : ℕ}
    (R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) : Prop where
  innerCoordinates_eq (w : Lp (ImaginaryForm 4) 2 T.volume) :
    innerCoordinates (P.frameValue k (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A))
      (QuaternionBundle.conjugateLp g.1 w) = R (innerCoordinates (P.frameValue k A) w)
  sum_eq (v : EuclideanSpace ℝ (Fin k)) : ∑ i, R v i • (Problem.direction
      (P.problem.frameAt ((), F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) k i)).2 =
    QuaternionBundle.conjForm (fun x => (g.1.1 x)⁻¹)
      (∑ i, v i • (Problem.direction (P.problem.frameAt ((), A) k i)).2)

/-- **The orthonormal bases** at a gauge transform differ by a rotation. -/
theorem exists_isFrameChange (h : P.IsRegularPoint k A) (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) (g : F.boundedGaugeGroup) :
    ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k), P.IsFrameChange A g R := by
  have hgA : F.theory.IsField (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) :=
    QuaternionBundle.isField_gaugeTransform g⁻¹ hA
  obtain ⟨e, he, hr, hn⟩ := exists_isometry_tangentSpace (h.isFrameAt hA hC)
  obtain ⟨e', he', hr', hn'⟩ :=
    exists_isometry_tangentSpace ((h.gaugeTransform hA g).isFrameAt hgA hC)
  let G : Unit × F.imaginaryForms.smoothSections →ₗ[ℝ] Unit × F.imaginaryForms.smoothSections :=
    LinearMap.id.prodMap (conjugateSections g)
  let j : Unit × F.imaginaryForms.smoothSections →ₗ[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
    F.imaginaryForms.jetValue.toLinearMap ∘ₗ F.imaginaryForms.smoothJet ∘ₗ LinearMap.snd ℝ Unit _
  have hj (y) : j (G y) = QuaternionBundle.conjugateLp g.1 (j y) :=
    (congrArg _ (smoothJet_conjugateSections g y.2)).trans (jetValue_conjugateJets g _)
  obtain ⟨R, hR⟩ := exists_isometry_eq (e := e') (e' := G ∘ₗ e) (j := j)
    (by rw [hr', LinearMap.range_comp, hr, tangentSpace_gaugeTransform h hA]) hn'
    (fun v => (congrArg norm (hj _)).trans ((LinearIsometryEquiv.norm_map _ _).trans (hn v)))
  have hR' (v) : e' (R v) = G (e v) := (hR v).symm
  refine ⟨R, fun w => ext_inner_left ℝ fun v => ?_, fun v => ?_⟩
  · obtain ⟨v, rfl⟩ := R.surjective v
    have h1 {u : Fin k → Lp (ImaginaryForm 4) 2 T.volume} (w) (v : EuclideanSpace ℝ (Fin k)) :
        ⟪v, innerCoordinates u w⟫ = ⟪∑ i, v i • u i, w⟫ := by
      simp only [innerCoordinates_apply, sum_inner, real_inner_smul_left, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 := congrArg j (apply_eq_sum he v)
    have h3 := congrArg j (apply_eq_sum he' (R v))
    rw [map_sum] at h2 h3
    simp only [map_smul] at h2 h3
    rw [R.inner_map_map, h1, h1]
    refine (congrArg (⟪·, _⟫) (h3.symm.trans ((congrArg j (hR' v)).trans (hj _)))).trans ?_
    rw [LinearIsometryEquiv.inner_map_map]
    exact congrArg (⟪·, w⟫) h2
  · let p : Unit × F.imaginaryForms.smoothSections →ₗ[ℝ] M → FormSpace :=
      LinearMap.snd ℝ Unit _ ∘ₗ Problem.direction
    have h2 := congrArg p (apply_eq_sum he v)
    have h3 := congrArg p (apply_eq_sum he' (R v))
    rw [map_sum] at h2 h3
    simp only [map_smul] at h2 h3
    refine h3.symm.trans ((congrArg p (hR' v)).trans (Eq.trans ?_
      (congrArg (QuaternionBundle.conjForm fun x => (g.1.1 x)⁻¹) h2)))
    refine funext fun x => (toForm_conjugate _ _ _).trans (PiLp.ext fun i => ?_)
    show g.1.1 x * _ * (g.1.1 x)⁻¹ = (g.1.1 x)⁻¹⁻¹ * _ * (g.1.1 x)⁻¹
    rw [inv_inv]
    rfl

variable {g : F.boundedGaugeGroup} {S : Set (M → FormSpace)} {o : (P.family Unit).Signs S}

/-- **The signs** at a gauge transform. -/
theorem IsFrameChange.sgn_eq {R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)}
    (hR : P.IsFrameChange A g R) (h : P.IsRegularPoint k A) (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) (ho : o.IsInvariant) (hS : A ∈ S)
    (hgS : F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A ∈ S) :
    o.sgn ((), F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A)
      (P.problem.framedLinearization ((), F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) k) =
        SignType.sign (LinearMap.det R.toLinearEquiv.toLinearMap) *
          o.sgn ((), A) (P.problem.framedLinearization ((), A) k) := by
  have hgA : F.theory.IsField (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) :=
    QuaternionBundle.isField_gaugeTransform g⁻¹ hA
  have hi := h.isInvertible hA hC
  have hgi := (h.gaugeTransform hA g).isInvertible hgA hC
  have hc := fst_comp_framedLinearization h hA
  have hgc := fst_comp_framedLinearization (h.gaugeTransform hA g) hgA
  obtain ⟨L, hL, -⟩ := h
  have hgL := hL.gaugeTransform ((P.family Unit).isGaugeInvariant_problem
    (F.theory.isCondition_of_contDiff (contDiff_const (c := ())))) hA g
  have hL0 := hL.linearization_eq
  have hgL0 := hgL.linearization_eq
  have h0 (v : Unit × F.imaginaryForms.jets) : P.problem.linearization
      ((), F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) (Problem.conjugateVariation Unit g v) =
        Problem.conjugateValue Unit g.1 (P.problem.linearization ((), A) v) := by
    rw [hgL0, hL0]
    exact congrArg (fun v => Problem.conjugateValue Unit g.1 (L v))
      ((Problem.conjugateVariation Unit g).symm_apply_apply v)
  clear hL hgL hL0 hgL0
  have h1 (v : Unit × F.imaginaryForms.jets) : P.problem.framedLinearization
      ((), F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) k (Problem.conjugateVariation Unit g v) =
        (QuaternionBundle.conjugateLp g.1 (P.problem.framedLinearization ((), A) k v).1,
          ((), R (P.problem.framedLinearization ((), A) k v).2.2)) := by
    refine (framedLinearization_apply _).trans (Prod.ext ?_ (Prod.ext rfl ?_))
    · exact (congrArg Prod.fst (h0 v) :)
    · have h2 := congrArg (fun p => p.2.2) (framedLinearization_apply (P := P) (k := k) (A := A) v)
      exact ((innerCoordinates_apply _ _).symm.trans
        (congrArg (innerCoordinates _) (jetValue_conjugateJets g v.2))).trans
          ((hR.innerCoordinates_eq _).trans
            (congrArg R ((innerCoordinates_apply _ _).trans h2.symm)))
  let β : (Unit × EuclideanSpace ℝ (Fin k)) ≃L[ℝ] Unit × EuclideanSpace ℝ (Fin k) :=
    (ContinuousLinearEquiv.refl ℝ Unit).prodCongr R.symm.toContinuousLinearEquiv
  have hβ : LinearMap.det β.toLinearMap = LinearMap.det R.symm.toLinearEquiv.toLinearMap :=
    (LinearMap.det_prodMap LinearMap.id R.symm.toLinearEquiv.toLinearMap).trans (by
      rw [LinearMap.det_id, one_mul])
  have h2 := Family.Signs.IsInvariant.sgn_gaugeTransform ho (z := ((), A)) hA hS g hgS
    (A := P.problem.framedLinearization ((), A) k)
    (A' := (ContinuousLinearMap.id ℝ _).prodMap (β : _ →L[ℝ] Unit × EuclideanSpace ℝ (Fin k)) ∘L
      P.problem.framedLinearization ((), F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) k)
    hc hi fun l J => by
      refine (congrArg ((ContinuousLinearMap.id ℝ _).prodMap
        (β : _ →L[ℝ] Unit × EuclideanSpace ℝ (Fin k))) (h1 (l, J))).trans ?_
      exact Prod.ext rfl (Prod.ext rfl (R.symm_apply_apply _))
  have h3 := Orientation.signOf_prodMap_comp o
    (z := (⟨((), F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A), hgS⟩ : T.FieldSpace _)) hgc hgi β
  have h4 (L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume ×
      (Unit × EuclideanSpace ℝ (Fin k))) :
      o.sgn ((), F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) L = o.signOf
        (⟨((), F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A), hgS⟩ : T.FieldSpace _) L := dif_pos hgS
  have h5 : (SignType.sign (LinearMap.det R.toLinearEquiv.toLinearMap) : ℤ) *
      SignType.sign (LinearMap.det β.toLinearMap) = 1 := by
    rw [hβ, ← SignType.coe_mul, ← sign_mul,
      show LinearMap.det R.toLinearEquiv.toLinearMap *
        LinearMap.det R.symm.toLinearEquiv.toLinearMap = 1 from
          R.toLinearEquiv.det_mul_det_symm, sign_one, SignType.coe_one]
  have h6 := h2.symm.trans ((h4 _).trans (h3.trans (congrArg _ (h4 _).symm)))
  refine Eq.trans ?_ (congrArg (_ * ·) h6.symm)
  rw [← mul_assoc, h5, one_mul]

/-- **Gauge equivalent solutions** have the same value. -/
theorem value_gaugeTransform (h : P.IsRegularPoint k A) (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) (g : F.boundedGaugeGroup) (ho : o.IsInvariant) (hS : A ∈ S)
    (hgS : F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A ∈ S) {𝒟 : Set (M → FormSpace)}
    {Ω : SectionForm M FormSpace k} (hΩ : F.IsBasic 𝒟 Ω) (h𝒟 : A ∈ 𝒟) :
    P.problem.value o.sgn (Ω.onPairs Unit) ((), F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) =
      P.problem.value o.sgn (Ω.onPairs Unit) ((), A) := by
  obtain ⟨R, hR⟩ := exists_isFrameChange h hA hC g
  obtain ⟨e, he, -⟩ := exists_isometry_tangentSpace (h.isFrameAt hA hC)
  let p : Unit × F.imaginaryForms.smoothSections →ₗ[ℝ] M → FormSpace :=
    LinearMap.snd ℝ Unit _ ∘ₗ Problem.direction
  have h1 (i : Fin k) : (Problem.direction (P.problem.frameAt
      ((), F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) k i)).2 = QuaternionBundle.conjForm
        (fun x => (g.1.1 x)⁻¹) (p (e (R.symm (EuclideanSpace.basisFun (Fin k) ℝ i)))) := by
    have h2 := hR.sum_eq (R.symm (EuclideanSpace.basisFun (Fin k) ℝ i))
    have h3 := congrArg p (apply_eq_sum he (R.symm (EuclideanSpace.basisFun (Fin k) ℝ i)))
    rw [map_sum] at h3
    simp only [map_smul] at h3
    rw [R.apply_symm_apply] at h2
    refine Eq.trans ?_ (h2.trans (congrArg _ h3.symm))
    simp
  have h2 : (Ω (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) fun i => (Problem.direction
      (P.problem.frameAt ((), F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) k i)).2) =
        LinearMap.det R.symm.toLinearEquiv.toLinearMap *
          Ω A fun i => (Problem.direction (P.problem.frameAt ((), A) k i)).2 := by
    simp only [h1]
    refine (hΩ.apply_gaugeTransform h𝒟 hA.1 (QuaternionBundle.inv_mem_gaugeGroup g.1.2) fun i =>
      QuaternionBundle.isConnection_toForm (MetricBundle.isJet_smoothJet _).isSmooth).trans ?_
    refine (alternatingMap_isometry_eq (p ∘ₗ e) R.symm (Ω A)).trans ?_
    simp only [LinearMap.comp_apply, he]
    rfl
  have h3 : LinearMap.det R.toLinearEquiv.toLinearMap *
      LinearMap.det R.symm.toLinearEquiv.toLinearMap = 1 := R.toLinearEquiv.det_mul_det_symm
  have h4 : LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∨
      LinearMap.det R.toLinearEquiv.toLinearMap = -1 :=
    (abs_eq zero_le_one).1 ((LinearMap.normDet_eq_abs_det _).symm.trans
      R.toLinearIsometry.normDet_eq_one)
  have h5 : LinearMap.det R.symm.toLinearEquiv.toLinearMap =
      LinearMap.det R.toLinearEquiv.toLinearMap := by
    rcases h4 with h4 | h4 <;> rw [h4] at h3 ⊢ <;> linarith
  refine (congrArg₂ (fun (n : ℤ) (r : ℝ) => n * r) (hR.sgn_eq h hA hC ho hS hgS) h2).trans ?_
  show ((_ * o.sgn ((), A) (P.problem.framedLinearization ((), A) k) : ℤ) : ℝ) * _ =
    o.sgn ((), A) (P.problem.framedLinearization ((), A) k) *
      Ω A fun i => (Problem.direction (P.problem.frameAt ((), A) k i)).2
  rw [h5]
  rcases h4 with h4 | h4 <;> rw [h4] <;> simp

end Perturbation

end FurtherProofs.InstantonKnot
