/-
The signs of the linearised equations with the coordinates of a parametrisation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoordinateSign

/-!
# Signs of parametrisations

The orientation of a space of solutions fixes on which bases of the tangent spaces the linearised
equation, with the coordinates of the basis as further equations, is positive.  These are the bases
which a positive parametrisation gives.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsPositiveChart.density_mul_value_eq`: the values of forms
  on the tangent vectors of a parametrisation.
* `FurtherProofs.InstantonKnot.Perturbation.exists_sign_tangentVector`: the sign of the tangent
  vectors of a parametrisation.
-/

open scoped Manifold ContDiff NNReal ENNReal RealInnerProductSpace Topology Quaternion
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The operator with coordinates which are dual to the solutions `x`, and its sign. -/
private theorem exists_sign_eq {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] {D : Z → E →L[ℝ] F}
    (o : Orientation D) {z : Z} {k : ℕ} {L : Unit × E →L[ℝ] F × (Unit × EuclideanSpace ℝ (Fin k))}
    (hz : .fst ℝ F _ ∘L L ∘L .inr ℝ Unit E = D z) (hL : L.IsInvertible)
    (α : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) {x : Fin k → E}
    (hx : ∀ j, L ((), x j) = (0, ((), α (EuclideanSpace.single j 1)))) :
    ∃ S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ), corner S = D z ∧ S.IsInvertible ∧
      (∀ j, S (x j, 0) = (0, Pi.single j 1)) ∧ o.signOf z L =
        coordinateSign k * SignType.sign (LinearMap.det α.toLinearMap) * o.sign z S := by
  let c : (Unit × EuclideanSpace ℝ (Fin k)) ≃L[ℝ] Fin k → ℝ :=
    (ContinuousLinearEquiv.uniqueProd ℝ (EuclideanSpace ℝ (Fin k)) Unit).trans
      (α.symm.trans (PiLp.continuousLinearEquiv 2 ℝ _))
  let e : (E × (Fin 0 → ℝ)) ≃L[ℝ] Unit × E :=
    (ContinuousLinearEquiv.prodUnique ℝ E (Fin 0 → ℝ)).trans (.symm (.uniqueProd ℝ E Unit))
  let S := ((ContinuousLinearEquiv.refl ℝ F).prodCongr c).toContinuousLinearMap ∘L L ∘L
    e.toContinuousLinearMap
  have hS (x : E) : S (x, 0) = ((L ((), x)).1, (α.symm (L ((), x)).2.2).ofLp) := rfl
  have hS' j : S (x j, 0) = (0, Pi.single j 1) := by
    rw [hS, hx, α.symm_apply_apply]
    rfl
  have h1 : corner S = D z := hz ▸ ContinuousLinearMap.ext fun x => rfl
  have h2 : S.IsInvertible := ContinuousLinearMap.IsInvertible.comp ⟨_, rfl⟩ (hL.comp ⟨e, rfl⟩)
  have h3 : (Matrix.of fun i j => (S (x j, 0)).2 i) = 1 := Matrix.ext fun i j => by
    rw [Matrix.of_apply, hS', Matrix.one_apply]
    exact Pi.single_apply j 1 i
  have h4 : ((standardBasis k).det fun j => (L ((), x j)).2) = LinearMap.det α.toLinearMap := by
    have h4 := (standardBasis k).det_comp (LinearMap.id.prodMap α.toLinearMap) (standardBasis k)
    rw [Basis.det_self, mul_one, LinearMap.det_prodMap, LinearMap.det_id, one_mul] at h4
    refine (congrArg (standardBasis k).det (funext fun j => ?_)).trans h4
    rw [hx, comp_apply, standardBasis_apply]
    rfl
  refine ⟨S, h1, h2, hS', ?_⟩
  rw [← h4]
  refine o.signOf_eq_mul_sign_det _ hz hL h1 h2 (fun j => ?_) (by
    rw [h3, Matrix.det_one]; exact one_pos)
  rw [← hz]
  exact congrArg Prod.fst (hx j)

/-- **The values of forms on the tangent vectors** of a positive parametrisation. -/
theorem Problem.IsPositiveChart.density_mul_value_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ}
    {K : Set (Λ × (M → FormSpace))} [P.IsInvariant K] {k : ℕ} {V : Set (EuclideanSpace ℝ (Fin k))}
    {γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace K}
    {sgn : Λ × (M → FormSpace) → (Λ × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Φ × EuclideanSpace ℝ (Fin k))) → ℤ}
    (h : IsPositiveChart sgn V γ) {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V)
    (Ω : PairForm Λ M FormSpace k) :
    orbitDensity (coordinates k) γ s * P.value sgn Ω ((γ s).parameter, (γ s).field) =
      Ω ((γ s).parameter, (γ s).field) fun i =>
        direction (tangentVector γ s (EuclideanSpace.single i 1)) := by
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  let b : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] Λ × (M → FormSpace) := e.toBasis.constr ℝ fun i =>
    direction (P.frameAt ((γ s).parameter, (γ s).field) k i)
  have h1 := alternatingMap_apply_comp_basis e.toBasis
    ((Ω ((γ s).parameter, (γ s).field)).compLinearMap b) (transition γ s).toLinearMap
  have h2 (v : EuclideanSpace ℝ (Fin k)) : b (transition γ s v) =
      direction (tangentVector γ s v) := by
    rw [Basis.constr_apply_fintype, tangentVector, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul direction _ _).symm
  rw [value, ← mul_assoc, mul_comm (orbitDensity _ _ _)]
  refine (congrArg (· * _) (h.sgn_mul_abs_det s hs)).trans (Eq.trans ?_ (h1.symm.trans ?_))
  · exact congrArg (fun y => (transition γ s).det * Ω ((γ s).parameter, (γ s).field) y)
      (funext fun i => (e.toBasis.constr_basis ℝ (fun i => direction
        (P.frameAt ((γ s).parameter, (γ s).field) k i)) i).symm)
  · refine congrArg (Ω _) (funext fun i => (h2 _).trans ?_)
    rw [e.coe_toBasis, EuclideanSpace.basisFun_apply]

namespace Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}
  {k : ℕ} {C : ℝ≥0}

/-- The linearised equation on combinations of the chosen tangent vectors. -/
private theorem framedLinearization_sum (h : P.IsRegularPoint k A) (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) (c : EuclideanSpace ℝ (Fin k)) :
    P.problem.framedLinearization ((), A) k ((), F.imaginaryForms.smoothJet
      (∑ i, c i • P.problem.frameAt ((), A) k i).2) = (0, ((), c)) := by
  have h1 : ∑ i, c i • P.problem.frameAt ((), A) k i ∈ P.problem.tangentSpace ((), A) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((h.isFrameAt hA hC).span_eq.le
      (Submodule.subset_span (mem_range_self i)))
  refine (framedLinearization_apply _).trans (Prod.ext (congrArg Prod.fst h1 :) (Prod.ext rfl ?_))
  refine PiLp.ext fun i => ?_
  have h2 : F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet
      (∑ i, c i • P.problem.frameAt ((), A) k i).2) = ∑ i, c i • P.frameValue k A i := by
    simp only [Prod.snd_sum, Prod.smul_snd, map_sum, map_smul]
    rfl
  exact (congrArg (⟪P.frameValue k A i, ·⟫) h2).trans
    ((h.orthonormal hA hC).inner_right_fintype c i)

private theorem eq_of_eq_mul {f m σ : ℤ} {d : ℝ} (hf : f * f = 1) (hd : d ≠ 0)
    (h : m * |d| = d) (h' : m = f * SignType.sign d * σ) : σ = f := by
  have h1 : m = SignType.sign d := by
    exact_mod_cast mul_right_cancel₀ (abs_ne_zero.2 hd) (h.trans (sign_mul_abs d).symm)
  have h2 : m ≠ 0 := fun h0 => hd (by rw [← h, h0, Int.cast_zero, zero_mul])
  rw [← h1] at h'
  exact mul_left_cancel₀ h2 (by linear_combination -f * h' - m * σ * hf)

private theorem exists_sign_aux (h : P.IsRegularPoint k A) (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) {S : Set (M → FormSpace)} {o : (P.family Unit).Signs S}
    (hS : A ∈ S) (L : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (hL : o.sgn ((), A) (P.problem.framedLinearization ((), A) k) *
      |(L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).det| =
        (L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).det) :
    ∃ R : F.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 T.volume × (Fin k → ℝ),
      corner R = P.problem.fieldOperator ((), A) ∧ R.IsInvertible ∧
        (∀ j, R (F.imaginaryForms.smoothJet (∑ i, L (EuclideanSpace.single j 1) i •
          P.problem.frameAt ((), A) k i).2, 0) = (0, Pi.single j 1)) ∧
        o.sign (⟨((), A), hS⟩ : T.FieldSpace {z | z.2 ∈ S}) R = coordinateSign k := by
  have hc : .fst ℝ _ _ ∘L P.problem.framedLinearization ((), A) k ∘L
      .inr ℝ Unit F.imaginaryForms.jets = P.problem.fieldOperator ((), A) := by
    obtain ⟨L, hL, -⟩ := h
    rw [hL.fieldOperator_eq hA, ← hL.linearization_eq]
    rfl
  obtain ⟨R, h1, h2, h3, h4⟩ := exists_sign_eq o (z := (⟨((), A), hS⟩ : T.FieldSpace _)) hc
    (h.isInvertible hA hC) L fun j => framedLinearization_sum h hA hC _
  have h5 : o.sgn ((), A) (P.problem.framedLinearization ((), A) k) =
      o.signOf (⟨((), A), hS⟩ : T.FieldSpace _) (P.problem.framedLinearization ((), A) k) :=
    dif_pos hS
  exact ⟨R, h1, h2, h3, eq_of_eq_mul (coordinateSign_mul_self k) L.toLinearEquiv.isUnit_det'.ne_zero
    hL (h5.trans h4)⟩

omit [SigmaCompactSpace M] in
/-- The linearised equation at a gauge transform. -/
private theorem fieldOperator_gaugeTransform (h : P.IsRegularPoint k A) (hA : F.theory.IsField A)
    (u : F.boundedGaugeGroup) (J : F.imaginaryForms.jets) :
    P.problem.fieldOperator ((), F.gaugeTransform u.1.1 A) (QuaternionBundle.conjugateJets u⁻¹ J) =
      QuaternionBundle.conjugateLp u⁻¹.1 (P.problem.fieldOperator ((), A) J) := by
  obtain ⟨L, hL, -⟩ := h
  have h1 := hL.gaugeTransform ((P.family Unit).isGaugeInvariant_problem
    (F.theory.isCondition_of_contDiff (contDiff_const (c := ())))) hA u⁻¹
  have h2 : F.gaugeTransform (fun x => (u⁻¹.1.1 x)⁻¹) A = F.gaugeTransform u.1.1 A :=
    congrArg (F.gaugeTransform · A) (funext fun x => inv_inv _)
  rw [h2] at h1
  rw [hL.fieldOperator_eq hA, h1.fieldOperator_eq (QuaternionBundle.isField_gaugeTransform u hA)]
  exact congrArg (fun v => QuaternionBundle.conjugateLp u⁻¹.1 (L v).1)
    ((Problem.conjugateVariation Unit u⁻¹).symm_apply_apply ((), J))

omit [SigmaCompactSpace M] in
/-- Signs at gauge transforms. -/
private theorem exists_carried (h : P.IsRegularPoint k A) (hA : F.theory.IsField A)
    {S : Set (M → FormSpace)} {o : (P.family Unit).Signs S} (ho : o.IsInvariant) (hS : A ∈ S)
    (u : F.boundedGaugeGroup) (hu : F.gaugeTransform u.1.1 A ∈ S)
    {R : F.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin k → ℝ)}
    (hR : corner R = P.problem.fieldOperator ((), A)) (hi : R.IsInvertible) :
    ∃ R' : F.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 T.volume × (Fin k → ℝ),
      corner R' = P.problem.fieldOperator ((), F.gaugeTransform u.1.1 A) ∧ R'.IsInvertible ∧
      (∀ J, R' (QuaternionBundle.conjugateJets u⁻¹ J, 0) =
        (QuaternionBundle.conjugateLp u⁻¹.1 (R (J, 0)).1, (R (J, 0)).2)) ∧
      o.sign (⟨((), F.gaugeTransform u.1.1 A), hu⟩ : T.FieldSpace {z | z.2 ∈ S}) R' =
        o.sign (⟨((), A), hS⟩ : T.FieldSpace {z | z.2 ∈ S}) R := by
  have h1 : F.gaugeTransform u.1.1 A = F.gaugeTransform (fun x => (u⁻¹.1.1 x)⁻¹) A :=
    congrArg (F.gaugeTransform · A) (funext fun x => (inv_inv _).symm)
  refine ⟨carried (QuaternionBundle.conjugateJets u⁻¹)
    (QuaternionBundle.conjugateLp u⁻¹.1).toContinuousLinearEquiv R,
    Orientation.corner_carried_eq (fieldOperator_gaugeTransform h hA u) hR,
    isInvertible_carried hi, fun J => ?_, ?_⟩
  · exact congrArg (fun J => ((QuaternionBundle.conjugateLp u⁻¹.1 (R (J, 0)).1, (R (J, 0)).2) :
      Lp (ImaginaryForm 4) 2 T.volume × (Fin k → ℝ)))
        ((QuaternionBundle.conjugateJets u⁻¹).symm_apply_apply J)
  · exact ho u⁻¹ (⟨((), A), hS⟩ : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S})
      (⟨((), F.gaugeTransform u.1.1 A), hu⟩ :
        T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S}) hA (congrArg (Prod.mk ()) h1)
          (L := R) hR hi

omit [SigmaCompactSpace M] in
/-- Transforms of variations. -/
private theorem isJet_conjForm (u : F.boundedGaugeGroup) (w : F.imaginaryForms.smoothSections) :
    F.imaginaryForms.IsJet (QuaternionBundle.conjugateJets u⁻¹ (F.imaginaryForms.smoothJet w)).1
      fun x => imaginaryPart (QuaternionBundle.conjForm u.1.1 (fun x => toForm (w.1 x)) x) := by
  refine (congrArg _ (funext fun x => ?_)).mp
    (QuaternionBundle.isJet_conjugateJets u⁻¹ (MetricBundle.isJet_smoothJet w))
  refine (imaginaryPart_toForm _).symm.trans (congrArg imaginaryPart
    ((toForm_conjugate _ x _).trans (PiLp.ext fun i => ?_)))
  exact congrArg ((u.1.1 x)⁻¹ * _ * ·) (inv_inv (u.1.1 x))

/-- **The sign of the tangent vectors** of a positive parametrisation, also after a gauge
transformation. -/
theorem exists_sign_tangentVector {K : Set (Unit × (M → FormSpace))} [P.problem.IsInvariant K]
    {V : Set (EuclideanSpace ℝ (Fin k))} {γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace K}
    {S : Set (M → FormSpace)} {o : (P.family Unit).Signs S} (ho : o.IsInvariant)
    (h : Problem.IsPositiveChart (P := P.problem) o.sgn V γ) {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ V) (hreg : P.IsRegularPoint k (γ s).field) (hC : F.imaginaryForms.IsEmbedded C)
    (hS : (γ s).field ∈ S) {u : F.boundedGaugeGroup}
    (hu : F.gaugeTransform u.1.1 (γ s).field = A) (hA : A ∈ S) :
    ∃ (J : Fin k → F.imaginaryForms.jets) (R : F.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 T.volume × (Fin k → ℝ)),
      (∀ j, F.imaginaryForms.IsJet (J j).1 fun x => imaginaryPart (QuaternionBundle.conjForm u.1.1
        (Problem.direction (Problem.tangentVector γ s (EuclideanSpace.single j 1))).2 x)) ∧
      corner R = P.problem.fieldOperator ((), A) ∧ R.IsInvertible ∧
      (∀ j, R (J j, 0) = (0, Pi.single j 1)) ∧
      o.sign (⟨((), A), hA⟩ : T.FieldSpace {z | z.2 ∈ S}) R = coordinateSign k := by
  subst hu
  obtain ⟨L, hL⟩ := h.velocity s hs
  have hL' : Problem.transition γ s = L := hL.fderiv
  have h1 := h.sgn_mul_abs_det s hs
  rw [hL'] at h1
  have hF := (γ s).isSolution.isField
  obtain ⟨R, h2, h3, h4, h5⟩ := exists_sign_aux hreg hF hC hS L h1
  obtain ⟨R', h6, h7, h8, h9⟩ := exists_carried hreg hF ho hS u hA h2 h3
  refine ⟨fun j => QuaternionBundle.conjugateJets u⁻¹ (F.imaginaryForms.smoothJet
    (Problem.tangentVector γ s (EuclideanSpace.single j 1)).2), R', fun j => isJet_conjForm u _,
    h6, h7, fun j => ?_, h9.trans h5⟩
  have h10 : Problem.tangentVector γ s (EuclideanSpace.single j 1) =
      ∑ i, L (EuclideanSpace.single j 1) i • P.problem.frameAt ((), (γ s).field) k i := by
    rw [Problem.tangentVector, hL']
    rfl
  rw [h8, h10, h4]
  exact Prod.ext (map_zero _) rfl

end Perturbation

end FurtherProofs.InstantonKnot
