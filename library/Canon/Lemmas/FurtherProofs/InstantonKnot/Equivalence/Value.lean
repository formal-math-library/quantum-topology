/-
Values of forms at solutions under equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# Values of forms under equivalences

The perturbed equations on two manifolds correspond under an equivalence of bundles.  A form on the
connections has a value on the positive orthonormal basis of the tangent space at each regular
solution.  At solutions which correspond, forms which correspond have the same value, up to the sign
by which the equivalence turns the orientations of the linearised equations.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.value_eq`: **the values**.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.integral_eq_mul`: the
  integrals.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace NNReal
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Signs of operators with coordinates** which correspond up to a rotation. -/
private theorem signOf_turned {X Y X' Y' Z Z' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [CompleteSpace X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    [TopologicalSpace Z] [TopologicalSpace Z'] {D : Z → X →L[ℝ] Y} {D' : Z' → X' →L[ℝ] Y'}
    {o : Orientation D} {o' : Orientation D'} {z : Z} {z' : Z'} {a : X ≃L[ℝ] X'} {b : Y ≃L[ℝ] Y'}
    {s : ℤ} (ho : o.IsTurned o' z z' a b s) {k : ℕ}
    {L : Unit × X →L[ℝ] Y × (Unit × EuclideanSpace ℝ (Fin k))}
    {L' : Unit × X' →L[ℝ] Y' × (Unit × EuclideanSpace ℝ (Fin k))}
    (hL : .fst ℝ _ _ ∘L L ∘L .inr ℝ Unit X = D z) (hi : L.IsInvertible)
    {R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)}
    (h : ∀ x, L' ((), a x) = (b (L ((), x)).1, ((), R.symm (L ((), x)).2.2))) :
    o'.signOf z' L' = s * SignType.sign (LinearMap.det R.toLinearEquiv.toLinearMap) *
      o.signOf z L := by
  let β : (Unit × EuclideanSpace ℝ (Fin k)) ≃L[ℝ] Unit × EuclideanSpace ℝ (Fin k) :=
    (ContinuousLinearEquiv.refl ℝ Unit).prodCongr R.toContinuousLinearEquiv
  have hβ : LinearMap.det β.toLinearMap = LinearMap.det R.toLinearEquiv.toLinearMap :=
    (LinearMap.det_prodMap LinearMap.id R.toLinearEquiv.toLinearMap).trans (by
      rw [LinearMap.det_id, one_mul])
  have h' (x : X') : L' ((), x) =
      (b (L ((), a.symm x)).1, ((), R.symm (L ((), a.symm x)).2.2)) := by
    rw [← h, a.apply_symm_apply]
  have h1 : L'.IsInvertible := by
    have h2 : L' = (b.prodCongr β.symm : _ →L[ℝ] _) ∘L L ∘L
        ((ContinuousLinearEquiv.refl ℝ Unit).prodCongr a.symm : _ →L[ℝ] _) :=
      ContinuousLinearMap.ext fun x => h' x.2
    rw [h2]
    exact ContinuousLinearMap.IsInvertible.comp ⟨_, rfl⟩ (hi.comp ⟨_, rfl⟩)
  have h2 : .fst ℝ _ _ ∘L L' ∘L .inr ℝ Unit X' = D' z' := ContinuousLinearMap.ext fun x => by
    have h3 := ho.apply_eq (a.symm x)
    rw [a.apply_symm_apply, ← hL] at h3
    exact (congrArg Prod.fst (h' x)).trans h3.symm
  have h3 := o'.signOf_prodMap_comp h2 h1 β
  have h4 : bordered ((ContinuousLinearMap.id ℝ Y').prodMap (β : _ →L[ℝ] _) ∘L L') =
      carried a b (bordered L) := ContinuousLinearMap.ext fun x =>
    (congrArg (fun v : Y' × (Unit × EuclideanSpace ℝ (Fin k)) => (v.1,
      (finBasis ℝ (Unit × EuclideanSpace ℝ (Fin k))).equivFunL (β v.2))) (h' x.1)).trans
      (congrArg (fun w => (b (L ((), a.symm x.1)).1,
        (finBasis ℝ (Unit × EuclideanSpace ℝ (Fin k))).equivFunL ((), w)))
          (R.apply_symm_apply (L ((), a.symm x.1)).2.2))
  have h5 := ho.sign_carried ((corner_bordered L).trans hL) (isInvertible_bordered hi)
  rw [← h4] at h5
  have h6 : LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∨
      LinearMap.det R.toLinearEquiv.toLinearMap = -1 :=
    (abs_eq zero_le_one).1 ((LinearMap.normDet_eq_abs_det _).symm.trans
      R.toLinearIsometry.normDet_eq_one)
  have h7 : s * o.signOf z L =
      SignType.sign (LinearMap.det R.toLinearEquiv.toLinearMap) * o'.signOf z' L' := by
    rw [← hβ, ← h3]
    exact h5.symm
  rcases h6 with h6 | h6 <;> simp [h6] at h7 ⊢ <;> linarith

namespace QuaternionBundle.IsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [I'.Boundaryless]
  [SigmaCompactSpace N] [T2Space N] {T : MetricFrame I M 4} {T' : MetricFrame I' N 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} {h : F'.IsEquivalence F j U K}
  {P : Perturbation F} {P' : Perturbation F'} (hP : h.IsImage P.problem P'.problem)
include hP

/-- **Inner products of variations correspond.** -/
private theorem inner_jetValue (w : F.imaginaryForms.smoothSections)
    (J : F.imaginaryForms.jets) :
    ⟪F'.imaginaryForms.jetValue (F'.imaginaryForms.smoothJet (h.sections w)),
      F'.imaginaryForms.jetValue (h.exists_jetEquiv.choose J)⟫ =
      ⟪F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet w), F.imaginaryForms.jetValue J⟫ := by
  refine MetricBundle.jets_induction (P := fun J => ⟪F'.imaginaryForms.jetValue
    (F'.imaginaryForms.smoothJet (h.sections w)),
      F'.imaginaryForms.jetValue (h.exists_jetEquiv.choose J)⟫ =
        ⟪F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet w), F.imaginaryForms.jetValue J⟫)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J v _ hJ => ?_) J
  obtain ⟨v, rfl⟩ : ∃ v, F.imaginaryForms.smoothJet v = J :=
    ⟨⟨v, J, hJ⟩, Subtype.ext ((MetricBundle.isJet_smoothJet ⟨v, J, hJ⟩).eq hJ)⟩
  rw [← smoothJet_sections]
  have h1 (w : F.imaginaryForms.smoothSections) : Problem.direction ((), h.sections w) =
    ((), fun x => formMap (T'.derivMatrix T j x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      ((Problem.direction ((), w)).2 (j x))) := direction_directions (h := h) ((), w)
  have h2 := Perturbation.product_direction P' ((), h.sections w) ((), h.sections v)
  rw [h1, h1] at h2
  exact h2.symm.trans ((hP.product_eq () _ _ _ _).trans (P.product_direction ((), w) ((), v)))

variable (hc : ∀ y, Continuous fun l => (P.problem.metric l).toFun y)
  (hc' : ∀ x, Continuous fun l => (P'.problem.metric l).toFun x) {A : M → FormSpace} {k : ℕ}

/-- **The linearised equations with coordinates in the tangent spaces** correspond up to a
rotation. -/
private theorem exists_framedLinearization_eq (hA : P.problem.IsSolution ((), A)) :
    ∃ (e : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] Unit × F.imaginaryForms.smoothSections)
      (R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)),
        (∀ i, e (EuclideanSpace.basisFun (Fin k) ℝ i) = P.problem.frameAt ((), A) k i) ∧
        (∀ i, h.directions Unit (e (R (EuclideanSpace.basisFun (Fin k) ℝ i))) =
          P'.problem.frameAt ((), h.carry A) k i) ∧
        ∀ J, P'.problem.framedLinearization ((), h.carry A) k ((), (hP.transfer hc hc').jets J) =
          ((hP.transfer hc hc').values () (P.problem.framedLinearization ((), A) k ((), J)).1,
            ((), R.symm (P.problem.framedLinearization ((), A) k ((), J)).2.2)) := by
  obtain ⟨e, R, he, hR⟩ := hP.exists_frameAt_eq hc hc' hA k isCompact_empty fun _ _ => rfl
  refine ⟨e, R, he, hR, fun J => ?_⟩
  rw [Perturbation.framedLinearization_apply, Perturbation.framedLinearization_apply]
  refine Prod.ext (congrArg Prod.fst (hP.linearization_carry hc hc' hA () J) :) (Prod.ext rfl ?_)
  let g : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ := innerₛₗ ℝ (F.imaginaryForms.jetValue J) ∘ₗ
    F.imaginaryForms.jetValue.toLinearMap ∘ₗ F.imaginaryForms.smoothJet ∘ₗ .snd ℝ Unit _ ∘ₗ e
  refine Eq.trans (congrArg (WithLp.toLp 2) (funext fun i => ?_)) ((toLp_isometry_eq g R).trans
    (congrArg (fun c => R.symm (WithLp.toLp 2 c)) (funext fun i => ?_)))
  · have h1 : P'.frameValue k (h.carry A) i = F'.imaginaryForms.jetValue
        (F'.imaginaryForms.smoothJet
          (h.sections (e (R (EuclideanSpace.basisFun (Fin k) ℝ i))).2)) :=
      congrArg (fun y : Unit × F'.imaginaryForms.smoothSections =>
        F'.imaginaryForms.jetValue (F'.imaginaryForms.smoothJet y.2)) (hR i).symm
    rw [h1]
    exact (inner_jetValue hP _ J).trans (real_inner_comm _ _)
  · have h1 : P.frameValue k A i = F.imaginaryForms.jetValue
        (F.imaginaryForms.smoothJet (e (EuclideanSpace.basisFun (Fin k) ℝ i)).2) :=
      congrArg (fun y : Unit × F.imaginaryForms.smoothSections =>
        F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet y.2)) (he i).symm
    rw [h1]
    exact real_inner_comm _ (F.imaginaryForms.jetValue J)

variable {S : Set (M → FormSpace)} {S' : Set (N → FormSpace)} {o : (P.family Unit).Signs S}
  {o' : (P'.family Unit).Signs S'} {s : ℤ} {C : ℝ≥0} {Ω : SectionForm M FormSpace k}
  {Ω' : SectionForm N FormSpace k}

/-- **The values of forms which correspond** differ by the sign of the isomorphism. -/
theorem IsImage.value_eq (hA : P.problem.IsSolution ((), A)) (hS : A ∈ S) (hS' : h.carry A ∈ S')
    (ho : o.IsTurned o' (⟨((), A), hS⟩ : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S})
      (⟨((), h.carry A), hS'⟩ : T'.FieldSpace {z : Unit × (N → FormSpace) | z.2 ∈ S'})
        (hP.transfer hc hc').jets ((hP.transfer hc hc').values ()) s)
    (hr : P.IsRegularPoint k A) (hC : F.imaginaryForms.IsEmbedded C)
    (hΩ : ∀ a : Fin k → M → FormSpace, (∀ i, F.IsConnection (a i)) → (Ω' (h.carry A) fun i x =>
      formMap (T'.derivMatrix T j x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a i (j x))) = Ω A a) :
    P'.problem.value o'.sgn (Ω'.onPairs Unit) ((), h.carry A) =
      s * P.problem.value o.sgn (Ω.onPairs Unit) ((), A) := by
  obtain ⟨e, R, he, hR, hL⟩ := exists_framedLinearization_eq hP hc hc' (k := k) hA
  have h1 : .fst ℝ _ _ ∘L P.problem.framedLinearization ((), A) k ∘L
      .inr ℝ Unit F.imaginaryForms.jets = P.problem.fieldOperator ((), A) := by
    obtain ⟨L, hL, -⟩ := hr
    rw [hL.fieldOperator_eq hA.isField, ← hL.linearization_eq]
    rfl
  have h2 := signOf_turned ho h1 (hr.isInvertible hA.isField hC) hL
  have h3 : o.sgn ((), A) (P.problem.framedLinearization ((), A) k) = _ := dif_pos hS
  have h4 : o'.sgn ((), h.carry A) (P'.problem.framedLinearization ((), h.carry A) k) = _ :=
    dif_pos hS'
  have h5 : (Ω' (h.carry A) fun i => (Problem.direction
      (P'.problem.frameAt ((), h.carry A) k i)).2) =
        LinearMap.det R.toLinearEquiv.toLinearMap *
          Ω A fun i => (Problem.direction (P.problem.frameAt ((), A) k i)).2 := by
    have h6 := alternatingMap_apply_comp_basis (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      ((Ω A).compLinearMap (.snd ℝ Unit _ ∘ₗ Problem.direction ∘ₗ e)) R.toLinearEquiv.toLinearMap
    rw [OrthonormalBasis.coe_toBasis] at h6
    refine (congrArg (Ω' (h.carry A)) (funext fun i => ?_)).trans ((hΩ (fun i => (Problem.direction
      (e (R (EuclideanSpace.basisFun (Fin k) ℝ i)))).2) fun i => ?_).trans (h6.trans
        (congrArg (_ * Ω A ·) (funext fun i => ?_))))
    · exact (congrArg (fun y => (Problem.direction y).2) (hR i).symm).trans
        (congrArg Prod.snd (direction_directions _))
    · exact isConnection_toForm (MetricBundle.isJet_smoothJet _).isSmooth
    · exact congrArg (fun y => (Problem.direction y).2) (he i)
  have h6 : LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∨
      LinearMap.det R.toLinearEquiv.toLinearMap = -1 :=
    (abs_eq zero_le_one).1 ((LinearMap.normDet_eq_abs_det _).symm.trans
      R.toLinearIsometry.normDet_eq_one)
  refine (congrArg₂ (fun (m : ℤ) x => (m : ℝ) * x) (h4.trans (h2.trans
    (congrArg (_ * ·) h3.symm))) h5).trans ?_
  show _ = s * ((o.sgn ((), A) (P.problem.framedLinearization ((), A) k) : ℝ) *
    Ω A fun i => (Problem.direction (P.problem.frameAt ((), A) k i)).2)
  rcases h6 with h6 | h6 <;> rw [h6] <;> simp [mul_assoc]

variable {R : Set (Unit × (M → FormSpace))} {R' : Set (Unit × (N → FormSpace))}
  [P.problem.IsInvariant R] [P'.problem.IsInvariant R'] {𝒟 : Set (M → FormSpace)}

/-- **The integrals of forms which correspond** over regular solutions differ by the sign of the
isomorphism, if this is the same at all solutions. -/
theorem IsImage.integral_eq_mul
    [LindelofSpace (OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace R))]
    (hR : ∀ z, (z.1, h.carry z.2) ∈ R' ↔ z ∈ R) (hS : ∀ z ∈ R, z.2 ∈ S) (hS' : ∀ z ∈ R', z.2 ∈ S')
    (ho : o.IsInvariant) (ht : ∀ z : P.problem.SolutionSpace R, o.IsTurned o'
      (⟨((), z.field), hS _ z.mem⟩ : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S})
      (⟨((), h.carry z.field), hS' _ ((hR _).2 z.mem)⟩ :
        T'.FieldSpace {z : Unit × (N → FormSpace) | z.2 ∈ S'})
          (hP.transfer hc hc').jets ((hP.transfer hc hc').values ()) s)
    (hC : F.imaginaryForms.IsEmbedded C)
    (hr : ∀ z : P.problem.SolutionSpace R, P.IsRegularPoint k z.field)
    (hγ : ∀ z : P.problem.SolutionSpace R, ∃ (V : Set (EuclideanSpace ℝ (Fin k)))
      (γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace R),
        IsOrbitChart F.boundedGaugeGroup edist (Problem.coordinates k) V γ ∧ ∃ s ∈ V, γ s = z)
    (hΩ : F.IsBasic 𝒟 Ω) (h𝒟 : ∀ z : P.problem.SolutionSpace R, z.field ∈ 𝒟)
    (hΩ' : ∀ A ∈ 𝒟, ∀ a : Fin k → M → FormSpace,
      (∀ i, F.IsConnection (a i)) → (Ω' (h.carry A) fun i x =>
        formMap (T'.derivMatrix T j x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a i (j x))) = Ω A a) :
    P'.problem.integral R' o'.sgn (Ω'.onPairs Unit) =
      s * P.problem.integral R o.sgn (Ω.onPairs Unit) := by
  refine hP.integral_eq hc hc' hR (fun _ => ⟨∅, isCompact_empty, fun _ _ => rfl⟩) hγ
    fun z w hzw => ?_
  obtain ⟨g, rfl⟩ := OrbitSpace.mk_eq_iff.1 hzw
  have h1 := (g • z).isSolution
  exact (hP.value_eq hc hc' h1 (hS _ (g • z).mem) (hS' _ ((hR _).2 (g • z).mem)) (ht _) (hr _) hC
    fun a ha => hΩ' _ (h𝒟 (g • z)) a ha).trans (congrArg (_ * ·)
      (Perturbation.value_gaugeTransform (hr z) z.isSolution.isField hC g ho (hS _ z.mem)
        (hS _ (g • z).mem) hΩ (h𝒟 z)))

end QuaternionBundle.IsEquivalence

end FurtherProofs.InstantonKnot
