/-
Values of forms at the solutions of a family under equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.CoherentSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ClosedStokes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# Values of forms for families of metrics

The equations of a family of metrics correspond to those of another family under an equivalence of
bundles, which need not be an isometry for the frames of the bundles.  Then the values of forms
which correspond agree, up to the sign by which the equivalence turns the orientations, and so do
the integrals over the solutions on closed four-manifolds.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.value_eq_mul`: **the
  values**.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.integral_eq_mul_of_family`:
  **the integrals**.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.exists_signs_carry`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.exists_signs`: invariant
  orientations correspond.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace NNReal
open Set Function Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Operators which are carried over and back. -/
private theorem carried_symm_carried {X Y X' Y' U W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] (a : X ≃L[ℝ] X') (b : Y ≃L[ℝ] Y')
    (S : X × U →L[ℝ] Y × W) : carried a.symm b.symm (carried a b S) = S := by
  ext x <;> simp [carried]

/-- **Signs of operators with parameters and conditions** which correspond. -/
theorem Orientation.IsTurned.signOf_eq {X Y X' Y' Λ Φ Z Z' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [FiniteDimensional ℝ Φ] [TopologicalSpace Z] [TopologicalSpace Z'] {D : Z → X →L[ℝ] Y}
    {D' : Z' → X' →L[ℝ] Y'} {o : Orientation D} {o' : Orientation D'} {z : Z} {z' : Z'}
    {a : X ≃L[ℝ] X'} {b : Y ≃L[ℝ] Y'} {s : ℤ} (ho : o.IsTurned o' z z' a b s)
    {L : Λ × X →L[ℝ] Y × Φ} {L' : Λ × X' →L[ℝ] Y' × Φ}
    (hL : .fst ℝ _ _ ∘L L ∘L .inr ℝ Λ X = D z) (hi : L.IsInvertible)
    (h : ∀ l x, L' (l, a x) = (b (L (l, x)).1, (L (l, x)).2)) :
    o'.signOf z' L' = s * o.signOf z L := by
  have h1 : bordered L' = carried a b (bordered L) := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h2 := h ((finBasis ℝ Λ).equivFunL.symm x.2) (a.symm x.1)
    rw [a.apply_symm_apply] at h2
    exact congrArg (fun w : Y' × Φ => (w.1, (finBasis ℝ Φ).equivFunL w.2)) h2
  exact (congrArg (o'.sign z') h1).trans
    (ho.sign_carried ((corner_bordered L).trans hL) (isInvertible_bordered hi))

/-- Operators which correspond have the same kernels, and are onto if one is. -/
private theorem surjective_and_finrank_ker {X Y X' Y' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {L : X →L[ℝ] Y}
    {L' : X' →L[ℝ] Y'} {a : X ≃L[ℝ] X'} {b : Y ≃L[ℝ] Y'} (h : ∀ x, L' (a x) = b (L x))
    (hs : Surjective L) (hf : FiniteDimensional ℝ L.ker) :
    Surjective L' ∧ FiniteDimensional ℝ L'.ker ∧ finrank ℝ L'.ker = finrank ℝ L.ker := by
  have h1 : L.ker.map a.toLinearEquiv.toLinearMap = L'.ker := by
    ext x
    obtain ⟨x, rfl⟩ := a.surjective x
    refine Iff.trans ⟨fun ⟨y, hy, h⟩ => a.injective h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      (b.map_eq_zero_iff.symm.trans (h x ▸ Iff.rfl))
  let e := a.toLinearEquiv.ofSubmodules _ _ h1
  exact ⟨fun y => (hs (b.symm y)).elim fun x hx => ⟨a x, by rw [h, hx, b.apply_symm_apply]⟩,
    e.finiteDimensional, e.finrank_eq.symm⟩

/-- Operators with parameters and conditions which correspond are isomorphisms if one is. -/
private theorem isInvertible_of_apply_eq {X Y X' Y' Λ Φ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {L : Λ × X →L[ℝ] Y × Φ}
    {L' : Λ × X' →L[ℝ] Y' × Φ} {a : X ≃L[ℝ] X'} {b : Y ≃L[ℝ] Y'}
    (h : ∀ l x, L' (l, a x) = (b (L (l, x)).1, (L (l, x)).2)) (h' : L'.IsInvertible) :
    L.IsInvertible := by
  let a' := (ContinuousLinearEquiv.refl ℝ Λ).prodCongr a
  let b' := b.prodCongr (ContinuousLinearEquiv.refl ℝ Φ)
  have h1 : L = b'.symm.toContinuousLinearMap ∘L L' ∘L a'.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x => (b'.symm_apply_eq.2 (h x.1 x.2)).symm
  rw [h1]
  exact ContinuousLinearMap.IsInvertible.comp ⟨_, rfl⟩ (h'.comp ⟨_, rfl⟩)

section Sign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {z : Λ × (M → FormSpace)} {k : ℕ}
  {C : ℝ≥0}

/-- The linearised equation at a regular solution has a sign. -/
private theorem sgn_framedLinearization_eq_one_or (h : P.IsRegularPair k z)
    (hC : F.imaginaryForms.IsEmbedded C) (hz : (P.problem fun _ _ => ()).IsSolution z)
    {S : Set (M → FormSpace)} (o : P.Signs S) (hS : z.2 ∈ S) :
    o.sgn z ((P.problem fun _ _ => ()).framedLinearization z k) = 1 ∨
      o.sgn z ((P.problem fun _ _ => ()).framedLinearization z k) = -1 := by
  have h1 : .fst ℝ _ _ ∘L (P.problem fun _ _ => ()).framedLinearization z k ∘L
      .inr ℝ Λ F.imaginaryForms.jets = (P.problem fun _ _ => ()).fieldOperator z := by
    rw [(Family.isLinearization_of_isSolution hC hz).fieldOperator_eq hz.isField]
    rfl
  have h2 : o.sgn z ((P.problem fun _ _ => ()).framedLinearization z k) = o.signOf
    (⟨z, hS⟩ : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S}) _ := dif_pos hS
  rw [h2]
  exact o.sign_eq_one_or ((corner_bordered _).trans h1)
    (isInvertible_bordered (h.isInvertible_framedLinearization hC hz))

end Sign

/-- Comparison of signs. -/
private theorem eq_mul_sign {a b s : ℤ} {d r : ℝ} (ha : a = 1 ∨ a = -1)
    (h : a = a * SignType.sign (d * r)) (h' : a = s * (b * SignType.sign d)) :
    a = s * (b * SignType.sign r) := by
  have h1 : SignType.sign d = SignType.sign r := by
    rw [sign_mul] at h
    rcases ha with rfl | rfl <;> generalize SignType.sign d = u at h ⊢ <;>
      generalize SignType.sign r = v at h ⊢ <;> revert u v <;> decide
  rw [← h1]
  exact h'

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
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {P' : Family F' Λ}
  (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ())) {l : Λ} {A : M → FormSpace}
  {k : ℕ}
include hP

omit [FiniteDimensional ℝ Λ] in
/-- Regular solutions correspond. -/
theorem IsImage.isRegularPair (hA : (P.problem fun _ _ => ()).IsSolution (l, A))
    (hr : P.IsRegularPair k (l, A)) : P'.IsRegularPair k (l, h.carry A) := by
  let e := hP.transfer P.continuous_metric P'.continuous_metric
  let a : (Λ × F.imaginaryForms.jets) ≃L[ℝ] Λ × F'.imaginaryForms.jets :=
    (ContinuousLinearEquiv.refl ℝ Λ).prodCongr e.jets
  let b : (Lp (ImaginaryForm 4) 2 T.volume × Unit) ≃L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume × Unit :=
    (e.values l).prodCongr (ContinuousLinearEquiv.refl ℝ Unit)
  have h1 (x : Λ × F.imaginaryForms.jets) :
      P'.linearEquation (l, h.carry A) (a x) = b (P.linearEquation (l, A) x) :=
    hP.linearization_carry P.continuous_metric P'.continuous_metric hA x.1 x.2
  obtain ⟨h2, h3, h4⟩ := surjective_and_finrank_ker h1 hr.surjective hr.finiteDimensional
  exact ⟨h2, h3, h4.trans hr.finrank_eq⟩

variable (hA : (P.problem fun _ _ => ()).IsSolution (l, A))

/-- Further conditions which correspond. -/
private def IsImage.conditions (q : Λ × F'.imaginaryForms.jets →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Λ × F.imaginaryForms.jets →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  q ∘L (ContinuousLinearMap.id ℝ Λ).prodMap
    (hP.transfer P.continuous_metric P'.continuous_metric).jets.toContinuousLinearMap

omit [FiniteDimensional ℝ Λ] in
include hA in
/-- The linearised equations with further conditions correspond. -/
private theorem IsImage.withConditions_apply
    (q : Λ × F'.imaginaryForms.jets →L[ℝ] EuclideanSpace ℝ (Fin k)) (v : Λ)
    (J : F.imaginaryForms.jets) : withConditions (P'.linearEquation (l, h.carry A)) q
        (v, (hP.transfer P.continuous_metric P'.continuous_metric).jets J) =
      ((hP.transfer P.continuous_metric P'.continuous_metric).values l
        (withConditions (P.linearEquation (l, A)) (hP.conditions q) (v, J)).1,
          (withConditions (P.linearEquation (l, A)) (hP.conditions q) (v, J)).2) :=
  Prod.ext (congrArg Prod.fst (hP.linearization_carry P.continuous_metric P'.continuous_metric hA
    v J) :) rfl

variable {S : Set (M → FormSpace)} {S' : Set (N → FormSpace)} {o : P.Signs S} {o' : P'.Signs S'}
  {s : ℤ} {C C' : ℝ≥0} (hS : A ∈ S) (hS' : h.carry A ∈ S')
  (ho : o.IsTurned o' (⟨(l, A), hS⟩ : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S})
    (⟨(l, h.carry A), hS'⟩ : T'.FieldSpace {z : Λ × (N → FormSpace) | z.2 ∈ S'})
      (hP.transfer P.continuous_metric P'.continuous_metric).jets
        ((hP.transfer P.continuous_metric P'.continuous_metric).values l) s)
  (hC : F.imaginaryForms.IsEmbedded C)
include hA hS hS' ho hC

/-- The signs of the linearised equations with further conditions. -/
private theorem IsImage.sgn_withConditions
    {q : Λ × F'.imaginaryForms.jets →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hq : (withConditions (P'.linearEquation (l, h.carry A)) q).IsInvertible) :
    o'.sgn (Ψ := Unit × EuclideanSpace ℝ (Fin k)) (l, h.carry A)
        (withConditions (P'.linearEquation (l, h.carry A)) q) =
      s * o.sgn (Ψ := Unit × EuclideanSpace ℝ (Fin k)) (l, A) (withConditions
        (P.linearEquation (l, A)) (hP.conditions q)) := by
  have h3 : .fst ℝ _ _ ∘L withConditions (P.linearEquation (l, A)) (hP.conditions q) ∘L
      .inr ℝ Λ F.imaginaryForms.jets = (P.problem fun _ _ => ()).fieldOperator (l, A) := by
    rw [(Family.isLinearization_of_isSolution hC hA).fieldOperator_eq hA.isField]
    rfl
  have h4 := ho.signOf_eq h3 (isInvertible_of_apply_eq (hP.withConditions_apply hA q) hq)
    (hP.withConditions_apply hA q)
  have h5 : o.sgn (Ψ := Unit × EuclideanSpace ℝ (Fin k)) (l, A)
      (withConditions (P.linearEquation (l, A)) (hP.conditions q)) = o.signOf
        (⟨(l, A), hS⟩ : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S}) _ := dif_pos hS
  exact (dif_pos hS').trans (h4.trans (congrArg (s * ·) h5.symm))

variable (hC' : F'.imaginaryForms.IsEmbedded C') (hr : P.IsRegularPair k (l, A))
include hC' hr

/-- **The signs of the linearised equations with coordinates in the tangent spaces**: the chosen
bases of these correspond up to the rotation `R`. -/
private theorem IsImage.sgn_framedLinearization
    {e : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] Λ × F.imaginaryForms.smoothSections}
    {R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)}
    (he : ∀ i, e (EuclideanSpace.basisFun (Fin k) ℝ i) =
      (P.problem fun _ _ => ()).frameAt (l, A) k i)
    (hR : ∀ i, h.directions Λ (e (R (EuclideanSpace.basisFun (Fin k) ℝ i))) =
      (P'.problem fun _ _ => ()).frameAt (l, h.carry A) k i) :
    o'.sgn (l, h.carry A) ((P'.problem fun _ _ => ()).framedLinearization (l, h.carry A) k) =
      s * (o.sgn (l, A) ((P.problem fun _ _ => ()).framedLinearization (l, A) k) *
        SignType.sign (LinearMap.det R.toLinearEquiv.toLinearMap)) := by
  have hA' : (P'.problem fun _ _ => ()).IsSolution (l, h.carry A) :=
    ((hP.transfer P.continuous_metric P'.continuous_metric).isomorphism.isSolution_iff l A).2 hA
  have hr' := hP.isRegularPair hA hr
  let q : Λ × F'.imaginaryForms.jets →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    .snd ℝ Unit _ ∘L .snd ℝ _ _ ∘L
      (P'.problem fun _ _ => ()).framedLinearization (l, h.carry A) k
  have hq : (withConditions (P'.linearEquation (l, h.carry A)) q).IsInvertible :=
    hr'.isInvertible_framedLinearization hC' hA'
  let B : EuclideanSpace ℝ (Fin k) →L[ℝ] Λ × F.imaginaryForms.jets :=
    (Family.jetMap F Λ ∘ₗ e).toContinuousLinearMap
  have h1 := hP.sgn_withConditions hA hS hS' ho hC hq
  have h2 := hr.sgn_withConditions hC hA o hS (q := hP.conditions q)
    (isInvertible_of_apply_eq (hP.withConditions_apply hA q) hq) (B := B) fun i => by
      have h3 := congrArg (Family.jetMap F Λ) (he i)
      rw [EuclideanSpace.basisFun_apply] at h3
      exact h3
  have h4 := hr'.sgn_withConditions hC' hA' o' hS' (q := q) hq
    (B := (ContinuousLinearMap.id ℝ Λ).prodMap (hP.transfer P.continuous_metric
      P'.continuous_metric).jets.toContinuousLinearMap ∘L B ∘L
        R.toContinuousLinearEquiv.toContinuousLinearMap) fun i => by
      have h3 (y : Λ × F.imaginaryForms.smoothSections) :
          (ContinuousLinearMap.id ℝ Λ).prodMap (hP.transfer P.continuous_metric
            P'.continuous_metric).jets.toContinuousLinearMap (Family.jetMap F Λ y) =
              Family.jetMap F' Λ (h.directions Λ y) :=
        Prod.ext rfl (h.smoothJet_sections y.2).symm
      rw [← hR i, ← h3, EuclideanSpace.basisFun_apply]
      rfl
  refine eq_mul_sign (d := (hP.conditions q ∘L B).det)
    (sgn_framedLinearization_eq_one_or hr' hC' hA' o' hS') (h4.trans (congrArg (fun r : ℝ => _ *
      (SignType.sign r : ℤ)) (LinearMap.det_comp (hP.conditions q ∘L B).toLinearMap
        R.toLinearEquiv.toLinearMap))) (h1.trans (congrArg (s * ·) h2))

/-- **The values of forms which correspond** differ by the sign of the isomorphism. -/
theorem IsImage.value_eq_mul {Ω : SectionForm M FormSpace k} {Ω' : SectionForm N FormSpace k}
    (hΩ : ∀ a : Fin k → M → FormSpace, (∀ i, F.IsConnection (a i)) → (Ω' (h.carry A) fun i x =>
      formMap (T'.derivMatrix T j x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a i (j x))) = Ω A a) :
    (P'.problem fun _ _ => ()).value o'.sgn (Ω'.onPairs Λ) (l, h.carry A) =
      s * (P.problem fun _ _ => ()).value o.sgn (Ω.onPairs Λ) (l, A) := by
  obtain ⟨e, R, he, hR⟩ := hP.exists_frameAt_eq P.continuous_metric P'.continuous_metric hA k
    P.isCompact_core fun _ => P.metric_eq_one l
  have h1 := hP.sgn_framedLinearization hA hS hS' ho hC hC' hr he hR
  have h2 : (Ω' (h.carry A) fun i => (Problem.direction
      ((P'.problem fun _ _ => ()).frameAt (l, h.carry A) k i)).2) =
        LinearMap.det R.toLinearEquiv.toLinearMap *
          Ω A fun i => (Problem.direction ((P.problem fun _ _ => ()).frameAt (l, A) k i)).2 := by
    have h6 := alternatingMap_apply_comp_basis (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      ((Ω A).compLinearMap (.snd ℝ Λ _ ∘ₗ Problem.direction ∘ₗ e)) R.toLinearEquiv.toLinearMap
    rw [OrthonormalBasis.coe_toBasis] at h6
    refine (congrArg (Ω' (h.carry A)) (funext fun i => ?_)).trans ((hΩ (fun i => (Problem.direction
      (e (R (EuclideanSpace.basisFun (Fin k) ℝ i)))).2) fun i => ?_).trans (h6.trans
        (congrArg (_ * Ω A ·) (funext fun i => ?_))))
    · exact (congrArg (fun y => (Problem.direction y).2) (hR i).symm).trans
        (congrArg Prod.snd (direction_directions _))
    · exact isConnection_toForm (MetricBundle.isJet_smoothJet _).isSmooth
    · exact congrArg (fun y => (Problem.direction y).2) (he i)
  have h3 : LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∨
      LinearMap.det R.toLinearEquiv.toLinearMap = -1 :=
    (abs_eq zero_le_one).1 ((LinearMap.normDet_eq_abs_det _).symm.trans
      R.toLinearIsometry.normDet_eq_one)
  refine (congrArg₂ (fun (m : ℤ) x => (m : ℝ) * x) h1 h2).trans ?_
  show _ = s * ((o.sgn (l, A) ((P.problem fun _ _ => ()).framedLinearization (l, A) k) : ℝ) *
    Ω A fun i => (Problem.direction ((P.problem fun _ _ => ()).frameAt (l, A) k i)).2)
  rcases h3 with h3 | h3 <;> rw [h3] <;> simp [mul_assoc]

end QuaternionBundle.IsEquivalence

namespace QuaternionBundle.IsEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N] {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  {h : F'.IsEquivalence F j U K}

/-- **The integrals of forms which correspond** over the solutions of families of metrics. -/
theorem IsImage.integral_eq_mul_of_family {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : Family F Λ} {P' : Family F' Λ}
    (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ())) {k : ℕ} {o : P.Signs univ}
    {o' : P'.Signs univ} {s : ℤ} {𝒟 : Set (M → FormSpace)} (ho : o.IsInvariant)
    (ht : ∀ l A, F.theory.IsField A → o.IsTurned o'
      (⟨(l, A), mem_univ A⟩ : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ univ})
      (⟨(l, h.carry A), mem_univ _⟩ : T'.FieldSpace {z : Λ × (N → FormSpace) | z.2 ∈ univ})
        (hP.transfer P.continuous_metric P'.continuous_metric).jets
          ((hP.transfer P.continuous_metric P'.continuous_metric).values l) s)
    (hcov : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, ∃ V γ,
      o.IsPositiveFamily (EuclideanSpace.basisFun (Fin k) ℝ).toBasis V γ ∧ ∃ s ∈ V, γ s = z)
    (hgap : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, ∃ D, F.HasGap z.field D)
    {Ω : SectionForm M FormSpace k} {Ω' : SectionForm N FormSpace k} (hΩ : F.IsBasic 𝒟 Ω)
    (h𝒟 : ∀ z : (P.problem fun _ _ => ()).SolutionSpace univ, z.field ∈ 𝒟)
    (hΩ' : ∀ A ∈ 𝒟, ∀ a : Fin k → M → FormSpace,
      (∀ i, F.IsConnection (a i)) → (Ω' (h.carry A) fun i x =>
        formMap (T'.derivMatrix T j x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a i (j x))) = Ω A a) :
    (P'.problem fun _ _ => ()).integral univ o'.sgn (Ω'.onPairs Λ) =
      s * (P.problem fun _ _ => ()).integral univ o.sgn (Ω.onPairs Λ) := by
  obtain ⟨C, hC⟩ := F.noEnds.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C', hC'⟩ := F'.noEnds.isEndSystem.exists_isSobolevPiece_univ
  have := Family.lindelofSpace_orbitSpace (P := P) (K := univ)
  refine hP.integral_eq P.continuous_metric P'.continuous_metric (S := univ) (S' := univ)
    (fun _ => iff_of_true (mem_univ _) (mem_univ _))
    (fun l => ⟨P.core, P.isCompact_core, fun x => P.metric_eq_one l⟩)
    (fun z => ?_) fun z w hzw => ?_
  · obtain ⟨V, γ, hγ, h1⟩ := hcov z
    exact ⟨V, γ, hγ.isOrbitChart, h1⟩
  · have hr : P.IsRegularPair k (w.parameter, w.field) := by
      obtain ⟨V, γ, hγ, s, hs, rfl⟩ := hcov w
      exact Family.isRegularPair_of_isInvertible (hγ.isInvertible s hs)
    exact (hP.value_eq_mul w.isSolution (mem_univ _) (mem_univ _) (ht _ _ w.isSolution.isField)
      (F.imaginaryForms.isEmbedded hC) (F'.imaginaryForms.isEmbedded hC') hr fun a ha =>
        hΩ' _ (h𝒟 w) a ha).trans (congrArg ((s : ℝ) * ·) (Family.value_eq hcov hgap
          (fun _ => mem_univ _) ho hΩ (h𝒟 w) (h𝒟 z) hzw.symm))

variable {P : Family F Unit} {P' : Family F' Unit}
  (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()))
include hP

/-- **Invariant orientations of the image.** -/
theorem IsImage.exists_signs_carry {o : P.Signs univ} (ho : o.IsInvariant) :
    ∃ o' : P'.Signs univ, o'.IsInvariant ∧ ∀ l A, o.IsTurned o'
      (⟨(l, A), mem_univ A⟩ : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ univ})
      (⟨(l, h.carry A), mem_univ _⟩ : T'.FieldSpace {z : Unit × (N → FormSpace) | z.2 ∈ univ})
        (hP.transfer P.continuous_metric P'.continuous_metric).jets
          ((hP.transfer P.continuous_metric P'.continuous_metric).values l) 1 := by
  have hm := hP.isMatching (W := F.noEnds) (W' := F'.noEnds) (R := 0) (fun k => k.elim)
    (fun _ _ _ => rfl) ()
  have hm' := hP.isMatching_symm (W := F.noEnds) (W' := F'.noEnds) (R := 0) (fun k => k.elim)
    (fun _ _ _ => rfl) ()
  refine ⟨hm'.signsOn (mapsTo_univ _ _) o, hm'.isInvariant_signsOn _ ho, fun l A =>
    ⟨hm.fieldOperator_apply (l, A), fun {p q S} _ _ => ?_⟩⟩
  have h1 : (⟨(l, h.carry.symm (h.carry A)), mem_univ _⟩ :
      T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ univ}) = ⟨(l, A), mem_univ A⟩ :=
    Subtype.ext (Prod.ext rfl (h.carry.symm_apply_apply A))
  exact (congrArg₂ (fun z L => o.sign z L) h1 (carried_symm_carried _ _ S)).trans (one_mul _).symm

/-- **Invariant orientations are carried back.** -/
theorem IsImage.exists_signs {o' : P'.Signs univ} (ho : o'.IsInvariant) :
    ∃ o : P.Signs univ, o.IsInvariant ∧ ∀ l A, o.IsTurned o'
      (⟨(l, A), mem_univ A⟩ : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ univ})
      (⟨(l, h.carry A), mem_univ _⟩ : T'.FieldSpace {z : Unit × (N → FormSpace) | z.2 ∈ univ})
        (hP.transfer P.continuous_metric P'.continuous_metric).jets
          ((hP.transfer P.continuous_metric P'.continuous_metric).values l) 1 := by
  have hm := hP.isMatching (W := F.noEnds) (W' := F'.noEnds) (R := 0) (fun k => k.elim)
    (fun _ _ _ => rfl) ()
  exact ⟨hm.signsOn (mapsTo_univ _ _) o', hm.isInvariant_signsOn _ ho, fun l A =>
    ⟨hm.fieldOperator_apply (l, A), fun {p q S} _ _ => (one_mul _).symm⟩⟩

end QuaternionBundle.IsEquivalence

end FurtherProofs.InstantonKnot
