/-
Regular solutions with insertions on isometric framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedLeft
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Insertions
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Operator
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Comparison

/-!
# Regular solutions and isometries

An isometry of framed four-manifolds carries regular solutions of the equation with insertions to
regular solutions, and the signs are the same for corresponding complex structures on forms.

## Main results

* `FurtherProofs.PropertyP.IsIsometry.isRegularInsertion_push_iff`: regular solutions.
* `FurtherProofs.PropertyP.IsIsometry.insertionSign_push`: their signs.
-/

open scoped Manifold ContDiff ENNReal NNReal Matrix Quaternion
open MeasureTheory Set Manifold

open SeibergWitten (coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

section Border

variable {E F E₁ F₁ V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {D : E →L[ℝ] F} {l : E →L[ℝ] V}
  {m : W →L[ℝ] V} {B : W →L[ℝ] W} (hB : 0 < LinearMap.det B.toLinearMap) (T : E ≃L[ℝ] E₁)
  (S : F ≃L[ℝ] F₁)

include hB

omit [FiniteDimensional ℝ V] in
/-- An operator with conditions, carried over by isomorphisms. -/
private theorem isInvertible_border_push_iff :
    (border (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap)
      (l ∘L T.symm.toContinuousLinearMap) (m ∘L B)).IsInvertible ↔ (border D l m).IsInvertible :=
  (ContinuousLinearMap.isInvertible_equiv_comp (e := S.prodCongr (.refl ℝ V))
    (f := border D l m ∘L T.symm.toContinuousLinearMap.prodMap B)).trans
      (ContinuousLinearMap.isInvertible_comp_equiv
        (e := T.symm.prodCongr (B.toContinuousLinearEquivOfDetNeZero hB.ne')))

/-- Its sign. -/
private theorem complexSign_border_push [CompleteSpace E] {J : E →L[ℝ] E} {J' : F →L[ℝ] F}
    {J₁ : E₁ →L[ℝ] E₁} {J₁' : F₁ →L[ℝ] F₁} {K : W →L[ℝ] W} {K' : V →L[ℝ] V}
    (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F) (hK : K ∘L K = -.id ℝ W)
    (hK' : K' ∘L K' = -.id ℝ V) (hT : IsComplexIso J J₁ T.toContinuousLinearMap)
    (hS : IsComplexIso J' J₁' S.toContinuousLinearMap) (hD : IsAlmostComplex J J' D)
    (h : (border D l m).IsInvertible) : complexSign (J₁.prodMap K) (J₁'.prodMap K')
      (border (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap)
        (l ∘L T.symm.toContinuousLinearMap) (m ∘L B)) =
          complexSign (J.prodMap K) (J'.prodMap K') (border D l m) := by
  have h1 : (border D l (m ∘L B)).IsInvertible :=
    (isInvertible_border_push_iff hB (.refl ℝ E) (.refl ℝ F)).2 h
  have h2 : border (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap)
      (l ∘L T.symm.toContinuousLinearMap) (m ∘L B) = S.toContinuousLinearMap.prodMap (.id ℝ _) ∘L
        border D l (m ∘L B) ∘L T.symm.toContinuousLinearMap.prodMap (.id ℝ _) := rfl
  have h3 := hT.inverse
  rw [ContinuousLinearMap.inverse_equiv] at h3
  rw [h2, complexSign_comp (prodMap_comp_self hJ hK) (prodMap_comp_self hJ' hK')
    (hS.prodMap (isComplexIso_id _)) (h3.prodMap (isComplexIso_id _)) h1 (hD.border _ _ _ _),
    complexSign_border_comp_right hJ hJ' hK hK' h hD
      ⟨B.toContinuousLinearEquivOfDetNeZero hB.ne', by simp⟩, sign_pos hB]
  simp

end Border

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [SigmaCompactSpace N] [T2Space N]
  {e e' : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ} {φ : M ≃ₘ^∞⟮I, I⟯ N}
  (h : IsIsometry G he e' f φ) (he' : IsLocalFrameOn I E ∞ e' univ)
  {T : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
    TwistedJets (twistForm q) imaginaryForms hf}
  (hT : ∀ J, ∀ᵐ x ∂frameVolume e,
    ((T J).1.1 (φ x)).1 = formTurn (frameMatrix he e' x) (J.1.1 x).1)
  {S : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
  (hS : ∀ F, ∀ᵐ x ∂frameVolume e,
    (S F).1 (φ x) = formTurn (valueTurn (frameMatrix he e' x)) (F.1 x))

/-- Continuous fields of matrices act on continuous forms. -/
private theorem continuousOn_turned {X : Type*} [TopologicalSpace X]
    {R : X → Matrix (Fin 4) (Fin 4) ℝ} (hR : ∀ i j, Continuous fun x => R x i j) {O : Set X}
    {w : X → FormSpace} (hw : ContinuousOn w O) : ContinuousOn (fun x => formTurn (R x) (w x)) O :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i =>
    continuousOn_finsetSum _ fun j _ => (hR i j).continuousOn.smul
      ((PiLp.continuous_apply 2 _ j).comp_continuousOn hw))

namespace IsIsometry

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N] [SigmaCompactSpace N]
  [T2Space N] in
include h in
private theorem det_pos (x : M) : 0 < (frameMatrix he e' x).det := by
  rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).2]
  exact one_pos

section Values

include h he' hT

omit [T2Space M] [SigmaCompactSpace N] [T2Space N] in
/-- The values of the images of forms in a region. -/
theorem hasValueOn_push {J : TwistedJets (twistForm q) imaginaryForms he} {O : Set M}
    (hO : IsOpen O) {w : M → FormSpace} (hJ : HasValueOn J O w) :
    HasValueOn (T J) (φ.symm ⁻¹' O) (pushValue he e' φ w) := by
  refine ⟨(continuousOn_turned (fun i j => (contMDiff_frameMatrix he he' i j).continuous)
    hJ.1).comp φ.symm.continuous.continuousOn fun _ hy => hy, ?_⟩
  refine (ae_restrict_iff' (hO.preimage φ.symm.continuous).measurableSet).2 (h.ae_comp_iff.1 ?_)
  filter_upwards [hT J, (ae_restrict_iff' hO.measurableSet).1 hJ.2] with x h1 h2 h3
  rw [mem_preimage, φ.symm_apply_apply] at h3
  rw [h1, h2 h3, pushValue_apply]

omit [T2Space M] [SigmaCompactSpace N] [T2Space N] in
/-- Every form with values in a region is an image. -/
theorem exists_hasValueOn_of_push {J : TwistedJets (twistForm q) imaginaryForms he}
    {v : N → FormSpace} : ∃ w, pushValue he e' φ w = v ∧ ∀ O, IsOpen O →
      HasValueOn (T J) (φ.symm ⁻¹' O) v → HasValueOn J O w := by
  have hO := fun x => norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem x)).1
  refine ⟨fun x => formTurn (frameMatrix he e' x)ᵀ (v (φ x)), funext fun y => ?_,
    fun O hO' hJ => ⟨?_, ?_⟩⟩
  · obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
    rw [pushValue_apply, (formTurn_transpose_apply (hO x) _).2]
  · refine continuousOn_turned (fun i j => (contMDiff_frameMatrix he he' j i).continuous)
      (hJ.1.comp φ.continuous.continuousOn fun x hx => ?_)
    rwa [mem_preimage, φ.symm_apply_apply]
  · refine (ae_restrict_iff' hO'.measurableSet).2 ?_
    filter_upwards [hT J, h.ae_comp_iff.2 ((ae_restrict_iff'
      (hO'.preimage φ.symm.continuous).measurableSet).1 hJ.2)] with x h1 h2 h3
    rw [← h2 (by rwa [mem_preimage, φ.symm_apply_apply]), h1,
      (formTurn_transpose_apply (hO x) _).1]

end Values

variable {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q}
  (hP : IsPushedTerm he e' φ P P') (ht : IsTwist e q) (ht' : IsTwist e' q) (htf : IsTwist f q)
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} (hC : C.IsAdmissible P) {A : Fin 4 → M → ℍ[ℝ]}
  (hA : IsConnection I q A) {x : ι → M}
  {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}

include he' hT hS hP ht htf hC hA

omit [Fintype ι] in
/-- **The linearised equations and conditions correspond.** -/
theorem isInsertionLinearization_push_iff : IsInsertionLinearization P'
    (C.push h.toIsFrameDiffeo he he') (pushForm he e' φ A) (fun i => φ (x i))
      (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap)
        (l ∘L T.symm.toContinuousLinearMap) ↔ IsInsertionLinearization P C A x D l := by
  have h0 := h.isLinearization_push_iff he' hP ht htf hT hS hA (D := D)
  have h1 : ∀ J, (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap) (T J) = S (D J) :=
    fun J => congrArg (fun K => S (D K)) (T.symm_apply_apply J)
  have h2 : ∀ J, (l ∘L T.symm.toContinuousLinearMap) (T J) = l J := fun J =>
    congrArg l (T.symm_apply_apply J)
  constructor
  · refine fun h3 => ⟨h0.1 h3.isLinearization, fun {J w} hJ hw => ?_⟩
    rw [← h2, h3.eq_derivForm (J := T J) (w := pushValue he e' φ w) (by rw [h1, hJ, map_zero])
      fun i => h.hasValueOn_push he' hT (hC.isOpen_region i) (hw i), components_pushValue,
      C.derivForm_push]
  · refine fun h3 => ⟨h0.2 h3.isLinearization, fun {J' v} hJ' hv => ?_⟩
    obtain ⟨J, rfl⟩ : ∃ J, T J = J' := ⟨_, T.apply_symm_apply J'⟩
    obtain ⟨w, rfl, hw⟩ := h.exists_hasValueOn_of_push he' hT (J := J) (v := v)
    rw [h1] at hJ'
    rw [h2, h3.eq_derivForm (S.injective (hJ'.trans (map_zero S).symm)) fun i =>
      hw _ (hC.isOpen_region i) (hv i), components_pushValue, C.derivForm_push]

omit hT hS hP ht htf [SigmaCompactSpace M] [T2Space M] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [SigmaCompactSpace N] [T2Space N] [Fintype ι] in
private theorem derivPoints_push : (C.push h.toIsFrameDiffeo he he').derivPoints q
    (pushForm he e' φ A) (fun i => φ (x i)) =
      C.derivPoints q A x ∘L pointTurn fun i => frameMatrix he e' (x i) :=
  C.derivPoints_push h.toIsFrameDiffeo he he' A (fun i =>
    ((hC.isTransportWeight i).contMDiff_transportSum (q := q) hA).mdifferentiable (by simp) _)
    fun i => (hC.contMDiff_place i).mdifferentiable (by simp) _

/-- **Regular solutions correspond.** -/
theorem isRegularInsertion_push_iff : IsRegularInsertion hf P' (C.push h.toIsFrameDiffeo he he')
    (pushForm he e' φ A) (fun i => φ (x i)) ↔ IsRegularInsertion he P C A x := by
  have hB := det_pointTurn_pos fun i => h.det_pos (x i)
  constructor
  · rintro ⟨⟨D', l'⟩, h2, h3⟩
    obtain ⟨D, rfl⟩ : ∃ D, S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap = D' :=
      ⟨S.symm.toContinuousLinearMap ∘L D' ∘L T.toContinuousLinearMap, by ext J : 1; simp⟩
    obtain ⟨l, rfl⟩ : ∃ l, l ∘L T.symm.toContinuousLinearMap = l' :=
      ⟨l' ∘L T.toContinuousLinearMap, by ext J : 1; simp⟩
    rw [h.derivPoints_push he' hC hA] at h3
    exact ⟨(D, l), (h.isInsertionLinearization_push_iff he' hT hS hP ht htf hC hA).1 h2,
      (isInvertible_border_push_iff hB T S).1 h3⟩
  · rintro ⟨⟨D, l⟩, h2, h3⟩
    refine ⟨(_, _), (h.isInsertionLinearization_push_iff he' hT hS hP ht htf hC hA).2 h2, ?_⟩
    rw [h.derivPoints_push he' hC hA]
    exact (isInvertible_border_push_iff hB T S).2 h3

section Complex

variable {s : M → ℍ[ℝ]} {s' : N → ℍ[ℝ]} (hs : IsComplexField he G s) (hs' : IsComplexField hf G s')
  (hss : ∀ x, s' (φ x) = quaternionTurn (frameMatrix he e' x) (s x))

omit he' hS hP hC hA in
include h hss in
/-- The complex structures on forms of class `L²_1` correspond. -/
theorem isComplexIso_pushJets : IsComplexIso (leftJets ht hs) (leftJets htf hs')
    T.toContinuousLinearMap := by
  refine ⟨⟨T, rfl⟩, ContinuousLinearMap.ext fun J => Subtype.ext (injective_jetValue hf
    (Lp.ext ?_))⟩
  refine (coeFn_jetValue hf _).trans (Filter.EventuallyEq.trans ?_ (coeFn_jetValue hf _).symm)
  refine h.ae_comp_iff.1 ?_
  filter_upwards [hT (leftJets ht hs J), hT J,
    coeFn_twistedJetMul he ht hs.isBoundedField (hs.isTwistedField q) J, h.ae_comp_iff.2
      (coeFn_twistedJetMul hf htf hs'.isBoundedField (hs'.isTwistedField q) (T J))]
    with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ (congrArg Prod.fst h4).symm)
  have h5 : (leftJets ht hs J).1.1 x = _ := h3
  rw [h5, h2, hss]
  exact formTurn_formLeft (h.mem x) _ _

omit he' hT hP ht htf hC hA [T2Space M] [BoundarylessManifold I N] [SigmaCompactSpace N]
  [T2Space N] in
include h hS hss in
/-- The complex structures on forms of class `L²` correspond. -/
theorem isComplexIso_pushLp : IsComplexIso (leftLp q hs) (leftLp q hs')
    S.toContinuousLinearMap := by
  refine ⟨⟨S, rfl⟩, ContinuousLinearMap.ext fun F => Subtype.ext (Lp.ext (h.ae_comp_iff.1 ?_))⟩
  filter_upwards [hS (leftLp q hs F), hS F,
    coeFn_twistedField hs.isBoundedField.memLp_top (hs.isTwistedField q) F, h.ae_comp_iff.2
      (coeFn_twistedField hs'.isBoundedField.memLp_top (hs'.isTwistedField q) (S F))]
    with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h4.symm)
  have h5 : (leftLp q hs F).1 x = _ := h3
  rw [h5, h2, hss]
  exact valueTurn_formLeft (h.mem x) _ _

variable [I.Boundaryless] [Fintype G] [FiniteDimensional ℂ Φ]
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) {K₀ : ℝ≥0} (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hPc : P.HasCompactDomain)

include hm hK₀ hd hPc hss in
/-- **The signs correspond.** -/
theorem insertionSign_push : insertionSign P' (C.push h.toIsFrameDiffeo he he')
    (pushForm he e' φ A) (fun i => φ (x i)) htf hs' = insertionSign P C A x ht hs := by
  have h0 := h.isRegularInsertion_push_iff he' hT hS hP ht htf hC hA (x := x)
  by_cases hreg : IsRegularInsertion he P C A x
  swap
  · rw [insertionSign, dif_neg (mt h0.1 hreg), insertionSign, dif_neg hreg]
  have h1 := (h0.2 hreg).choose_spec
  rw [insertionSign, dif_pos (h0.2 hreg)]
  generalize (h0.2 hreg).choose = p at h1 ⊢
  obtain ⟨D', l'⟩ := p
  dsimp only at h1 ⊢
  obtain ⟨D, rfl⟩ : ∃ D, S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap = D' :=
    ⟨S.symm.toContinuousLinearMap ∘L D' ∘L T.toContinuousLinearMap, by ext J : 1; simp⟩
  obtain ⟨l, rfl⟩ : ∃ l, l ∘L T.symm.toContinuousLinearMap = l' :=
    ⟨l' ∘L T.toContinuousLinearMap, by ext J : 1; simp⟩
  have h2 := (h.isInsertionLinearization_push_iff he' hT hS hP ht htf hC hA).1 h1.1
  have hD := (h2.isLinearization.hasDeformationPart hPc ht hA hm hK₀ hd).isAlmostComplex ht
    (fun i => (hA i).1.continuous) hs
  have hB := det_pointTurn_pos fun i => h.det_pos (x i)
  have h3 := h1.2
  rw [h.derivPoints_push he' hC hA] at h3 ⊢
  have h4 := (isInvertible_border_push_iff hB T S).1 h3
  rw [complexSign_border_push hB T S (leftJets_comp_self ht hs) (leftLp_comp_self q hs)
    (pointLeft_comp_self ι) (valueLeft_comp_self ι Φ) (h.isComplexIso_pushJets hT ht htf hs hs' hss)
    (h.isComplexIso_pushLp hS hs hs' hss) hD h4, insertionSign_eq ht hA hm hK₀ hd hC hs h2 h4 hD]

end Complex

end IsIsometry

end FurtherProofs.PropertyP
