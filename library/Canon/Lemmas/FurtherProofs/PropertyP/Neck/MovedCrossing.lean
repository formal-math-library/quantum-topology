/-
The spectral flow of the loops of the neck of genus two in another frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.MovedRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SmallSliceTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.LoopCrossing

/-!
# The flow when the loops change their signs, in another frame

The terms of the two families of loops on the neck of genus two are gradients of functions.  In
another frame the gradients of the same functions have the same spectral flow when the families
change their signs.

## Main definitions

* `FurtherProofs.PropertyP.IsFramedNeck.movedOperator`: the second derivative for one family in
  another frame.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.boundedFlow_movedOperator`: the flow.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame matForm starCovCurl l2Inner)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

namespace SliceTerm

variable {G : Type*} [Group G] [Fintype G] [MulAction G N] {q : G → ℍ[ℝ]}
  {S : SliceTerm e.isFrame q} {ht : IsTwist e.toFun q} {ht' : IsTwist f.toFun q}

/-- The kernel of the operator on the slices with the term in another frame consists of smooth
forms. -/
theorem exists_smoothJet_eq_of_moved (hS : S.IsHolonomyGradient) (h0 : S.toFun 0 = 0)
    {L : TwistedJets (twistForm q) imaginaryForms f.isFrame}
    (hL : perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht' f.isFrame) ((S.moved ht ht').operator (isConnection_zero _)) L = 0) :
    ∃ w : ↥(smoothTwisted (twistForm q) imaginaryForms f.isFrame),
      smoothJet (twistForm q) imaginaryForms f.isFrame w = L ∧
      ∀ i y, covExtDeriv e.isFrame 0 (matForm (f.transition e) fun i => components w.1 i.succ)
        (i + 1) (i + 2) y + S.deriv 0 (matForm (f.transition e) fun i => components w.1 i.succ) i y
          = 0 := by
  obtain ⟨P, π, hP⟩ := (hS.moved ht ht').exists_gradient_eq
  have hc : IsConnection (𝓡 3) q (0 : Form N) := isConnection_zero _
  obtain ⟨w, hw, -, heq⟩ := SliceTerm.exists_smoothJet_eq (P := P) (π := π) ht' hc
    (fun b hb => SliceTerm.gradientDeriv_eq hP hc hb) (L := L) (by
      rw [connectionTerm_zero, zero_add]
      exact hL)
  have hw' := isSmoothJet_smoothJet w
  have h1 : (S.moved ht ht').toFun 0 = 0 := by
    rw [moved_toFun, matForm_zero_right, h0, matForm_zero_right]
  have h2 := fun i y => (heq i y).trans (SliceTerm.covDeriv_eq_zero ht' hc
    (fun x i => curvature_zero f.isFrame _ _ x) (fun i x => congrFun (congrFun h1 i) x)
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contDiff.comp_contMDiff hw'.contMDiff)
    (fun x => hw'.isCarried.mem x 0)
    (fun g x => congrArg (fun a : FormSpace => a 0) (hw'.isCarried.smul g x))
    (isConnection_succ w.2) heq i y)
  refine ⟨w, hw, fun i y => ?_⟩
  set a : Form N := fun i => components w.1 i.succ
  have h3 : starCovCurl e 0 (matForm (f.transition e) a) + S.deriv 0 (matForm (f.transition e) a) =
      0 := by
    have h4 := starCovCurl_matForm_transition e f 0 (b := matForm (f.transition e) a)
      fun l => ((isConnection_succ w.2).matForm (contMDiff_transition f e)
        (ht'.transition_smul ht) l).1
    rw [matForm_transition_symm, matForm_zero_right] at h4
    have h5 := S.moved_deriv ht ht' 0 a
    rw [matForm_zero_right] at h5
    have h6 : matForm (cofactorField e f) (starCovCurl e 0 (matForm (f.transition e) a) +
        S.deriv 0 (matForm (f.transition e) a)) = 0 := by
      rw [matForm_add, ← h4, ← h5]
      exact funext fun i => funext fun y => h2 i y
    rw [← matForm_cofactorField_symm e f (_ + _), h6, matForm_zero_right]
  exact congrFun (congrFun h3 i) y

/-- One-forms as smooth forms on the product with an interval. -/
theorem exists_components_eq (ht : IsTwist e.toFun q) {b : Form N} (hb : IsConnection (𝓡 3) q b) :
    ∃ u : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame),
      (fun i : Fin 3 => components u.1 i.succ) = b :=
  ⟨⟨toForm (Fin.cons 0 b), mem_smoothTwisted ht (isTwistedSymbol_sliceSymbol ht).source
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_pi_space.2 fun i => Fin.cases contMDiff_const (fun i => (hb i).1) i))
    ⟨fun y i => Fin.cases rfl (fun i => (hb i).2.1 y) i, fun g y => by
      ext i : 1
      exact Fin.cases (by simp [toForm]) (fun i => (hb i).2.2 g y) i⟩⟩, rfl⟩

/-- The quadratic form of the derivative at a smooth form. -/
theorem inner_operator_eq_l2Inner {A : Form N} (ht : IsTwist e.toFun q)
    (hA : IsConnection (𝓡 3) q A) (w : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame)) :
    ⟪S.operator hA (smoothForm e.isFrame q w), smoothForm e.isFrame q w⟫ =
      l2Inner e (S.deriv A fun i => components w.1 i.succ) fun i => components w.1 i.succ :=
  inner_operator_smoothForm ht hA w w

/-- If the derivative at the trivial connection is not positive, then neither is that in another
frame. -/
theorem inner_operator_moved_nonpos
    (h : ∀ v, ⟪S.operator (isConnection_zero _) v, v⟫ ≤ 0)
    (v : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun))) :
    ⟪(S.moved ht ht').operator (isConnection_zero _) v, v⟫ ≤ 0 := by
  set K := (S.moved ht ht').operator (isConnection_zero _)
  refine (denseRange_smoothForm (he := f.isFrame) ht').induction_on v
    (isClosed_le (K.continuous.inner continuous_id) continuous_const) fun w => ?_
  have hb := (isConnection_succ w.2).matForm (contMDiff_transition f e) (ht'.transition_smul ht)
  set b : Form N := matForm (f.transition e) fun i => components w.1 i.succ
  obtain ⟨u, hu⟩ := exists_components_eq ht hb
  have h1 := h (smoothForm e.isFrame q u)
  rw [inner_operator_eq_l2Inner ht, hu] at h1
  rw [inner_operator_eq_l2Inner ht', moved_deriv, matForm_zero_right, l2Inner_matForm_cofactorField]
  exact h1

end SliceTerm

variable [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {κ : Fin 2 → ℝ → ℝ → ℝ}

namespace IsFramedNeck

variable (hN : IsFramedNeck (𝓡 3) e.toFun pairTwist d d' up low) (hκ : IsLoopProfile κ)
  (ht : IsTwist f.toFun pairTwist)

/-- The second derivative of the function of one family of loops, at the trivial connection, in
another frame. -/
def movedOperator (k : Fin 2) :
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) :=
  (((hN.layer e.isFrame hκ k).sliceTerm hN.isTwist).moved hN.isTwist ht).operator
    (isConnection_zero _)

/-- The second derivative of the term with multiples of the weights. -/
theorem operator_moved_const_mul (c : Fin 2 → ℝ) :
    ((hN.term e.isFrame (hκ.const_mul c)).moved hN.isTwist ht).operator (isConnection_zero _) =
      ∑ k, c k • hN.movedOperator hκ ht k := by
  rw [Fin.sum_univ_two]
  refine SliceTerm.operator_eq_add ht _ fun a _ i x => ?_
  have h : (hN.term e.isFrame (hκ.const_mul c)).deriv 0 (matForm (f.transition e) a) =
      ∑ k, c k • (hN.layer e.isFrame hκ k).termDeriv 0 (matForm (f.transition e) a) :=
    funext₂ fun i x => (hN.term_deriv_const_mul (hκ := hκ) c i x).trans (by simp)
  simp only [SliceTerm.moved_deriv, matForm_zero_right]
  rw [h, Fin.sum_univ_two, matForm_add, matForm_smul, matForm_smul]
  rfl

variable {hκ ht}

/-- The second derivative vanishes in the direction of a form without periods. -/
theorem movedOperator_smoothJet {k : Fin 2}
    {w : ↥(smoothTwisted (twistForm pairTwist) imaginaryForms f.isFrame)}
    (h : (hN.layer e.isFrame hκ k).termDeriv 0
      (matForm (f.transition e) fun i => components w.1 i.succ) = 0) :
    hN.movedOperator hκ ht k (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame
      (smoothJet (twistForm pairTwist) imaginaryForms f.isFrame w)) = 0 := by
  refine Subtype.ext (Lp.ext ((SliceTerm.coeFn_operator_twistedValue ht _
    (isSmoothJet_smoothJet w)).trans ?_))
  filter_upwards [Lp.coeFn_zero FormSpace 2 (frameVolume f.toFun)] with x hx
  refine Eq.trans ?_ hx.symm
  rw [SliceTerm.formDeriv, SliceTerm.moved_deriv, matForm_zero_right]
  rw [show ((hN.layer e.isFrame hκ k).sliceTerm hN.isTwist).deriv 0
    (matForm (f.transition e) fun i => components w.1 i.succ) = 0 from h, matForm_zero_right]
  ext i : 1
  exact Fin.cases rfl (fun _ => rfl) i

/-- With the loops of one family the forms in the kernel have no periods on these loops. -/
theorem termDeriv_eq_zero_of_ne_zero (hκ' : IsSmallProfile κ) {k : Fin 2} {c : ℝ} (hc : c ≠ 0)
    {b : Form N} (hb : IsConnection (𝓡 3) pairTwist b)
    (h₁ : ∀ i y, covExtDeriv e.isFrame 0 b (i + 1) (i + 2) y +
      (hN.term e.isFrame (hκ.const_mul fun i => if i = k then c else 0)).deriv 0 b i y = 0) :
    (hN.layer e.isFrame hκ k).termDeriv 0 b = 0 := by
  obtain ⟨ε, δ, n, m, hn, hm, hnm, hε, hδ⟩ := hN.exists_isUnitPair
  have h0 : IsConnection (𝓡 3) pairTwist (0 : Form N) := isConnection_zero _
  have hf := hN.isTwist.isNeckFrame_zero e.isFrame d d' up low
  have hk : k + 1 ≠ k := by fin_cases k <;> decide
  refine hN.termDeriv_eq_zero hκ h0 hf hb (if_neg hk) h₁ hn hm hnm hε hδ
    fun x hx => (hN.isPeriodForm h0 hf hn hb h₁).period_eq_zero_of_integral_ne_zero
      ((hκ.const_mul _).const_mul _) (fun t r => by simp [hk]) (Or.inl hε) ?_ hx
  simp only [loopWeight, if_true, intervalIntegral.integral_const_mul]
  exact mul_ne_zero (mul_ne_zero (by fin_cases k <;> simp) (loopSign_ne_zero _ _))
    (mul_ne_zero hc (abs_pos.1 (hκ' k).1))

/-- Some combination of two closed forms has no periods on the loops of one family. -/
theorem exists_termDeriv_eq_zero (k : Fin 2) {b b' : Form N}
    (hb : IsConnection (𝓡 3) pairTwist b) (hb' : IsConnection (𝓡 3) pairTwist b')
    (h : ∀ r r' : ℝ, ∀ i y, covExtDeriv e.isFrame 0 (r • b + r' • b') (i + 1) (i + 2) y +
      (hN.term e.isFrame (hκ.const_mul 0)).deriv 0 (r • b + r' • b') i y = 0) :
    ∃ r r' : ℝ, (r ≠ 0 ∨ r' ≠ 0) ∧
      (hN.layer e.isFrame hκ k).termDeriv 0 (r • b + r' • b') = 0 := by
  obtain ⟨ε, δ, n, m, hn, hm, hnm, hε, hδ⟩ := hN.exists_isUnitPair
  have h0 : IsConnection (𝓡 3) pairTwist (0 : Form N) := isConnection_zero _
  have hf := hN.isTwist.isNeckFrame_zero e.isFrame d d' up low
  have hx₀ : ((0, ⟨1 / 2, 1 / 2⟩) : ℝ × ℂ) ∈ loopPart k := fun m => by
    fin_cases k <;>
      exact lt_abs_sub_intCast_of_lt (by norm_num [loopPosition]) (by norm_num [loopPosition]) m
  have hx₀' : ((0, ⟨1 / 2, 1 / 2⟩) : ℝ × ℂ) ∈ loopStrip k := by
    fin_cases k <;> norm_num [loopStrip, loopPosition]
  have hy₀ : up (0, ⟨1 / 2, 1 / 2⟩) ∈ (hN.layer e.isFrame hκ k).region := ⟨1, _, hx₀, one_smul _ _⟩
  obtain ⟨r, r', hr, h2⟩ := (hN.layer e.isFrame hκ k).exists_re_holonomyDeriv_mul_eq_zero
    h0 hb hb' hy₀ (n _)
  have ha : IsConnection (𝓡 3) pairTwist (r • b + r' • b') := (hb.smul r).add (hb'.smul r')
  refine ⟨r, r', hr, hN.termDeriv_eq_zero hκ h0 hf ha rfl (h r r') hn hm hnm hε hδ fun x hx => ?_⟩
  rw [(hN.isPeriodForm h0 hf hn ha (h r r')).period_eq_period ((hκ.const_mul _).const_mul _)
    (fun t r => by simp) hx hx₀', hN.period_factorAlong (hκ := hκ) hx₀]
  rw [LoopLayer.re_holonomyDeriv_mul h0 ha hy₀ hn.isParallelFunction
    (hN.holonomy_eq_loopSign h0 hf hx₀), neg_eq_zero, mul_eq_zero] at h2
  rw [h2.resolve_left (loopSign_ne_zero _ k), zero_smul]

/-- The trivial connection is critical, and the term vanishes there. -/
theorem term_toFun_zero (c : Fin 2 → ℝ) : (hN.term e.isFrame (hκ.const_mul c)).toFun 0 = 0 :=
  funext₂ fun i x => by
    have h := (hN.isCritical (he := e.isFrame) (hκ := hκ.const_mul c) (isConnection_zero _)
      (hN.isTwist.isNeckFrame_zero e.isFrame d d' up low)).2 i x
    rwa [curvature_zero, zero_add] at h

/-- With the loops of one family the kernel consists of forms without periods on these loops. -/
theorem movedOperator_eq_zero (hκ' : IsSmallProfile κ) {k : Fin 2} {c : ℝ} (hc : c ≠ 0)
    {L : TwistedJets (twistForm pairTwist) imaginaryForms f.isFrame}
    (hL : perturbed (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (c • hN.movedOperator hκ ht k) L = 0) :
    hN.movedOperator hκ ht k (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame L) =
      0 := by
  have h1 : c • hN.movedOperator hκ ht k =
      ((hN.term e.isFrame (hκ.const_mul fun i => if i = k then c else 0)).moved hN.isTwist
        ht).operator (isConnection_zero _) := by
    rw [hN.operator_moved_const_mul hκ]
    simp
  rw [h1] at hL
  obtain ⟨w, rfl, h⟩ := SliceTerm.exists_smoothJet_eq_of_moved (hN.isHolonomyGradient _)
    (hN.term_toFun_zero (hκ := hκ) _) hL
  exact hN.movedOperator_smoothJet (hN.termDeriv_eq_zero_of_ne_zero hκ' hc
    ((isConnection_succ w.2).matForm (contMDiff_transition f e) (ht.transition_smul hN.isTwist)) h)

/-- On the kernel of the operator on the slices the second derivative for one family of loops has
rank at most one. -/
theorem exists_movedOperator_eq_zero (k : Fin 2)
    {L L' : TwistedJets (twistForm pairTwist) imaginaryForms f.isFrame}
    (hL : sliceOperator ht f.isFrame L = 0) (hL' : sliceOperator ht f.isFrame L' = 0) :
    ∃ r r' : ℝ, (r ≠ 0 ∨ r' ≠ 0) ∧ hN.movedOperator hκ ht k
      (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame (r • L + r' • L')) = 0 := by
  have h0 : ((hN.term e.isFrame (hκ.const_mul 0)).moved hN.isTwist ht).operator
      (isConnection_zero _) = 0 := by
    rw [hN.operator_moved_const_mul hκ]
    simp
  have key : ∀ {L}, sliceOperator ht f.isFrame L = 0 → _ := fun {L} h =>
    SliceTerm.exists_smoothJet_eq_of_moved (L := L) (hN.isHolonomyGradient _)
      (hN.term_toFun_zero (hκ := hκ) 0) (ht := hN.isTwist) (ht' := ht)
      ((congrArg (fun K => perturbed _ _ K L) h0).trans
        ((DFunLike.congr_fun (perturbed_zero _ _) _).trans h))
  obtain ⟨w, rfl, -⟩ := key hL
  obtain ⟨w', rfl, -⟩ := key hL'
  let J := smoothJet (twistForm pairTwist) imaginaryForms f.isFrame
  have hJ : ∀ r r' : ℝ, J (r • w + r' • w') = r • J w + r' • J w' := fun r r' =>
    (J.map_add _ _).trans (congrArg₂ (· + ·) (J.map_smul r w) (J.map_smul r' w'))
  have hw : ∀ w : ↥(smoothTwisted (twistForm pairTwist) imaginaryForms f.isFrame),
      IsConnection (𝓡 3) pairTwist (matForm (f.transition e) fun i => components w.1 i.succ) :=
    fun w => (isConnection_succ w.2).matForm (contMDiff_transition f e)
      (ht.transition_smul hN.isTwist)
  have hb : ∀ r r' : ℝ, (matForm (f.transition e) fun i => components (r • w + r' • w').1 i.succ) =
      (r • matForm (f.transition e) fun i => components w.1 i.succ) +
        r' • matForm (f.transition e) fun i => components w'.1 i.succ := fun r r' => by
    rw [← matForm_smul, ← matForm_smul, ← matForm_add]
    rfl
  let K := (sliceOperator ht f.isFrame).ker
  obtain ⟨r, r', hr, h⟩ := hN.exists_termDeriv_eq_zero (hκ := hκ) k (hw w) (hw w')
    fun r r' i y => by
      obtain ⟨v, hv, h⟩ := key ((congrArg _ (hJ r r')).trans
        (K.add_mem (K.smul_mem r hL) (K.smul_mem r' hL')))
      have h2 := isSmoothJet_smoothJet v
      rw [hv] at h2
      rw [← hb, ← h2.eq (isSmoothJet_smoothJet _)]
      exact h i y
  refine ⟨r, r', hr, ?_⟩
  rw [← hJ]
  exact hN.movedOperator_smoothJet (by rw [hb, h])

/-- The second derivative at the trivial connection is not positive. -/
theorem inner_movedOperator_nonpos (h0 : ∀ k t r, 0 ≤ κ k t r) (k : Fin 2)
    (v : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))) :
    ⟪hN.movedOperator hκ ht k v, v⟫ ≤ 0 :=
  SliceTerm.inner_operator_moved_nonpos (hN.inner_loopOperator_nonpos (hκ := hκ) h0 k) v

/-- With multiples of both terms the operator on the slices has no kernel. -/
theorem injective_movedOperator (hκ' : IsSmallProfile κ) {c : Fin 2 → ℝ} (hc : ∀ k, c k ≠ 0)
    (hc' : ∀ k, |c k| ≤ 1) :
    Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (∑ k, c k • hN.movedOperator hκ ht k)) := by
  have : ConnectedSpace N :=
    { toPreconnectedSpace := hN.preconnectedSpace, toNonempty := ⟨up 0⟩ }
  have hS := hN.isHolonomyGradient (f := e) (hκ.const_mul c)
  obtain ⟨P, π, hP⟩ := (hS.moved hN.isTwist ht).exists_gradient_eq
  have h0 : IsConnection (𝓡 3) pairTwist (0 : Form N) := isConnection_zero _
  have hcr := hN.isCritical (he := e.isFrame) (hκ := hκ.const_mul c) h0
    (hN.isTwist.isNeckFrame_zero e.isFrame d d' up low)
  have hr := (hN.isRegular (fun _ _ => mul_comm _ _) (hκ'.const_mul_of_abs_le_one hc hc')
    hcr).moved hS hcr hN.isTwist ht
  rw [matForm_zero_right] at hr
  have h := SliceTerm.injective_of_isRegular (P := P) (π := π) ht h0
    (fun b hb => SliceTerm.gradientDeriv_eq hP h0 hb) hr
  rwa [connectionTerm_zero, zero_add, hN.operator_moved_const_mul hκ] at h

variable (ht) in
include hN in
/-- The kernel of the operator on the slices has at least dimension two. -/
theorem two_le_finrank_ker_sliceOperator_of_isTwist :
    2 ≤ Module.finrank ℝ (sliceOperator ht f.isFrame).ker := by
  have h0 : IsConnection (𝓡 3) pairTwist (0 : Form N) := isConnection_zero _
  obtain ⟨v, hv, hv0, hvd⟩ := hN.exists_closedForm (he := e.isFrame) h0
    (hN.isTwist.isNeckFrame_zero e.isFrame d d' up low)
  have h1 : ∀ m i y, covExtDeriv f.isFrame 0 (matForm (e.transition f) (v m)) (i + 1) (i + 2) y =
      0 := fun m i y => by
    have h2 := starCovCurl_matForm_transition e f 0 fun l => (hv m l).1
    rw [matForm_zero_right, show starCovCurl e 0 (v m) = 0 from funext₂ fun i y => hv0 m _ _ y,
      matForm_zero_right] at h2
    exact congrFun (congrFun h2 i) y
  have h := le_finrank_ker_sliceOperator ht h0 (fun i k y => curvature_zero f.isFrame i k y)
    (fun m => matForm (e.transition f) (v m))
    (fun m => (hv m).matForm (contMDiff_transition e f) (hN.isTwist.transition_smul ht))
    (fun m i k y => eq_zero_of_cyclic
      (F := fun i k => covExtDeriv f.isFrame 0 (matForm (e.transition f) (v m)) i k y)
      (fun i k => by
        simp only [covExtDeriv, extDeriv, structureFunction_neg f.isFrame k i, neg_smul,
          Finset.sum_neg_distrib]
        abel) (fun i => h1 m i y) i k) fun c u hu hu0 hut heq => hvd c u hu hu0 hut fun i y => ?_
  · rwa [perturbed_connectionTerm_zero] at h
  · have h2 : matForm (e.transition f) (∑ m, c m • v m) =
        matForm (e.transition f) (covDeriv e.toFun 0 u) := by
      have h3 := covDeriv_matForm e f 0 u
      rw [matForm_zero_right] at h3
      rw [matForm_sum]
      simp only [matForm_smul]
      exact (funext₂ fun i y => Eq.trans (by simp) (heq i y)).trans h3
    have h3 := congrArg (matForm (f.transition e)) h2
    rw [matForm_transition_symm, matForm_transition_symm] at h3
    simpa using congrFun (congrFun h3 i) y

/-- **The flow when the loops change their signs**, in another frame. -/
theorem boundedFlow_movedOperator (h0 : ∀ k t r, 0 ≤ κ k t r) (hκ' : IsSmallProfile κ)
    (c : Fin 2 → ℤˣ) :
    boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (∑ k, hN.movedOperator hκ ht k)
        (∑ k, ((c k : ℤ) : ℝ) • hN.movedOperator hκ ht k) = Finset.card {k | c k = -1} :=
  boundedFlow_eq_card (compactResolvent_sliceOperator ht f.isFrame)
    (fun _ => SliceTerm.operator_mem_symmOps ht _) (hN.inner_movedOperator_nonpos h0)
    (fun _ => hN.injective_movedOperator hκ') (fun _ _ _ hc h => hN.movedOperator_eq_zero hκ' hc h)
    (fun k _ _ => hN.exists_movedOperator_eq_zero k)
    (hN.two_le_finrank_ker_sliceOperator_of_isTwist ht) c

end IsFramedNeck

end FurtherProofs.PropertyP
