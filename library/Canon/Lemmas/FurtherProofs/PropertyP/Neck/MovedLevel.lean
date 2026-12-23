/-
The levels of the critical points on the neck of genus two in another frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.MovedCrossing
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignFlow

/-!
# Levels in another frame

The terms of the loops on the neck of genus two are gradients of functions, which have the same
critical points in every frame.  The levels of the critical points in two frames differ by a
constant, which is the same for a term and its opposite.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.exists_level_moved_eq`: the levels in another frame.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame matForm)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e f : OrientedFrame o} {A : Form N}
  {T : N → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- A trivialisation of a flat connection is one in every frame. -/
theorem IsTrivialisation.matForm {G : Type*} [CommGroup G] [MulAction G N] {q : G → ℍ[ℝ]}
    {O : Set N} (hT : IsTrivialisation (𝓡 3) e.toFun q A O T) (f : OrientedFrame o) :
    IsTrivialisation (𝓡 3) f.toFun q (matForm (e.transition f) A) O T where
  contMDiffOn := hT.contMDiffOn
  exists_eq := hT.exists_eq
  smul_eq := hT.smul_eq
  frameDeriv_eq i x hx v := by
    have h1 : frameDeriv f.toFun i (fun y => T y v) x =
        ∑ j, e.transition f x i j • frameDeriv e.toFun j (fun y => T y v) x :=
      deriv_eq_sum_transition e f i _ x
    rw [h1]
    simp only [hT.frameDeriv_eq _ x hx, InstantonFloer.Closed.matForm, Ring.lie_def, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sub, map_sum, map_smul, smul_sub,
      Finset.sum_sub_distrib]

/-- The pullback of a form is the same in every frame. -/
private theorem formPullback_matForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (e f : OrientedFrame o) (p : P → N) (A : Form N) :
    formPullback f.isFrame p (matForm (e.transition f) A) = formPullback e.isFrame p A := by
  have h1 : ∀ x, ofFrameMap f.isFrame (matForm (e.transition f) A) x = ofFrameMap e.isFrame A x :=
    fun x => (f.isFrame.toBasisAt (mem_univ x)).ext fun i => by
      rw [f.isFrame.toBasisAt_coe]
      exact ofFrame_apply_frame f.isFrame _ i x
  funext x
  rw [formPullback, formPullback, h1]

/-- The signs of a critical point on the neck of genus two are the same in every frame. -/
theorem IsNeckFrame.matForm {G : Type*} [CommGroup G] [MulAction G N] {q : G → ℍ[ℝ]}
    {d d' : Fin 3 → G} {up low : ℝ × ℂ → N} {s : Fin 3 → ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]}
    (h : IsNeckFrame e.isFrame q d d' up low A s g g') (f : OrientedFrame o) :
    IsNeckFrame f.isFrame q d d' up low (matForm (e.transition f) A) s g g' where
  up := formPullback_matForm e f up A ▸ h.up
  low := formPullback_matForm e f low A ▸ h.low
  ring := h.ring

variable [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

/-- **The derivative at a flat connection** is the image of that of another term at the trivial
connection, if the trivialisation carries one to the other. -/
theorem SliceTerm.operator_eq_conjOp {G : Type*} [CommGroup G] [MulAction G N] [Fintype G]
    {q : G → ℍ[ℝ]} {S S' : SliceTerm e.isFrame q} (ht : IsTwist e.toFun q)
    (hT : IsTrivialisation (𝓡 3) e.toFun q A univ T) (hA : IsConnection (𝓡 3) q A)
    {U : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun)) ≃ₗᵢ[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e.toFun))}
    (hU : ∀ w, (U w : Lp FormSpace 2 (frameVolume e.toFun)) =ᵐ[frameVolume e.toFun] fun x =>
      mapForm (T x) (w.1 x))
    (h : ∀ a, IsConnection (𝓡 3) q a → ∀ i x,
      T x (S.deriv A a i x) = S'.deriv 0 (fun i y => T y (a i y)) i x) :
    S.operator hA = conjOp U (S'.operator (isConnection_zero _)) := by
  have h0 : IsConnection (𝓡 3) q (0 : Form N) := isConnection_zero _
  have key : ∀ v, U (S.operator hA v) = S'.operator h0 (U v) := fun v => by
    refine (SliceTerm.denseRange_smoothForm (he := e.isFrame) ht).induction_on v
      (isClosed_eq (U.continuous.comp (S.operator hA).continuous)
        ((S'.operator h0).continuous.comp U.continuous)) fun w => Subtype.ext (Lp.ext ?_)
    have hw := isSmoothJet_smoothJet w
    have hu := SliceTerm.coeFn_smoothForm w
    have hTw : (fun y => mapForm (T y) (w.1 y)) ∈
        smoothTwisted (twistForm q) imaginaryForms e.isFrame :=
      mem_smoothTwisted ht (isTwistedSymbol_sliceSymbol ht).source
        (hT.contMDiff_mapForm isOpen_univ hw.contMDiff (subset_univ _))
        (hT.isCarried_mapForm hw.isCarried fun x hx => (hx (mem_univ x)).elim)
    have hu' : (U (SliceTerm.smoothForm e.isFrame q w)).1 =ᵐ[frameVolume e.toFun]
        fun y => mapForm (T y) (w.1 y) := by
      filter_upwards [hU (SliceTerm.smoothForm e.isFrame q w), hu] with x h1 h2
      exact h1.trans (congrArg _ h2)
    filter_upwards [hU (S.operator hA (SliceTerm.smoothForm e.isFrame q w)),
      SliceTerm.coeFn_operator (S := S) ht hA w.2 hu,
      SliceTerm.coeFn_operator (S := S') ht h0 hTw hu'] with x h1 h2 h3
    refine h1.trans ((congrArg _ h2).trans (Eq.trans ?_ h3.symm))
    ext i : 1
    exact Fin.cases (map_zero (T x)) (fun i => h _ (isConnection_succ w.2) i x) i
  exact ContinuousLinearMap.ext fun v => (U.symm_apply_eq.2 (key v).symm).symm

variable [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {κ : Fin 2 → ℝ → ℝ → ℝ} {s : Fin 3 → ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]}

namespace IsFramedNeck

variable (hN : IsFramedNeck (𝓡 3) e.toFun pairTwist d d' up low) {hκ : IsLoopProfile κ}
  (ht : IsTwist f.toFun pairTwist)

theorem movedOperator_const_mul (c : Fin 2 → ℝ) (k : Fin 2) :
    hN.movedOperator (hκ.const_mul c) ht k = c k • hN.movedOperator hκ ht k := by
  refine (SliceTerm.operator_eq_add (r := c k) (r' := 0) ht _ fun a _ i x => ?_).trans
    ((congrArg _ (zero_smul ℝ (hN.movedOperator hκ ht k))).trans (add_zero _))
  have h : ((hN.layer e.isFrame (hκ.const_mul c) k).sliceTerm hN.isTwist).deriv 0
      (InstantonFloer.Closed.matForm (f.transition e) a) =
        c k • ((hN.layer e.isFrame hκ k).sliceTerm hN.isTwist).deriv 0
          (InstantonFloer.Closed.matForm (f.transition e) a) :=
    funext₂ fun i x => hN.termDeriv_const_mul c k i x
  simp only [SliceTerm.moved_deriv, matForm_zero_right, h, matForm_smul, zero_smul, add_zero]
  rfl

theorem sum_smul_movedOperator_mem_symmOps (c : Fin 2 → ℝ) :
    ∑ k, c k • hN.movedOperator hκ ht k ∈ symmOps _ := by
  rw [← hN.operator_moved_const_mul hκ]
  exact SliceTerm.operator_mem_symmOps ht _

variable {ht}

variable (hA : IsConnection (𝓡 3) pairTwist A)
  (hA' : IsConnection (𝓡 3) pairTwist (InstantonFloer.Closed.matForm (e.transition f) A))
  (h : IsNeckFrame e.isFrame pairTwist d d' up low A s g g')

include hA h in
/-- The second derivative at a critical point. -/
theorem operator_moved_eq_conjOp (hT : IsTrivialisation (𝓡 3) e.toFun pairTwist A univ T)
    {U : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) ≃ₗᵢ[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hU : ∀ w, (U w : Lp FormSpace 2 (frameVolume f.toFun)) =ᵐ[frameVolume f.toFun] fun x =>
      mapForm (T x) (w.1 x)) :
    ((hN.term e.isFrame hκ).moved hN.isTwist ht).operator hA' =
      conjOp U (∑ k, loopSign s k • hN.movedOperator hκ ht k) := by
  rw [← hN.operator_moved_const_mul hκ]
  refine SliceTerm.operator_eq_conjOp ht (hT.matForm f) hA' hU fun a ha i x => ?_
  have h1 := fun j => hN.apply_term_deriv hA h hT (hκ := hκ)
    (ha.matForm (contMDiff_transition f e) (ht.transition_smul hN.isTwist)) j x
  have h2 : (fun i y => T y (InstantonFloer.Closed.matForm (f.transition e) a i y)) =
      InstantonFloer.Closed.matForm (f.transition e) fun i y => T y (a i y) :=
    funext₂ fun i y => by simp [InstantonFloer.Closed.matForm]
  rw [h2] at h1
  rw [SliceTerm.moved_deriv, matForm_transition_symm, SliceTerm.moved_deriv, matForm_zero_right]
  simp only [InstantonFloer.Closed.matForm, map_sum, map_smul] at h1 ⊢
  simp only [h1]

include hA h in
/-- The level of a critical point is the flow to the sum of the second derivatives with signs. -/
theorem level_moved_eq_boundedFlow
    {K : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hK : K ∈ symmOps _) : ((hN.term e.isFrame hκ).moved hN.isTwist ht).level ht K hA' =
      boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
        (sliceOperator ht f.isFrame) K (∑ k, loopSign s k • hN.movedOperator hκ ht k) := by
  obtain ⟨T, hT, -, -⟩ := h.exists_isTrivialisation hN.toIsGenusTwoNeck hN.isTwist hA
  exact SliceTerm.level_eq_boundedFlow ht (hT.matForm f) hA' hK
    (hN.sum_smul_movedOperator_mem_symmOps ht _) fun hU =>
      hN.operator_moved_eq_conjOp hA hA' h hT hU

/-- The flow to the sum of the second derivatives with signs. -/
theorem boundedFlow_movedOperator_eq_add (h0 : ∀ k t r, 0 ≤ κ k t r) (hκ' : IsSmallProfile κ)
    {K : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hK : K ∈ symmOps _) (s : Fin 3 → ℤˣ) :
    boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) K (∑ k, loopSign s k • hN.movedOperator hκ ht k) =
    boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) K (∑ k, hN.movedOperator hκ ht k) +
        Finset.card {k : Fin 2 | s (![1, 0] k) = -1} := by
  have h1 : ∑ k, loopSign 1 k • hN.movedOperator hκ ht k = ∑ k, hN.movedOperator hκ ht k :=
    Finset.sum_congr rfl fun k _ => by simp [loopSign]
  refine (boundedFlow_add (compactResolvent_sliceOperator ht f.isFrame) hK
    (h1 ▸ hN.sum_smul_movedOperator_mem_symmOps (hκ := hκ) ht (loopSign 1))
      (hN.sum_smul_movedOperator_mem_symmOps (hκ := hκ) ht (loopSign s))).symm.trans ?_
  exact congrArg _ (hN.boundedFlow_movedOperator (hκ := hκ) h0 hκ' fun k => s (![1, 0] k))

variable {K : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume e.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume e.toFun))}
  {K' : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}

private theorem loopSign_smul (σ : ℤˣ) (s : Fin 3 → ℤˣ) (k : Fin 2) :
    loopSign s k * ((σ : ℤ) : ℝ) = loopSign (σ • s) k := by
  simp [loopSign, mul_comm]

/-- The levels for a multiple of the weights. -/
private theorem level_const_mul (hκ : IsLoopProfile κ) (h0 : ∀ k t r, 0 ≤ κ k t r)
    (hκ' : IsSmallProfile κ) (hK : K ∈ symmOps _) (σ : ℤˣ) (hA : IsConnection (𝓡 3) pairTwist A)
    (h : IsNeckFrame e.isFrame pairTwist d d' up low A s g g') :
    (hN.term e.isFrame (hκ.const_mul fun _ => ((σ : ℤ) : ℝ))).level hN.isTwist K hA =
      boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms e.isFrame)
        (sliceOperator hN.isTwist e.isFrame) K (∑ k, hN.loopOperator hκ k) +
          Finset.card {k : Fin 2 | (σ • s) (![1, 0] k) = -1} := by
  have h1 : ∑ k, loopSign s k • hN.loopOperator (hκ.const_mul fun _ => ((σ : ℤ) : ℝ)) k =
      ∑ k, loopSign (σ • s) k • hN.loopOperator hκ k := Finset.sum_congr rfl fun k _ => by
    rw [hN.loopOperator_const_mul (hκ := hκ), smul_smul]
    exact congrArg (· • hN.loopOperator hκ k) (loopSign_smul σ s k)
  have h2 := hN.level_eq_boundedFlow hA h (hκ := hκ.const_mul fun _ => ((σ : ℤ) : ℝ)) hK
  refine h2.trans ((congrArg Int.cast ((congrArg (boundedFlow _ _ K) h1).trans
    (hN.boundedFlow_eq_add (s := σ • s) (hκ := hκ) hK h0 hκ'))).trans (Int.cast_add _ _))

/-- The levels in another frame for a multiple of the weights. -/
private theorem level_moved_const_mul (hκ : IsLoopProfile κ) (h0 : ∀ k t r, 0 ≤ κ k t r)
    (hκ' : IsSmallProfile κ) (hK' : K' ∈ symmOps _) (σ : ℤˣ)
    (hA : IsConnection (𝓡 3) pairTwist A)
    (hA' : IsConnection (𝓡 3) pairTwist (InstantonFloer.Closed.matForm (e.transition f) A))
    (h : IsNeckFrame e.isFrame pairTwist d d' up low A s g g') :
    ((hN.term e.isFrame (hκ.const_mul fun _ => ((σ : ℤ) : ℝ))).moved hN.isTwist ht).level ht K'
        hA' = boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
        (sliceOperator ht f.isFrame) K' (∑ k, hN.movedOperator hκ ht k) +
          Finset.card {k : Fin 2 | (σ • s) (![1, 0] k) = -1} := by
  have h1 : ∑ k, loopSign s k • hN.movedOperator (hκ.const_mul fun _ => ((σ : ℤ) : ℝ)) ht k =
      ∑ k, loopSign (σ • s) k • hN.movedOperator hκ ht k := Finset.sum_congr rfl fun k _ => by
    rw [hN.movedOperator_const_mul (hκ := hκ), smul_smul]
    exact congrArg (· • hN.movedOperator hκ ht k) (loopSign_smul σ s k)
  have h2 := hN.level_moved_eq_boundedFlow (ht := ht) hA hA' h
    (hκ := hκ.const_mul fun _ => ((σ : ℤ) : ℝ)) hK'
  refine h2.trans ((congrArg Int.cast ((congrArg (boundedFlow _ _ K') h1).trans
    (hN.boundedFlow_movedOperator_eq_add (hκ := hκ) h0 hκ' hK' (σ • s)))).trans (Int.cast_add _ _))

/-- **The levels in another frame** differ by a constant, which is the same for a term and its
opposite. -/
theorem exists_level_moved_eq {κ : ℤˣ → Fin 2 → ℝ → ℝ → ℝ} {hκ : ∀ σ, IsLoopProfile (κ σ)}
    (hκ' : IsSmallProfile (κ 1)) (hκ0 : ∀ k t r, κ 1 k t r ≤ 0)
    (hκ1 : ∀ k t r, κ (-1) k t r = -κ 1 k t r) (hK : K ∈ symmOps _) (hK' : K' ∈ symmOps _) :
    ∃ c : ℝ, ∀ (σ : ℤˣ) {A : Form N} {s g g'} (hA : IsConnection (𝓡 3) pairTwist A)
      (hA' : IsConnection (𝓡 3) pairTwist (InstantonFloer.Closed.matForm (e.transition f) A)),
      IsNeckFrame e.isFrame pairTwist d d' up low A s g g' →
      ((hN.term e.isFrame (hκ σ)).moved hN.isTwist ht).level ht K' hA' =
        (hN.term e.isFrame (hκ σ)).level hN.isTwist K hA + c := by
  have h1 : κ (-1) = fun k t r => -1 * κ 1 k t r :=
    funext fun k => funext fun t => funext fun r => by rw [hκ1, neg_one_mul]
  have h2 : ∀ k t r, 0 ≤ κ (-1) k t r := fun k t r => by
    rw [hκ1]
    exact neg_nonneg.2 (hκ0 k t r)
  have h3 : IsSmallProfile (κ (-1)) := h1 ▸ hκ'.const_mul (c := fun _ => -1) fun _ => by simp
  have h4 : ∀ (σ : ℤˣ) {κ' : Fin 2 → ℝ → ℝ → ℝ} (h' : IsLoopProfile κ'),
      (κ' = fun k t r => ((σ : ℤ) : ℝ) * κ (-1) k t r) → ∀ {A : Form N} {s g g'}
        (hA : IsConnection (𝓡 3) pairTwist A)
        (hA' : IsConnection (𝓡 3) pairTwist (InstantonFloer.Closed.matForm (e.transition f) A)),
        IsNeckFrame e.isFrame pairTwist d d' up low A s g g' →
        ((hN.term e.isFrame h').moved hN.isTwist ht).level ht K' hA' =
          (hN.term e.isFrame h').level hN.isTwist K hA +
            (boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
              (sliceOperator ht f.isFrame) K' (∑ k, hN.movedOperator (hκ (-1)) ht k) -
            boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms e.isFrame)
              (sliceOperator hN.isTwist e.isFrame) K (∑ k, hN.loopOperator (hκ (-1)) k)) := by
    rintro σ _ h' rfl A s g g' hA hA' h
    rw [hN.level_const_mul (hκ (-1)) h2 h3 hK σ hA h,
      hN.level_moved_const_mul (hκ (-1)) h2 h3 hK' σ hA hA' h]
    ring
  refine ⟨_, fun σ A s g g' hA hA' h => h4 (-σ) (hκ σ) ?_ hA hA' h⟩
  funext k t r
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hκ1]

end IsFramedNeck

end FurtherProofs.PropertyP
