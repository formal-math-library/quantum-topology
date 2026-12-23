/-
Regular connections have no kernel on square integrable twisted forms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TermOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceConnection
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.ProjectionGap
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedGap

/-!
# Regular connections

At a regular connection the linearised equation with the gauge fixing has no smooth solution.  The
Hessian is then bounded below on the smooth twisted forms, so that the operator on the slices has no
kernel on the forms of class `L²_1` either.

## Main results

* `FurtherProofs.PropertyP.sliceAt_add_sliceBracket`: the operator on the slices.
* `FurtherProofs.PropertyP.SliceTerm.exists_norm_le_of_isRegular`: the bound below.
* `FurtherProofs.PropertyP.SliceTerm.injective_of_isRegular`: no kernel.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily Pair IsSmoothPair)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {G : Type*} [Group G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o}

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {f : Fin 3 → (y : N) → TangentSpace J y}

/-- **The operator on the slices** of a product, at a connection. -/
theorem sliceAt_add_sliceBracket (hf : IsLocalFrameOn J E ∞ f univ) (A : Fin 3 → N → ℍ[ℝ])
    {w : N → FormSpace} (hw : ContMDiff J 𝓘(ℝ, FormSpace) ∞ w) (y : N) :
    sliceAt hf w y + sliceBracket A y (w y) = WithLp.toLp 2
      (Fin.cons (covDivergence hf A (fun i => components w i.succ) y) fun i =>
        covExtDeriv hf A (fun i => components w i.succ) (i + 1) (i + 2) y -
          covDeriv f A (components w 0) i y) := by
  have h1 : ∀ l i, frameDeriv f l w y i = frameDeriv f l (components w i) y := fun l i =>
    (frameDeriv_clm_apply f l (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
      (hw.mdifferentiableAt (by simp))).symm
  have h2 : halfField hf sliceSymbol y + sliceField hf y =
      deformationPotential (isLocalFrameOn_cylinderFrame hf) 0 (0, y) := add_sub_cancel _ _
  rw [sliceAt, h2, deformationPotential_cylinderFrame hf]
  have h3 : ∀ v : FormSpace, sliceBracket A y v = WithLp.toLp 2 (Fin.cons (∑ k, ⁅A k y, v k.succ⁆)
      fun i => ⁅A (i + 1) y, v (i + 2).succ⁆ - ⁅A (i + 2) y, v (i + 1).succ⁆ - ⁅A i y, v 0⁆) :=
    fun v => by
      ext i : 1
      refine Fin.cases ?_ (fun i => ?_) i
      · show ∑ k, ⁅(Fin.cons 0 A : Fin 4 → N → ℍ[ℝ]) k y, v k⁆ = _
        rw [Fin.sum_univ_succ]
        simp [Ring.lie_def]
      · show ⁅(0 : ℍ[ℝ]), v i.succ⁆ - ⁅A i y, v 0⁆ +
          (⁅A (i + 1) y, v (i + 2).succ⁆ - ⁅A (i + 2) y, v (i + 1).succ⁆) = _
        simp only [Ring.lie_def, zero_mul, mul_zero, Fin.cons_succ]
        abel
  rw [h3]
  ext i : 1
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, sliceSymbol_eq, h1]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.sum_univ_three, covDivergence, Fin.cons_zero]
    simp [components]
    abel
  · simp only [Fin.cons_succ, covExtDeriv, extDeriv, covDeriv]
    fin_cases i <;> simp [components, Fin.sum_univ_three] <;> abel

end Slice

/-- The covariant derivative of the opposite function. -/
theorem covDeriv_neg {A : Form N} {f : N → ℍ[ℝ]} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (i : Fin 3)
    (y : N) : covDeriv e.toFun A (-f) i y = -covDeriv e.toFun A f i y := by
  have h : frameDeriv e.toFun i (-f) y = -frameDeriv e.toFun i f y :=
    frameDeriv_clm_apply e.toFun i (-ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hf.mdifferentiableAt (by simp))
  simp only [covDeriv, h, Pi.neg_apply, Ring.lie_def, mul_neg, neg_mul]
  abel

/-- The pair of the means. -/
def meanPair (q : G → ℍ[ℝ]) (u : Pair N) : Pair N :=
  (twistedMean q u.1, fun i => twistedMean q (u.2 i))

/-- The means of a smooth pair are a smooth pair. -/
theorem isSmoothPair_meanPair (ht : IsTwist e.toFun q) {u : Pair N} (hu : IsSmoothPair u) :
    IsSmoothPair (meanPair q u) :=
  ⟨ht.contMDiff_twistedMean hu.1, re_twistedMean ht.ne_zero hu.2.1, fun i =>
    ⟨ht.contMDiff_twistedMean (hu.2.2 i).1, re_twistedMean ht.ne_zero (hu.2.2 i).2⟩⟩

/-- The projection of the pairs to the twisted pairs. -/
def pairMean (ht : IsTwist e.toFun q) : End ℝ (PairFields e) :=
  liftPairMap (meanPair q) (fun _ hu => isSmoothPair_meanPair ht hu)
    (fun u v _ _ => Prod.ext (twistedMean_add u.1 v.1) (funext fun i =>
      twistedMean_add (u.2 i) (v.2 i)))
    fun u c _ => Prod.ext (twistedMean_smul c u.1) (funext fun i => twistedMean_smul c (u.2 i))

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N]

/-- The norm of a field by the components. -/
theorem norm_sq_pairFields (u : PairFields e) : ‖u‖ ^ 2 =
    meanNorm e.toFun (toPair u).1 ^ 2 + ∑ i, meanNorm e.toFun ((toPair u).2 i) ^ 2 := by
  obtain ⟨h1, -, h2⟩ := isSmoothPair_toPair u
  rw [← l2Inner_self_eq h2, meanNorm_sq e.isFrame h1.continuous, ← real_inner_self_eq_norm_sq,
    inner_eq_integral_pairInner, InstantonFloer.Closed.l2Inner, ← integral_add]
  · simp only [InstantonFloer.Closed.pairInner, real_inner_self_eq_norm_sq]
  · exact integrable_of_continuous e.isFrame (h1.continuous.norm.fun_pow 2)
  · exact integrable_of_continuous e.isFrame (continuous_finsetSum _ fun a _ =>
      (h2 a).1.continuous.inner (h2 a).1.continuous)

/-- The projection does not increase the norm. -/
theorem norm_pairMean_le (ht : IsTwist e.toFun q) (u : PairFields e) : ‖pairMean ht u‖ ≤ ‖u‖ := by
  obtain ⟨h1, -, h2⟩ := isSmoothPair_toPair u
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [norm_sq_pairFields, norm_sq_pairFields, pairMean, toPair_liftPairMap]
  exact add_le_add (pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ht.jetNorm_twistedMean_le e.isFrame 0 h1) 2) (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ ENNReal.toReal_nonneg (ht.jetNorm_twistedMean_le e.isFrame 0 (h2 i).1) 2)

omit [Fintype G] in
/-- The norm of a square integrable form in terms of that of a pair. -/
theorem norm_eq_norm_pairFields {x : ↥(twistedLp (twistForm q) imaginaryForms 2
    (frameVolume e.toFun))} {v : N → FormSpace} (hx : x.1 =ᵐ[frameVolume e.toFun] v)
    {u : PairFields e} (hu : ∀ y, ‖v y‖ ^ 2 =
      InstantonFloer.Closed.pairInner (toPair u) (toPair u) y) : ‖x‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq u, inner_eq_integral_pairInner]
  refine (real_inner_self_eq_norm_sq x.1).symm.trans (integral_congr_ae ?_)
  filter_upwards [hx] with y hy
  rw [hy, ← hu, real_inner_self_eq_norm_sq]

namespace SliceTerm

/-- **The operator on the slices** with the term, on the smooth forms. -/
theorem coeFn_perturbed_smoothJet [T2Space N] {S : SliceTerm e.isFrame q} {A : Form N}
    (ht : IsTwist e.toFun q) (hA : IsConnection (𝓡 3) q A)
    (w : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame)) :
    (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame) (sliceOperator ht e.isFrame)
      (connectionTerm ht e.isFrame hA + S.operator hA)
        (smoothJet (twistForm q) imaginaryForms e.isFrame w)).1 =ᵐ[frameVolume e.toFun] fun y =>
      WithLp.toLp 2 (Fin.cons (covDivergence e.isFrame A (fun i => components w.1 i.succ) y)
        fun i => covExtDeriv e.isFrame A (fun i => components w.1 i.succ) (i + 1) (i + 2) y -
          covDeriv e.toFun A (components w.1 0) i y +
            S.deriv A (fun i => components w.1 i.succ) i y) := by
  have hw := isSmoothJet_smoothJet w
  set L₀ := smoothJet (twistForm q) imaginaryForms e.isFrame w
  set v₀ := twistedValue (twistForm q) imaginaryForms e.isFrame L₀
  filter_upwards [coeFn_sliceOperator ht e.isFrame hw,
    coeFn_twistedField (hA.memLp_top_sliceBracket e.isFrame)
      (hA.isTwistedField_sliceBracket ht.ne_zero) v₀, hw.coeFn_twistedValue,
    coeFn_operator_twistedValue (S := S) ht hA hw,
    Lp.coeFn_add (sliceOperator ht e.isFrame L₀).1
      ((connectionTerm ht e.isFrame hA + S.operator hA) v₀).1,
    Lp.coeFn_add (connectionTerm ht e.isFrame hA v₀).1 (S.operator hA v₀).1]
    with y a1 a2 a3 a4 a5 a6
  refine a5.trans ?_
  have a7 := sliceAt_add_sliceBracket e.isFrame A hw.contMDiff y
  have a8 : ((connectionTerm ht e.isFrame hA + S.operator hA) v₀).1 y =
    sliceBracket A y (w.1 y) + S.formDeriv A w.1 y := by
      refine a6.trans ?_
      rw [Pi.add_apply, a4, ← a3]
      exact congrArg (· + _) a2
  rw [Pi.add_apply, a1, a8, ← add_assoc, a7]
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [formDeriv, selfDualForm]
  · simp [formDeriv, selfDualForm]

variable [T2Space N] {P : PerturbationFamily e} {π : P.Element} {S : SliceTerm e.isFrame q}
  {A : Form N} (ht : IsTwist e.toFun q) (hA : IsConnection (𝓡 3) q A)
  (hS : ∀ b, IsConnection (𝓡 3) q b → P.gradientDeriv π A b = S.deriv A b) (hreg : S.IsRegular A)

include ht hA hS hreg

/-- **The Hessian at a regular connection is bounded below** on the smooth twisted pairs. -/
theorem exists_norm_le_of_isRegular : ∃ C > 0, ∀ u : PairFields e, pairMean ht u = u →
    ‖u‖ ≤ C * ‖hessianEnd P π hA.closed u‖ := by
  refine (solvableOperator_hessianEnd P π hA.closed).toRegularOperator.exists_norm_le_of_projection
    (norm_pairMean_le ht) fun u hu hpu => ?_
  have h1 := congrArg toPair hpu
  rw [pairMean, toPair_liftPairMap] at h1
  have h2 : IsTwisted q (toPair u).1 := by
    rw [← congrArg Prod.fst h1]
    exact ht.isTwisted_twistedMean _
  have h3 : IsConnection (𝓡 3) q (toPair u).2 := by
    rw [← congrArg Prod.snd h1]
    exact isConnection_twistedMean ht (isSmoothPair_toPair u).2.2
  obtain ⟨hf, hf0, -⟩ := isSmoothPair_toPair u
  have h4 : InstantonFloer.Closed.hessian P π A (toPair u) = 0 := by
    rw [← toPair_hessianEnd P π hA.closed, hu, map_zero]
  have h5 := hreg (-(toPair u).1) (toPair u).2 hf.neg (fun x => by simp [hf0 x])
    (fun g x => by simp [h2 g x]) h3 (fun y => ?_) fun i y => ?_
  · exact toPair_injective (Prod.ext (neg_eq_zero.1 h5.1) h5.2)
  · have h6 : InstantonFloer.Closed.covAdjoint e A (toPair u).2 y + 0 = 0 :=
      congrFun (congrArg Prod.fst h4) y
    rw [add_zero, InstantonFloer.Closed.covAdjoint, neg_eq_zero] at h6
    exact h6
  · have h6 : covDeriv e.toFun A (toPair u).1 i y +
        covExtDeriv e.isFrame A (toPair u).2 (i + 1) (i + 2) y +
          P.gradientDeriv π A (toPair u).2 i y = 0 :=
      congrFun (congrFun (congrArg Prod.snd h4) i) y
    rw [hS _ h3] at h6
    rw [covDeriv_neg hf]
    linear_combination (norm := abel) h6

/-- **Regular connections have no kernel** on the forms of class `L²_1`. -/
theorem injective_of_isRegular : Function.Injective
    (perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame) (sliceOperator ht e.isFrame)
      (connectionTerm ht e.isFrame hA + S.operator hA)) := by
  obtain ⟨C, hC, hCb⟩ := exists_norm_le_of_isRegular ht hA hS hreg
  set T := perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
    (sliceOperator ht e.isFrame) (connectionTerm ht e.isFrame hA + S.operator hA)
  have key : ∀ L, ‖twistedValue (twistForm q) imaginaryForms e.isFrame L‖ ≤ C * ‖T L‖ := fun L => by
    refine (denseRange_smoothJet_twistForm ht).induction_on (p := fun L =>
      ‖twistedValue (twistForm q) imaginaryForms e.isFrame L‖ ≤ C * ‖T L‖) L
        (isClosed_le (twistedValue _ _ _).continuous.norm (T.continuous.norm.const_mul C))
          fun w => ?_
    have hw := isSmoothJet_smoothJet w
    have hb := isConnection_succ w.2
    have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (components w.1 0) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contDiff.comp_contMDiff hw.contMDiff
    have hu : IsSmoothPair (-components w.1 0, fun i => components w.1 i.succ) :=
      ⟨h0.neg, fun x => by simp [components, hw.isCarried.mem x 0], hb.closed⟩
    have hp : pairMean ht (ofPair e _ hu) = ofPair e _ hu := toPair_injective <| by
      rw [pairMean, toPair_liftPairMap, toPair_ofPair]
      refine Prod.ext (IsTwisted.twistedMean_eq ht.ne_zero fun g x => ?_)
        (funext fun i => (hb i).2.2.twistedMean_eq ht.ne_zero)
      have h1 := congrArg (fun a : FormSpace => a 0) (hw.isCarried.smul g x)
      simp [components, h1]
    have h1 : ‖twistedValue (twistForm q) imaginaryForms e.isFrame
        (smoothJet (twistForm q) imaginaryForms e.isFrame w)‖ = ‖ofPair e _ hu‖ :=
      norm_eq_norm_pairFields hw.coeFn_twistedValue fun y => by
        rw [toPair_ofPair, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
        simp [InstantonFloer.Closed.pairInner, components]
    have h2 : ‖T (smoothJet (twistForm q) imaginaryForms e.isFrame w)‖ =
        ‖hessianEnd P π hA.closed (ofPair e _ hu)‖ := by
      refine norm_eq_norm_pairFields (coeFn_perturbed_smoothJet ht hA w) fun y => ?_
      rw [toPair_hessianEnd, toPair_ofPair, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
      have a1 : (InstantonFloer.Closed.hessian P π A (-components w.1 0,
          fun i => components w.1 i.succ)).1 y =
            -covDivergence e.isFrame A (fun i => components w.1 i.succ) y + 0 := rfl
      have a2 : ∀ i, (InstantonFloer.Closed.hessian P π A (-components w.1 0,
          fun i => components w.1 i.succ)).2 i y = covDeriv e.toFun A (-components w.1 0) i y +
            covExtDeriv e.isFrame A (fun i => components w.1 i.succ) (i + 1) (i + 2) y +
              P.gradientDeriv π A (fun i => components w.1 i.succ) i y := fun i => rfl
      simp only [InstantonFloer.Closed.pairInner, a1, a2, hS _ hb, covDeriv_neg h0,
        real_inner_self_eq_norm_sq, add_zero, norm_neg, Fin.cons_zero, Fin.cons_succ]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      congr 2
      abel
    exact h1.trans_le ((hCb _ hp).trans_eq (congrArg (C * ·) h2.symm))
  refine (injective_iff_map_eq_zero T).2 fun L hL => (injective_iff_map_eq_zero _).1
    (compactResolvent_sliceOperator ht e.isFrame).injective L ?_
  have h1 := key L
  rw [hL, norm_zero, mul_zero] at h1
  exact norm_le_zero_iff.1 h1

end SliceTerm

end FurtherProofs.PropertyP
