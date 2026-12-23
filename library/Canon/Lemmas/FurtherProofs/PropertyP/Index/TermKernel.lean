/-
The kernel of the operator on the slices consists of smooth forms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CriticalKernel

/-!
# The kernel on the forms of class `L²_1`

The forms of class `L²_1` in the kernel of the operator on the slices at a connection, with a slice
term, are smooth, so they are the solutions of the linearised equation with the gauge fixing.

## Main definitions

* `FurtherProofs.PropertyP.formPair`: the pair of a function and a form of a form on the product
  with an interval.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.exists_smoothJet_eq`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily Pair IsSmoothPair)

noncomputable section

namespace FurtherProofs.PropertyP

open SliceTerm (smoothForm coeFn_smoothForm denseRange_smoothForm)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] {G : Type*} [Group G] [MulAction G N]
  {q : G → ℍ[ℝ]} {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o}

theorem isSmoothPair_form (w : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame)) :
    IsSmoothPair (-components w.1 0, fun i => components w.1 i.succ) :=
  have hw := isSmoothJet_smoothJet w
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (components w.1 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contDiff.comp_contMDiff hw.contMDiff
  ⟨h0.neg, fun x => by simp [components, hw.isCarried.mem x 0], (isConnection_succ w.2).closed⟩

/-- The pair of a smooth form. -/
def formPair : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame) →ₗ[ℝ] PairFields e where
  toFun w := ofPair e _ (isSmoothPair_form w)
  map_add' w v := toPair_injective <| by
    simp only [map_add, toPair_ofPair]
    refine Prod.ext (funext fun x => ?_) rfl
    simp [components, add_comm]
  map_smul' c w := toPair_injective <| by
    simp only [map_smul, toPair_ofPair]
    refine Prod.ext (funext fun x => ?_) rfl
    simp [components]

theorem toPair_formPair (w : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame)) :
    toPair (formPair w) = (-components w.1 0, fun i => components w.1 i.succ) :=
  toPair_ofPair _ (isSmoothPair_form w)

variable [CompactSpace N]

/-- The inner product of square integrable forms in terms of that of pairs. -/
theorem inner_eq_inner_pairFields {x x' : ↥(twistedLp (twistForm q) imaginaryForms 2
    (frameVolume e.toFun))} {v v' : N → FormSpace} (hx : x.1 =ᵐ[frameVolume e.toFun] v)
    (hx' : x'.1 =ᵐ[frameVolume e.toFun] v') {u u' : PairFields e} (hu : ∀ y, ⟪v y, v' y⟫ =
      InstantonFloer.Closed.pairInner (toPair u) (toPair u') y) : ⟪x, x'⟫ = ⟪u, u'⟫ := by
  rw [inner_eq_integral_pairInner]
  refine integral_congr_ae ?_
  filter_upwards [hx, hx'] with y h1 h2
  exact (congrArg₂ (fun a b : FormSpace => ⟪a, b⟫) h1 h2).trans (hu y)

theorem inner_smoothForm (w v : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame)) :
    ⟪smoothForm e.isFrame q w, smoothForm e.isFrame q v⟫ = ⟪formPair w, formPair v⟫ :=
  inner_eq_inner_pairFields (coeFn_smoothForm w) (coeFn_smoothForm v) fun y => by
    rw [toPair_formPair, toPair_formPair, PiLp.inner_apply, Fin.sum_univ_succ]
    simp [InstantonFloer.Closed.pairInner, components]

theorem norm_formPair (w : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame)) :
    ‖formPair w‖ = ‖smoothForm e.isFrame q w‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_smoothForm]

variable [Fintype G]

omit [CompactSpace N] in
theorem pairMean_formPair (ht : IsTwist e.toFun q)
    (w : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame)) :
    pairMean ht (formPair w) = formPair w := by
  rw [pairMean_eq_self_iff, toPair_formPair]
  refine ⟨fun g x => ?_, isConnection_succ w.2⟩
  have h1 := congrArg (fun a : FormSpace => a 0) ((isSmoothJet_smoothJet w).isCarried.smul g x)
  simp [components, h1]

variable [T2Space N]

/-- All twisted pairs come from forms. -/
theorem exists_formPair_eq (ht : IsTwist e.toFun q) {u : PairFields e} (hu : pairMean ht u = u) :
    ∃ w : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame), formPair w = u := by
  obtain ⟨h1, h2⟩ := (pairMean_eq_self_iff ht).1 hu
  obtain ⟨h3, h4, -⟩ := isSmoothPair_toPair u
  refine ⟨⟨fun y => WithLp.toLp 2 (Fin.cons (-(toPair u).1 y) fun i => (toPair u).2 i y),
    mem_smoothTwisted ht (isTwistedSymbol_sliceSymbol ht).source
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
        (contMDiff_pi_space.2 fun i => Fin.cases h3.neg (fun i => (h2 i).1) i))
      ⟨fun y i => ?_, fun g y => ?_⟩⟩, toPair_injective ?_⟩
  · exact Fin.cases (by simp [h4]) (fun i => (h2 i).2.1 y) i
  · ext i : 1
    exact Fin.cases (by simp [h1 g y]) (fun i => (h2 i).2.2 g y) i
  · rw [toPair_formPair]
    exact Prod.ext (funext fun y => by simp [components]) rfl

namespace SliceTerm

variable {P : PerturbationFamily e} {π : P.Element} {S : SliceTerm e.isFrame q}
  {A : Form N} (ht : IsTwist e.toFun q) (hA : IsConnection (𝓡 3) q A)
  (hS : ∀ b, IsConnection (𝓡 3) q b → P.gradientDeriv π A b = S.deriv A b)
include hS

/-- The operator on the slices is the Hessian of the pairs. -/
theorem inner_perturbed_smoothJet
    (w v : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame)) :
    ⟪smoothForm e.isFrame q w, perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (sliceOperator ht e.isFrame) (connectionTerm ht e.isFrame hA + S.operator hA)
        (smoothJet (twistForm q) imaginaryForms e.isFrame v)⟫ =
      ⟪formPair w, hessianEnd P π hA.closed (formPair v)⟫ := by
  refine inner_eq_inner_pairFields (coeFn_smoothForm w) (coeFn_perturbed_smoothJet ht hA v)
    fun y => ?_
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (components v.1 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contDiff.comp_contMDiff
      (isSmoothJet_smoothJet v).contMDiff
  have a1 : (InstantonFloer.Closed.hessian P π A (-components v.1 0,
      fun i => components v.1 i.succ)).1 y =
        -covDivergence e.isFrame A (fun i => components v.1 i.succ) y + 0 := rfl
  have a2 : ∀ i, (InstantonFloer.Closed.hessian P π A (-components v.1 0,
      fun i => components v.1 i.succ)).2 i y = covDeriv e.toFun A (-components v.1 0) i y +
        covExtDeriv e.isFrame A (fun i => components v.1 i.succ) (i + 1) (i + 2) y +
          P.gradientDeriv π A (fun i => components v.1 i.succ) i y := fun i => rfl
  rw [toPair_hessianEnd, toPair_formPair, toPair_formPair, PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [InstantonFloer.Closed.pairInner, a1, a2, hS _ (isConnection_succ v.2), covDeriv_neg h0,
    add_zero, Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, inner_neg_neg]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  abel

/-- **The kernel consists of smooth forms.** -/
theorem exists_smoothJet_eq {L : TwistedJets (twistForm q) imaginaryForms e.isFrame}
    (hL : perturbed (twistedValue (twistForm q) imaginaryForms e.isFrame)
      (sliceOperator ht e.isFrame) (connectionTerm ht e.isFrame hA + S.operator hA) L = 0) :
    ∃ w : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame),
      smoothJet (twistForm q) imaginaryForms e.isFrame w = L ∧
      (∀ y, covDivergence e.isFrame A (fun i => components w.1 i.succ) y = 0) ∧
      ∀ i y, covExtDeriv e.isFrame A (fun i => components w.1 i.succ) (i + 1) (i + 2) y +
        S.deriv A (fun i => components w.1 i.succ) i y =
          covDeriv e.toFun A (components w.1 0) i y := by
  set j := twistedValue (twistForm q) imaginaryForms e.isFrame
  set T := perturbed j (sliceOperator ht e.isFrame)
    (connectionTerm ht e.isFrame hA + S.operator hA)
  have hT : CompactResolvent j T := compactResolvent_perturbed
    (compactResolvent_sliceOperator ht e.isFrame) (add_mem_symmOps
      (connectionTerm_mem_symmOps ht e.isFrame hA) (operator_mem_symmOps ht hA))
  have hs := solvableOperator_hessianEnd P π hA.closed
  obtain ⟨x, hx, hxL⟩ := mem_closure_iff_seq_limit.1
    (denseRange_smoothForm (he := e.isFrame) ht (j L))
  choose w hw using hx
  have hdist : ∀ w v : ↥(smoothTwisted (twistForm q) imaginaryForms e.isFrame),
      dist (formPair w) (formPair v) =
        dist (smoothForm e.isFrame q w) (smoothForm e.isFrame q v) := fun w v => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, norm_formPair]
  have hc : CauchySeq fun n => formPair (w n) := by
    rw [Metric.cauchySeq_iff]
    simpa only [hdist, hw] using Metric.cauchySeq_iff.1 hxL.cauchySeq
  -- the projection to the twisted pairs
  have hp := norm_pairMean_le ht
  have hpp : ∀ u, pairMean ht (pairMean ht u) = pairMean ht u := fun u => by
    rw [pairMean_eq_self_iff, pairMean, toPair_liftPairMap]
    exact ⟨ht.isTwisted_twistedMean _, isConnection_twistedMean ht (isSmoothPair_toPair u).2.2⟩
  have hlim : ∀ v, Tendsto (fun n => ⟪formPair (w n), hessianEnd P π hA.closed v⟫) atTop
      (𝓝 0) := fun v => by
    obtain ⟨v', hv'⟩ := exists_formPair_eq ht (hpp v)
    have h1 : ∀ n, ⟪formPair (w n), hessianEnd P π hA.closed v⟫ =
        ⟪x n, T (smoothJet (twistForm q) imaginaryForms e.isFrame v')⟫ := fun n => by
      have h2 := inner_eq_zero_of_norm_map_le hp
        (pairMean_hessianEnd ht hA hS (pairMean_formPair ht (w n))) (w := v - pairMean ht v)
          (by rw [map_sub, hpp, sub_self])
      rw [inner_sub_right, hs.isSymmetric, hs.isSymmetric, sub_eq_zero] at h2
      rw [h2, ← hw n, ← hv']
      exact (inner_perturbed_smoothJet ht hA hS (w n) v').symm
    have h2 : ⟪j L, T (smoothJet (twistForm q) imaginaryForms e.isFrame v')⟫ = 0 := by
      rw [← hT.symm, hL, inner_zero_left]
    simp only [h1, ← h2]
    exact hxL.inner tendsto_const_nhds
  obtain ⟨u, hu⟩ := hs.exists_tendsto_source 0 0 _ hc fun v => by
    simpa only [zero_smul, sub_zero, inner_zero_left] using hlim v
  have hpu : pairMean ht u = u := by
    have h1 := ((pairMean ht).mkContinuous 1 fun u => by simpa using hp u).continuous.tendsto u
    refine tendsto_nhds_unique (h1.comp hu) (hu.congr fun n => ?_)
    exact (pairMean_formPair ht (w n)).symm
  have hu0 : hessianEnd P π hA.closed u = 0 := (inner_self_eq_zero (𝕜 := ℝ)).1 <| by
    rw [hs.isSymmetric]
    exact tendsto_nhds_unique (hu.inner tendsto_const_nhds) (hlim _)
  obtain ⟨v, rfl⟩ := exists_formPair_eq ht hpu
  have h0 : InstantonFloer.Closed.hessian P π A
      (-components v.1 0, fun i => components v.1 i.succ) = 0 := by
    rw [← toPair_formPair, ← toPair_hessianEnd P π hA.closed, hu0, map_zero]
  refine ⟨v, hT.injective (tendsto_nhds_unique (f := x) (l := atTop) ?_ hxL), fun y => ?_,
    fun i y => ?_⟩
  · rw [tendsto_iff_dist_tendsto_zero] at hu
    simp only [hdist, hw] at hu
    exact tendsto_iff_dist_tendsto_zero.2 hu
  · have h1 : -covDivergence e.isFrame A (fun i => components v.1 i.succ) y + 0 = 0 :=
      congrFun (congrArg Prod.fst h0) y
    rwa [add_zero, neg_eq_zero] at h1
  · have h1 : covDeriv e.toFun A (-components v.1 0) i y +
        covExtDeriv e.isFrame A (fun i => components v.1 i.succ) (i + 1) (i + 2) y +
          P.gradientDeriv π A (fun i => components v.1 i.succ) i y = 0 :=
      congrFun (congrFun (congrArg Prod.snd h0) i) y
    have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (components v.1 0) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contDiff.comp_contMDiff
        (isSmoothJet_smoothJet v).contMDiff
    rw [hS _ (isConnection_succ v.2), covDeriv_neg h2] at h1
    linear_combination (norm := abel) h1

end SliceTerm

end FurtherProofs.PropertyP
