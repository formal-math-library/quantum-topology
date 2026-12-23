/-
The spectral flow to the critical points on the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TrivialDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.Index.Restriction
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceLevel
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.TrivialLoops
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.LoopCrossing
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignLevel

/-!
# The flow to the critical points

A trivialisation of a critical point on the neck of genus two carries the operator on the slices to
that at the trivial connection, with the signs of the critical point as factors of the terms of the
two families of loops.  So the levels of the critical points differ by the numbers of negative
signs.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.level_eq_boundedFlow`: the level of a connection with a
  trivialisation.
* `FurtherProofs.PropertyP.IsFramedNeck.level_eq`: the levels of the critical points.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame chernSimons)

/-- The flow to the image of a term under an isometry. -/
private theorem boundedFlow_add_conjOp {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
    {j T : X →L[ℝ] 𝓗} {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗} {W K L : 𝓗 →L[ℝ] 𝓗} (hU : Intertwines j T j T U W)
    (hT : SpectralFlow.CompactResolvent j T) (hK : K ∈ symmOps 𝓗) (hL : L ∈ symmOps 𝓗) :
    boundedFlow j T K (W + conjOp U L) = boundedFlow j T K L + boundedFlow j T 0 W := by
  have hW := hU.mem_symmOps hT hT
  have h1 := hU.boundedFlow_map hT hT zero_mem_symmOps hL
  rw [show W + conjOp U 0 = W by ext v; simp] at h1
  have h2 := boundedFlow_add hT hK hW (add_mem_symmOps hW (conjOp_mem_symmOps U hL))
  have h3 := boundedFlow_add hT hK zero_mem_symmOps hW
  have h4 := boundedFlow_add hT hK zero_mem_symmOps hL
  omega

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {A : Form N}
  {T : N → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **The level of a connection with a trivialisation** is the flow to the term which the
trivialisation carries to that of the connection. -/
theorem SliceTerm.level_eq_boundedFlow {G : Type*} [CommGroup G] [MulAction G N] [Fintype G]
    [IsKleinFour G] {q : G → ℍ[ℝ]} {S : SliceTerm f.isFrame q} (ht : IsTwist f.toFun q)
    (hT : IsTrivialisation (𝓡 3) f.toFun q A univ T) (hA : IsConnection (𝓡 3) q A)
    {K L : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun))} (hK : K ∈ symmOps _)
    (hL : L ∈ symmOps _) (h : ∀ {U : ↥(twistedLp (twistForm q) imaginaryForms 2
      (frameVolume f.toFun)) ≃ₗᵢ[ℝ] ↥(twistedLp (twistForm q) imaginaryForms 2
        (frameVolume f.toFun))}, (∀ w, (U w : Lp FormSpace 2 (frameVolume f.toFun)) =ᵐ[frameVolume
          f.toFun] fun x => mapForm (T x) (w.1 x)) → S.operator hA = conjOp U L) :
    S.level ht K hA = boundedFlow (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) K L := by
  obtain ⟨a, b, p, p', hp⟩ := ht.exists_isOddPair
  refine (hT.exists_intertwines ht hA).elim fun U hU => ?_
  have h1 := boundedFlow_add_conjOp hU.2 (compactResolvent_sliceOperator ht f.isFrame) hK hL
  have h2 := hT.boundedFlow_eq ht hA hp
  have h3 := chernSimons_eq_of_starCurvature_eq_zero (f := f) (fun i => (hA i).2.1)
    (funext fun a => funext fun x => hT.curvature_eq_zero f.isFrame (fun i => (hA i).1)
      (fun i => (hA i).2.1) (a + 1) (a + 2) x)
  rw [connectionTerm_zero, ← h3] at h2
  refine sub_eq_of_eq_add ((congrArg (fun L => (boundedFlow _ _ K (connectionTerm ht f.isFrame hA +
    L) : ℝ)) (h hU.1)).trans ?_)
  exact (congrArg Int.cast h1).trans ((Int.cast_add _ _).trans (congrArg _ h2))

variable [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {κ : Fin 2 → ℝ → ℝ → ℝ} {s : Fin 3 → ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]}

namespace IsFramedNeck

variable (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low) {hκ : IsLoopProfile κ}
  (hA : IsConnection (𝓡 3) pairTwist A) (h : IsNeckFrame f.isFrame pairTwist d d' up low A s g g')

include hA h in
/-- The rotations carry the derivative of the gradient to that at the trivial connection, with the
signs of the critical point. -/
theorem apply_term_deriv (hT : IsTrivialisation (𝓡 3) f.toFun pairTwist A univ T) {a : Form N}
    (ha : IsConnection (𝓡 3) pairTwist a) (i : Fin 3) (x : N) :
    T x ((hN.term f.isFrame hκ).deriv A a i x) =
      (hN.term f.isFrame (hκ.const_mul (loopSign s))).deriv 0 (fun i y => T y (a i y)) i x := by
  have h1 : ∀ k, T x ((hN.layer f.isFrame hκ k).termDeriv A a i x) = loopSign s k •
      (hN.layer f.isFrame hκ k).termDeriv 0 (fun i y => T y (a i y)) i x := fun k => by
    by_cases hx : x ∈ (hN.layer f.isFrame hκ k).region
    · exact LoopLayer.apply_termDeriv hT hA hx ha (hN.holonomy_eq_loopSign_of_mem hA h hx) i
    · rw [LoopLayer.termDeriv, LoopLayer.termDeriv, LoopLayer.weight_eq_zero _ hx]
      simp
  rw [hN.term_deriv_const_mul (hκ := hκ), Fin.sum_univ_two, ← h1, ← h1, ← map_add]
  rfl

include h in
/-- The second derivative at a critical point. -/
theorem operator_eq_conjOp (hT : IsTrivialisation (𝓡 3) f.toFun pairTwist A univ T)
    {U : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) ≃ₗᵢ[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hU : ∀ w, (U w : Lp FormSpace 2 (frameVolume f.toFun)) =ᵐ[frameVolume f.toFun] fun x =>
      mapForm (T x) (w.1 x)) :
    (hN.term f.isFrame hκ).operator hA = conjOp U (∑ k, loopSign s k • hN.loopOperator hκ k) := by
  have h0 : IsConnection (𝓡 3) pairTwist (0 : Form N) := isConnection_zero _
  rw [← hN.operator_const_mul]
  set S := hN.term f.isFrame hκ
  set S' := hN.term f.isFrame (hκ.const_mul (loopSign s))
  have key : ∀ v, U (S.operator hA v) = S'.operator h0 (U v) := fun v => by
    refine (SliceTerm.denseRange_smoothForm (he := f.isFrame) hN.isTwist).induction_on v
      (isClosed_eq (U.continuous.comp (S.operator hA).continuous)
        ((S'.operator h0).continuous.comp U.continuous)) fun w => Subtype.ext (Lp.ext ?_)
    have hw := isSmoothJet_smoothJet w
    have hu := SliceTerm.coeFn_smoothForm w
    have hTw : (fun y => mapForm (T y) (w.1 y)) ∈
        smoothTwisted (twistForm pairTwist) imaginaryForms f.isFrame :=
      mem_smoothTwisted hN.isTwist (isTwistedSymbol_sliceSymbol hN.isTwist).source
        (hT.contMDiff_mapForm isOpen_univ hw.contMDiff (subset_univ _))
        (hT.isCarried_mapForm hw.isCarried fun x hx => (hx (mem_univ x)).elim)
    have hu' : (U (SliceTerm.smoothForm f.isFrame pairTwist w)).1 =ᵐ[frameVolume f.toFun]
        fun y => mapForm (T y) (w.1 y) := by
      filter_upwards [hU (SliceTerm.smoothForm f.isFrame pairTwist w), hu] with x h1 h2
      exact h1.trans (congrArg _ h2)
    filter_upwards [hU (S.operator hA (SliceTerm.smoothForm f.isFrame pairTwist w)),
      SliceTerm.coeFn_operator (S := S) hN.isTwist hA w.2 hu,
      SliceTerm.coeFn_operator (S := S') hN.isTwist h0 hTw hu'] with x h1 h2 h3
    refine h1.trans ((congrArg _ h2).trans (Eq.trans ?_ h3.symm))
    ext i : 1
    refine Fin.cases (map_zero (T x)) (fun i => ?_) i
    exact hN.apply_term_deriv hA h hT (isConnection_succ w.2) i x
  exact ContinuousLinearMap.ext fun v => (U.symm_apply_eq.2 (key v).symm).symm

theorem loopOperator_const_mul (c : Fin 2 → ℝ) (k : Fin 2) :
    hN.loopOperator (hκ.const_mul c) k = c k • hN.loopOperator hκ k := by
  refine (SliceTerm.operator_eq_add (r := c k) (r' := 0) hN.isTwist _ fun a _ i x => ?_).trans
    ((congrArg _ (zero_smul ℝ (hN.loopOperator hκ k))).trans (add_zero _))
  exact (hN.termDeriv_const_mul c k i x).trans (by rw [zero_smul, add_zero]; rfl)

theorem sum_smul_mem_symmOps (c : Fin 2 → ℝ) : ∑ k, c k • hN.loopOperator hκ k ∈ symmOps _ := by
  rw [← hN.operator_const_mul]
  exact SliceTerm.operator_mem_symmOps hN.isTwist _

include h in
/-- The level of a critical point is the flow to the sum of the second derivatives with signs. -/
theorem level_eq_boundedFlow
    {K : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hK : K ∈ symmOps _) : (hN.term f.isFrame hκ).level hN.isTwist K hA =
      boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
        (sliceOperator hN.isTwist f.isFrame) K (∑ k, loopSign s k • hN.loopOperator hκ k) := by
  obtain ⟨T, hT, -, -⟩ := h.exists_isTrivialisation hN.toIsGenusTwoNeck hN.isTwist hA
  exact SliceTerm.level_eq_boundedFlow hN.isTwist hT hA hK (hN.sum_smul_mem_symmOps _) fun hU =>
    hN.operator_eq_conjOp hA h hT hU

variable {K : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
  ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))} (hK : K ∈ symmOps _)
include hK

/-- The flow to the sum of the second derivatives with signs. -/
theorem boundedFlow_eq_add (h0 : ∀ k t r, 0 ≤ κ k t r) (hκ' : IsSmallProfile κ) :
    boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator hN.isTwist f.isFrame) K (∑ k, loopSign s k • hN.loopOperator hκ k) =
    boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator hN.isTwist f.isFrame) K (∑ k, hN.loopOperator hκ k) +
        Finset.card {k : Fin 2 | s (![1, 0] k) = -1} := by
  have h1 : ∑ k, loopSign 1 k • hN.loopOperator hκ k = ∑ k, hN.loopOperator hκ k :=
    Finset.sum_congr rfl fun k _ => by simp [loopSign]
  refine (boundedFlow_add (compactResolvent_sliceOperator hN.isTwist f.isFrame) hK
    (h1 ▸ hN.sum_smul_mem_symmOps (hκ := hκ) (loopSign 1))
      (hN.sum_smul_mem_symmOps (hκ := hκ) (loopSign s))).symm.trans ?_
  exact congrArg _ (hN.boundedFlow_loopOperator (hκ := hκ) h0 hκ' fun k => s (![1, 0] k))

include h in
/-- **The levels of the critical points** differ by the numbers of negative signs. -/
theorem level_eq (h0 : ∀ k t r, 0 ≤ κ k t r) (hκ' : IsSmallProfile κ) :
    (hN.term f.isFrame hκ).level hN.isTwist K hA =
      (hN.term f.isFrame hκ).level hN.isTwist K (isConnection_zero _) +
        Finset.card {k : Fin 2 | s (![1, 0] k) = -1} := by
  have h1 := hN.level_eq_boundedFlow (isConnection_zero _)
    (hN.isTwist.isNeckFrame_zero f.isFrame d d' up low) (hκ := hκ) hK
  rw [hN.boundedFlow_eq_add hK h0 hκ'] at h1
  refine (hN.level_eq_boundedFlow hA h hK).trans ?_
  rw [hN.boundedFlow_eq_add hK h0 hκ', h1]
  simp

include h in
/-- The levels of the critical points if the weights are not positive. -/
theorem level_eq_of_nonpos (h0 : ∀ k t r, κ k t r ≤ 0) (hκ' : IsSmallProfile κ) :
    (hN.term f.isFrame hκ).level hN.isTwist K hA =
      (hN.term f.isFrame hκ).level hN.isTwist K (isConnection_zero _) -
        Finset.card {k : Fin 2 | s (![1, 0] k) = -1} := by
  have h1 : ∀ s : Fin 3 → ℤˣ, ∑ k, loopSign s k • hN.loopOperator hκ k =
      ∑ k, loopSign (-s) k • hN.loopOperator (hκ.const_mul (-1)) k := fun s =>
    Finset.sum_congr rfl fun k _ => ((congrArg (loopSign (-s) k • ·)
      (hN.loopOperator_const_mul (hκ := hκ) (-1) k)).trans ((smul_smul _ _ _).trans
        (congrArg (· • hN.loopOperator hκ k) (by simp [loopSign])))).symm
  have h2 := fun s => hN.boundedFlow_eq_add (hκ := hκ.const_mul (-1)) (s := s) hK
    (fun k t r => by simpa using h0 k t r) (hκ'.const_mul fun k => by simp)
  have h3 := (hN.level_eq_boundedFlow (isConnection_zero _)
    (hN.isTwist.isNeckFrame_zero f.isFrame d d' up low) (hκ := hκ) hK).trans
      (congrArg Int.cast ((congrArg (boundedFlow _ _ K) (h1 _)).trans (h2 _)))
  refine ((hN.level_eq_boundedFlow hA h hK).trans
    (congrArg Int.cast ((congrArg (boundedFlow _ _ K) (h1 _)).trans (h2 _)))).trans ?_
  have h4 : Finset.card {k : Fin 2 | (-s) (![1, 0] k) = -1} +
      Finset.card {k : Fin 2 | s (![1, 0] k) = -1} =
        Finset.card {k : Fin 2 | (-1 : Fin 3 → ℤˣ) (![1, 0] k) = -1} := by
    clear h
    revert s
    decide
  rw [h3, ← h4]
  push_cast
  ring

end IsFramedNeck

end FurtherProofs.PropertyP
