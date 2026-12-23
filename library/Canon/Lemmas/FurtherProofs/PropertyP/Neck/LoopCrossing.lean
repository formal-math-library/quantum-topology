/-
The spectral flow when the loops of the neck of genus two change their signs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Held.PeakOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ConnectionIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Index.PairCrossing
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TermKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.ClosedLoops
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.HolonomyGradient
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Regular
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignCritical

/-!
# The flow when the loops change their signs

On the neck of genus two the operator on the slices at the trivial connection has a kernel of
dimension two.  The second derivatives of the functions of the two families of loops are negative
there, each in one direction, so for every family which changes the sign of its weights one
eigenvalue becomes positive.

## Main definitions

* `FurtherProofs.PropertyP.IsFramedNeck.loopOperator`: the second derivative for one family.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.isHolonomyGradient`: the term of the neck is the gradient
  of a holonomy perturbation.
* `FurtherProofs.PropertyP.IsFramedNeck.boundedFlow_loopOperator`: the flow.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

private theorem sum_ite_smul {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    (K : ι → V) (k : ι) (c : ℝ) : ∑ i, (if i = k then c else 0) • K i = c • K k := by
  simp

section Periods

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]} {κ : Fin 2 → ℝ → ℝ → ℝ}
  {he : IsLocalFrameOn I E ∞ e univ} {A a b : Fin 3 → N → ℍ[ℝ]} {n m : N → ℍ[ℝ]} {ε δ : G → ℝ}
  {s : Fin 3 → ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]} {k : Fin 2} {c : Fin 2 → ℝ}

omit [IsManifold I ∞ N] in
theorem IsConnection.smul (ha : IsConnection I q a) (r : ℝ) : IsConnection I q (r • a) := fun i =>
  ⟨(r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (ha i).1, fun x => by simp [(ha i).2.1 x],
    fun g x => by simp [(ha i).2.2 g x]⟩

/-- Some combination of two forms does not change one component of a holonomy. -/
theorem LoopLayer.exists_re_holonomyDeriv_mul_eq_zero (L : LoopLayer he q) {y : N}
    (hA : IsConnection I q A) (ha : IsConnection I q a) (hb : IsConnection I q b)
    (hy : y ∈ L.region) (v : ℍ[ℝ]) : ∃ r r' : ℝ, (r ≠ 0 ∨ r' ≠ 0) ∧
      (L.holonomyDeriv A (r • a + r' • b) y * v).re = 0 := by
  have h : ∀ r r' : ℝ, (L.holonomyDeriv A (r • a + r' • b) y * v).re =
      r * (L.holonomyDeriv A a y * v).re + r' * (L.holonomyDeriv A b y * v).re := fun r r' => by
    rw [holonomyDeriv_add hA (ha.smul r) (hb.smul r') hy, holonomyDeriv_smul, holonomyDeriv_smul,
      add_mul, Quaternion.re_add, smul_mul_assoc, smul_mul_assoc, Quaternion.re_smul,
      Quaternion.re_smul]
    rfl
  rcases eq_or_ne (L.holonomyDeriv A a y * v).re 0 with h1 | h1
  · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h, h1, mul_zero, zero_mul, zero_add]⟩
  · exact ⟨_, _, Or.inr (neg_ne_zero.2 h1), (h (L.holonomyDeriv A b y * v).re _).trans (by ring)⟩

variable [FiniteDimensional ℝ E] [BoundarylessManifold I N] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] [Finite G]

/-- **Forms without periods.** -/
theorem IsFramedNeck.termDeriv_eq_zero (hN : IsFramedNeck I e q d d' up low) (hκ : IsLoopProfile κ)
    (hA : IsConnection I q A) (h : IsNeckFrame he q d d' up low A s g g') (ha : IsConnection I q a)
    (hc : c (k + 1) = 0) (h₁ : ∀ i x, covExtDeriv he A a (i + 1) (i + 2) x +
      (hN.term he (hκ.const_mul c)).deriv A a i x = 0)
    (hn : IsParallelLine e A q ε n) (hm : IsParallelLine e A q δ m)
    (hnm : ∀ x, IsUnitPair ![n x, m x]) (hε : ε (d 0) = 1) (hδ : δ (d 0) = -1)
    (h0 : ∀ x ∈ loopStrip k, loopPeriod (formPullback he up (factorAlong n a)) k x = 0) :
    (hN.layer he hκ k).termDeriv A a = 0 := by
  have hP : ∀ {ε' : G → ℝ} {v : N → ℍ[ℝ]}, IsParallelLine e A q ε' v → ε' (d 0) = -1 →
      ∀ x ∈ loopStrip k, loopPeriod (formPullback he up (factorAlong v a)) k x = 0 :=
    fun {ε' v} hv hε' x hx => (hN.isPeriodForm hA h hv ha h₁).period_eq_zero_of_neg
      ((hκ.const_mul c).const_mul _) (fun t r => by simp [hc]) hε' hx
  have hz : ∀ {ε' : G → ℝ} {v : N → ℍ[ℝ]}, IsParallelLine e A q ε' v →
      (∀ x ∈ loopStrip k, loopPeriod (formPullback he up (factorAlong v a)) k x = 0) →
      ∀ y ∈ (hN.layer he hκ k).region, ((hN.layer he hκ k).holonomyDeriv A a y * v y).re = 0 :=
    fun {ε' v} hv h2 y hy => by
      rw [LoopLayer.re_holonomyDeriv_mul hA ha hy hv.isParallelFunction
        (hN.holonomy_eq_loopSign_of_mem hA h hy),
        hN.integral_along_eq_zero_of_loopPeriod hv ha h2 hy, mul_zero, neg_zero]
  have hl := hn.mul hN.isTwist hm fun x => (hnm x).2
  funext i y
  rw [LoopLayer.termDeriv]
  by_cases hy : y ∈ (hN.layer he hκ k).region
  · have h2 := hz hn h0 y hy
    have h3 := hz hm (hP hm hδ) y hy
    have h4 := hz hl (hP hl (by rw [hε, hδ, one_mul])) y hy
    have h5 : ((hN.layer he hκ k).holonomyDeriv A a y).im = 0 := by
      rw [(hnm y).eq_sum ((hN.layer he hκ k).holonomyDeriv A a y).im]
      show (_ : ℍ[ℝ]).re • 1 - (_ * n y).re • n y - (_ * m y).re • m y -
        (_ * (n y * m y)).re • (n y * m y) = 0
      rw [re_im_mul (hn.re_eq_zero y), re_im_mul (hm.re_eq_zero y), re_im_mul (hl.re_eq_zero y), h2,
        h3, h4]
      simp
    rw [h5, smul_zero, ite_self]
    rfl
  · rw [LoopLayer.weight_eq_zero _ hy, zero_smul, ite_self]
    rfl

end Periods

open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {κ : Fin 2 → ℝ → ℝ → ℝ}

namespace IsFramedNeck

variable (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low) (hκ : IsLoopProfile κ)

include hN in
/-- Two anticommuting parallel functions of the trivial connection, of which one does not change its
sign with the time. -/
theorem exists_isUnitPair : ∃ (ε δ : (Fin 2 → ℤˣ) → ℝ) (n m : N → ℍ[ℝ]),
    IsParallelLine f.toFun (0 : Form N) pairTwist ε n ∧
      IsParallelLine f.toFun (0 : Form N) pairTwist δ m ∧ (∀ x, IsUnitPair ![n x, m x]) ∧
        ε (d 0) = 1 ∧ δ (d 0) = -1 := by
  have : ConnectedSpace N :=
    { toPreconnectedSpace := hN.preconnectedSpace, toNonempty := ⟨up 0⟩ }
  obtain ⟨ε, δ, n, m, hn, hm, hnm, hε, -, hδ⟩ := PropertyP.exists_isUnitPair (A := (0 : Form N))
    f.isFrame hN.isTwist (fun _ _ => mul_comm _ _) hN.anticommute fun k => by
      simp only [Pi.zero_apply, mul_zero, zero_mul]
      exact IsGaugeEquivalent.refl (0 : Form N)
  rw [← hN.time_eq fun g x => hN.isTwist.eq_one_of_smul_eq g x] at hε hδ
  exact ⟨ε, δ, n, m, hn, hm, hnm, hε, hδ⟩

variable [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

include hN in
/-- The term of the neck is the gradient of a holonomy perturbation. -/
theorem isHolonomyGradient : (hN.term f.isFrame hκ).IsHolonomyGradient :=
  have h : ∀ k, ((hN.layer f.isFrame hκ k).sliceTerm hN.isTwist).IsHolonomyGradient := fun k =>
    (hN.layer f.isFrame hκ k).isHolonomyGradient_sliceTerm hN.isTwist fun _ hx =>
      (hN.layer f.isFrame hκ k).flow_one_of_pairTwist hx
  (h 0).add (h 1)

/-- The second derivative of the function of one family of loops, at the trivial connection. -/
def loopOperator (k : Fin 2) :
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) :=
  ((hN.layer f.isFrame hκ k).sliceTerm hN.isTwist).operator (isConnection_zero _)

/-- The second derivative of the term with multiples of the weights. -/
theorem operator_const_mul (c : Fin 2 → ℝ) :
    (hN.term f.isFrame (hκ.const_mul c)).operator (isConnection_zero _) =
      ∑ k, c k • hN.loopOperator hκ k := by
  rw [Fin.sum_univ_two]
  refine SliceTerm.operator_eq_add hN.isTwist _ fun a _ i x => ?_
  rw [hN.term_deriv_const_mul, Fin.sum_univ_two]
  rfl

/-- The kernel of the operator on the slices with the term. -/
theorem exists_smoothJet_eq {c : Fin 2 → ℝ}
    {L : TwistedJets (twistForm pairTwist) imaginaryForms f.isFrame}
    (hL : perturbed (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator hN.isTwist f.isFrame) (∑ k, c k • hN.loopOperator hκ k) L = 0) :
    ∃ w : ↥(smoothTwisted (twistForm pairTwist) imaginaryForms f.isFrame),
      smoothJet (twistForm pairTwist) imaginaryForms f.isFrame w = L ∧
      ∀ i y, covExtDeriv f.isFrame 0 (fun i => components w.1 i.succ) (i + 1) (i + 2) y +
        (hN.term f.isFrame (hκ.const_mul c)).deriv 0 (fun i => components w.1 i.succ) i y = 0 := by
  obtain ⟨P, π, hP⟩ := (hN.isHolonomyGradient (hκ.const_mul c)).exists_gradient_eq
  have h0 : IsConnection (𝓡 3) pairTwist (0 : Form N) := isConnection_zero _
  obtain ⟨w, hw, -, heq⟩ := SliceTerm.exists_smoothJet_eq (P := P) (π := π) hN.isTwist h0
    (fun b hb => SliceTerm.gradientDeriv_eq hP h0 hb) (L := L) (by
      rw [connectionTerm_zero, zero_add, hN.operator_const_mul]
      exact hL)
  have hw' := isSmoothJet_smoothJet w
  have hcr := hN.isCritical (he := f.isFrame) (hκ := hκ.const_mul c) h0
    (hN.isTwist.isNeckFrame_zero f.isFrame d d' up low)
  refine ⟨w, hw, fun i y => (heq i y).trans (SliceTerm.covDeriv_eq_zero hN.isTwist h0
    (fun x i => curvature_zero f.isFrame _ _ x) (fun i x => ?_)
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contDiff.comp_contMDiff hw'.contMDiff)
    (fun x => hw'.isCarried.mem x 0) (fun g x => ?_) (isConnection_succ w.2) heq i y)⟩
  · have h1 := hcr.2 i x
    rwa [curvature_zero, zero_add] at h1
  · exact congrArg (fun a : FormSpace => a 0) (hw'.isCarried.smul g x)

variable {hκ} in
/-- The second derivative vanishes in the direction of a form without periods. -/
theorem loopOperator_smoothJet {k : Fin 2}
    {w : ↥(smoothTwisted (twistForm pairTwist) imaginaryForms f.isFrame)}
    (h : (hN.layer f.isFrame hκ k).termDeriv 0 (fun i => components w.1 i.succ) = 0) :
    hN.loopOperator hκ k (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame
      (smoothJet (twistForm pairTwist) imaginaryForms f.isFrame w)) = 0 := by
  refine Subtype.ext (Lp.ext ((SliceTerm.coeFn_operator_twistedValue hN.isTwist _
    (isSmoothJet_smoothJet w)).trans ?_))
  filter_upwards [Lp.coeFn_zero FormSpace 2 (frameVolume f.toFun)] with x hx
  refine Eq.trans ?_ hx.symm
  show selfDualForm ((hN.layer f.isFrame hκ k).termDeriv 0 fun i => components w.1 i.succ) x = 0
  rw [h]
  ext i : 1
  exact Fin.cases rfl (fun _ => rfl) i

variable {hκ} in
/-- With the loops of one family the kernel consists of forms without periods on these loops. -/
theorem loopOperator_eq_zero (hκ' : IsSmallProfile κ) {k : Fin 2} {c : ℝ} (hc : c ≠ 0)
    {L : TwistedJets (twistForm pairTwist) imaginaryForms f.isFrame}
    (hL : perturbed (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator hN.isTwist f.isFrame) (c • hN.loopOperator hκ k) L = 0) :
    hN.loopOperator hκ k (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame L) = 0 := by
  obtain ⟨w, rfl, h₁⟩ := hN.exists_smoothJet_eq hκ (L := L)
    ((congrArg (fun K => perturbed _ _ K L) (sum_ite_smul (hN.loopOperator hκ) k c)).trans hL)
  obtain ⟨ε, δ, n, m, hn, hm, hnm, hε, hδ⟩ := hN.exists_isUnitPair
  have h0 : IsConnection (𝓡 3) pairTwist (0 : Form N) := isConnection_zero _
  have hf := hN.isTwist.isNeckFrame_zero f.isFrame d d' up low
  have ha := isConnection_succ w.2
  have hk : k + 1 ≠ k := by fin_cases k <;> decide
  refine hN.loopOperator_smoothJet (hN.termDeriv_eq_zero hκ h0 hf ha (if_neg hk) h₁ hn hm hnm hε hδ
    fun x hx => (hN.isPeriodForm h0 hf hn ha h₁).period_eq_zero_of_integral_ne_zero
      ((hκ.const_mul _).const_mul _) (fun t r => by simp [hk]) (Or.inl hε) ?_ hx)
  simp only [loopWeight, if_true, intervalIntegral.integral_const_mul]
  exact mul_ne_zero (mul_ne_zero (by fin_cases k <;> simp) (loopSign_ne_zero _ _))
    (mul_ne_zero hc (abs_pos.1 (hκ' k).1))

variable {hκ} in
/-- The second derivative for one family of loops vanishes in the direction of a closed form, if the
period round one loop does. -/
theorem loopOperator_eq_zero_of_closed {k : Fin 2} {ε δ : (Fin 2 → ℤˣ) → ℝ} {n m : N → ℍ[ℝ]}
    (hn : IsParallelLine f.toFun (0 : Form N) pairTwist ε n)
    (hm : IsParallelLine f.toFun (0 : Form N) pairTwist δ m) (hnm : ∀ x, IsUnitPair ![n x, m x])
    (hε : ε (d 0) = 1) (hδ : δ (d 0) = -1)
    {w : ↥(smoothTwisted (twistForm pairTwist) imaginaryForms f.isFrame)}
    (hw : sliceOperator hN.isTwist f.isFrame
      (smoothJet (twistForm pairTwist) imaginaryForms f.isFrame w) = 0)
    {x₀ : ℝ × ℂ} (hx₀ : x₀ ∈ loopPart k) (hx₀' : x₀ ∈ loopStrip k)
    (h : ((hN.layer f.isFrame hκ k).holonomyDeriv 0 (fun i => components w.1 i.succ) (up x₀) *
      n (up x₀)).re = 0) :
    hN.loopOperator hκ k (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame
      (smoothJet (twistForm pairTwist) imaginaryForms f.isFrame w)) = 0 := by
  have hs : ∑ i, (0 : Fin 2 → ℝ) i • hN.loopOperator hκ i = 0 :=
    Finset.sum_eq_zero fun i _ => zero_smul ℝ _
  obtain ⟨v, hv, h₁⟩ := hN.exists_smoothJet_eq hκ ((congrArg (fun K => perturbed _ _ K _) hs).trans
    ((DFunLike.congr_fun (perturbed_zero _ _) _).trans hw))
  have hvw : v.1 = w.1 := by
    have h2 := isSmoothJet_smoothJet v
    rw [hv] at h2
    exact h2.eq (isSmoothJet_smoothJet w)
  rw [hvw] at h₁
  have h0 : IsConnection (𝓡 3) pairTwist (0 : Form N) := isConnection_zero _
  have hf := hN.isTwist.isNeckFrame_zero f.isFrame d d' up low
  have ha := isConnection_succ w.2
  refine hN.loopOperator_smoothJet (hN.termDeriv_eq_zero hκ h0 hf ha rfl h₁ hn hm hnm hε hδ
    fun x hx => ?_)
  rw [(hN.isPeriodForm h0 hf hn ha h₁).period_eq_period ((hκ.const_mul _).const_mul _)
    (fun t r => by simp) hx hx₀', hN.period_factorAlong (hκ := hκ) hx₀]
  have hy₀ : up x₀ ∈ (hN.layer f.isFrame hκ k).region := ⟨1, x₀, hx₀, one_smul _ _⟩
  rw [LoopLayer.re_holonomyDeriv_mul h0 ha hy₀ hn.isParallelFunction
    (hN.holonomy_eq_loopSign h0 hf hx₀), neg_eq_zero, mul_eq_zero] at h
  rw [h.resolve_left (loopSign_ne_zero _ k), zero_smul]

variable {hκ} in
/-- On the kernel of the operator on the slices the second derivative for one family of loops has
rank at most one. -/
theorem exists_loopOperator_eq_zero (k : Fin 2)
    {L L' : TwistedJets (twistForm pairTwist) imaginaryForms f.isFrame}
    (hL : sliceOperator hN.isTwist f.isFrame L = 0)
    (hL' : sliceOperator hN.isTwist f.isFrame L' = 0) : ∃ r r' : ℝ, (r ≠ 0 ∨ r' ≠ 0) ∧
      hN.loopOperator hκ k (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame
        (r • L + r' • L')) = 0 := by
  have hs : ∑ i, (0 : Fin 2 → ℝ) i • hN.loopOperator hκ i = 0 :=
    Finset.sum_eq_zero fun i _ => zero_smul ℝ _
  have key : ∀ {L}, sliceOperator hN.isTwist f.isFrame L = 0 →
      ∃ w, smoothJet (twistForm pairTwist) imaginaryForms f.isFrame w = L := fun {L} h =>
    let ⟨w, hw, _⟩ := hN.exists_smoothJet_eq hκ (L := L)
      ((congrArg (fun K => perturbed _ _ K L) hs).trans
        ((DFunLike.congr_fun (perturbed_zero _ _) L).trans h))
    ⟨w, hw⟩
  obtain ⟨w, rfl⟩ := key hL
  obtain ⟨w', rfl⟩ := key hL'
  obtain ⟨ε, δ, n, m, hn, hm, hnm, hε, hδ⟩ := hN.exists_isUnitPair
  have hx₀ : ((0, ⟨1 / 2, 1 / 2⟩) : ℝ × ℂ) ∈ loopPart k := fun m => by
    fin_cases k <;>
      exact lt_abs_sub_intCast_of_lt (by norm_num [loopPosition]) (by norm_num [loopPosition]) m
  have hx₀' : ((0, ⟨1 / 2, 1 / 2⟩) : ℝ × ℂ) ∈ loopStrip k := by
    fin_cases k <;> norm_num [loopStrip, loopPosition]
  have hy₀ : up (0, ⟨1 / 2, 1 / 2⟩) ∈ (hN.layer f.isFrame hκ k).region := ⟨1, _, hx₀, one_smul _ _⟩
  obtain ⟨r, r', hr, h⟩ := (hN.layer f.isFrame hκ k).exists_re_holonomyDeriv_mul_eq_zero
    (isConnection_zero (ι := Fin 3) (𝓡 3)) (isConnection_succ w.2) (isConnection_succ w'.2) hy₀
      (n _)
  refine ⟨r, r', hr, ?_⟩
  let J := smoothJet (twistForm pairTwist) imaginaryForms f.isFrame
  have hJ : J (r • w + r' • w') = r • J w + r' • J w' :=
    (J.map_add _ _).trans (congrArg₂ (· + ·) (J.map_smul r w) (J.map_smul r' w'))
  let K := (sliceOperator hN.isTwist f.isFrame).ker
  exact (congrArg (fun L => hN.loopOperator hκ k (twistedValue _ _ _ L)) hJ).symm.trans
    (hN.loopOperator_eq_zero_of_closed hn hm hnm hε hδ ((congrArg _ hJ).trans
      (K.add_mem (K.smul_mem r hL) (K.smul_mem r' hL'))) hx₀ hx₀' h)

variable {hκ} in
/-- The second derivative at the trivial connection is not positive. -/
theorem inner_loopOperator_nonpos (h0 : ∀ k t r, 0 ≤ κ k t r) (k : Fin 2)
    (v : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))) :
    ⟪hN.loopOperator hκ k v, v⟫ ≤ 0 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hN.layer f.isFrame hκ k).contMDiff_weight.continuous.continuousOn
  have hF : IsFlatFamily (fun _ : Unit => hN.layer f.isFrame hκ k) 1 0 (|C| + 1) :=
    ⟨one_pow 2, isConnection_zero _, fun i j y => curvature_zero f.isFrame i j y, fun _ => rfl,
      fun _ y hy => (hN.holonomy_eq_loopSign_of_mem (isConnection_zero _)
        (hN.isTwist.isNeckFrame_zero f.isFrame d d' up low) hy).trans (by simp [loopSign]),
      fun _ y => by
        rw [one_mul]
        exact ⟨hN.weight_nonneg h0 k y, (le_abs_self _).trans ((hC y (mem_univ y)).trans
          ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))⟩⟩
  have h1 := hF.isPeak hN.isTwist (S := (hN.layer f.isFrame hκ k).sliceTerm hN.isTwist) fun A =>
    (Fintype.sum_unique fun _ : Unit => (hN.layer f.isFrame hκ k).term A).symm
  exact h1.inner_operator_nonpos (isConnection_zero _) hN.isTwist v

variable {hκ} in
/-- With multiples of both terms the operator on the slices has no kernel. -/
theorem injective_loopOperator (hκ' : IsSmallProfile κ) {c : Fin 2 → ℝ} (hc : ∀ k, c k ≠ 0)
    (hc' : ∀ k, |c k| ≤ 1) :
    Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator hN.isTwist f.isFrame) (∑ k, c k • hN.loopOperator hκ k)) := by
  have : ConnectedSpace N :=
    { toPreconnectedSpace := hN.preconnectedSpace, toNonempty := ⟨up 0⟩ }
  obtain ⟨P, π, hP⟩ := (hN.isHolonomyGradient (hκ.const_mul c)).exists_gradient_eq
  have h0 : IsConnection (𝓡 3) pairTwist (0 : Form N) := isConnection_zero _
  have h := SliceTerm.injective_of_isRegular (P := P) (π := π) hN.isTwist h0
    (fun b hb => SliceTerm.gradientDeriv_eq hP h0 hb)
    (hN.isRegular (fun _ _ => mul_comm _ _) (hκ'.const_mul_of_abs_le_one hc hc')
      (hN.isCritical h0 (hN.isTwist.isNeckFrame_zero f.isFrame d d' up low)))
  rwa [connectionTerm_zero, zero_add, hN.operator_const_mul] at h

/-- The kernel of the operator on the slices has at least dimension two. -/
theorem two_le_finrank_ker_sliceOperator :
    2 ≤ Module.finrank ℝ (sliceOperator hN.isTwist f.isFrame).ker := by
  have h0 : IsConnection (𝓡 3) pairTwist (0 : Form N) := isConnection_zero _
  have h := (hN.exists_closedForm h0 (hN.isTwist.isNeckFrame_zero f.isFrame d d' up low)).elim
    fun v hv => le_finrank_ker_sliceOperator hN.isTwist h0
      (fun i k y => curvature_zero f.isFrame i k y) v hv.1 hv.2.1 hv.2.2
  rwa [perturbed_connectionTerm_zero] at h

variable {hκ} in
/-- **The flow when the loops change their signs.** -/
theorem boundedFlow_loopOperator (h0 : ∀ k t r, 0 ≤ κ k t r) (hκ' : IsSmallProfile κ)
    (c : Fin 2 → ℤˣ) :
    boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator hN.isTwist f.isFrame) (∑ k, hN.loopOperator hκ k)
        (∑ k, ((c k : ℤ) : ℝ) • hN.loopOperator hκ k) = Finset.card {k | c k = -1} :=
  boundedFlow_eq_card (compactResolvent_sliceOperator hN.isTwist f.isFrame)
    (fun _ => SliceTerm.operator_mem_symmOps hN.isTwist _) (hN.inner_loopOperator_nonpos h0)
    (fun _ => hN.injective_loopOperator hκ') (fun _ _ _ hc h => hN.loopOperator_eq_zero hκ' hc h)
    (fun k _ _ => hN.exists_loopOperator_eq_zero k) hN.two_le_finrank_ker_sliceOperator c

end IsFramedNeck

end FurtherProofs.PropertyP
