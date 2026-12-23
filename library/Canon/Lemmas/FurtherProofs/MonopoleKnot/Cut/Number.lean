/-
The number of zeros of an equivariant function on trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BasisSign
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.OfficialSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ParameterSign
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Number

/-!
# Numbers of zeros on trajectories

Let `f` be a function of the pairs on a slice which gauge transformations multiply by a character,
and let its zeros at time zero of trajectories be transverse.  With official signs the solutions on
the cylinder with the condition that `f` vanishes are counted as in the complex.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.cutNumber D d σ s t`: the signed count of the complex.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsCutFunction.number_eq`: solutions with a further
  parameter.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsCutFunction.number_mul_conj_eq`: solutions in a region.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold MeasureTheory MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {p : D.Slice} {χ : (D.Slice → ℂ) → ℂ}
  {τ f g : MonopoleFloer.Field D.Slice → ℂ} {m : ℤ} {s t : D.CriticalClass}

variable (D) in
/-- The signed count of the trajectories of dimension two which the section `σ` cuts out. -/
def cutNumber (d : D.OrientationData) (σ : BlownUp D.Slice → ℂ) (s t : D.CriticalClass) : ℤ :=
  signedCount (cutTrajectories D.isLocalFrameOn D.field D.perturbation σ s t) (d.IsSignOf
    (fun γ β => IsPlaneBorder D.isLocalFrameOn D.field D.perturbation σ γ β ∧ β.m = 0) s t)

/-- The field `v` is the trajectory `z` of index two, up to gauge, and `f` vanishes at time
zero. -/
private structure IsGivenBy (f : MonopoleFloer.Field D.Slice → ℂ) (s t : D.CriticalClass)
    (v : ℝ × D.Slice → PairSpace) (x y : MonopoleFloer.Field D.Slice)
    (z : ℝ → MonopoleFloer.Field D.Slice) : Prop where
  left : s.IsRepresentedBy x
  right : t.IsRepresentedBy y
  isFlowLine : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z
  flow_eq : D.flow x y = 2
  isGaugeEquivalent : IsGaugeEquivalent D.metric.cylinder v (D.pathEquiv (0, z))
  eq_zero : f (z 0) = 0

/-- Trajectories of index two on which `f` vanishes are regular solutions. -/
private theorem IsCutFunction.isRegular (h : D.IsCutFunction f g m) (hm : 2 ≤ m)
    (hD : D.IsRegular) (hτ : D.IsBasepointFactor p χ τ) (hf : D.IsEquivariantFunction χ f)
    (hg : D.IsEquivariantFunction χ g) {v : ℝ × D.Slice → PairSpace}
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsGivenBy f s t v x y z) : ((D.family Unit).problem fun _ v =>
      f (D.neck.slice v 0) * conj (g (D.neck.slice v 0))).IsRegular ((), D.pathEquiv (0, z)) := by
  have hx := hD.isNondegenerate hz.left.isMonopole
  have hy := hD.isNondegenerate hz.right.isMonopole
  have h1 := hasDimension_family (l := ()) (isCondition_mul_conj hτ hf hg Unit) hx hy
    (isAsymptotic_flowLine hz.isFlowLine hx hy)
  have h2 := hD.mem_between (Λ := Unit) (l := ()) (C := fun _ v =>
    f (D.neck.slice v 0) * conj (g (D.neck.slice v 0))) hz.left hz.right hz.isFlowLine
  refine Problem.IsRegularTo.isRegular (K := {((), D.pathEquiv (0, z))}) (k := 0) ?_
    ⟨⟨h2.1, h2.2.1, ?_⟩, rfl⟩ ?_ le_rfl
  · rintro _ ⟨-, rfl⟩ L hL - -
    exact h.surjective hD hf hg hz.left.isGenerator hz.right.isGenerator hz.isFlowLine
      (hz.flow_eq.trans_le hm) hz.eq_zero hL
  · change f (D.neck.slice (D.pathEquiv (0, z)) 0) * _ = 0
    rw [slice_pathEquiv, hz.eq_zero, zero_mul]
  · have h3 : D.flow x y + (finrank ℝ Unit : ℤ) - finrank ℝ ℂ = 0 := by
      rw [hz.flow_eq, finrank_zero_of_subsingleton, Complex.finrank_real_complex]
      rfl
    exact h3 ▸ h1

/-- The sign of a trajectory of index two on which `f` vanishes. -/
private theorem IsCutFunction.exists_sgn_eq (h : D.IsCutFunction f g m) (hm : 2 ≤ m)
    (hD : D.IsRegular) (hτ : D.IsBasepointFactor p χ τ) (hf : D.IsEquivariantFunction χ f)
    (hg : D.IsEquivariantFunction χ g) {d : D.OrientationData} {o : D.Signs} {ε : ℤ}
    (ho : D.HasOfficialCutSigns d o τ f g ε) (hi : (o.withParameter (limits s t)).IsInvariant)
    {u : (Unit × ℝ) × (ℝ × D.Slice → PairSpace)} (hu : u ∈ (D.family (Unit × ℝ)).solutions
      (withLimits D.cylinder.toEnd (limits s t))) (h0 : u.1 = ((), 0))
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsGivenBy f s t u.2 x y z) :
    ((D.family (Unit × ℝ)).problem (cutCondition f g)).IsRegular u ∧ ∃ σ : ℤ, σ ≠ 0 ∧
      (∀ σ', d.IsSignOf (fun γ β => IsPlaneBorder D.isLocalFrameOn D.field D.perturbation
        (fun c => τ c.blowDown * f c.blowDown) γ β ∧ β.m = 0) s t
          (gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field fun θ => blowUp D.frame (z θ)) σ' ↔
            σ' = σ) ∧
        (o.withParameter (limits s t)).sgn u (((D.family (Unit × ℝ)).problem
          (cutCondition f g)).linearization u) = lastSign Unit * lastSign ℂ * ε * σ := by
  have h1 := h.isRegular hm hD hτ hf hg hz
  have h2 := hD.mem_between (Λ := Unit) (l := ()) (C := fun _ v =>
    f (D.neck.slice v 0) * conj (g (D.neck.slice v 0))) hz.left hz.right hz.isFlowLine
  have hv : ((), D.pathEquiv (0, z)) ∈ (D.family Unit).solutions
      (withLimits D.cylinder.toEnd (limits s t)) :=
    ⟨⟨h2.1, h2.2.1, rfl⟩, (between_eq s t).subset h2.2.2⟩
  have hx := hD.isNondegenerate hz.left.isMonopole
  have hy := hD.isNondegenerate hz.right.isMonopole
  have hg0 : 0 < ‖g (z 0)‖ ^ 2 := pow_pos (norm_pos_iff.2 (h.ne_zero
    ⟨x, y, z, hz.left.isGenerator, hz.right.isGenerator, hz.isFlowLine, hz.flow_eq.trans_le hm, rfl⟩
      hz.eq_zero)) 2
  have h3 := isLinearization_cutCondition h1.choose_spec.1 hf hg
    (isSmoothField_slice hz.isFlowLine.smooth 0) hz.eq_zero
  have h4 := (isInvertible_withParameter_iff hg0.ne').2 h1.choose_spec.2
  have h5 := hi.sgn_eq (isCondition_cutCondition hτ hf hg) (z := (((), 0), D.pathEquiv (0, z)))
    (w := u) ⟨⟨h2.1, h2.2.1, rfl⟩, hv.2⟩ hu h0.symm
      (D.spinc.theory.equivalence.symm hz.isGaugeEquivalent) ⟨_, h3, h4⟩
  have h6 := SpincBundle.Family.fst_comp_eq_fieldOperator h1.choose_spec.1 h2.1
  have h7 := ho hz.isFlowLine hz.left hz.right hz.flow_eq hz.eq_zero
  have h8 := h7.choose_spec.2 _ h1.choose_spec.1 h1.choose_spec.2
  have h9 := (o.sgn_withParameter hv h6 h1.choose_spec.2 hg0).trans
    (congrArg (lastSign Unit * lastSign ℂ * ·) h8)
  have h10 := congrArg ((o.withParameter (limits s t)).sgn (Ψ := ℂ × ℝ)
    (((), 0), D.pathEquiv (0, z))) h3.linearization_eq
  exact ⟨h5.1, h7.choose, right_ne_zero_of_mul (h8.symm.trans_ne (sgn_ne_zero (o (limits s t))
    hv h6 h1.choose_spec.2)), h7.choose_spec.1, h5.2.symm.trans (h10.trans (h9.trans
      (mul_assoc _ _ _).symm))⟩

/-- Regular solutions are trajectories of index two on which `f` vanishes. -/
private theorem IsCutFunction.exists_isGivenBy (h : D.IsCutFunction f g m) (hm : 2 ≤ m)
    (hD : D.IsRegular) (hC : D.spinc.theory.IsCondition (cutCondition f g))
    {u : (Unit × ℝ) × (ℝ × D.Slice → PairSpace)}
    (hu : ((D.family (Unit × ℝ)).problem (cutCondition f g)).IsSolution u)
    (hu' : u.2 ∈ withLimits D.cylinder.toEnd (limits s t))
    (hr : ((D.family (Unit × ℝ)).problem (cutCondition f g)).IsRegular u) :
    u.1 = ((), 0) ∧ ∃ x y z, IsGivenBy f s t u.2 x y z := by
  obtain ⟨x, y, z, hx, hy, hz, huz⟩ := hD.exists_isFlowLine (a := s) (b := t) hu.isField
    hu.equation_eq_zero ((between_eq s t).superset hu')
  obtain ⟨h1, h2, h3⟩ := h.eq_zero hD hC hu hr.hasDimension ((zero_add _).trans_le hm)
    hx.isGenerator hy.isGenerator hz huz
  exact ⟨h1, x, y, z, hx, hy, hz, h2, huz, h3⟩

section Orbits

variable {v v' : ℝ × D.Slice → PairSpace} {x y x' y' : MonopoleFloer.Field D.Slice}
  {z z' : ℝ → MonopoleFloer.Field D.Slice} (hz : IsGivenBy f s t v x y z)

include hz

/-- These trajectories are counted in the complex. -/
private theorem IsGivenBy.mem_cutTrajectories (hD : D.IsRegular)
    (τ : MonopoleFloer.Field D.Slice → ℂ) :
    gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field (fun θ => blowUp D.frame (z θ)) ∈
      cutTrajectories D.isLocalFrameOn D.field D.perturbation
        (fun c => τ c.blowDown * f c.blowDown) s t := by
  have hx := hz.left.isGenerator
  refine ⟨_, isTrajectory_iff.2 ⟨x, y, z, hz.left, hz.right, hz.isFlowLine, rfl⟩,
    (hD.hasDimension_iff hx hz.right.isGenerator hz.isFlowLine).2 hz.flow_eq.symm, ?_, rfl⟩
  beta_reduce
  rw [blowDown_blowUp D.isLocalFrameOn (isSmoothField_slice hz.isFlowLine.smooth 0)
    (hz.isFlowLine.spinor_ne_zero D.contMDiff_field D.field_ne_zero D.isTame hx.spinor_ne_zero 0),
    hz.eq_zero, mul_zero]

/-- Gauge equivalent solutions belong to the same trajectory. -/
private theorem IsGivenBy.gaugeOrbit_eq_iff (hz' : IsGivenBy f s t v' x' y' z') :
    gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field (fun θ => blowUp D.frame (z θ)) =
        gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field (fun θ => blowUp D.frame (z' θ)) ↔
      IsGaugeEquivalent D.metric.cylinder v v' := by
  have h1 := gaugeOrbit_blowUp_eq_iff D.contMDiff_field D.field_ne_zero D.isTame hz.isFlowLine
    hz.left.isMonopole.spinor_ne_zero hz'.isFlowLine hz'.left.isMonopole.spinor_ne_zero
  have h2 := D.spinc.theory.equivalence
  refine h1.trans (.trans ?_ (D.isGaugeEquivalent_pathEquiv_iff (z := z) (z' := z') |>.symm.trans
    ⟨fun h => ?_, fun h => ?_⟩))
  · simp only [eq_comm]
  · exact h2.trans hz.isGaugeEquivalent (h2.trans h (h2.symm hz'.isGaugeEquivalent))
  · exact h2.trans (h2.symm hz.isGaugeEquivalent) (h2.trans h hz'.isGaugeEquivalent)

end Orbits

/-- Each trajectory which is counted in the complex is a solution. -/
private theorem exists_mem_solutions (hD : D.IsRegular) (hτ : D.IsBasepointFactor p χ τ)
    {O : Set (ℝ → BlownUp D.Slice)}
    (hO : O ∈ cutTrajectories D.isLocalFrameOn D.field D.perturbation
      (fun c => τ c.blowDown * f c.blowDown) s t) : ∃ x y z,
        ((D.family (Unit × ℝ)).problem (cutCondition f g)).IsSolution
          (((), 0), D.pathEquiv (0, z)) ∧
        D.pathEquiv (0, z) ∈ withLimits D.cylinder.toEnd (limits s t) ∧
        IsGivenBy f s t (D.pathEquiv (0, z)) x y z ∧
        gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field (fun θ => blowUp D.frame (z θ)) = O := by
  obtain ⟨γ, hγ, hγ2, hγ0, rfl⟩ := hO
  obtain ⟨x, y, z, hxs, hyt, hz, rfl⟩ := isTrajectory_iff.1 hγ
  have hx := hxs.isGenerator
  beta_reduce at hγ0
  rw [blowDown_blowUp D.isLocalFrameOn (isSmoothField_slice hz.smooth 0)
    (hz.spinor_ne_zero D.contMDiff_field D.field_ne_zero D.isTame hx.spinor_ne_zero 0)] at hγ0
  have h0 : f (z 0) = 0 := (mul_eq_zero.1 hγ0).resolve_left fun h => by
    simpa [h] using hτ.norm_eq_one (z 0)
  have h1 := hD.mem_between (Λ := Unit × ℝ) (C := cutCondition f g) (l := ((), 0)) hxs hyt hz
  refine ⟨x, y, z, ⟨h1.1, h1.2.1, ?_⟩, (between_eq s t).subset h1.2.2, ⟨hxs, hyt, hz,
    ((hD.hasDimension_iff hx hyt.isGenerator hz).1 hγ2).symm,
      D.spinc.theory.equivalence.refl _, h0⟩, rfl⟩
  change cutCondition f g ((), 0) (D.pathEquiv (0, z)) = 0
  rw [cutCondition, slice_pathEquiv, h0]
  simp [zeroPair]

/-- **The zeros of `f` on trajectories** are counted as in the complex, up to a sign. -/
theorem IsCutFunction.number_eq (h : D.IsCutFunction f g m) (hm : 2 ≤ m) (hD : D.IsRegular)
    (hτ : D.IsBasepointFactor p χ τ) (hf : D.IsEquivariantFunction χ f)
    (hg : D.IsEquivariantFunction χ g) {d : D.OrientationData} {o : D.Signs} {ε : ℤ}
    (ho : D.HasOfficialCutSigns d o τ f g ε) (hi : ∀ x, (o.withParameter x).IsInvariant)
    {U : Set (Unit × ℝ)} (hU : ((), 0) ∈ U) (s t : D.CriticalClass) :
    ((D.family (Unit × ℝ)).problem (cutCondition f g)).number
      {u | u.2 ∈ withLimits D.cylinder.toEnd (limits s t) ∧ u.1 ∈ U}
        (o.withParameter (limits s t)).sgn = lastSign Unit * lastSign ℂ * ε *
          D.cutNumber d (fun c => τ c.blowDown * f c.blowDown) s t := by
  classical
  let P := (D.family (Unit × ℝ)).problem (cutCondition f g)
  let K := {u : (Unit × ℝ) × (ℝ × D.Slice → PairSpace) |
    u.2 ∈ withLimits D.cylinder.toEnd (limits s t) ∧ u.1 ∈ U}
  have h1 (q : Quotient (P.setoid K)) (hq : P.IsRegular q.out.1) := h.exists_isGivenBy hm hD
    (isCondition_cutCondition hτ hf hg) q.out.2.1 q.out.2.2.1 hq
  choose! hq0 x y z hz using h1
  have h2 (q : Quotient (P.setoid K)) (hq : q.out.1.1 = ((), 0)) {x y z}
      (hz : IsGivenBy f s t q.out.1.2 x y z) := h.exists_sgn_eq hm hD hτ hf hg ho
    (hi (limits s t)) ⟨⟨q.out.2.1.isField, q.out.2.1.equation_eq_zero, rfl⟩, q.out.2.2.1⟩ hq hz
  have h3 : BijOn (fun q => gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field
      fun θ => blowUp D.frame (z q θ)) {q : Quotient (P.setoid K) | P.IsRegular q.out.1}
        (cutTrajectories D.isLocalFrameOn D.field D.perturbation
          (fun c => τ c.blowDown * f c.blowDown) s t) := by
    refine ⟨fun q hq => (hz q hq).mem_cutTrajectories hD τ, fun q hq q' hq' he =>
      Quotient.out_equiv_out.1 ⟨(hq0 q hq).trans (hq0 q' hq').symm,
        ((hz q hq).gaugeOrbit_eq_iff (hz q' hq')).1 he⟩, fun O hO => ?_⟩
    obtain ⟨x', y', z', hs, hs', hz', rfl⟩ := exists_mem_solutions (g := g) hD hτ hO
    let q : Quotient (P.setoid K) := ⟦⟨_, hs, hs', hU⟩⟧
    have h4 := Quotient.mk_out (s := P.setoid K) ⟨_, hs, hs', hU⟩
    have h5 := (h2 q h4.1 { hz' with isGaugeEquivalent := h4.2 }).1
    exact ⟨q, h5, ((hz q h5).gaugeOrbit_eq_iff hz').2 h4.2⟩
  exact finsum_eq_mul_signedCount h3 fun q hq => (h2 q (hq0 q hq) (hz q hq)).2

section Factor

/-- Multiplication of the conditions by a number. -/
private def factorEquiv {c : ℂ} (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc)).restrictScalars ℝ

/-- The operator `L` with conditions multiplied by `c * c`. -/
private abbrev withSquare {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y × ℂ) {c : ℂ} (hc : c ≠ 0) :
    X →L[ℝ] Y × ℂ :=
  (ContinuousLinearMap.id ℝ Y).prodMap (factorEquiv hc : ℂ →L[ℝ] ℂ) ∘L
    (ContinuousLinearMap.id ℝ Y).prodMap (factorEquiv hc : ℂ →L[ℝ] ℂ) ∘L L

/-- A square does not change the sign. -/
private theorem signOf_withSquare {X Y Λ Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [TopologicalSpace Z]
    {D : Z → X →L[ℝ] Y} (o : InstantonKnot.Orientation D) {z : Z} {L : Λ × X →L[ℝ] Y × ℂ}
    (hz : .fst ℝ Y ℂ ∘L L ∘L .inr ℝ Λ X = D z) (hL : L.IsInvertible) {c : ℂ} (hc : c ≠ 0) :
    (withSquare L hc).IsInvertible ∧ o.signOf z (withSquare L hc) = o.signOf z L := by
  let s := basisSign (.refl ℝ Λ) * basisSign (factorEquiv hc)
  have h1 {L : Λ × X →L[ℝ] Y × ℂ} (hz : .fst ℝ Y ℂ ∘L L ∘L .inr ℝ Λ X = D z)
      (hL : L.IsInvertible) : o.signOf z ((ContinuousLinearMap.id ℝ Y).prodMap
        (factorEquiv hc : ℂ →L[ℝ] ℂ) ∘L L) = s * o.signOf z L :=
    o.signOf_comp_equiv hz hL (.refl ℝ Λ) (factorEquiv hc)
  have h2 : ((ContinuousLinearMap.id ℝ Y).prodMap
      (factorEquiv hc : ℂ →L[ℝ] ℂ)).IsInvertible := (isInvertible_id Y).prodMap ⟨_, rfl⟩
  have hs : s * s = 1 := by
    linear_combination basisSign (factorEquiv hc) ^ 2 * basisSign_mul_self (.refl ℝ Λ) +
      basisSign_mul_self (factorEquiv hc)
  refine ⟨h2.comp (h2.comp hL), (h1 (L := (ContinuousLinearMap.id ℝ Y).prodMap
    (factorEquiv hc : ℂ →L[ℝ] ℂ) ∘L L) hz (h2.comp hL)).trans ?_⟩
  rw [h1 hz hL, ← mul_assoc, hs, one_mul]

variable {g' : MonopoleFloer.Field D.Slice → ℂ} {z : ℝ → MonopoleFloer.Field D.Slice}

/-- The linearised problem at a zero of `f` if `g` is replaced by another function. -/
private theorem isLinearization_mul_conj (hf : D.IsEquivariantFunction χ f)
    (hg : D.IsEquivariantFunction χ g) (hg' : D.IsEquivariantFunction χ g')
    (hz : IsSmoothField (z 0)) (h0 : f (z 0) = 0) {c : ℂ} (hc : c ≠ 0)
    (hgc : conj (g' (z 0)) = conj (g (z 0)) * (c * c)) {L}
    (hL : ((D.family Unit).problem fun _ v => f (D.neck.slice v 0) *
      conj (g (D.neck.slice v 0))).IsLinearization ((), D.pathEquiv (0, z)) L) :
    ((D.family Unit).problem fun _ v => f (D.neck.slice v 0) *
      conj (g' (D.neck.slice v 0))).IsLinearization ((), D.pathEquiv (0, z)) (withSquare L hc) := by
  intro l J w hJ
  obtain ⟨⟨b, κ⟩, rfl⟩ := D.pathEquiv.surjective w
  have hκ := isSmoothField_slice (isSmooth_path.1 hJ.isSmooth).2 0
  refine ⟨(hL l J _ hJ).1, ?_⟩
  have h1 := (hf.differentiable hz hκ 0).hasDerivAt.mul
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hg'.differentiable hz hκ 0).hasDerivAt)
  have h2 := linearization_apply_snd hL hf hg hz h0 hκ hJ
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · refine Eq.trans ?_ (congrArg (· * c * c) h2).symm
    simp [h0, hgc, mul_assoc]
  · refine congrArg (fun x => f x * conj (g' x)) ((D.neck.slice_add_smul _ _ s 0).trans ?_)
    exact congrArg₂ (· + s • ·) (slice_pathEquiv 0 z 0) (slice_pathEquiv b κ 0)

/-- The sign of a trajectory of index two on which `f` vanishes, with another function `g`. -/
private theorem IsCutFunction.exists_sgn_eq_mul (h : D.IsCutFunction f g m) (hm : 2 ≤ m)
    (hD : D.IsRegular) (hτ : D.IsBasepointFactor p χ τ) (hf : D.IsEquivariantFunction χ f)
    (hg : D.IsEquivariantFunction χ g) (hg' : D.IsEquivariantFunction χ g') {d : D.OrientationData}
    {o : D.Signs} {ε : ℤ} (ho : D.HasOfficialCutSigns d o τ f g ε)
    (hi : (o (limits s t)).IsInvariant) {v : ℝ × D.Slice → PairSpace}
    {x y : MonopoleFloer.Field D.Slice} (hz : IsGivenBy f s t v x y z) (hg0 : g' (z 0) ≠ 0)
    (hv : ((), v) ∈ (D.family Unit).solutions (withLimits D.cylinder.toEnd (limits s t))) :
    let P := (D.family Unit).problem fun _ v => f (D.neck.slice v 0) * conj (g' (D.neck.slice v 0))
    P.IsRegular ((), v) ∧ ∃ σ : ℤ, σ ≠ 0 ∧
      (∀ σ', d.IsSignOf (fun γ β => IsPlaneBorder D.isLocalFrameOn D.field D.perturbation
        (fun c => τ c.blowDown * f c.blowDown) γ β ∧ β.m = 0) s t
          (gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field fun θ => blowUp D.frame (z θ)) σ' ↔
            σ' = σ) ∧ (o (limits s t)).sgn ((), v) (P.linearization ((), v)) = ε * σ := by
  intro P
  obtain ⟨L, hL, hLi⟩ := h.isRegular hm hD hτ hf hg hz
  have hg1 : g (z 0) ≠ 0 := h.ne_zero
    ⟨x, y, z, hz.left.isGenerator, hz.right.isGenerator, hz.isFlowLine, hz.flow_eq.trans_le hm, rfl⟩
      hz.eq_zero
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self (conj (g' (z 0)) / conj (g (z 0)))
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [hg0, hg1] at hc
  have hL' := isLinearization_mul_conj hf hg hg' (isSmoothField_slice hz.isFlowLine.smooth 0)
    hz.eq_zero hc0 (by rw [← hc, mul_div_cancel₀ _ ((map_ne_zero _).2 hg1)]) hL
  have h2 := hD.mem_between (Λ := Unit) (l := ()) (C := fun _ _ => ()) hz.left hz.right
    hz.isFlowLine
  have hv' : ((), D.pathEquiv (0, z)) ∈ (D.family Unit).solutions
      (withLimits D.cylinder.toEnd (limits s t)) :=
    ⟨⟨h2.1, h2.2.1, rfl⟩, (between_eq s t).subset h2.2.2⟩
  have h6 := SpincBundle.Family.fst_comp_eq_fieldOperator hL h2.1
  obtain ⟨σ, hσ, h7⟩ := ho hz.isFlowLine hz.left hz.right hz.flow_eq hz.eq_zero
  have h8 := h7 L hL hLi
  have h9 := signOf_withSquare (o (limits s t)) (z := ⟨((), D.pathEquiv (0, z)), hv'⟩) h6 hLi hc0
  obtain ⟨h10, h11⟩ := hi.sgn_eq (isCondition_mul_conj hτ hf hg' Unit) hv' hv rfl
    (D.spinc.theory.equivalence.symm hz.isGaugeEquivalent) ⟨_, hL', h9.1⟩
  refine ⟨h10, σ, right_ne_zero_of_mul (h8.symm.trans_ne (sgn_ne_zero (o (limits s t)) hv' h6 hLi)),
    hσ, h11.symm.trans ?_⟩
  have h12 (A : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × ℂ) :
      (o (limits s t)).sgn ((), D.pathEquiv (0, z)) A =
        (o (limits s t)).signOf ⟨((), D.pathEquiv (0, z)), hv'⟩ A := dif_pos hv'
  rw [hL'.linearization_eq, ← h8]
  exact (h12 _).trans (h9.2.trans (h12 L).symm)

/-- **The zeros of `f` on trajectories** are the solutions with the condition `f * conj g'` in a
region which contains them, if `g'` does not vanish there. -/
theorem IsCutFunction.number_mul_conj_eq (h : D.IsCutFunction f g m) (hm : 2 ≤ m)
    (hD : D.IsRegular) (hτ : D.IsBasepointFactor p χ τ) (hf : D.IsEquivariantFunction χ f)
    (hg : D.IsEquivariantFunction χ g) (hg' : D.IsEquivariantFunction χ g') {d : D.OrientationData}
    {o : D.Signs} {ε : ℤ} (ho : D.HasOfficialCutSigns d o τ f g ε)
    (hi : (o (limits s t)).IsInvariant) {b : (ℝ × D.Slice → PairSpace) → ℝ}
    (hb : D.spinc.theory.IsCondition fun _ : Unit => b)
    (hgb : ∀ {z}, D.IsTrajectoryOfIndex s t 2 z → (b (D.pathEquiv (0, z)) < 0 → g' (z 0) ≠ 0) ∧
      (f (z 0) = 0 → b (D.pathEquiv (0, z)) < 0)) :
    let P := (D.family Unit).problem fun _ v => f (D.neck.slice v 0) * conj (g' (D.neck.slice v 0))
    (∀ {z}, D.IsTrajectoryOfIndex s t 2 z → f (z 0) = 0 → P.IsRegular ((), D.pathEquiv (0, z))) ∧
      P.number {u | u.2 ∈ withLimits D.cylinder.toEnd (limits s t) ∧ b u.2 < 0}
        (o (limits s t)).sgn = ε * D.cutNumber d (fun c => τ c.blowDown * f c.blowDown) s t := by
  classical
  intro P
  let K := {u : Unit × (ℝ × D.Slice → PairSpace) |
    u.2 ∈ withLimits D.cylinder.toEnd (limits s t) ∧ b u.2 < 0}
  have hC : D.spinc.theory.IsCondition fun (_ : Unit) v =>
    f (D.neck.slice v 0) * conj (g' (D.neck.slice v 0)) := isCondition_mul_conj hτ hf hg' Unit
  have h1 (q : Quotient (P.setoid K)) (hq : P.IsRegular q.out.1) :
      ∃ x y z, IsGivenBy f s t q.out.1.2 x y z ∧ g' (z 0) ≠ 0 := by
    obtain ⟨hu, hs, hbu⟩ := q.out.2
    obtain ⟨x, y, z, hx, hy, hz, huz⟩ := hD.exists_isFlowLine (a := s) (b := t) hu.isField
      hu.equation_eq_zero ((between_eq s t).superset hs)
    have hx' := hD.isNondegenerate hx.isMonopole
    have hy' := hD.isNondegenerate hy.isMonopole
    have h1 := dimension_eq (((D.family Unit).isGaugeInvariant_problem hC).hasDimension hu.isField
      (isField_flowLine hz hx' hy') huz hq.hasDimension)
        (hasDimension_family (l := ()) hC hx' hy' (isAsymptotic_flowLine hz hx' hy'))
    rw [finrank_zero_of_subsingleton, Complex.finrank_real_complex] at h1
    have h2 : D.flow x y = 2 := by
      push_cast at h1
      linarith
    have h3 := (hgb ⟨x, y, hx, hy, hz, h2⟩).1
      ((hb.eq_of_isGaugeEquivalent () hu.isField huz).symm.trans_lt hbu)
    have h4 : f (D.neck.slice (D.pathEquiv (0, z)) 0) *
        conj (g' (D.neck.slice (D.pathEquiv (0, z)) 0)) = 0 :=
      (hC.eq_of_isGaugeEquivalent () hu.isField huz).symm.trans hu.condition_eq_zero
    rw [slice_pathEquiv] at h4
    exact ⟨x, y, z, ⟨hx, hy, hz, h2, huz,
      (mul_eq_zero.1 h4).resolve_right ((map_ne_zero _).2 h3)⟩, h3⟩
  choose! x y z hz hz0 using h1
  have h2 (q : Quotient (P.setoid K)) {x y z} (hz : IsGivenBy f s t q.out.1.2 x y z)
      (hz0 : g' (z 0) ≠ 0) := h.exists_sgn_eq_mul hm hD hτ hf hg hg' ho hi hz hz0
        ⟨⟨q.out.2.1.isField, q.out.2.1.equation_eq_zero, rfl⟩, q.out.2.2.1⟩
  have h3 {x y z} (hz : IsGivenBy f s t (D.pathEquiv (0, z)) x y z) :
      ((), D.pathEquiv (0, z)) ∈ P.solutions K ∧ g' (z 0) ≠ 0 := by
    have h1 := hD.mem_between (Λ := Unit) (l := ()) (C := fun _ v =>
      f (D.neck.slice v 0) * conj (g' (D.neck.slice v 0))) hz.left hz.right hz.isFlowLine
    have h2 := hgb ⟨x, y, hz.left, hz.right, hz.isFlowLine, hz.flow_eq⟩
    refine ⟨⟨⟨h1.1, h1.2.1, ?_⟩, (between_eq s t).subset h1.2.2, h2.2 hz.eq_zero⟩,
      h2.1 (h2.2 hz.eq_zero)⟩
    change f (D.neck.slice (D.pathEquiv (0, z)) 0) * _ = 0
    rw [slice_pathEquiv, hz.eq_zero, zero_mul]
  have h4 : BijOn (fun q => gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field
      fun θ => blowUp D.frame (z q θ)) {q : Quotient (P.setoid K) | P.IsRegular q.out.1}
        (cutTrajectories D.isLocalFrameOn D.field D.perturbation
          (fun c => τ c.blowDown * f c.blowDown) s t) := by
    refine ⟨fun q hq => (hz q hq).mem_cutTrajectories hD τ, fun q hq q' hq' he =>
      Quotient.out_equiv_out.1 ⟨rfl, ((hz q hq).gaugeOrbit_eq_iff (hz q' hq')).1 he⟩,
        fun O hO => ?_⟩
    obtain ⟨x', y', z', -, -, hz', rfl⟩ := exists_mem_solutions (g := g) hD hτ hO
    let q : Quotient (P.setoid K) := ⟦⟨_, (h3 hz').1⟩⟧
    have h5 := Quotient.mk_out (s := P.setoid K) ⟨_, (h3 hz').1⟩
    have h6 := (h2 q { hz' with isGaugeEquivalent := h5.2 } (h3 hz').2).1
    exact ⟨q, h6, ((hz q h6).gaugeOrbit_eq_iff hz').2 h5.2⟩
  refine ⟨fun {z} ⟨x, y, hx, hy, hz, h5⟩ h0 => ?_,
    finsum_eq_mul_signedCount h4 fun q hq => (h2 q (hz q hq) (hz0 q hq)).2⟩
  have h6 : IsGivenBy f s t (D.pathEquiv (0, z)) x y z :=
    ⟨hx, hy, hz, h5, D.spinc.theory.equivalence.refl _, h0⟩
  obtain ⟨⟨h7, h8⟩, h9⟩ := h3 h6
  exact (h.exists_sgn_eq_mul hm hD hτ hf hg hg' ho hi h6 h9
    ⟨⟨h7.isField, h7.equation_eq_zero, rfl⟩, h8.1⟩).1

end Factor

end FurtherProofs.MonopoleKnot.SliceDatum
