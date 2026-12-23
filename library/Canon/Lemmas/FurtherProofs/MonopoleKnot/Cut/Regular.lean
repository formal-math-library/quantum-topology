/-
The trajectories on which an equivariant function vanishes at time zero are regular.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.CylinderEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Linearization
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.EquivariantDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Kernel

/-!
# Zeros of equivariant functions on trajectories

Let `f` be a function of the pairs on a slice which gauge transformations multiply by a character,
and let its zeros at time zero of trajectories be transverse.  Then these trajectories are regular
solutions of the Seiberg-Witten equations on the cylinder with the condition that `f` vanishes.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsCutFunction D f g m`: the zeros of `f` on trajectories
  of dimension at most `m` are transverse, and `g` does not vanish there.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsCutFunction.surjective`: the linearised equations.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsCutFunction.exists_isFlowLine`: the solutions.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsCutFunction.isRegularOver`: the solutions are regular.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold MeasureTheory MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

/-- The trajectories in moduli spaces of dimension at most `m` meet the zeros of `f` at time zero
transversely, and `g` does not vanish there. -/
structure IsCutFunction (D : SliceDatum) (f g : MonopoleFloer.Field D.Slice → ℂ) (m : ℤ) :
    Prop where
  ne_zero {c : MonopoleFloer.Field D.Slice} : D.IsOnTrajectory m c → f c = 0 → g c ≠ 0
  exists_deriv_eq {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (a : ℂ) : D.IsGenerator x → D.IsGenerator y →
    IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z → D.flow x y ≤ m → f (z 0) = 0 →
      ∃ h, DecaysBetween D.isLocalFrameOn D.field x y h ∧
        pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0 ∧
          deriv (fun s : ℝ => f (z 0 + s • h 0)) 0 = a

/-- An operator with one more complex condition is onto if this condition is so on the kernel. -/
private theorem surjective_of_exists {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : Unit × X →L[ℝ] Y × ℂ} {A : X →L[ℝ] Y}
    (hA : Function.Surjective A) (h1 : ∀ J, (L ((), J)).1 = A J)
    (h2 : ∀ a, ∃ J, A J = 0 ∧ (L ((), J)).2 = a) : Function.Surjective L := by
  rintro ⟨y, a⟩
  obtain ⟨J, hJ⟩ := hA y
  obtain ⟨K, hK, hK'⟩ := h2 (a - (L ((), J)).2)
  refine ⟨((), J) + ((), K), ?_⟩
  rw [map_add]
  exact Prod.ext (by simp [h1, hJ, hK]) (by simp [hK'])

/-- An operator with a further parameter is onto. -/
theorem surjective_withParameter {X Y Λ Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {L : Λ × X →L[ℝ] Y × Φ} {c : ℝ} (hc : c ≠ 0)
    (hL : Function.Surjective L) : Function.Surjective (withParameter L c) := by
  rintro ⟨y, a, b⟩
  obtain ⟨x, hx⟩ := hL (y, a)
  refine ⟨((x.1, b / c), x.2), (withParameter_apply _).trans ?_⟩
  rw [hx, mul_div_cancel₀ b hc]

variable {D : SliceDatum} {p : D.Slice} {χ : (D.Slice → ℂ) → ℂ}
  {τ f g : MonopoleFloer.Field D.Slice → ℂ} {m : ℤ}

/-- At a zero of `f` the derivative of `f` along a variation is that along its gauge transform. -/
private theorem deriv_eq_of_eq_add (hf : D.IsEquivariantFunction χ f)
    {x κ w : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (h0 : f x = 0)
    (hκ : IsSmoothField κ) {F : D.Slice → ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F)
    (hw : w = κ + orbitDirection D.isLocalFrameOn D.field x F) :
    deriv (fun s : ℝ => f (x + s • κ)) 0 = deriv (fun s : ℝ => f (x + s • w)) 0 := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  rw [hw, deriv_add_of_contDiff hf.contDiff hx hκ (isSmoothField_orbitDirection hF hn hx),
    hf.deriv_orbitDirection hx h0 hF, add_zero]

/-- The condition on elements of a kernel. -/
private theorem exists_linearization_eq {z w : ℝ → MonopoleFloer.Field D.Slice}
    {A : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (h : ∃ (J : D.spinc.pairs.jets) (c : ℝ → D.Slice → ℝ) (κ : ℝ → MonopoleFloer.Field D.Slice)
      (F : ℝ → D.Slice → ℝ), FarTopology.InstantonClosed.IsSmoothFamily F ∧
        D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ)) ∧ A J = 0 ∧
          ∀ t, w t = κ t + orbitDirection D.isLocalFrameOn D.field (z t) (F t))
    (hf : D.IsEquivariantFunction χ f) (hg : D.IsEquivariantFunction χ g)
    (hz : IsSmoothField (z 0)) (h0 : f (z 0) = 0) (hg0 : g (z 0) ≠ 0)
    {L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × ℂ}
    (hL : ((D.family Unit).problem fun _ v => f (D.neck.slice v 0) *
      conj (g (D.neck.slice v 0))).IsLinearization ((), D.pathEquiv (0, z)) L) {a : ℂ}
    (ha : deriv (fun s : ℝ => f (z 0 + s • w 0)) 0 = a / conj (g (z 0))) :
    ∃ J, A J = 0 ∧ (L ((), J)).2 = a := by
  obtain ⟨J, c, κ, F, hF, hJ, hJ0, hwκ⟩ := h
  have hκ := isSmoothField_slice (isSmooth_path.1 hJ.isSmooth).2 0
  refine ⟨J, hJ0, (linearization_apply_snd hL hf hg hz h0 hκ hJ).trans ?_⟩
  rw [deriv_eq_of_eq_add hf hz h0 hκ (FarTopology.InstantonClosed.contMDiff_slice hF 0) (hwκ 0), ha,
    div_mul_cancel₀ _ ((map_ne_zero _).2 hg0)]

namespace IsCutFunction

variable (h : D.IsCutFunction f g m) (hD : D.IsRegular)

section Surjective

variable (hf : D.IsEquivariantFunction χ f) (hg : D.IsEquivariantFunction χ g)
  {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
  (hx : D.IsGenerator x) (hy : D.IsGenerator y)
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (hm : D.flow x y ≤ m)
  (h0 : f (z 0) = 0)

include h hD hf hg hx hy hz hm h0

/-- **The condition is transverse** at the zeros of `f` on trajectories of small dimension. -/
theorem surjective {L : Unit × D.spinc.pairs.jets →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × ℂ}
    (hL : ((D.family Unit).problem fun _ v => f (D.neck.slice v 0) *
      conj (g (D.neck.slice v 0))).IsLinearization ((), D.pathEquiv (0, z)) L) :
    Function.Surjective L := by
  have hg0 : g (z 0) ≠ 0 := h.ne_zero ⟨x, y, z, hx, hy, hz, hm, rfl⟩ h0
  have h1 := surjective_operator hz hx hy hD.hasRegularLines
  have hx' := hD.isNondegenerate hx.1
  have hy' := hD.isNondegenerate hy.1
  have h2 := fst_linearization_apply hx' hy' (isAsymptotic_flowLine hz hx' hy') hL
  choose w hw hw0 hwa using fun a => h.exists_deriv_eq (a / conj (g (z 0))) hx hy hz hm h0
  have h3 (a : ℂ) : ∃ J, D.operator (D.pathEquiv (0, z)) J = 0 ∧ (L ((), J)).2 = a := by
    have h5 := exists_operator_eq_zero hD.hasRegularLines hx hy hz (hw a) (hw0 a)
    exact exists_linearization_eq (A := D.operator (D.pathEquiv (0, z)))
      h5 hf hg (isSmoothField_slice hz.smooth 0) h0 hg0 hL (hwa a)
  exact surjective_of_exists (A := D.operator (D.pathEquiv (0, z))) h1 h2 h3

/-- The conditions with the further parameter are transverse, too. -/
private theorem surjective_cutCondition (hτ : D.IsBasepointFactor p χ τ)
    {L : (Unit × ℝ) × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × ℂ × ℝ}
    (hL : ((D.family (Unit × ℝ)).problem (cutCondition f g)).IsLinearization
      (((), 0), D.pathEquiv (0, z)) L) : Function.Surjective L := by
  have hx' := hD.isNondegenerate hx.1
  have hy' := hD.isNondegenerate hy.1
  obtain ⟨L', hL', -⟩ := hasDimension_family (l := ()) (isCondition_mul_conj hτ hf hg Unit) hx' hy'
    (isAsymptotic_flowLine hz hx' hy')
  have hg0 : g (z 0) ≠ 0 := h.ne_zero ⟨x, y, z, hx, hy, hz, hm, rfl⟩ h0
  rw [hL.eq (isLinearization_cutCondition hL' hf hg (isSmoothField_slice hz.smooth 0) h0)]
  exact surjective_withParameter (pow_ne_zero 2 (norm_ne_zero_iff.2 hg0))
    (h.surjective hD hf hg hx hy hz hm h0 hL')

end Surjective

end IsCutFunction

/-- Solutions with given limits on the cylinder are flow lines up to gauge. -/
theorem IsRegular.exists_isFlowLine_of_mem_withLimits (hD : D.IsRegular) {Λ Φ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {C : Λ → (ℝ × D.Slice → PairSpace) → Φ} {u : Λ × (ℝ × D.Slice → PairSpace)}
    {s : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D) k).CriticalClass}
    (hu : ((D.family Λ).problem C).IsSolution u) (hs : u.2 ∈ withLimits D.cylinder.toEnd s) :
    ∃ x y z, D.IsGenerator x ∧ D.IsGenerator y ∧
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z ∧
        IsGaugeEquivalent D.metric.cylinder u.2 (D.pathEquiv (0, z)) := by
  have h1 : ∃ a b : D.CriticalClass, u.2 ∈ D.cylinder.between (fun _ => a) fun _ => b := by
    refine ⟨s (.inl ()), s (.inr ()), (congrArg (fun a => u.2 ∈ withLimits D.cylinder.toEnd a)
      (funext fun k => ?_)).mp hs⟩
    rcases k with k | k <;> rfl
  obtain ⟨a, b, hab⟩ := h1
  obtain ⟨x, y, z, hx, hy, hz, h⟩ := hD.exists_isFlowLine hu.isField hu.equation_eq_zero hab
  exact ⟨x, y, z, hx.isGenerator, hy.isGenerator, hz, h⟩

/-- The linearised problem at a gauge transform is onto, too. -/
theorem surjective_of_isGaugeEquivalent {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem D.spinc.theory Λ Φ}
    (hP : IsGaugeInvariant P) {l : Λ} {u v : ℝ × D.Slice → PairSpace}
    (hu : D.spinc.theory.IsField u) (hv : D.spinc.theory.IsField v)
    (h : IsGaugeEquivalent D.metric.cylinder u v)
    {L : Λ × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × Φ}
    (hL : P.IsLinearization (l, u) L)
    (h' : ∀ L', P.IsLinearization (l, v) L' → Function.Surjective L') : Function.Surjective L := by
  obtain ⟨g, rfl⟩ := exists_turn_eq hu hv h
  let a := (turnLp (T := D.metric.cylinder) g).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ)
  let b := ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr (turnJets D.spinc g)).symm
  have h1 : Function.Surjective (a ∘ L ∘ b) := h' _ (hP.isLinearization hu g hL)
  exact (h1.of_comp_left a.injective).of_comp

/-- The dimension of a solution is determined. -/
theorem dimension_eq {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem D.spinc.theory Λ Φ}
    {u : Λ × (ℝ × D.Slice → PairSpace)} {d d' : ℤ} (h : P.HasDimension u d)
    (h' : P.HasDimension u d') : d = d' := by
  obtain ⟨L, hL, -, rfl⟩ := h
  obtain ⟨L', hL', -, rfl⟩ := h'
  rw [hL.eq hL']

/-- Flow lines are bounded fields. -/
theorem isField_flowLine {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (hx : D.IsNondegenerate x)
    (hy : D.IsNondegenerate y) : D.spinc.theory.IsField (D.pathEquiv (0, z)) :=
  have hv := isAsymptotic_flowLine hz hx hy
  ⟨hv.1, SpincBundle.exists_norm_le_of_isAsymptotic D.cylinder.isEndSystem hv.1
    (Sum.rec (fun _ => hx.1.smooth) fun _ => hy.1.smooth) hv.2⟩

namespace IsCutFunction

variable (h : D.IsCutFunction f g m) (hD : D.IsRegular)

include h hD

/-- The trajectories which are solutions: the parameter is zero, and `f` vanishes at time zero. -/
theorem eq_zero (hC : D.spinc.theory.IsCondition (cutCondition f g))
    {u : (Unit × ℝ) × (ℝ × D.Slice → PairSpace)}
    (hu : ((D.family (Unit × ℝ)).problem (cutCondition f g)).IsSolution u) {d : ℤ}
    (hd : ((D.family (Unit × ℝ)).problem (cutCondition f g)).HasDimension u d) (hm : d + 2 ≤ m)
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hx : D.IsGenerator x) (hy : D.IsGenerator y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (huz : IsGaugeEquivalent D.metric.cylinder u.2 (D.pathEquiv (0, z))) :
    u.1 = ((), 0) ∧ D.flow x y = d + 2 ∧ f (z 0) = 0 := by
  have hP := (D.family (Unit × ℝ)).isGaugeInvariant_problem hC
  have hx' := hD.isNondegenerate hx.1
  have hy' := hD.isNondegenerate hy.1
  have hv := isField_flowLine hz hx' hy'
  have h1 := hP.hasDimension hu.isField hv huz hd
  have h2 := hasDimension_family (l := u.1) hC hx' hy' (isAsymptotic_flowLine hz hx' hy')
  have h3 : D.flow x y = d + 2 := by
    have h4 := dimension_eq h1 h2
    simp only [finrank_prod, Complex.finrank_real_complex, finrank_self] at h4
    have h5 : finrank ℝ Unit = 0 := finrank_zero_of_subsingleton
    rw [h5] at h4
    push_cast at h4
    linarith
  have h4 : cutCondition f g u.1 (D.pathEquiv (0, z)) = 0 :=
    ((hP.isInvariant (K := univ) fun _ _ _ _ => trivial).mem_solutions
      ⟨hu, trivial⟩ hv huz).1.condition_eq_zero
  rw [cutCondition, slice_pathEquiv, zeroPair_eq_zero_iff (h.ne_zero
    ⟨x, y, z, hx, hy, hz, h3.trans_le hm, rfl⟩)] at h4
  exact ⟨Prod.ext rfl h4.2, h3, h4.1⟩

/-- **The solutions** are the flow lines on which `f` vanishes at time zero. -/
theorem exists_isFlowLine (hC : D.spinc.theory.IsCondition (cutCondition f g))
    {u : (Unit × ℝ) × (ℝ × D.Slice → PairSpace)}
    {s : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D) k).CriticalClass}
    (hu : ((D.family (Unit × ℝ)).problem (cutCondition f g)).IsSolution u)
    (hs : u.2 ∈ withLimits D.cylinder.toEnd s) {d : ℤ}
    (hd : ((D.family (Unit × ℝ)).problem (cutCondition f g)).HasDimension u d) (hm : d + 2 ≤ m) :
    u.1 = ((), 0) ∧ ∃ x y z, D.IsGenerator x ∧ D.IsGenerator y ∧
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z ∧ D.flow x y = d + 2 ∧
        IsGaugeEquivalent D.metric.cylinder u.2 (D.pathEquiv (0, z)) ∧ f (z 0) = 0 := by
  obtain ⟨x, y, z, hx, hy, hz, huz⟩ := hD.exists_isFlowLine_of_mem_withLimits hu hs
  obtain ⟨h1, h2, h3⟩ := h.eq_zero hD hC hu hd hm hx hy hz huz
  exact ⟨h1, x, y, z, hx, hy, hz, h2, huz, h3⟩

end IsCutFunction

/-- **The zeros on trajectories of small dimension are regular.** -/
theorem IsCutFunction.isRegularTo (h : D.IsCutFunction f g 3) (hD : D.IsRegular)
    (hτ : D.IsBasepointFactor p χ τ) (hf : D.IsEquivariantFunction χ f)
    (hg : D.IsEquivariantFunction χ g)
    (s : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D) k).CriticalClass) :
    ((D.family (Unit × ℝ)).problem (cutCondition f g)).IsRegularTo
      {u | u.2 ∈ withLimits D.cylinder.toEnd s} 1 := by
  have hC := isCondition_cutCondition hτ hf hg
  intro u ⟨hu, hs⟩ L hL hF hi
  obtain ⟨h1, x, y, z, hx, hy, hz, hd, huz, h0⟩ := h.exists_isFlowLine hD hC hu hs
    ⟨L, hL, hF, rfl⟩ (by linarith)
  refine surjective_of_isGaugeEquivalent ((D.family (Unit × ℝ)).isGaugeInvariant_problem hC)
    hu.isField (isField_flowLine hz (hD.isNondegenerate hx.1) (hD.isNondegenerate hy.1)) huz hL
    fun L' hL' => ?_
  rw [h1] at hL'
  exact h.surjective_cutCondition hD hf hg hx hy hz (by linarith) h0 hτ hL'

/-- **The zeros on trajectories** are solutions of a regular family. -/
theorem IsCutFunction.isRegularOver (h : D.IsCutFunction f g 3) (hD : D.IsRegular)
    (hτ : D.IsBasepointFactor p χ τ) (hf : D.IsEquivariantFunction χ f)
    (hg : D.IsEquivariantFunction χ g) {U : Set (Unit × ℝ)} (ho : IsOpen U) (h0 : ((), 0) ∈ U)
    (hU : ∀ l ∈ U, l.2 ∈ Icc (-1 : ℝ) 1) :
    (D.family (Unit × ℝ)).IsRegularOver D.cylinder (cutCondition f g) U 1 := by
  have hC := isCondition_cutCondition hτ hf hg
  refine ⟨hD.hasRegularEnds_family hC, ho, ?_, fun s => ?_, fun s u ⟨hu, hs, hd⟩ hl => ?_⟩
  · exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset isClosed_closure fun l hl =>
      ⟨trivial, closure_minimal hU (isClosed_Icc.preimage continuous_snd) hl⟩
  · exact (h.isRegularTo hD hτ hf hg s).mono fun u hu => hu.1
  · obtain ⟨h1, -⟩ := h.exists_isFlowLine hD hC hu hs hd (by norm_num)
    exact hl.2 (ho.interior_eq.superset (h1.symm ▸ h0))

end FurtherProofs.MonopoleKnot.SliceDatum
