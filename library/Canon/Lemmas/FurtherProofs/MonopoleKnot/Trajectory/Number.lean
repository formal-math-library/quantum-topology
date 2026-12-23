/-
Numbers of trajectories which satisfy a condition.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OfficialSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Velocity

/-!
# Numbers of trajectories

If a condition singles out one translate of each trajectory of index one in a region, these
translates are regular solutions on the cylinder.  With official signs their number is that of the
complex, up to the direction in which the condition changes.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.hasNumber_zero`: conditions which never hold.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLocalCut.number_eq`: trajectories in a region.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLocalCut.hasNumber`: conditions which hold once on each
  trajectory.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory MonopoleFloer Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

open Classical in
/-- The signed number of the elements of a set as a sum over a set in bijection with it. -/
theorem finsum_eq_mul_signedCount {X Y : Type*} {r : X → Prop} {F : X → ℤ} {S : Set Y}
    {R : Y → ℤ → Prop} {e : X → Y} {c : ℤ} (he : BijOn e {x | r x} S)
    (h : ∀ x, r x → ∃ σ ≠ 0, (∀ σ', R (e x) σ' ↔ σ' = σ) ∧ F x = c * σ) :
    ∑ᶠ x, (if r x then F x else 0) = c * signedCount S R := by
  let G (y : Y) : ℤ := if h : ∃! σ, R y σ then h.choose else 0
  have h1 (x) (hx : r x) : G (e x) ≠ 0 ∧ F x = c * G (e x) := by
    obtain ⟨σ, h0, hσ, h1⟩ := h x hx
    have h2 : ∃! σ', R (e x) σ' := ⟨σ, (hσ σ).2 rfl, fun σ' => (hσ σ').1⟩
    have h3 : G (e x) = σ := (dif_pos h2).trans ((hσ _).1 h2.choose_spec.1)
    exact ⟨h3.trans_ne h0, h3.symm ▸ h1⟩
  have h2 : ∑ᶠ x, (if r x then F x else 0) = c * ∑ᶠ y ∈ S, G y := by
    rw [mul_finsum_mem, ← finsum_mem_eq_of_bijOn (g := fun y => c * G y) e he fun x hx =>
      (h1 x hx).2, finsum_mem_def]
    exact finsum_congr fun x => (indicator_apply {x | r x} F x).symm
  refine h2.trans (congrArg (c * ·) ?_)
  by_cases hS : S.Finite
  · exact (if_pos hS).symm
  · refine (finsum_mem_eq_zero_of_infinite ?_).trans (if_neg hS).symm
    refine Set.Infinite.mono (fun y hy => ⟨hy, ?_⟩) hS
    obtain ⟨x, hx, rfl⟩ := he.surjOn hy
    exact (h1 x hx).1

/-- The signs of invertible problems do not vanish. -/
theorem sgn_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ Φ Ψ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [FiniteDimensional ℝ Ψ] {P : Problem 𝒯 Λ Φ}
    {K : Set (Λ × (M → V))} (o : P.Signs K) {z : Λ × (M → V)} (hz : z ∈ K)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Ψ}
    (hL : .fst ℝ _ Ψ ∘L L ∘L .inr ℝ Λ _ = P.fieldOperator z) (hi : L.IsInvertible) :
    o.sgn z L ≠ 0 := by
  rw [Problem.Signs.sgn, dif_pos hz]
  rcases o.sign_eq_one_or (z := (⟨z, hz⟩ : T.FieldSpace K)) ((corner_bordered L).trans hL)
    (isInvertible_bordered hi) with h | h
  · exact h.trans_ne one_ne_zero
  · exact h.trans_ne (by decide)

namespace SliceDatum

/-- The fields on the cylinder with given limits. -/
theorem between_eq {D : SliceDatum} (s t : D.CriticalClass) :
    D.cylinder.between (fun _ => s) (fun _ => t) = withLimits D.cylinder.toEnd (limits s t) :=
  congrArg (withLimits D.cylinder.toEnd) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))

variable {D : SliceDatum} (hD : D.IsRegular) {s t : D.CriticalClass}
  {h : (ℝ × D.Slice → PairSpace) → ℝ} (hC : D.spinc.theory.IsCondition fun _ : Unit => h)

include hD hC

/-- The solutions of the problem are trajectories. -/
private theorem IsRegular.exists_isFlowLine_of_mem {z : Unit × (ℝ × D.Slice → PairSpace)}
    (hz : z ∈ ((D.family Unit).problem fun _ => h).solutions
      {z | z.2 ∈ withLimits D.cylinder.toEnd (limits s t)}) :
    ∃ x y w, s.IsRepresentedBy x ∧ t.IsRepresentedBy y ∧
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x y w ∧
          IsGaugeEquivalent D.metric.cylinder z.2 (D.pathEquiv (0, w)) ∧
            h (D.pathEquiv (0, w)) = 0 ∧
              ∀ L, ((D.family Unit).problem fun _ => h).IsLinearization z L →
                L.toLinearMap.index = D.flow x y - 1 := by
  obtain ⟨x, y, w, hx, hy, hw, h1⟩ := hD.exists_isFlowLine (a := s) (b := t) hz.1.isField
    hz.1.equation_eq_zero ((between_eq s t).superset hz.2)
  have h2 := (hD.mem_between (Λ := Unit) (C := fun _ => h) (l := ()) hx hy hw).1
  refine ⟨x, y, w, hx, hy, hw, h1, ?_, fun L hL => ?_⟩
  · exact (hC.eq_of_isGaugeEquivalent () hz.1.isField h1).symm.trans hz.1.condition_eq_zero
  · have hx' := hD.isNondegenerate hx.isMonopole
    have hy' := hD.isNondegenerate hy.isMonopole
    have h3 := hasDimension_family (l := ()) hC hx' hy' (isAsymptotic_flowLine hw hx' hy')
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_self, Nat.cast_zero, Nat.cast_one,
      add_zero] at h3
    have h4 : ((D.family Unit).problem fun _ => h).HasDimension z (D.flow x y - 1) :=
      ((D.family Unit).isGaugeInvariant_problem hC).hasDimension h2 hz.1.isField
        (D.spinc.theory.equivalence.symm h1) h3
    obtain ⟨L', hL', -, h5⟩ := h4
    exact (congrArg (fun A => A.toLinearMap.index) (hL.eq hL')).trans h5

/-- **Trajectories which never satisfy the condition.** -/
theorem hasNumber_zero (o : D.Signs) (h0 : ∀ x y w, s.IsRepresentedBy x → t.IsRepresentedBy y →
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x y w → D.flow x y ≤ 1 →
        h (D.pathEquiv (0, w)) ≠ 0) : D.HasNumber o s t h 0 := by
  classical
  have h1 {z L} (hz : z ∈ ((D.family Unit).problem fun _ => h).solutions
      {z | z.2 ∈ withLimits D.cylinder.toEnd (limits s t)})
      (hL : ((D.family Unit).problem fun _ => h).IsLinearization z L) :
      0 < L.toLinearMap.index := by
    obtain ⟨x, y, w, hx, hy, hw, -, h1, h2⟩ := hD.exists_isFlowLine_of_mem hC hz
    rw [h2 L hL, sub_pos]
    exact lt_of_not_ge fun h3 => h0 x y w hx hy hw h3 h1
  refine ⟨fun z hz L hL _ hi => absurd hi (h1 hz hL).not_ge, ?_⟩
  rw [Problem.number, Problem.count]
  refine finsum_eq_zero_of_forall_eq_zero fun c => if_neg ?_
  rintro ⟨L, hL, hi⟩
  exact (h1 c.out.2 hL).ne' (isFredholm_of_isInvertible hi).2

omit hD hC

variable {b : (ℝ × D.Slice → PairSpace) → ℝ}
  (hb : D.spinc.theory.IsCondition fun _ : Unit => b) {c : ℤˣ} (hh : D.IsLocalCut s t h b c)
  {x y : MonopoleFloer.Field D.Slice} {w w' : ℝ → MonopoleFloer.Field D.Slice}

/-- Trajectories may be moved in time. -/
private theorem isFlowLine_shift (hw : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y w)
    (a : ℝ) : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y fun t => w (t + a) where
  smooth := isSmoothFamily_shift hw.smooth a
  flow t := (timeDeriv_shift w a t).trans (hw.flow _)
  tendsto_atBot := ⟨fun v ε hε => (tendsto_atBot_add_const_right _ a tendsto_id).eventually
    (hw.tendsto_atBot.1 v ε hε), fun v ε hε => (tendsto_atBot_add_const_right _ a
      tendsto_id).eventually (hw.tendsto_atBot.2 v ε hε)⟩
  tendsto_atTop := ⟨fun v ε hε => (tendsto_atTop_add_const_right _ a tendsto_id).eventually
    (hw.tendsto_atTop.1 v ε hε), fun v ε hε => (tendsto_atTop_add_const_right _ a
      tendsto_id).eventually (hw.tendsto_atTop.2 v ε hε)⟩

include hD hh in
/-- Trajectories of which one translate satisfies the condition are not constant. -/
private theorem IsLocalCut.flow_eq_one (hw : D.IsCutAt s t h b w)
    (hx : s.IsRepresentedBy x) (hy : t.IsRepresentedBy y)
    (hxy : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y w) (hf : D.flow x y ≤ 1) :
    D.flow x y = 1 ∧ ∃ τ, w τ ≠ w 0 := by
  have hm : ∃ τ, w τ ≠ w 0 := by
    by_contra! h0
    have h1 : (fun θ => w (θ + 1)) = w := funext fun θ => (h0 _).trans (h0 _).symm
    exact one_ne_zero (hh.eq_zero hw (h1.symm ▸ hw))
  exact ⟨le_antisymm hf (hD.flow_pos hx.isGenerator hy.isGenerator hxy hm), hm⟩

variable {d : D.OrientationData} {o : D.Signs} (ho : D.HasOfficialSigns d o)

include hD hC hh ho in
/-- The sign of a trajectory which satisfies the condition. -/
private theorem IsLocalCut.exists_sgn_eq (hi : ∀ x, (o x).IsInvariant)
    {z : Unit × (ℝ × D.Slice → PairSpace)}
    (hz : z ∈ ((D.family Unit).problem fun _ => h).solutions
      {z | z.2 ∈ withLimits D.cylinder.toEnd (limits s t)}) (hw : D.IsCutAt s t h b w)
    (hzw : IsGaugeEquivalent D.metric.cylinder z.2 (D.pathEquiv (0, w))) :
    ((D.family Unit).problem fun _ => h).IsRegular z ∧ ∃ σ : ℤ, σ ≠ 0 ∧
      (∀ σ', d.IsSignOf (fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧
        β.m = 0) s t (unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field
          fun τ => blowUp D.frame (w τ)) σ' ↔ σ' = σ) ∧
      (o (limits s t)).sgn z (((D.family Unit).problem fun _ => h).linearization z) = c * σ := by
  obtain ⟨x, y, hxs, hyt, hxy, hf⟩ := hw.exists_isFlowLine
  have hx := hD.isNondegenerate hxs.isMonopole
  have hy := hD.isNondegenerate hyt.isMonopole
  obtain ⟨h1, hm⟩ := hh.flow_eq_one hD hw hxs hyt hxy hf
  obtain ⟨L, hL, -, -⟩ := hasDimension_family (l := ()) hC hx hy (isAsymptotic_flowLine hxy hx hy)
  obtain ⟨J, hJ⟩ := exists_isJet_timeDeriv hxy hx hy
  obtain ⟨m, hm', h2⟩ := hh.exists_hasDerivAt hw
  have h3 : (L ((), J)).2 = m := (hL () J _ hJ).2.unique h2
  have hL' := isInvertible_linearization hxy hxs.isGenerator hyt.isGenerator hD.hasRegularLines h1
    hm hJ hL (by
    rw [h3]
    rintro rfl
    simp at hm')
  obtain ⟨σ, hσ, h4⟩ := ho hxy hxs hyt
    ((hD.hasDimension_iff hxs.isGenerator hyt.isGenerator hxy).2 h1.symm) hm
  obtain ⟨hv, he, hv'⟩ := hD.mem_between (Λ := Unit) (C := fun _ => h) (l := ()) hxs hyt hxy
  have hv'' : ((), D.pathEquiv (0, w)) ∈ (D.family Unit).solutions
      (withLimits D.cylinder.toEnd (limits s t)) := ⟨⟨hv, he, rfl⟩, (between_eq s t).subset hv'⟩
  obtain ⟨h5, h6⟩ := (hi (limits s t)).sgn_eq hC (z := ((), D.pathEquiv (0, w))) (w := z) hv''
    ⟨⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hz.2⟩ rfl
      (D.spinc.theory.equivalence.symm hzw) ⟨L, hL, hL'⟩
  have h7 : (o (limits s t)).sgn ((), D.pathEquiv (0, w)) L = c * σ := by
    rw [h4 h L hL hL' J hJ, h3, hm', neg_neg]
  refine ⟨h5, σ, right_ne_zero_of_mul (h7.symm.trans_ne (sgn_ne_zero (o (limits s t)) hv''
    (SpincBundle.Family.fst_comp_eq_fieldOperator hL hv) hL')), hσ, h6.symm.trans ?_⟩
  rw [hL.linearization_eq, h7]

include hD hC hb hh in
/-- Trajectories which satisfy the condition are gauge equivalent if they differ by a gauge
transformation and a translation. -/
private theorem IsLocalCut.isGaugeEquivalent (hw : D.IsCutAt s t h b w) (hw' : D.IsCutAt s t h b w')
    (he : unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field
      (fun τ => blowUp D.frame (w τ)) = unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field
        fun τ => blowUp D.frame (w' τ)) :
    IsGaugeEquivalent D.metric.cylinder (D.pathEquiv (0, w)) (D.pathEquiv (0, w')) := by
  obtain ⟨x, y, hxs, hyt, hxy, hf⟩ := hw.exists_isFlowLine
  obtain ⟨x', y', hxs', hyt', hxy', -⟩ := hw'.exists_isFlowLine
  obtain ⟨τ, g, hg, h1⟩ := (unparametrisedOrbit_blowUp_eq_iff D.contMDiff_field D.field_ne_zero
    D.isTame hxy hxs.isMonopole.spinor_ne_zero hxy' hxs'.isMonopole.spinor_ne_zero).1 he
  have h2 := D.isGaugeEquivalent_pathEquiv_iff.2 ⟨g, hg, fun t => (h1 t).symm⟩
  have h3 := isFlowLine_shift hxy τ
  have h4 := (hD.mem_between (Λ := Unit) (C := fun _ => h) (l := ()) hxs hyt h3).1
  have hτ : τ = 0 := hh.eq_zero hw ⟨⟨x, y, hxs, hyt, h3, hf⟩,
    (hC.eq_of_isGaugeEquivalent () h4 h2).trans hw'.eq_zero,
      (hb.eq_of_isGaugeEquivalent () h4 h2).trans_le hw'.nonpos⟩
  simpa only [hτ, add_zero] using h2

/-- Gauge equivalent trajectories are one. -/
private theorem unparametrisedOrbit_eq (hw : D.IsCutAt s t h b w) (hw' : D.IsCutAt s t h b w')
    (hv : IsGaugeEquivalent D.metric.cylinder (D.pathEquiv (0, w)) (D.pathEquiv (0, w'))) :
    unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field (fun τ => blowUp D.frame (w τ)) =
      unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field fun τ =>
        blowUp D.frame (w' τ) := by
  obtain ⟨x, y, hxs, hyt, hxy, hf⟩ := hw.exists_isFlowLine
  obtain ⟨x', y', hxs', hyt', hxy', -⟩ := hw'.exists_isFlowLine
  obtain ⟨g, hg, h1⟩ := D.isGaugeEquivalent_pathEquiv_iff.1 hv
  exact (unparametrisedOrbit_blowUp_eq_iff D.contMDiff_field D.field_ne_zero D.isTame
    hxy hxs.isMonopole.spinor_ne_zero hxy' hxs'.isMonopole.spinor_ne_zero).2
        ⟨0, g, hg, fun t => by rw [add_zero, h1]⟩

include hD hC hb in
/-- Regular solutions are trajectories of index at most one which satisfy the condition. -/
private theorem exists_isCutAt_of_index {z : Unit × (ℝ × D.Slice → PairSpace)}
    (hz : z ∈ ((D.family Unit).problem fun _ => h).solutions
      {z | z.2 ∈ withLimits D.cylinder.toEnd (limits s t)}) (hzb : b z.2 ≤ 0) {L}
    (hL : ((D.family Unit).problem fun _ => h).IsLinearization z L)
    (hi : L.toLinearMap.index ≤ 0) : ∃ w, D.IsCutAt s t h b w ∧
      IsGaugeEquivalent D.metric.cylinder z.2 (D.pathEquiv (0, w)) := by
  obtain ⟨x, y, w, hx, hy, hw, h1, h2, h3⟩ := hD.exists_isFlowLine_of_mem hC hz
  have h4 := h3 L hL
  exact ⟨w, ⟨⟨x, y, hx, hy, hw, by omega⟩, h2,
    (hb.eq_of_isGaugeEquivalent () hz.1.isField h1).symm.trans_le hzb⟩, h1⟩

include hD hC hb hh ho in
/-- **Trajectories in a region** at which a condition holds once are counted as in the complex. -/
theorem IsLocalCut.number_eq (hi : ∀ x, (o x).IsInvariant) :
    (∀ z ∈ ((D.family Unit).problem fun _ => h).solutions (D.cylinder.ofDimension
      ((D.family Unit).problem fun _ => h) (limits s t) 0), b z.2 ≤ 0 →
        ((D.family Unit).problem fun _ => h).IsRegular z) ∧
    ((D.family Unit).problem fun _ => h).number
      {z | z.2 ∈ withLimits D.cylinder.toEnd (limits s t) ∧ b z.2 < 0} (o (limits s t)).sgn =
        c * signedCount (D.cutOrbits s t h b) (d.IsSignOf (fun γ β =>
          IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧ β.m = 0) s t) := by
  classical
  let P := (D.family Unit).problem fun _ => h
  let K := {z : Unit × (ℝ × D.Slice → PairSpace) |
    z.2 ∈ withLimits D.cylinder.toEnd (limits s t) ∧ b z.2 < 0}
  have ht := D.spinc.theory.equivalence
  refine ⟨fun z hz hzb => ?_, ?_⟩
  · obtain ⟨L, hL, -, h0⟩ := hz.2.2
    obtain ⟨w, hw, hzw⟩ := exists_isCutAt_of_index hD hC hb ⟨hz.1, hz.2.1⟩ hzb hL h0.le
    exact (hh.exists_sgn_eq hD hC ho hi ⟨hz.1, hz.2.1⟩ hw hzw).1
  have h1 (q : Quotient (P.setoid K)) (hq : P.IsRegular q.out.1) :
      ∃ w, D.IsCutAt s t h b w ∧
        IsGaugeEquivalent D.metric.cylinder q.out.1.2 (D.pathEquiv (0, w)) := by
    obtain ⟨L, hL, hL'⟩ := hq
    exact exists_isCutAt_of_index hD hC hb ⟨q.out.2.1, q.out.2.2.1⟩ q.out.2.2.2.le hL
      (isFredholm_of_isInvertible hL').2.le
  choose! w hw hqw using h1
  have h2 : BijOn (fun q => unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field
      fun τ => blowUp D.frame (w q τ)) {q : Quotient (P.setoid K) | P.IsRegular q.out.1}
        (D.cutOrbits s t h b) := by
    refine ⟨fun q hq => ⟨_, hw q hq, rfl⟩, fun q hq q' hq' he => ?_, fun O hO => ?_⟩
    · exact Quotient.out_equiv_out.1 ⟨rfl, ht.trans (hqw q hq) (ht.trans
        (hh.isGaugeEquivalent hD hC hb (hw q hq) (hw q' hq') he) (ht.symm (hqw q' hq')))⟩
    · obtain ⟨w', hw', rfl⟩ := hO
      obtain ⟨x, y, hxs, hyt, hxy, -⟩ := hw'.exists_isFlowLine
      obtain ⟨hv, he, hv'⟩ := hD.mem_between (Λ := Unit) (C := fun _ => h) (l := ()) hxs hyt hxy
      let q : Quotient (P.setoid K) := ⟦⟨((), D.pathEquiv (0, w')), ⟨hv, he, hw'.eq_zero⟩,
        (between_eq s t).subset hv', hh.neg hw'⟩⟧
      have hq0 : IsGaugeEquivalent D.metric.cylinder q.out.1.2 (D.pathEquiv (0, w')) :=
        (Quotient.mk_out (s := P.setoid K) _).2
      have hq := (hh.exists_sgn_eq hD hC ho hi ⟨q.out.2.1, q.out.2.2.1⟩ hw' hq0).1
      exact ⟨q, hq, unparametrisedOrbit_eq (hw q hq) hw' (ht.trans (ht.symm (hqw q hq)) hq0)⟩
  refine finsum_eq_mul_signedCount h2 fun q hq => ?_
  obtain ⟨-, σ, h0, hσ, h3⟩ := hh.exists_sgn_eq hD hC ho hi ⟨q.out.2.1, q.out.2.2.1⟩ (hw q hq)
    (hqw q hq)
  exact ⟨σ, h0, hσ, h3⟩

include hD hC ho in
/-- **Trajectories at which a condition holds once** are counted as in the complex. -/
theorem IsLocalCut.hasNumber (hh : D.IsLocalCut s t h (fun _ => -1) c)
    (h0 : ∀ x y w, s.IsRepresentedBy x → t.IsRepresentedBy y →
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x y w → D.flow x y ≤ 1 →
        ∃ τ : ℝ, h (D.pathEquiv (0, fun θ => w (θ + τ))) = 0) (hi : ∀ x, (o x).IsInvariant) :
    D.HasNumber o s t h (c * integralRigid d s t) := by
  have hb : D.spinc.theory.IsCondition fun (_ : Unit) _ => (-1 : ℝ) :=
    hC.comp (f := fun _ => -1) contDiff_const
  refine ⟨fun z hz L hL _ hi' => ?_, ?_⟩
  · obtain ⟨w, hw, hzw⟩ := exists_isCutAt_of_index hD hC hb hz (by norm_num) hL hi'
    obtain ⟨⟨L', hL', e, he⟩, -⟩ := hh.exists_sgn_eq hD hC ho hi hz hw hzw
    rw [hL.eq hL', ← he]
    exact e.surjective
  have h1 : D.cutOrbits s t h (fun _ => -1) =
      rigidTrajectories D.isLocalFrameOn D.field D.perturbation s t := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨x, y, hxs, hyt, hxy, hf⟩ := hw.exists_isFlowLine
      obtain ⟨hf, τ, hτ⟩ := hh.flow_eq_one hD hw hxs hyt hxy hf
      have hx := hxs.isGenerator
      exact ⟨_, isTrajectory_iff.2 ⟨_, _, _, hxs, hyt, hxy, rfl⟩, fun hc =>
        hτ ((isConstantModuloGauge_blowUp_iff D.contMDiff_field D.field_ne_zero D.isTame
          hxy hx.spinor_ne_zero).1 hc τ),
        (hD.hasDimension_iff hx hyt.isGenerator hxy).2 hf.symm, rfl⟩
    · rintro _ ⟨γ, hγ, hγ0, hγ1, rfl⟩
      obtain ⟨x, y, w, hxs, hyt, hw, rfl⟩ := isTrajectory_iff.1 hγ
      have hx := hxs.isGenerator
      have hf : D.flow x y ≤ 1 := ((hD.hasDimension_iff hx hyt.isGenerator hw).1 hγ1).ge
      obtain ⟨τ, hτ⟩ := h0 x y w hxs hyt hw hf
      have hw' := isFlowLine_shift hw τ
      refine ⟨_, ⟨⟨x, y, hxs, hyt, hw', hf⟩, hτ, by norm_num⟩, (unparametrisedOrbit_blowUp_eq_iff
        D.contMDiff_field D.field_ne_zero D.isTame hw hx.spinor_ne_zero hw' hx.spinor_ne_zero).2
          ⟨τ, fun _ => 1, ⟨contMDiff_const, fun _ => norm_one⟩, fun t => (gaugeField_one _).symm⟩⟩
  have h2 := (hh.number_eq hD hC hb ho hi).2
  rw [h1, ← integralRigid_eq_signedCount] at h2
  simpa using h2

end SliceDatum

end FurtherProofs.MonopoleKnot
