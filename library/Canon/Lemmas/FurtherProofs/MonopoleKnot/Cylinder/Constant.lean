/-
The monopoles of the constant equations on four-manifolds which are unions of cylinders.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.Energy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SignSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.LimitPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Velocity

/-!
# The monopoles of the constant equations on unions of cylinders

On a union of cylinders over regular data the dimension of a monopole is the sum of the flows of its
limits.  If the equations are those of the slices, constant in time, then the monopoles of dimension
zero are regular and constant in time, up to a gauge transformation.  So their number is that of an
identity matrix, up to signs.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.TendsTo`: pairs which tend to monopoles of
  given classes.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.hasDimension`: the dimension.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.isRegular`: monopoles of dimension
  zero.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.number_eq_zero`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.number_eq_sgn`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.number_eq`: **the numbers of
  monopoles**.
-/

open scoped ContDiff
open Set Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum.IsRegular

variable {D : SliceDatum} (hD : D.IsRegular) {a b : D.CriticalClass}
  {v : ℝ × D.Slice → PairSpace} {x y : MonopoleFloer.Field D.Slice}
include hD

/-- **Trajectories of index zero** are regular monopoles on the cylinder. -/
private theorem isRegular_of_flow_eq_zero {z : ℝ → MonopoleFloer.Field D.Slice}
    (hx : a.IsRepresentedBy x) (hy : b.IsRepresentedBy y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (h0 : D.flow x y = 0) :
    ((D.family Unit).problem fun _ _ => ()).IsRegular ((), D.pathEquiv (0, z)) := by
  have hx₀ := hD.isNondegenerate hx.isMonopole
  have hy₀ := hD.isNondegenerate hy.isMonopole
  have hz₀ := isAsymptotic_flowLine hz hx₀ hy₀
  have h1 := hD.mem_between (Λ := Unit) (C := fun _ _ => ()) (l := ()) hx hy hz
  have h2 := hasDimension_family (l := ()) (C := fun _ _ => ())
    (D.spinc.theory.isCondition_of_contDiff contDiff_const) hx₀ hy₀ hz₀
  rw [add_sub_cancel_right, h0] at h2
  refine Problem.IsRegularTo.isRegular (K := {((), D.pathEquiv (0, z))}) (k := 0)
    (fun w hw L hL _ _ f => ?_) ⟨⟨h1.1, h1.2.1, rfl⟩, rfl⟩ h2 le_rfl
  rw [mem_singleton_iff.1 hw.2] at hL
  obtain ⟨J, hJ⟩ := surjective_operator hz hx.isGenerator hy.isGenerator hD.hasRegularLines f.1
  exact ⟨((), J), Prod.ext ((fst_linearization_apply hx₀ hy₀ hz₀ hL J).trans hJ) rfl⟩

/-- A monopole on a cylinder has a dimension which is not negative.  If it is zero, the monopole is
regular, and constant in time up to gauge. -/
private theorem exists_const (hv : D.spinc.theory.IsField v)
    (hv0 : ((D.family Unit).problem fun _ _ => ()).equation ((), v) = 0)
    (hx : a.IsRepresentedBy x) (hy : b.IsRepresentedBy y)
    (hxy : SpincBundle.IsAsymptotic D.cylinder.toEnd v fun
      | .inl _ => x
      | .inr _ => y) :
    0 ≤ D.flow x y ∧ (D.flow x y = 0 →
      ((D.family Unit).problem fun _ _ => ()).IsRegular ((), v) ∧ a = b ∧
        ∀ x', a.IsRepresentedBy x' →
          IsGaugeEquivalent D.metric.cylinder v (D.pathEquiv (0, fun _ => x'))) := by
  have hC := D.spinc.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  have h0 := (D.family Unit).isGaugeInvariant_problem hC
  obtain ⟨x', y', z, hx', hy', hz, h1⟩ := hD.exists_isFlowLine (a := a) (b := b) hv hv0
    (SpincBundle.IsAsymptotic.mem_withLimits D.cylinder.isEndSystem hxy
      (Sum.rec (fun _ => hx) fun _ => hy))
  have hx₀ := hD.isNondegenerate hx'.isMonopole
  have hy₀ := hD.isNondegenerate hy'.isMonopole
  have hz₀ := isAsymptotic_flowLine hz hx₀ hy₀
  have hzf := (hD.mem_between (Λ := Unit) (C := fun _ _ => ()) (l := ()) hx' hy' hz).1
  have h2 := hasDimension_family (l := ()) hC hx₀ hy₀ hz₀
  have h3 : D.flow x y = D.flow x' y' := by
    obtain ⟨L, hL, -, hi⟩ := h0.hasDimension hzf hv (D.spinc.theory.equivalence.symm h1) h2
    obtain ⟨L', hL', -, hi'⟩ := hasDimension_family (l := ()) hC (hD.isNondegenerate hx.isMonopole)
      (hD.isNondegenerate hy.isMonopole) hxy
    rw [hL.eq hL', hi'] at hi
    exact add_right_cancel (sub_left_inj.1 hi)
  refine ⟨(hD.flow_nonneg hx'.isGenerator hy'.isGenerator hz).trans_eq h3.symm, fun hd => ?_⟩
  have h4 : z = fun _ => z 0 := funext fun t => by
    by_contra ht
    exact (hD.flow_pos hx'.isGenerator hy'.isGenerator hz ⟨t, ht⟩).ne' (h3.symm.trans hd)
  have h5 {l : Filter ℝ} [l.NeBot] {p : MonopoleFloer.Field D.Slice}
      (hp : TendsToField D.frame l z p) : z 0 = p := by
    rw [h4] at hp
    exact Prod.ext (funext fun y => tendsto_nhds_unique tendsto_const_nhds
      (tendsto_of_tendsSmoothly hp.1 y)) (funext fun y => tendsto_nhds_unique tendsto_const_nhds
        (tendsto_of_tendsSmoothly hp.2 y))
  have h6 := hD.isRegular_of_flow_eq_zero hx' hy' hz (h3.symm.trans hd)
  rw [← h5 hz.tendsto_atBot] at hx'
  rw [← h5 hz.tendsto_atTop] at hy'
  refine ⟨h0.isRegular hzf hv (D.spinc.theory.equivalence.symm h1) h6,
    hx'.eq hy', fun w hw => D.spinc.theory.equivalence.trans h1 ?_⟩
  obtain ⟨g, hg, rfl⟩ := hx'.iff.1 hw
  exact D.isGaugeEquivalent_pathEquiv_iff.2 ⟨g, hg, fun t => by rw [h4]⟩

end SliceDatum.IsRegular

namespace SpincBundle.Cobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {ι : Type}
  {N : ι → SliceDatum} {W : S.Cobordism N N}

variable (W) in
/-- The pair `v` tends to monopoles of the classes `a` at the incoming and `b` at the outgoing ends,
up to a gauge transformation. -/
def TendsTo (a b : ∀ i, (N i).CriticalClass) (v : M → PairSpace) : Prop :=
  ∃ w, S.theory.IsField w ∧ IsGaugeEquivalent T v w ∧ ∃ x y : ∀ i, MonopoleFloer.Field (N i).Slice,
    (∀ i, (a i).IsRepresentedBy (x i)) ∧ (∀ i, (b i).IsRepresentedBy (y i)) ∧
      IsAsymptotic W.toEnd w fun | .inl i => x i | .inr i => y i

namespace IsCylinder

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M} (h : W.IsCylinder c) [Fintype ι]
include h

/-- **The dimension** on a union of cylinders is the sum of the flows of the limits. -/
theorem hasDimension {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
    {P : S.Family Λ} (hP : P.IsCylindrical W) {C : Λ → (M → PairSpace) → Φ}
    (hC : S.theory.IsCondition C) {l : Λ} {v : M → PairSpace}
    {x y : ∀ i, MonopoleFloer.Field (N i).Slice} (hx : ∀ i, (N i).IsNondegenerate (x i))
    (hy : ∀ i, (N i).IsNondegenerate (y i))
    (hv : IsAsymptotic W.toEnd v fun | .inl i => x i | .inr i => y i) :
    (P.problem C).HasDimension (l, v)
      (∑ i, (N i).flow (x i) (y i) + finrank ℝ Λ - finrank ℝ Φ) := by
  have hw := contDiff_const (𝕜 := ℝ) (E := ℝ) (n := ∞) (c := (1 : ℝ))
  have hQ := (h.isOn_family (Λ := Unit) hw (R := 0) fun _ _ => rfl).isAdapted
  have h3 := IsConstant.hasDimension (h := h)
    ⟨rfl, fun i v x hx => h.family_term hw () v hx⟩ hQ hx hy hv
  rw [← add_sub_cancel_right (∑ i, (N i).flow (x i) (y i)) (finrank ℝ Unit : ℤ)] at h3
  exact Family.hasDimension_of_isAsymptotic W.isEndSystem
    (x := fun | .inl i => x i | .inr i => y i)
    (Sum.rec (fun i => (hx i).1) fun i => (hy i).1) (Sum.rec (fun i => (hx i).2) fun i => (hy i).2)
    hQ (fun y => Matrix.PosDef.one) hP.hasEnds.isAdapted (hP.posDef l) hv.1 hv.2 hC hv.1 hv.2
    h3

variable (hN : ∀ i, (N i).IsRegular) {P : S.Family Unit} {a b : ∀ i, (N i).CriticalClass}
  {z : Unit × (M → PairSpace)}
include hN

section Adapted

variable (hP : P.IsAdapted W.toEnd) (hPc : h.IsConstant P)
include hP hPc

/-- The dimension is not negative.  Monopoles of dimension zero are regular, and constant in time up
to gauge. -/
private theorem isRegular_and (hz : (P.problem fun _ _ => ()).IsSolution z)
    (hzl : W.TendsTo a b z.2) {d : ℤ} (hd : (P.problem fun _ _ => ()).HasDimension z d)
    (hd0 : d ≤ 0) :
    (P.problem fun _ _ => ()).IsRegular z ∧ a = b ∧ ∀ u (x : ∀ i, MonopoleFloer.Field (N i).Slice),
      (∀ i, (a i).IsRepresentedBy (x i)) →
        (∀ i, u ∘ c i = (N i).pathEquiv (0, fun _ => x i)) → IsGaugeEquivalent T z.2 u := by
  have hC := S.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  have h0 := P.isGaugeInvariant_problem hC
  obtain ⟨w, hw, hzw, x, y, hx, hy, h1⟩ := hzl
  have h2 (i : ι) := (hN i).isNondegenerate (hx i).isMonopole
  have h3 (i : ι) := (hN i).isNondegenerate (hy i).isMonopole
  have h4 (i : ι) := (hN i).exists_const (v := w ∘ c i)
    ⟨h.isSmooth_iff.1 hw.1 i, hw.2.imp fun C hC p => hC _⟩
    (funext fun p => (hPc.equation_comp hw.1 i p).trans (congrFun (h0.equation_eq_zero hz hzw) _))
    (hx i) (hy i) (h.isAsymptotic_comp h1 i)
  have h5 : ∑ i, (N i).flow (x i) (y i) = 0 := by
    refine (hd0.trans' (le_of_eq ?_)).antisymm (Finset.sum_nonneg fun i _ => (h4 i).1)
    obtain ⟨L, hL, -, hi⟩ := hPc.hasDimension hP h2 h3 h1
    obtain ⟨L', hL', -, hi'⟩ := h0.hasDimension hz.isField hw hzw hd
    rw [← hi, ← hi', hL.eq hL']
  have h6 (i : ι) := (h4 i).2 <|
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (h4 i).1).1 h5 i (Finset.mem_univ i)
  refine ⟨h0.isRegular hw hz.isField (S.theory.equivalence.symm hzw)
    (hPc.isRegular hP h2 h3 h1 fun i => (h6 i).1), funext fun i => (h6 i).2.1,
      fun u x hx hu => S.theory.equivalence.trans hzw (h.isGaugeEquivalent_of_forall fun i => ?_)⟩
  rw [hu i]
  exact (h6 i).2.2 (x i) (hx i)

/-- **Pairs which are constant in time** are monopoles of dimension zero. -/
theorem mem_solutions {u : M → PairSpace} {x : ∀ i, MonopoleFloer.Field (N i).Slice}
    (hax : ∀ i, (a i).IsRepresentedBy (x i))
    (hu : ∀ i, u ∘ c i = (N i).pathEquiv (0, fun _ => x i)) :
    ((), u) ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) (fun | .inl i => a i | .inr i => a i) 0) := by
  have hx (i : ι) := (hax i).isMonopole
  have h1 := h.isAsymptotic_of_comp_eq (fun i => (hx i).smooth) hu
  have h2 (i : ι) := (hN i).isNondegenerate (hax i).isMonopole
  have h3 := hPc.hasDimension hP h2 h2 h1
  rw [Finset.sum_eq_zero fun i _ => SliceDatum.flow_self (hx i).smooth] at h3
  refine ⟨⟨⟨h1.1, ?_⟩, funext fun y => ?_, rfl⟩, ?_, h3⟩
  · exact exists_norm_le_of_isAsymptotic W.isEndSystem h1.1
      (Sum.rec (fun i => (hx i).smooth) fun i => (hx i).smooth) h1.2
  · obtain ⟨i, p, rfl⟩ := h.exists_eq y
    refine (hPc.equation_comp (C' := fun _ _ => ()) h1.1 i p).symm.trans ?_
    rw [hu i]
    exact congrFun ((hN i).mem_between (hax i) (hax i) (hx i).isFlowLine).2.1 p
  · exact IsAsymptotic.mem_withLimits W.isEndSystem h1 (Sum.rec hax hax)

/-- **Monopoles which are constant in time** are regular. -/
theorem isRegular_const {u : M → PairSpace} {x : ∀ i, MonopoleFloer.Field (N i).Slice}
    (hax : ∀ i, (a i).IsRepresentedBy (x i))
    (hu : ∀ i, u ∘ c i = (N i).pathEquiv (0, fun _ => x i)) :
    (P.problem fun _ _ => ()).IsRegular ((), u) :=
  have h1 := h.mem_solutions hN hP hPc hax hu
  have h2 := h.isAsymptotic_of_comp_eq (fun i => (hax i).isMonopole.smooth) hu
  (h.isRegular_and hN hP hPc h1.1
    ⟨u, h1.1.isField, S.theory.equivalence.refl u, x, x, hax, hax, h2⟩ h1.2.2 le_rfl).1

variable {K : Set (M → PairSpace)} {o : P.Signs K} (ho : o.IsInvariant)
include ho

/-- **There are no regular monopoles** with different limits at both ends. -/
theorem number_eq_zero (hK : ∀ z ∈ P.solutions K, W.TendsTo a b z.2) (hab : a ≠ b) :
    (P.problem fun _ _ => ()).number {z | z.2 ∈ K ∧ z.1 ∈ univ} o.sgn = 0 := by
  refine (Problem.count_eq_sum (P.problem fun _ _ => ()) (R := ∅) (fun z hz w hw => ?_) (by simp)
    fun z hz hr => ?_).trans Finset.sum_empty
  · exact ho.sgn_eq (S.theory.isCondition_of_contDiff contDiff_const) ⟨hz.1, hz.2.1⟩ ⟨hw.1, hw.2.1⟩
  · exact absurd
      (h.isRegular_and hN hP hPc hz.1 (hK z ⟨hz.1, hz.2.1⟩) hr.hasDimension le_rfl).2.1 hab

/-- **The number of monopoles** with the same limits at both ends is the sign of a constant one. -/
theorem number_eq_sgn (hK : ∀ z ∈ P.solutions K, W.TendsTo a a z.2) {u : M → PairSpace}
    {x : ∀ i, MonopoleFloer.Field (N i).Slice} (hax : ∀ i, (a i).IsRepresentedBy (x i))
    (hu : ∀ i, u ∘ c i = (N i).pathEquiv (0, fun _ => x i)) (huK : u ∈ K) :
    (P.problem fun _ _ => ()).number {z | z.2 ∈ K ∧ z.1 ∈ univ} o.sgn =
      o.sgn ((), u) ((P.problem fun _ _ => ()).linearization ((), u)) := by
  have h1 := h.mem_solutions hN hP hPc hax hu
  refine (Problem.count_eq_sum (P.problem fun _ _ => ()) (R := {((), u)}) (fun z hz w hw => ?_)
    (fun z hz => ?_) fun z hz hr => ?_).trans (Finset.sum_singleton _ _)
  · exact ho.sgn_eq (S.theory.isCondition_of_contDiff contDiff_const) ⟨hz.1, hz.2.1⟩ ⟨hw.1, hw.2.1⟩
  · rw [Finset.mem_singleton.1 hz]
    exact ⟨⟨h1.1, huK, mem_univ _⟩, h.isRegular_const hN hP hPc hax hu⟩
  · exact ⟨_, ⟨Finset.mem_singleton_self _, rfl, S.theory.equivalence.symm
      ((h.isRegular_and hN hP hPc hz.1 (hK z ⟨hz.1, hz.2.1⟩) hr.hasDimension le_rfl).2.2 u x hax
        hu)⟩, fun w hw => Finset.mem_singleton.1 hw.1⟩

end Adapted

variable (hP : P.IsCylindrical W)
include hP

omit h [Fintype ι] [SigmaCompactSpace M] in
private theorem tendsTo [Finite ι] (hz : (P.problem fun _ _ => ()).IsSolution z)
    (hzl : z.2 ∈ withLimits W.toEnd fun | .inl i => a i | .inr i => b i) : W.TendsTo a b z.2 := by
  obtain ⟨w, hw, hzw, y, hy, hwy⟩ :=
    Ends.exists_isAsymptotic_of_mem_withLimits W (Sum.rec hN hN) hP.hasEnds hz hzl
  exact ⟨w, hw, hzw, fun i => y (.inl i), fun i => y (.inr i), fun i => hy (.inl i),
    fun i => hy (.inr i), hwy.1, Sum.rec (fun i => hwy.2 (.inl i)) fun i => hwy.2 (.inr i)⟩

variable (hPc : h.IsConstant P)
include hPc

/-- **Monopoles of dimension zero** are regular, and have the same limits at both ends. -/
theorem isRegular (hz : z ∈ (P.problem fun _ _ => ()).solutions
    (W.ofDimension (P.problem fun _ _ => ()) (fun | .inl i => a i | .inr i => b i) 0)) :
    a = b ∧ (P.problem fun _ _ => ()).IsRegular z :=
  have h1 := h.isRegular_and hN hP.hasEnds.isAdapted hPc hz.1 (tendsTo hN hP hz.1 hz.2.1) hz.2.2
    le_rfl
  ⟨h1.2.1, h1.1⟩

/-- There are no monopoles of negative dimension. -/
theorem isRegularTo (x : ∀ k, (Sum.elim N N k).CriticalClass) :
    (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0 := by
  intro z hz L hL hF hi
  have h1 : x = fun | .inl i => x (.inl i) | .inr i => x (.inr i) :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hzx : z.2 ∈ withLimits W.toEnd x := hz.2
  rw [h1] at hzx
  obtain ⟨⟨L', hL', hi'⟩, -⟩ := h.isRegular_and hN hP.hasEnds.isAdapted hPc hz.1
    (tendsTo hN hP hz.1 hzx) ⟨L, hL, hF, rfl⟩ hi
  exact hL.eq hL' ▸ hi'.surjective

/-- **The number of monopoles** on a union of cylinders is one up to sign if the limits at both ends
are the same, and zero otherwise. -/
theorem number_eq {r d o₀} (σ : W.SignSystem r d o₀) :
    (a = b → σ.number hP univ (fun | .inl i => a i | .inr i => b i) = 1 ∨
      σ.number hP univ (fun | .inl i => a i | .inr i => b i) = -1) ∧
    (a ≠ b → σ.number hP univ (fun | .inl i => a i | .inr i => b i) = 0) := by
  set s : ∀ k, (Sum.elim N N k).CriticalClass := fun | .inl i => a i | .inr i => b i
  have ho := (σ.isCoherent hP).isInvariant s
  have hP' := hP.hasEnds.isAdapted
  have hK (z) (hz : z ∈ P.solutions (withLimits W.toEnd s)) : W.TendsTo a b z.2 :=
    tendsTo hN hP hz.1 hz.2
  refine ⟨fun hab => ?_, fun hab => h.number_eq_zero hN hP' hPc ho hK hab⟩
  subst hab
  choose x hx using fun i => (a i).exists_isRepresentedBy
  obtain ⟨u, hux⟩ := h.exists_comp_eq fun i => (N i).pathEquiv (0, fun _ => x i)
  have hu := h.mem_solutions hN hP' hPc hx hux
  have h2 := h.number_eq_sgn hN hP' hPc ho hK hx hux hu.2.1
  obtain ⟨L, hL, hi⟩ := h.isRegular_const hN hP' hPc hx hux
  have hu' : ((), u) ∈ P.solutions (withLimits W.toEnd s) := ⟨hu.1, hu.2.1⟩
  have h3 := Family.fst_comp_eq_fieldOperator hL hu.1.isField
  have h4 := (σ.signs hP s).sign_eq_one_or (z := ⟨((), u), hu'⟩) ((corner_bordered L).trans h3)
    (isInvertible_bordered hi)
  have h5 := congrArg ((σ.signs hP s).sgn ((), u)) hL.linearization_eq
  have h6 := h2.trans (h5.trans (dif_pos hu'))
  exact h4.imp h6.trans h6.trans

end IsCylinder

end SpincBundle.Cobordism

end FurtherProofs.MonopoleKnot
