/-
Series of perturbations over an orbifold with cylindrical ends with regular solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.PerturbationSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CountableClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsValues
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Onto
import Canon.Lemmas.FurtherProofs.Orbifold.Good.SeriesZeros
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.NearbySolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.LimitGap

/-!
# Generic series of terms over an orbifold with ends

Countably many terms of the equation of anti-self-duality over a four-orbifold with cylindrical ends
vanish where a connection is near a critical connection of the slices.  Then a generic series of
these terms with small coefficients makes all solutions regular at which the linearised equation is
onto together with the terms.

The solutions for all coefficients form a space with a countable basis.  Near each of them the
coefficients with a singular solution lie in a closed set without interior.  So all coefficients
with a singular solution form a set of the first category, and one can choose coefficients which are
generic for countably many orbifolds at the same time.

## Main definitions

* `FurtherProofs.Orbifold.Perturbation.IsSeriesOf R s Q`: the series `Q c` of the terms `R i` with
  the coefficients `c i * s i`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.withTerm W S`: the ends `W` with the perturbations
  `S` of the slices.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isMeagre_isOntoWith_empty`: the theorem.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isRegularTo_of_isOntoWith_empty`: solutions are
  regular if the linearised equation is onto there.
-/

open scoped Quaternion NNReal Topology
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace twistForm_apply)
open FurtherProofs.InstantonKnot (ImaginaryForm Represents toForm)

noncomputable section

namespace FurtherProofs.Orbifold

namespace Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F} {R : ℕ → Perturbation F} {s : ℕ → ℝ≥0}
  {Q : lp (fun _ : ℕ => ℝ) 1 → Perturbation F} {A : M → FormSpace}
  {c : lp (fun _ : ℕ => ℝ) 1}

variable (R s Q) in
/-- The perturbation `Q c` is the sum of the terms `R i` with the coefficients `c i * s i`. -/
def IsSeriesOf : Prop :=
  ∀ (c : lp (fun _ : ℕ => ℝ) 1) {B : M → FormSpace} (x : M), F.IsConnection B →
    HasSum (fun i => c i • (s i : ℝ) • (R i).toFun B x) ((Q c).toFun B x)

/-- The series at sums of coefficients. -/
private theorem IsSeriesOf.toFun_add (hQ : IsSeriesOf R s Q) (c c' : lp (fun _ : ℕ => ℝ) 1)
    (hA : F.IsConnection A) :
    (P + Q (c + c')).toFun A = ((P + Q c) + Q c').toFun A := by
  funext x
  have h1 : (Q (c + c')).toFun A x = (Q c).toFun A x + (Q c').toFun A x :=
    (hQ _ x hA).unique (((hQ c x hA).add (hQ c' x hA)).congr_fun fun i => by
      rw [← add_smul]
      rfl)
  rw [add_toFun, add_toFun, add_toFun, Pi.add_apply, Pi.add_apply, Pi.add_apply, h1, add_assoc]

/-- The estimate for a series. -/
private theorem IsSeriesOf.intertwinesUpTo (hQ : IsSeriesOf R s Q)
    (hR : Summable fun i => s i * (R i).majorant.bound) (c : lp (fun _ : ℕ => ℝ) 1) :
    (Q c).IntertwinesUpTo (‖c‖₊ * ∑' i, s i * (R i).majorant.bound) := by
  intro A B f hA hB hf
  have hs (x : M) : HasSum (fun i => c i • (s i : ℝ) • (R i).intertwiningError A B f x)
      ((Q c).intertwiningError A B f x) := by
    have h1 (C : M → FormSpace) (hC : F.IsConnection C) (j : Fin 4) :=
      (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) j : FormSpace →L[ℝ] ℍ[ℝ]).hasSum (hQ c x hC)
    refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.toContinuousLinearMap.hasSum
      (Pi.hasSum.2 fun j => ((h1 B hB j).mul_left (f x)).sub
        ((h1 A hA j).mul_right (f x)))).congr_fun fun i => PiLp.ext fun j => ?_
    simp [intertwiningError, smul_sub]
  set e : ℕ → M → FormSpace := fun i => c i • (s i : ℝ) • (R i).intertwiningError A B f
  have hm (i : ℕ) : AEStronglyMeasurable (e i) T.volume :=
    (((R i).aestronglyMeasurable_intertwiningError hA hB
      hf.stronglyMeasurable.aestronglyMeasurable).const_smul _).const_smul _
  have he (i : ℕ) : eLpNorm (e i) 2 T.volume ≤
      (‖c‖₊ * (s i * (R i).majorant.bound) : ℝ≥0) * eLpNorm (F.defect A B f) 2 T.volume := by
    rw [eLpNorm_const_smul, eLpNorm_const_smul]
    push_cast
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul' ?_ (mul_le_mul' ?_ ((R i).intertwinesUpTo A B f hA hB hf))
    · exact enorm_le_iff_norm_le.2 (lp.norm_apply_le_norm one_ne_zero c i)
    · exact ((Real.enorm_eq_ofReal (s i).2).trans ENNReal.ofReal_coe_nnreal).le
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n => ∑ i ∈ Finset.range n, e i)
    (fun n => Finset.aestronglyMeasurable_sum _ fun i _ => hm i) _ (ae_of_all _ fun x => by
      simp only [Finset.sum_apply]
      exact (hs x).tendsto_sum_nat)).trans ?_
  refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ((eLpNorm_sum_le (fun i _ => hm i) one_le_two).trans
    ((Finset.sum_le_sum fun i _ => he i).trans ?_))
  rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, ← Finset.mul_sum]
  exact mul_le_mul' (ENNReal.coe_le_coe.2 (mul_le_mul' le_rfl
    (hR.sum_le_tsum _ fun _ _ => zero_le))) le_rfl

/-- The estimate for a sum. -/
private theorem IntertwinesUpTo.add {K L : ℝ≥0} (hP : P.IntertwinesUpTo K)
    {P' : Perturbation F} (hP' : P'.IntertwinesUpTo L) : (P + P').IntertwinesUpTo (K + L) := by
  intro A B f hA hB hf
  have h1 : (P + P').intertwiningError A B f =
      P.intertwiningError A B f + P'.intertwiningError A B f := funext fun x => PiLp.ext fun i => by
    simp only [intertwiningError, add_toFun, Pi.add_apply, PiLp.add_apply, PiLp.toLp_apply]
    noncomm_ring
  have h2 := hf.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  rw [h1, ENNReal.coe_add, add_mul]
  exact (eLpNorm_add_le (P.aestronglyMeasurable_intertwiningError hA hB h2)
    (P'.aestronglyMeasurable_intertwiningError hA hB h2) one_le_two).trans
      (add_le_add (hP A B f hA hB hf) (hP' A B f hA hB hf))

/-- The estimate near some coefficients. -/
private theorem IsSeriesOf.eventually_intertwinesUpTo (hQ : IsSeriesOf R s Q)
    (hR : Summable fun i => s i * (R i).majorant.bound) (c₀ : lp (fun _ : ℕ => ℝ) 1) :
    ∀ᶠ c in 𝓝 c₀, (P + Q c).IntertwinesUpTo
      (P.majorant.bound + (‖c₀‖₊ + 1) * ∑' i, s i * (R i).majorant.bound) := by
  filter_upwards [continuous_nnnorm.continuousAt.eventually_le_const
    (lt_add_of_pos_right ‖c₀‖₊ one_pos)] with c hc A B f hA hB hf
  exact ((P.intertwinesUpTo.add (hQ.intertwinesUpTo hR c)) A B f hA hB hf).trans
    (mul_le_mul' (ENNReal.coe_le_coe.2 (add_le_add le_rfl (mul_le_mul' hc le_rfl))) le_rfl)

/-- The solutions of the equation without parameters and conditions. -/
theorem equation_problem_eq_zero_iff (hA : F.IsConnection A) :
    P.problem.equation ((), A) = 0 ↔ F.IsSolution P.toFun A := by
  rw [isSolution_iff, and_iff_right hA]
  refine Eq.congr_left (funext fun x => congrArg₂ (· + ·)
    (QuaternionBundle.equation_of_eq_one (fun _ => rfl) (hA.1.isSmoothAt x)) ?_)
  exact congrFun (congrFun (P.family_term ()) A) x

variable (P Q) in
/-- The equation with the coefficients of the series as parameters. -/
private def seriesProblem : Problem F.theory (lp (fun _ : ℕ => ℝ) 1) Unit where
  metric _ := 1
  term c := (P + Q c).toFun
  condition _ _ := ()

private theorem isGaugeInvariant_seriesProblem : (seriesProblem P Q).IsGaugeInvariant where
  term_gaugeTransform c A u x hA hu := PiLp.ext fun i => by
    rw [twistForm_apply, inv_inv]
    exact (P + Q c).toFun_gaugeTransform hA hu x i
  isCondition := Theory.isCondition_of_subsingleton _ _

private instance [T2Space M] : (seriesProblem P Q).IsInvariant univ :=
  isGaugeInvariant_seriesProblem.isInvariant fun _ _ _ _ => trivial

private theorem equation_eq_zero_iff (hA : F.IsConnection A) :
    (seriesProblem P Q).equation (c, A) = 0 ↔ F.IsSolution (P + Q c).toFun A := by
  rw [isSolution_iff, and_iff_right hA]
  refine Eq.congr_left (funext fun x => ?_)
  exact congrArg (· + _) (QuaternionBundle.equation_of_eq_one (fun _ => rfl) (hA.1.isSmoothAt x))

/-- The equation with gauge fixing near a solution. -/
private theorem isSliceMap_seriesProblem (hQ : IsSeriesOf R s Q) (hA : F.IsConnection A)
    (h0 : (seriesProblem P Q).equation (c, A) = 0)
    {f : lp (fun _ : ℕ => ℝ) 1 × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume}
    (hf : Continuous f)
    (hfw : ∀ (c') {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4},
      F.imaginaryForms.IsJet J.1 w → Represents (f (c', J)) fun x =>
        F.deformation A (fun y => toForm (w y)) x +
          (1 / 2 : ℝ) • PropertyP.formBracket (toForm (w x)) (toForm (w x)) +
            ((P + Q c).toFun (A + fun y => toForm (w y)) x - (P + Q c).toFun A x) +
              (Q c').toFun (A + fun y => toForm (w y)) x) :
    (seriesProblem P Q).IsSliceMap (c, A) fun z => (f z, ()) where
  continuous := hf.prodMk continuous_const
  apply_eq c' K w hw := by
    refine ⟨?_, rfl⟩
    filter_upwards [hfw c' hw] with p hp
    refine hp.trans ?_
    have ha := QuaternionBundle.isConnection_toForm (F := F) hw.isSmooth
    set a := fun p => toForm (w p)
    have h1 := QuaternionBundle.equation_add_fixing (F := F) 1
      (hA.1.isSmoothAt p) (ha.1.isSmoothAt p)
    rw [QuaternionBundle.deformation_stretch isOpen_univ (fun _ _ => rfl) (mem_univ p) A
      (ha.1.isSmoothAt p), MetricFrame.Stretch.components_of_eq_one _ _ rfl] at h1
    have h2 : F.theory.equation 1 A p = -(P + Q c).toFun A p :=
      eq_neg_of_add_eq_zero_left (congrFun h0 p)
    show _ = F.theory.equation 1 (A + a) p +
      (P + Q (c + c')).toFun (A + a) p + F.theory.fixing 1 A a p
    rw [add_right_comm (F.theory.equation 1 (A + a) p), h1, h2,
      hQ.toFun_add c c' (hA.add ha), add_toFun (P + Q c), Pi.add_apply]
    abel

variable [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- The coefficients of the singular solutions near a solution in a gauge in which the first
derivatives are bounded. -/
private theorem exists_isMeagre_of_orderSize_le (W : F.Ends N ε)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hs : IsGenericSeries R s) (hQ : IsSeriesOf R s Q) (z : (seriesProblem P Q).SolutionSpace univ)
    (hP : (P + Q z.parameter).IsSmoothTerm)
    (hRb : Summable fun i => s i * (R i).majorant.bound) {k : ℝ≥0}
    (hk : ∀ x, F.forms.orderSize 1 z.field x ≤ k) {r : ℕ → F.imaginaryValues.jets}
    (hr : ∀ i, Represents (F.imaginaryValues.jetValue (r i)) ((R i).toFun z.field))
    (hrs : Summable fun i => s i * ‖r i‖₊) {G : ℝ≥0} (hG : F.HasGap z.field G)
    (hF : ∀ (hA : F.IsConnection z.field) (hb : ∃ K, ∀ x, ‖z.field x‖ ≤ K) {C : ℝ≥0}
      (hC : F.imaginaryForms.IsEmbedded C),
        ((P + Q z.parameter).sliceDeriv hA hb hC 0).IsFredholm)
    (h : (P + Q z.parameter).IsOntoWith (range R) z.field) :
    ∃ Z : Set (lp (fun _ : ℕ => ℝ) 1), IsMeagre Z ∧ ∀ᶠ y in 𝓝 z, y.parameter ∉ Z →
      (P + Q y.parameter).IsOntoWith ∅ y.field := by
  obtain ⟨hA, hb⟩ : F.theory.IsField z.field := z.isSolution.isField
  have hτ := W.isEndSystem
  obtain ⟨C, hC⟩ := hτ.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hC
  obtain ⟨B, hB⟩ := hτ.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryValues
  obtain ⟨f, hf, hfw, Z, hZ, hZ', hfZ⟩ := hs.exists_isClosed hA hb hC hP hk hQ hr hrs (hF hA hb hC)
    fun p hp hpr => h hA hb hC p hp (forall_mem_range.2 fun i => by
      rw [← hpr i, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hr i] with x hx
      rw [← hx, toForm.inner_map_map])
  refine ⟨(· - z.parameter) ⁻¹' Z, ((hZ.isNowhereDense_iff.2 hZ').isMeagre).preimage_of_isOpenMap
    (continuous_sub_right _) (isOpenMap_sub_right _), ?_⟩
  obtain ⟨U, hU, hU'⟩ := hfZ.exists_mem
  have h0 := isSliceMap_seriesProblem hQ hA z.isSolution.equation_eq_zero hf hfw
  have hQ' (c : lp (fun _ : ℕ => ℝ) 1) : (P + Q c).toFun = (seriesProblem P Q).term c := rfl
  have h1 := Problem.SolutionSpace.eventually_exists_isTranslate hQ'
    (MetricFrame.isSmoothFamily_const 1) isCompact_empty (fun _ _ _ => rfl) W z hG
      (hQ.eventually_intertwinesUpTo hRb _) h0 hU
  filter_upwards [h1] with y hy hyZ
  obtain ⟨x, hx, hx0, g, w, hw, e⟩ := hy
  obtain ⟨e1, e2⟩ : (g • y).parameter = z.parameter + x.1 ∧
      (g • y).field = z.field + fun p => toForm (w p) := Prod.ext_iff.1 e
  obtain ⟨e3, e4⟩ := (Problem.SolutionSpace.exists_smul_eq_iff (z := y) (w := g • y)).1 ⟨g, rfl⟩
  rw [mem_preimage, e3, e1, add_sub_cancel_left] at hyZ
  have h2 := (equation_eq_zero_iff (g • y).isSolution.isField.1).1
    (g • y).isSolution.equation_eq_zero
  rw [e2] at h2
  have h3 := isOntoWith_empty_of_denseRange hA hb hC hw h2 (fun B hB => by
    rw [e1]
    exact hQ.toFun_add _ _ hB) (hU' x hx (congrArg Prod.fst hx0) hyZ) hτ.isExhaustion hB
      fun U hU hne => hτ.volume_eq_top hU (hM U hU hne)
  rw [← e2, ← e3] at h3
  exact h3.of_isGaugeEquivalent (g • y).isSolution.isField y.isSolution.isField e4.symm

end Perturbation

namespace QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **The ends with other perturbations of the slices.** -/
def withTerm (W : F.Ends N ε) (S : ∀ k, SliceTerm (N k).bundle) :
    F.Ends (fun k => ({ N k with term := S k } : SliceDatum J)) ε where
  endAt k :=
    { map := (W.endAt k).map
      mem_source_map := (W.endAt k).mem_source_map
      isIdentification := (W.endAt k).isIdentification }
  sign_mul_self := W.sign_mul_self
  time := W.time
  isEndSystem := W.isEndSystem

variable [I.Boundaryless] [J.Boundaryless] [T2Space M] [Finite κ] {P : Perturbation F}
  {A : M → FormSpace}

/-- **The linearised equation at a solution with non-degenerate limits** is a Fredholm operator. -/
theorem isFredholm_of_isSolution (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsRegular)
    (hP : (P.family Unit).IsAdapted W) (hs : F.IsSolution P.toFun A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) :
    (P.sliceDeriv hs.isConnection hb hC 0).IsFredholm := by
  obtain ⟨A₀, r, hA₀, hAA₀, hr⟩ := hx
  have h0 := (Perturbation.equation_problem_eq_zero_iff hs.isConnection).2 hs
  obtain ⟨L, hL, h1, -⟩ := W.hasDimension_of_memLp hP hN hA₀ hr (W.exists_norm_le hA₀ hr) hC
    ⟨hs.isConnection, hb⟩ hAA₀ (fun _ => .one)
      (F.theory.isCondition_of_subsingleton fun _ _ => ()) (l := ()) (by
        rw [h0]
        exact MemLp.zero)
  have h2 := Perturbation.linearization_apply (P := P) hL hs.isConnection hb hC
  exact (congrArg ContinuousLinearMap.IsFredholm (ContinuousLinearMap.ext fun J =>
    congrArg Prod.fst (h2 ((), J)))).mp (FloerAnalysis.isFredholm_equiv_comp h1
      (ContinuousLinearEquiv.uniqueProd ℝ _ Unit).symm
        (ContinuousLinearEquiv.prodUnique ℝ _ Unit)).1

/-- **The solutions are regular** if the linearised equation is onto there. -/
theorem isRegularTo_of_isOntoWith_empty (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsRegular)
    (hP : (P.family Unit).IsAdapted W) {x : ∀ k, (N k).CriticalClass}
    (h : ∀ A, F.theory.IsField A → F.IsSolution P.toFun A → A ∈ W.withLimits x → P.IsOntoWith ∅ A)
    (k : ℤ) : P.problem.IsRegularTo {z | z.2 ∈ W.withLimits x} k := by
  rintro ⟨⟨⟩, A⟩ ⟨hs, hx⟩ L hL - -
  have hs' := (Perturbation.equation_problem_eq_zero_iff hs.isField.1).1 hs.equation_eq_zero
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hC
  have h1 := (W.isFredholm_of_isSolution hN hP hs' hs.isField.2 hx hC).surjective_coprod
    (L := (0 : Unit →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)) fun p hp _ =>
      h A hs.isField hs' hx hs.isField.1 hs.isField.2 hC p hp fun R hR => hR.elim
  intro y
  obtain ⟨⟨_, K⟩, hK⟩ := h1 y.1
  refine ⟨((), K), (Perturbation.linearization_apply hL hs.isField.1 hs.isField.2 hC _).trans ?_⟩
  exact Prod.ext (by simpa using hK) rfl

open Perturbation in
/-- The coefficients of the singular solutions near a solution. -/
private theorem exists_isMeagre_of_mem_withLimits [∀ k, ConnectedSpace (N k).Slice]
    {R : ℕ → Perturbation F} {s ρ : ℕ → ℝ≥0} {Q : lp (fun _ : ℕ => ℝ) 1 → Perturbation F}
    (W : F.Ends N ε) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hs : IsGenericSeries R s) (hQ : IsSeriesOf R s Q)
    (hρ : ∀ i, 0 < ρ i) {r₀ : ℝ} (hR : ∀ i, W.VanishesWithin (R i) (ρ i) r₀)
    (hsρ : Summable fun i => s i * ((1 + (ρ i)⁻¹) * ((R i).bound + (R i).majorant.bound)))
    (z : (seriesProblem P Q).SolutionSpace univ) (hP : (P + Q z.parameter).IsSmoothTerm)
    (hW : ((P + Q z.parameter).family Unit).IsAdapted W) {x : ∀ k, (N k).CriticalClass}
    (hx : z.field ∈ W.withLimits x) (h : (P + Q z.parameter).IsOntoWith (range R) z.field) :
    ∃ Z : Set (lp (fun _ : ℕ => ℝ) 1), IsMeagre Z ∧ ∀ᶠ y in 𝓝 z, y.parameter ∉ Z →
      (P + Q y.parameter).IsOntoWith ∅ y.field := by
  have hs' := (equation_eq_zero_iff z.isSolution.isField.1).1 z.isSolution.equation_eq_zero
  obtain ⟨g, hg, ⟨k, hk⟩, K, hK⟩ := exists_forall_represents hN z.isSolution.isField.1 hx
    (hW.exists_isSolutionAfter (C := fun _ _ => ()) z.isSolution.isField.1 (l := ())
      ((equation_problem_eq_zero_iff hs'.isConnection).2 hs')) r₀
  choose r hr hrK using fun i => hK (R i) (ρ i) (hρ i) (hR i)
  have hrs : Summable fun i => s i * ‖r i‖₊ := NNReal.summable_of_le (fun i =>
    (mul_le_mul' le_rfl (hrK i)).trans_eq (mul_left_comm _ _ _)) (hsρ.mul_left K)
  have hf : F.theory.IsField (F.gaugeTransform g z.field) := ⟨hs'.isConnection.gaugeTransform hg, k,
    fun y => enorm_le_coe.1 ((F.forms.enorm_le_orderSize 1 _ y).trans (hk y))⟩
  have he : F.IsGaugeEquivalent z.field (F.gaugeTransform g z.field) := ⟨g, hg, rfl⟩
  set z' : (seriesProblem P Q).SolutionSpace univ :=
    ⟨(z.parameter, F.gaugeTransform g z.field), Problem.IsInvariant.mem_solutions z.2 hf he⟩
  obtain ⟨u, hu⟩ : ∃ u : F.boundedGaugeGroup, u • z = z' :=
    Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, he⟩
  have hx' : z'.field ∈ W.withLimits x := by
    obtain ⟨A₀, r, hA₀, hAA₀, hr⟩ := hx
    exact ⟨A₀, r, hA₀, hAA₀.of_isGaugeEquivalent he, hr⟩
  have hs'' := (equation_eq_zero_iff z'.isSolution.isField.1).1 z'.isSolution.equation_eq_zero
  obtain ⟨G, hG⟩ := W.exists_hasGap hM (fun k B _ f hf hf0 h0 =>
    (hN k).eq_zero_of_covForm B.2 ⟨hf, .of_compactSpace f, hf0⟩ h0) hs''.isConnection hx'
  have hRb : Summable fun i => s i * (R i).majorant.bound := NNReal.summable_of_le (fun i =>
    mul_le_mul' le_rfl (le_mul_of_one_le_of_le le_self_add le_add_self)) hsρ
  obtain ⟨Z, hZ, h1⟩ := exists_isMeagre_of_orderSize_le W hM hs hQ z' hP hRb hk hr hrs hG
    (fun _ hb _ hC => W.isFredholm_of_isSolution hN hW hs'' hb hx' hC)
    (h.of_isGaugeEquivalent z.isSolution.isField hf he)
  refine ⟨Z, hZ, ?_⟩
  rw [← hu] at h1
  filter_upwards [(continuous_const_smul u).continuousAt.eventually h1] with y hy hyZ
  obtain ⟨e1, e2⟩ := (Problem.SolutionSpace.exists_smul_eq_iff (z := y) (w := u • y)).1 ⟨u, rfl⟩
  rw [← e1] at hy
  exact (hy hyZ).of_isGaugeEquivalent (u • y).isSolution.isField y.isSolution.isField e2.symm

section Generic

open Perturbation

variable [SigmaCompactSpace M] [∀ k, ConnectedSpace (N k).Slice] {R : ℕ → Perturbation F}
  {s ρ : ℕ → ℝ≥0} {Q : lp (fun _ : ℕ => ℝ) 1 → Perturbation F} (W : F.Ends N ε)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hs : IsGenericSeries R s) (hQ : IsSeriesOf R s Q) (hρ : ∀ i, 0 < ρ i) {r₀ : ℝ}
  (hR : ∀ i, W.VanishesWithin (R i) (ρ i) r₀)
  (hsρ : Summable fun i => s i * ((1 + (ρ i)⁻¹) * ((R i).bound + (R i).majorant.bound)))
  {U : Set (lp (fun _ : ℕ => ℝ) 1)} (hP : ∀ c ∈ U, (P + Q c).IsSmoothTerm)
  {S : lp (fun _ : ℕ => ℝ) 1 → ∀ k, SliceTerm (N k).bundle} (hS : ∀ c ∈ U, ∀ k, (S c k).IsRegular)
  (hSN : ∀ c ∈ U, ∀ k X, (S c k).IsCritical X → (N k).term.IsCritical X)
  (hW : ∀ c ∈ U, ((P + Q c).family Unit).IsAdapted (W.withTerm (S c)))
include hM hs hQ hρ hR hsρ hP hS hSN hW

/-- The coefficients of the singular solutions near a connection. -/
private theorem exists_isMeagre_of_isNear (A₀ : M → FormSpace) :
    ∃ Z : Set (lp (fun _ : ℕ => ℝ) 1), IsMeagre Z ∧
      ∀ z : (seriesProblem P Q).SolutionSpace univ, T.IsNear z.field A₀ → z.parameter ∈ U →
        z.parameter ∉ Z → (∃ x, z.field ∈ (W.withTerm (S z.parameter)).withLimits x) →
          (P + Q z.parameter).IsOntoWith (range R) z.field →
            (P + Q z.parameter).IsOntoWith ∅ z.field := by
  have := Problem.SolutionSpace.secondCountableTopology (P := seriesProblem P Q) (K := univ) A₀
  let G : Set {z : (seriesProblem P Q).SolutionSpace univ // T.IsNear z.field A₀} :=
    {z | z.1.parameter ∈ U ∧ (∃ x, z.1.field ∈ (W.withTerm (S z.1.parameter)).withLimits x) ∧
      (P + Q z.1.parameter).IsOntoWith (range R) z.1.field}
  have key (z) (hz : z ∈ G) : ∃ Z : Set (lp (fun _ : ℕ => ℝ) 1), IsMeagre Z ∧ ∀ᶠ y in 𝓝 z.1,
      y.parameter ∉ Z → (P + Q y.parameter).IsOntoWith ∅ y.field := by
    obtain ⟨hzU, ⟨x, hx⟩, h⟩ := hz
    have (k : κ) : ConnectedSpace ({ N k with term := S z.1.parameter k } : SliceDatum J).Slice :=
      inferInstanceAs (ConnectedSpace (N k).Slice)
    exact exists_isMeagre_of_mem_withLimits (W.withTerm (S z.1.parameter)) hM (hS _ hzU) hs hQ hρ
      (fun i k A t X hA ht hX => hR i k A t X hA ht (hSN _ hzU k X hX)) hsρ z.1 (hP _ hzU)
        (hW _ hzU) hx h
  choose! Z hZ h using key
  obtain ⟨t, htG, ht, hGt⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := G) (f := fun z =>
    {y | y.1.parameter ∉ Z z → (P + Q y.1.parameter).IsOntoWith ∅ y.1.field})
      fun z hz => mem_nhdsWithin_of_mem_nhds
        (continuous_subtype_val.continuousAt.eventually (h z hz))
  refine ⟨⋃ z ∈ t, Z z, isMeagre_biUnion ht fun z hz => hZ z (htG hz), fun z hn hz hzZ hI hr => ?_⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hGt (show ⟨z, hn⟩ ∈ G from ⟨hz, hI, hr⟩))
  exact hzy fun h => hzZ (mem_biUnion hy h)

/-- **Generic coefficients.**  For all coefficients of the series off a set of the first category,
the linearised equation is onto at the solutions where it is onto together with the terms. -/
theorem exists_isMeagre_isOntoWith_empty (hN : ∀ k, (N k).term.IsRegular) :
    ∃ Z : Set (lp (fun _ : ℕ => ℝ) 1), IsMeagre Z ∧ ∀ c ∈ U, c ∉ Z → ∀ A, F.theory.IsField A →
      F.IsSolution (P + Q c).toFun A → (∃ x, A ∈ (W.withTerm (S c)).withLimits x) →
        (P + Q c).IsOntoWith (range R) A → (P + Q c).IsOntoWith ∅ A := by
  choose Z hZ h using exists_isMeagre_of_isNear W hM hs hQ hρ hR hsρ hP hS hSN hW
  -- the classes of the connections with given limits
  choose 𝒜 h𝒜 hc hA using exists_countable_inClass (Φ := W.toEnd) W.isEndSystem
  have (k : κ) : Finite (W.toEnd k).term.CriticalClass := (N k).term.finite_criticalClass (hN k)
  refine ⟨⋃ x, ⋃ A₀ ∈ 𝒜 x, Z A₀, isMeagre_iUnion fun x => isMeagre_biUnion (h𝒜 x) fun A₀ _ =>
    hZ A₀, fun c hcU hcZ A hf hI hx hr => ?_⟩
  obtain ⟨x', A₁, r, hA₁, hAA₁, hr'⟩ := hx
  choose B hB hB' using hr'
  obtain ⟨A₀, hA₀, u, hu, hn⟩ := hA (fun k => ⟦⟨(B k).1, hSN c hcU k _ (B k).2⟩⟧) A
    ⟨A₁, r, hA₁, hAA₁, fun k => ⟨_, rfl, hB' k⟩⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, ‖A₀ x‖ ≤ K := by
    obtain ⟨h1, r, hr⟩ := hc _ A₀ hA₀
    exact W.exists_norm_le h1 hr
  obtain ⟨K', hK'⟩ := hn.exists_norm_le
  have hf' : F.theory.IsField (F.gaugeTransform u A) := ⟨hf.1.gaugeTransform hu, K' + K, fun p =>
    (norm_le_norm_sub_add _ (A₀ p)).trans (add_le_add (hK' p) (hK p))⟩
  have he : F.IsGaugeEquivalent A (F.gaugeTransform u A) := ⟨u, hu, rfl⟩
  have hz : (c, F.gaugeTransform u A) ∈ (seriesProblem P Q).solutions univ :=
    Problem.IsInvariant.mem_solutions (z := (c, A))
      ⟨⟨hf, (equation_eq_zero_iff hf.1).2 hI, rfl⟩, mem_univ _⟩ hf' he
  exact (h A₀ ⟨_, hz⟩ hn hcU (fun h => hcZ (mem_iUnion.2 ⟨_, mem_biUnion hA₀ h⟩))
    ⟨x', A₁, r, hA₁, hAA₁.of_isGaugeEquivalent he, fun k => ⟨B k, hB k, hB' k⟩⟩
      (hr.of_isGaugeEquivalent hf hf' he)).of_isGaugeEquivalent hf' hf he.symm

end Generic

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
