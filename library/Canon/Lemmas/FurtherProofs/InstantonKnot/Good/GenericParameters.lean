/-
Generic multiples of further terms make instantons regular.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CountableClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.CriticalSet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.GaugeObstruction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.InstantonTrajectory
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Inverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Invariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.ParameterMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Trajectory
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.NearbySolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LineTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Gap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Solution

/-!
# Generic coefficients

Let the critical connections of a perturbed Chern-Simons function be regular, and let further terms
not change them.  If multiples of these terms with generic small coefficients are added, all
instantons are regular at which the linearised equation is onto together with these terms.

Near such an instanton the equation with the coefficients as parameters is a submersion.  So the
coefficients of its singular solutions form a meagre set.  The space of all solutions is covered by
countably many neighbourhoods of this kind.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.IsRegular.exists_isRegularWith_empty`: generic
  coefficients.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace twistForm_apply)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S Q : SliceTerm F} {ι : Type*} [Fintype ι]
  {R : ι → SliceTerm F} {A a : ℝ × N → FormSpace}

variable (S R) in
/-- The term with multiples of other terms. -/
private theorem line_toFun_add_combination (c : ι → ℝ) (A : ℝ × N → FormSpace) :
    (S + combination R c).line.toFun A = S.line.toFun A + ∑ j, c j • (R j).line.toFun A := by
  funext p
  simp only [line_toFun, add_toFun, combination_toFun, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, map_add, map_sum, map_smul]

/-- The derivative of the term with multiples of other terms. -/
private theorem line_deriv_add_combination (c : ι → ℝ) (hA : F.cylinder.IsConnection A)
    (ha : F.cylinder.IsConnection a) : (S + combination R c).line.deriv A a =
      S.line.deriv A a + ∑ j, c j • (R j).line.deriv A a := by
  funext p
  have h1 := congrFun (combination_deriv R c (hA.isConnectionPath_timeSlice.isConnection p.1)
    (ha.isConnectionPath_timeSlice.isConnection p.1)) p.2
  have h2 : (S + combination R c).deriv (timeSlice A p.1) (timeSlice a p.1) p.2 =
      S.deriv (timeSlice A p.1) (timeSlice a p.1) p.2 +
        (combination R c).deriv (timeSlice A p.1) (timeSlice a p.1) p.2 := rfl
  rw [line_deriv, h2, h1]
  simp only [line_deriv, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, map_add, map_sum, map_smul]

variable [T2Space N] [ConnectedSpace N] {C k : ℝ≥0}
  {q : ι → Lp (ImaginaryForm 4) 2 T.cylinder.volume}

namespace IsInstanton

/-- The values of directions at instantons are of class `L²_1`. -/
private theorem exists_represents (hS : S.IsRegular) (hA : S.IsInstanton A) (hQ : S.IsDirection Q) :
    ∃ r : F.cylinder.imaginaryValues.jets,
      Represents (F.cylinder.imaginaryValues.jetValue r) (Q.line.toFun A) := by
  obtain ⟨r, hr⟩ := hA.exists_toFun_eq_zero hS hQ
  have h1 : F.cylinder.imaginaryValues.IsSmooth fun p => imaginaryPart (Q.line.toFun A p) :=
    (MetricBundle.isParallel_projection
      (F.cylinder.isInvariant_imaginary.tensor T.cylinder.values)).isSmooth
        (Q.line.isSmooth hA.isConnection)
  obtain ⟨J, hJ⟩ := h1.exists_isJet (.intro (isCompact_Icc.prod isCompact_univ)
    fun p (hp : p ∉ Icc (-r) r ×ˢ (univ : Set N)) => by
      have h2 : r ≤ |p.1| := not_lt.1 fun h => hp ⟨abs_le.1 h.le, mem_univ _⟩
      rw [line_toFun, hr p.1 h2, Pi.zero_apply, map_zero, map_zero])
  exact ⟨J, hJ.fst_ae_eq.mono fun p hp => (congrArg toForm hp).trans
    (toForm_imaginaryPart fun i => Q.line.re_eq_zero p i hA.isConnection)⟩

/-- The linearised equation is onto together with terms if no obstruction is orthogonal to them. -/
private theorem exists_sliceDeriv_add_eq (hS : S.IsRegular) (hA : S.IsInstanton A)
    (hb : ∃ K, ∀ p, ‖A p‖ ≤ K) (hC : F.cylinder.imaginaryForms.IsEmbedded C)
    (h : S.IsRegularWith (range R) A) (hq : ∀ j, Represents (q j) ((R j).line.toFun A))
    (y : Lp (ImaginaryForm 4) 2 T.cylinder.volume) : ∃ J, ∃ c : ι → ℝ,
      S.line.sliceDeriv hA.isConnection hb hC 0 J + ∑ j, c j • q j = y := by
  obtain ⟨K, -, h1⟩ := (hA.isFredholm_sliceDeriv hS hb hC).exists_preimage (q := q)
    fun p hp hpq => by
      obtain ⟨ψ, hψ, hpψ⟩ := exists_isObstruction hA.isConnection hb hC hp
      obtain rfl : ψ = 0 := h ψ hψ (forall_mem_range.2 fun j => by
        rw [← hpq j, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hpψ, hq j] with x h2 h3
        rw [← h2, ← h3, toForm.inner_map_map])
      refine Lp.ext ?_
      filter_upwards [hpψ, Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with x h1 h2
      rw [h2]
      exact toForm.injective (h1.trans (map_zero toForm).symm)
  exact (h1 y).imp fun J hJ => hJ.imp fun c hc => hc.1

/-- The coefficients of the singular solutions near an instanton, with gauge fixing. -/
private theorem exists_isSingularSet (hS : S.IsRegular) (hS' : S.IsSmoothTerm)
    (hR : ∀ j, S.IsDirection (R j)) (hA : S.IsInstanton A) (hb : ∃ K, ∀ p, ‖A p‖ ≤ K)
    (hk : ∀ p, F.cylinder.forms.orderSize 1 A p ≤ k)
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) (h : S.IsRegularWith (range R) A) :
    ∃ q, (∀ j, Represents (q j) ((R j).line.toFun A)) ∧
      ∃ Z, S.line.IsSingularSet (fun j => (R j).line) q hA.isConnection hb hC Z := by
  choose r hr using fun j => hA.exists_represents hS (hR j)
  have hF (c : ℝ) : F.cylinder.imaginaryForms.IsIdentification F.cylinder.imaginaryForms
      (translate N c) := (F.toMetricBundle.isIdentification_translate c).forms.restrict _ _
  obtain ⟨τ, hτ⟩ := T.exists_isEndSystem_cylinder
  obtain ⟨K, hK⟩ := MetricBundle.exists_isCurvatureBound_of_translate hF
  obtain ⟨K', hK'⟩ := MetricBundle.exists_isCurvatureBound_of_translate fun c => (hF c).forms
  obtain ⟨D, hD⟩ := T.exists_isSobolevPiece_cylinder
  have h1 : S.line.IsSmoothTerm := hS'.perturbation _ _
  have h2 (j : ι) : (R j).line.IsSmoothTerm := (hR j).isSmoothTerm.perturbation _ _
  exact ⟨_, hr, Perturbation.exists_isSingularSet hA.isConnection hb hC h1 h2
    hτ.isSecondExhaustion hK hK' hD hk (hA.isFredholm_sliceDeriv hS hb hC) (fun j => rfl)
      (hA.exists_sliceDeriv_add_eq hS hb hC h hr)⟩

end IsInstanton

end SliceTerm

namespace SliceDatum

open SliceTerm (combination line_toFun_add_combination line_deriv_add_combination)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {ι : Type*} [Fintype ι] {R : ι → SliceTerm N.bundle}
  {A : ℝ × N.Slice → FormSpace} {c : ι → ℝ}

variable (N R) in
/-- The equation over the cylinder, with the coefficients of the terms `R j` as parameters. -/
private def problem : Problem N.bundle.cylinder.theory (ι → ℝ) Unit where
  metric _ := 1
  term c := (N.term + combination R c).line.toFun
  condition _ _ := ()

private theorem isGaugeInvariant_problem : (problem N R).IsGaugeInvariant where
  term_gaugeTransform c A u x hA hu := PiLp.ext fun i => by
    have h := (N.term + combination R c).line.toFun_gaugeTransform hA hu x i
    rw [twistForm_apply, inv_inv]
    exact h
  isCondition := Theory.isCondition_of_subsingleton _ _

private instance : (problem N R).IsInvariant univ :=
  isGaugeInvariant_problem.isInvariant fun _ _ _ _ => trivial

private theorem equation_eq_zero_iff (hA : N.bundle.cylinder.IsConnection A) :
    (problem N R).equation (c, A) = 0 ↔ (N.term + combination R c).IsSolutionOn univ A := by
  let N' : SliceDatum J := { N with term := N.term + combination R c }
  have h1 := equation_family_eq_zero_iff_isSolutionOn (N := N') (Λ := Unit) (l := ())
    (C := fun _ _ => ()) (B := A) hA
  have h2 : (problem N R).equation (c, A) =
      ((N'.family Unit).problem fun _ _ => ()).equation ((), A) :=
    funext fun p => congrArg (_ + ·) (congrFun (congrFun (N'.perturbation.family_term ()).symm A) p)
  rw [h2]
  exact h1

section Slice

variable (hA : N.bundle.cylinder.IsConnection A) (hb : ∃ K, ∀ p, ‖A p‖ ≤ K) {C : ℝ≥0}
  (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C)
  {q : ι → Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}

/-- The equation with gauge fixing near a solution. -/
private theorem isSliceMap (h0 : (problem N R).equation (c, A) = 0)
    (hq : ∀ j, Represents (q j) ((R j).line.toFun A)) : (problem N R).IsSliceMap (c, A) fun z =>
      ((N.term + combination R c).line.parameterMap (fun j => (R j).line) q hA hb hC z, ()) where
  continuous := (Perturbation.contDiff_parameterMap hA hb hC).continuous.prodMk continuous_const
  apply_eq c' K w hw := by
    refine ⟨?_, rfl⟩
    filter_upwards [Perturbation.represents_parameterMap hA hb hC hq c' hw] with p hp
    refine hp.trans ?_
    have ha := QuaternionBundle.isConnection_toForm (F := N.bundle.cylinder) hw.isSmooth
    set a := fun p => toForm (w p)
    have h1 := QuaternionBundle.equation_add_fixing (F := N.bundle.cylinder) 1
      (hA.1.isSmoothAt p) (ha.1.isSmoothAt p)
    rw [QuaternionBundle.deformation_stretch isOpen_univ (fun _ _ => rfl) (mem_univ p) A
      (ha.1.isSmoothAt p), MetricFrame.Stretch.components_of_eq_one _ _ rfl] at h1
    have h2 : N.bundle.cylinder.theory.equation 1 A p =
        -(N.term + combination R c).line.toFun A p := eq_neg_of_add_eq_zero_left (congrFun h0 p)
    show _ = N.bundle.cylinder.theory.equation 1 (A + a) p +
      (N.term + combination R (c + c')).line.toFun (A + a) p +
        N.bundle.cylinder.theory.fixing 1 A a p
    rw [add_right_comm (N.bundle.cylinder.theory.equation 1 (A + a) p), h1, h2]
    simp only [line_toFun_add_combination, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, add_smul,
      Finset.sum_add_distrib]
    abel

/-- Solutions are regular if the linearised equation has dense range. -/
private theorem isRegularWith_of_denseRange [ConnectedSpace N.Slice]
    (y : (problem N R).SolutionSpace univ) {x : (ι → ℝ) × N.bundle.cylinder.imaginaryForms.jets}
    {w : ℝ × N.Slice → ImaginaryForm 4} (hw : N.bundle.cylinder.imaginaryForms.IsJet x.2.1 w)
    (h1 : y.parameter = c + x.1) (h2 : y.field = A + fun p => toForm (w p))
    (h : DenseRange ((N.term + combination R c).line.sliceDeriv hA hb hC x.2 +
      ∑ j, x.1 j • (R j).line.jetDeriv hA hC x.2)) :
    (N.term + combination R y.parameter).IsRegularWith ∅ y.field := by
  have hB := hA.add (QuaternionBundle.isConnection_toForm hw.isSmooth)
  have h3 : (N.term + combination R y.parameter).IsSolutionOn univ y.field :=
    (equation_eq_zero_iff y.isSolution.isField.1).1 y.isSolution.equation_eq_zero
  intro ψ hψ _
  have h4 := h3.apply_zero_eq_zero y.isSolution.isField.2 hψ
  rw [h2] at hψ
  refine Perturbation.IsObstruction.eq_zero_of_denseRange (R := fun j => (R j).line) (c := x.1) hA
    hb hC hw (fun a ha => ?_) h hψ h4
  rw [line_deriv_add_combination _ hB ha, line_deriv_add_combination _ hB ha, h1]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_assoc]

end Slice

variable [ConnectedSpace N.Slice] (hE : finrank ℝ E = 3) (hN : N.term.IsSmoothTerm)
include hE hN

section Solution

variable (z : (problem N R).SolutionSpace univ) (hz1 : ‖z.parameter‖ < 1)
  (hS : (N.term + combination R z.parameter).IsRegular)
  (hR : ∀ j, (N.term + combination R z.parameter).IsDirection (R j))
  (h : (N.term + combination R z.parameter).IsRegularWith (range R) z.field)
include hz1 hS hR h

/-- The coefficients of the singular solutions near a trajectory. -/
private theorem exists_isMeagre_of_isTrajectory {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (N.term + combination R z.parameter).IsTrajectory X Y a) (hz : z.field = pathForm a) :
    ∃ Z : Set (ι → ℝ), IsMeagre Z ∧ ∀ᶠ y in 𝓝 z, y.parameter ∉ Z →
      (N.term + combination R y.parameter).IsRegularWith ∅ y.field := by
  obtain ⟨hA, hb⟩ : N.bundle.cylinder.IsConnection z.field ∧ ∃ K, ∀ p, ‖z.field p‖ ≤ K :=
    z.isSolution.isField
  obtain ⟨C, hC⟩ : ∃ C, N.bundle.cylinder.imaginaryForms.IsEmbedded C :=
    N.frame.exists_isSobolevPiece_cylinder.imp' _ fun _ h =>
      N.bundle.cylinder.imaginaryForms.isEmbedded h
  have hS' : (N.term + combination R z.parameter).IsSmoothTerm := SliceTerm.isSmoothTerm_ofField
    (hN.add (SliceTerm.isSmoothTerm_combination _ fun j => (hR j).isSmoothTerm))
  obtain ⟨k, hk⟩ := (ha.hasNondegenerateEnds hE hS).orderSize_le 1
  obtain ⟨G, hG⟩ := ha.exists_hasGap hE hS
  rw [← hz] at hk hG
  obtain ⟨q, hq, Z, hZ⟩ := SliceTerm.IsInstanton.exists_isSingularSet hS hS' hR
    (hz ▸ ha.isInstanton) hb hk hC h
  refine ⟨(· - z.parameter) ⁻¹' Z, hZ.isMeagre.preimage_of_isOpenMap (continuous_sub_right _)
    (isOpenMap_sub_right _), ?_⟩
  obtain ⟨M, Q, hQ⟩ := N.term.line.exists_majorant_bound_le fun j => (R j).line
  have hQ' (c : ι → ℝ) : (Q c).toFun = (problem N R).term c := funext fun A =>
    ((hQ c).1 A).trans (line_toFun_add_combination N.term R c A).symm
  have hM : ∀ᶠ c in 𝓝 z.parameter, (Q c).majorant.bound ≤ M := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz1] with c hc
    exact (hQ c).2 hc.le
  obtain ⟨U, hU, hU'⟩ := hZ.eventually_denseRange.exists_mem
  filter_upwards [z.eventually_exists_isTranslate hQ' (MetricFrame.isSmoothFamily_const 1)
    isCompact_empty (fun _ _ _ => rfl) N.cylinder hG hM
      (isSliceMap hA hb hC z.isSolution.equation_eq_zero hq) hU] with y hy hyZ
  obtain ⟨x, hx, hx0, g, w, hw, e⟩ := hy
  have e1 : y.parameter = z.parameter + x.1 := congrArg Prod.fst e
  have e2 : (g • y).field = z.field + fun p => toForm (w p) := congrArg Prod.snd e
  rw [← SliceTerm.isRegularWith_gaugeTransform_iff y.isSolution.isField.1
    (QuaternionBundle.inv_mem_gaugeGroup g.1.2)]
  exact isRegularWith_of_denseRange hA hb hC (g • y) hw e1 e2
    (hU' x hx (congrArg Prod.fst hx0) (by rwa [mem_preimage, e1, add_sub_cancel_left] at hyZ))

/-- The coefficients of the singular solutions near an instanton. -/
private theorem exists_isMeagre_of_isInstanton
    (hz : (N.term + combination R z.parameter).IsInstanton z.field) :
    ∃ Z : Set (ι → ℝ), IsMeagre Z ∧ ∀ᶠ y in 𝓝 z, y.parameter ∉ Z →
      (N.term + combination R y.parameter).IsRegularWith ∅ y.field := by
  obtain ⟨X, Y, a, ha, he⟩ := hz.exists_isTrajectory hE hS
  have hf : N.bundle.cylinder.theory.IsField (pathForm a) := by
    obtain ⟨K, hK⟩ := (ha.hasNondegenerateEnds hE hS).orderSize_le 0
    exact ⟨ha.isInstanton.isConnection, K, fun p => enorm_le_coe.1
      ((MetricBundle.orderSize_zero ..).symm.trans_le (hK p))⟩
  set z' : (problem N R).SolutionSpace univ :=
    ⟨(z.parameter, pathForm a), Problem.IsInvariant.mem_solutions z.2 hf he⟩
  obtain ⟨g, hg⟩ : ∃ g : N.bundle.cylinder.boundedGaugeGroup, g • z = z' :=
    Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, he⟩
  have key (𝓢 : Set (SliceTerm N.bundle)) (y : (problem N R).SolutionSpace univ) :
      (N.term + combination R y.parameter).IsRegularWith 𝓢 (g • y).field ↔
        (N.term + combination R y.parameter).IsRegularWith 𝓢 y.field :=
    SliceTerm.isRegularWith_gaugeTransform_iff y.isSolution.isField.1
      (QuaternionBundle.inv_mem_gaugeGroup g.1.2)
  obtain ⟨Z, hZ, h1⟩ := exists_isMeagre_of_isTrajectory hE hN z' hz1 hS hR (hg ▸ (key _ z).2 h) ha
    rfl
  refine ⟨Z, hZ, ?_⟩
  rw [← hg] at h1
  filter_upwards [(continuous_const_smul g).continuousAt.eventually h1] with y hy hyZ
  exact (key _ y).1 (hy hyZ)

end Solution

/-- The coefficients of the singular instantons near a connection. -/
private theorem exists_isMeagre_of_isNear {U : Set (ι → ℝ)} (hU : ∀ c ∈ U, ‖c‖ < 1)
    (hS : ∀ c ∈ U, (N.term + combination R c).IsRegular)
    (hR : ∀ c ∈ U, ∀ j, (N.term + combination R c).IsDirection (R j))
    (A₀ : ℝ × N.Slice → FormSpace) : ∃ Z : Set (ι → ℝ), IsMeagre Z ∧
      ∀ z : (problem N R).SolutionSpace univ, N.frame.cylinder.IsNear z.field A₀ →
        z.parameter ∈ U → z.parameter ∉ Z →
          (N.term + combination R z.parameter).IsInstanton z.field →
            (N.term + combination R z.parameter).IsRegularWith (range R) z.field →
              (N.term + combination R z.parameter).IsRegularWith ∅ z.field := by
  have := Problem.SolutionSpace.secondCountableTopology (P := problem N R) (K := univ) A₀
  let G : Set {z : (problem N R).SolutionSpace univ // N.frame.cylinder.IsNear z.field A₀} :=
    {z | z.1.parameter ∈ U ∧ (N.term + combination R z.1.parameter).IsInstanton z.1.field ∧
      (N.term + combination R z.1.parameter).IsRegularWith (range R) z.1.field}
  choose! Z hZ h using fun z (hz : z ∈ G) => exists_isMeagre_of_isInstanton hE hN z.1
    (hU _ hz.1) (hS _ hz.1) (hR _ hz.1) hz.2.2 hz.2.1
  obtain ⟨t, htG, ht, hGt⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := G) (f := fun z =>
    {y | y.1.parameter ∉ Z z → (N.term + combination R y.1.parameter).IsRegularWith ∅ y.1.field})
      fun z hz => mem_nhdsWithin_of_mem_nhds
        (continuous_subtype_val.continuousAt.eventually (h z hz))
  refine ⟨⋃ z ∈ t, Z z, isMeagre_biUnion ht fun z hz => hZ z (htG hz), fun z hn hz hzZ hI hr => ?_⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hGt (show ⟨z, hn⟩ ∈ G from ⟨hz, hI, hr⟩))
  exact hzy fun h => hzZ (mem_biUnion hy h)

omit hE hN [Fintype ι] in
/-- Instantons for a term with the same critical connections have limits. -/
private theorem exists_mem_withLimits {S : SliceTerm N.bundle} (hS : S.IsRegular)
    (h : ∀ X, S.IsCritical X → N.term.IsCritical X) (hA : S.IsInstanton A) :
    ∃ x, A ∈ N.cylinder.withLimits x := by
  let N' : SliceDatum J := { N with term := S }
  have : ConnectedSpace N'.Slice := ‹ConnectedSpace N.Slice›
  obtain ⟨s, s', A₀, r, hA₀, hA', hr⟩ :=
    SliceTerm.IsInstanton.exists_mem_withLimits (N := N') hS hA
  obtain ⟨X, -, hX⟩ := hr (.inl 0)
  obtain ⟨Y, -, hY⟩ := hr (.inr 0)
  exact ⟨fun
    | .inl _ => ⟦⟨X.1, h _ X.2⟩⟧
    | .inr _ => ⟦⟨Y.1, h _ Y.2⟩⟧, A₀, r, hA₀, hA', fun
    | .inl 0 => ⟨_, rfl, hX⟩
    | .inr 0 => ⟨_, rfl, hY⟩⟩

/-- Generic coefficients for the slice term of a datum. -/
private theorem exists_isRegularWith_empty (hS : N.term.IsRegular)
    (hR : ∀ j, N.term.IsDirection (R j)) {V : Set (ι → ℝ)} (hV : V ∈ 𝓝 0) :
    ∃ c ∈ V, ∀ A, (N.term + combination R c).IsInstanton A →
      (N.term + combination R c).IsRegularWith (range R) A →
        (N.term + combination R c).IsRegularWith ∅ A := by
  obtain ⟨U, hUV, hU, h0⟩ := mem_nhds_iff.1 (inter_mem hV (inter_mem
    (Metric.ball_mem_nhds (0 : ι → ℝ) one_pos) (hS.eventually_isRegular_add hR)))
  have hUR (c) (hc : c ∈ U) (j : ι) : (N.term + combination R c).IsDirection (R j) := by
    have h1 := (hUV hc).2.2.2
    obtain ⟨r, hr, h2⟩ := (hR j).exists_toFun_eq_zero
    exact ⟨(hR j).isSmoothTerm, ⟨r, hr, fun X A hX => h2 X A ((h1 X).1 hX)⟩, fun X Y hX hY =>
      (hR j).function_eq X Y ((h1 X).1 hX) ((h1 Y).1 hY)⟩
  choose Z hZ h using exists_isMeagre_of_isNear hE hN
    (fun c hc => mem_ball_zero_iff.1 (hUV hc).2.1) (fun c hc => (hUV hc).2.2.1) hUR
  -- the classes of the connections with given limits
  choose 𝒜 h𝒜 hc hA using exists_countable_inClass (Φ := N.cylinder.toEnd) N.cylinder.isEndSystem
  have (k : Fin 1 ⊕ Fin 1) : Finite (N.cylinder.toEnd k).term.CriticalClass := by
    rcases k with k | k <;> exact N.term.finite_criticalClass hS
  have hM : IsMeagre (⋃ x, ⋃ A₀ ∈ 𝒜 x, Z A₀) :=
    isMeagre_iUnion fun x => isMeagre_biUnion (h𝒜 x) fun A₀ _ => hZ A₀
  obtain ⟨c, hcU, hcM⟩ := (dense_of_mem_residual hM).inter_open_nonempty U hU ⟨0, h0⟩
  refine ⟨c, (hUV hcU).1, fun A hI hr => ?_⟩
  obtain ⟨x, hx⟩ := exists_mem_withLimits (hUV hcU).2.2.1 (fun X => ((hUV hcU).2.2.2 X).1) hI
  obtain ⟨A₀, hA₀, u, hu, hn⟩ := hA x A hx
  have hI' := hI.toIsSolutionOn.gaugeTransform hu
  have hf : N.bundle.cylinder.theory.IsField (N.bundle.cylinder.gaugeTransform u A) := by
    obtain ⟨h1, r, hr⟩ := hc x A₀ hA₀
    obtain ⟨B, hB⟩ := N.cylinder.exists_norm_le h1 hr
    obtain ⟨B', hB'⟩ := hn.exists_norm_le
    exact ⟨hI'.isConnection, B' + B, fun p =>
      (norm_le_norm_sub_add _ (A₀ p)).trans (add_le_add (hB' p) (hB p))⟩
  have key (𝓢 : Set (SliceTerm N.bundle)) := SliceTerm.isRegularWith_gaugeTransform_iff
    (S := N.term + combination R c) (𝓢 := 𝓢) hI.isConnection hu
  refine (key ∅).1 (h A₀ ⟨(c, _), ⟨⟨hf, (equation_eq_zero_iff hf.1).2 hI', rfl⟩, mem_univ _⟩⟩ hn hcU
    (fun h => hcM (mem_iUnion.2 ⟨x, mem_biUnion hA₀ h⟩)) ⟨hI', ?_⟩ ((key _).2 hr))
  exact hI.integrable.congr (.of_forall fun t =>
    (hI.toIsSolutionOn.sliceEnergy_gaugeTransform hu (mem_univ t)).symm)

end SliceDatum

/-- **Generic coefficients.**  There are arbitrarily small multiples of the terms `R j` which make
all instantons regular at which the linearised equation is onto together with these terms. -/
theorem SliceTerm.IsRegular.exists_isRegularWith_empty {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N]
    [T2Space N] [CompactSpace N] [SecondCountableTopology N] [ConnectedSpace N]
    {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {ι : Type*} [Fintype ι]
    {R : ι → SliceTerm F} (hE : finrank ℝ E = 3) (hS : S.IsRegular) (hS' : S.IsSmoothTerm)
    (hR : ∀ j, S.IsDirection (R j)) {V : Set (ι → ℝ)} (hV : V ∈ 𝓝 0) :
    ∃ c ∈ V, ∀ A, (S + combination R c).IsInstanton A →
      (S + combination R c).IsRegularWith (range R) A →
        (S + combination R c).IsRegularWith ∅ A := by
  obtain rfl := BorelSpace.measurable_eq (α := N)
  exact SliceDatum.exists_isRegularWith_empty (N := ⟨N, T, F, S⟩) hE hS' hS hR hV

end FurtherProofs.InstantonKnot
