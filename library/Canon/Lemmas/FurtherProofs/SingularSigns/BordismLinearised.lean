/-
The linearised equations of a connection over a cobordism as operators over the four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.FarOut
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.MovingMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.One
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldFamily
import Canon.Lemmas.FurtherProofs.SingularCobordism.Closure
import Canon.Lemmas.FurtherProofs.SingularCobordism.Deformation
import Canon.Lemmas.FurtherProofs.SingularCobordism.Solutions

/-!
# Linearised equations over a cobordism

The linearised equations of a connection over a cobordism with gauge fixing are those of the family
of equations over the four-orbifold.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.readValue_cobordismOperator`: the linearised equations on a
  smooth form.
* `FurtherProofs.Orbifold.IsCobordism.isReadAs_operator`: the linearised equations.
-/

open scoped Manifold ContDiff NNReal Quaternion Topology
open Set SingularInstanton MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (IsSmoothOver component readPath readValue)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]}

omit [MeasurableSpace X] [BorelSpace X] in
/-- The deformation operator on a smooth form over the complement. -/
theorem IsCobordism.deformation_eq_readValue (h : IsCobordism V G A₀ R F r) {A φ : PairPath}
    (hφ : ∀ ν, IsSmoothOver V (component φ ν)) {a z : X → FormSpace} (hz : F.forms.IsSmooth z)
    (e : ∀ x, (r x).2 ∈ V (r x).1 → z x = readPath R r φ x) {x : X} (hx : (r x).2 ∈ V (r x).1)
    (hA : a x = readPath R r (A - A₀) x) :
    F.deformation a z x = readValue R r (fun t => (divergence G A φ t,
      selfDualPart G (electric A φ) (fun s => covCurl (A s).2 (φ s).2) t)) x := by
  have hx' : (r (proj (lift x : Cover I X))).2 ∈ V (r (proj (lift x : Cover I X))).1 := by
    rwa [proj_lift]
  have h1 := h.isReading.deformation_readPath hφ (A - A₀) hx'
  rw [add_sub_cancel] at h1
  have h2 : z ∘ proj =ᶠ[𝓝 (lift x : Cover I X)] readPath R (r ∘ proj) φ := by
    filter_upwards [h.isThin_complement.isClosed.isOpen_compl.mem_nhds (not_not.2 hx')] with y hy
      using e _ (not_not.1 hy)
  have h3 := congrFun (QuaternionBundle.deformation_comp_proj (A := a) hz) (lift x)
  rw [Function.comp_apply, proj_lift] at h3
  rw [h3, InstantonKnot.QuaternionBundle.deformation_congr (B := readPath R (r ∘ proj) (A - A₀))
    ?_ h2, h1]
  · simp only [readValue, Function.comp_apply, proj_lift]
  · rw [Function.comp_apply, proj_lift, hA]
    simp only [readPath, Function.comp_apply, proj_lift]

omit [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] in
/-- The derivative of a one-form with respect to a parameter. -/
theorem IsCobordism.readValue_deriv (h : IsCobordism V G A₀ R F r) {x : X}
    (hx : (r x).2 ∈ V (r x).1) {p : ℝ → ℝ → Form} {v : FormSpace}
    (hv : HasDerivAt (fun s => readValue R r (fun t => (0, p s t)) x) v 0) :
    readValue R r (fun t => (0, fun k y => deriv (fun s => p s t k y) 0)) x = v := by
  have h1 (i : Fin 4) : HasDerivAt (fun s => readValue R r (fun t => (0, p s t)) x i) (v i) 0 := by
    have h2 := (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i : FormSpace →L[ℝ] ℍ[ℝ]).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ) hv
    exact h2
  set B : Matrix (Fin 3) (Fin 3) ℝ := fun i a => R (r x).1 (r x).2 i.succ a.succ
  have h0 := (h.isReading.det_pos hx).ne'
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ] at h0
  simp only [h.isReading.apply_zero_succ _ hx, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero] at h0
  have hB : B.det ≠ 0 := right_ne_zero_of_mul h0
  have h2 (k : Fin 3) : DifferentiableAt ℝ (fun s => p s (r x).1 k (r x).2) 0 := by
    have h3 : (fun s => p s (r x).1 k (r x).2) = fun s => ∑ i : Fin 3, B⁻¹ k i •
        (R (r x).1 (r x).2 0 0)⁻¹ • readValue R r (fun t => (0, p s t)) x i.succ := by
      funext s
      have h4 (i : Fin 3) : (R (r x).1 (r x).2 0 0)⁻¹ •
          readValue R r (fun t => (0, p s t)) x i.succ = ∑ a, B i a • p s (r x).1 a (r x).2 :=
        inv_smul_smul₀ (left_ne_zero_of_mul h0) _
      have h5 := InstantonKnot.sum_smul_sum_smul B⁻¹ B (fun a => p s (r x).1 a (r x).2) k
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB)] at h5
      simp only [h4, h5]
      simp [Matrix.one_apply]
    rw [h3]
    exact .fun_sum fun i _ => ((h1 i.succ).differentiableAt.fun_const_smul _).fun_const_smul _
  refine PiLp.ext (Fin.cases ((hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])).unique (h1 0)) fun i => ?_)
  exact ((HasDerivAt.fun_sum fun a _ => (h2 a).hasDerivAt.const_smul (B i a)).const_smul
    (R (r x).1 (r x).2 0 0)).unique (h1 i.succ)

omit [MeasurableSpace X] [BorelSpace X] in
/-- **The linearised equations on a smooth form** over the complement. -/
theorem IsCobordism.readValue_cobordismOperator (h : IsCobordism V G A₀ R F r)
    {P : ℝ → Form → Form} {Q : (X → FormSpace) → X → FormSpace} (hP : IsPathTermOf F V R A₀ r P Q)
    {A φ : PairPath} {a z : X → FormSpace} (ha : F.IsConnection a)
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) (hz : F.IsConnection z)
    (hφ : ∀ x, (r x).2 ∈ V (r x).1 → z x = readPath R r φ x)
    (hs : ∀ ν, IsSmoothOver V (component φ ν)) {x : X} (hx : (r x).2 ∈ V (r x).1) {v : FormSpace}
    (hv : HasDerivAt (fun s : ℝ => Q (a + s • z) x) v 0) :
    readValue R r (cobordismOperator V G P A φ) x = F.deformation a z x + v := by
  have e6 (s : ℝ) : Q (a + s • z) x =
      readValue R r (fun t => (0, P t ((A t).2 + s • (φ t).2))) x := by
    refine hP (A + s • φ) _ (ha.add (hz.const_smul s)) (fun y hy => ?_) x hx
    rw [Pi.add_apply, hA y hy, Pi.smul_apply, hφ y hy]
    refine PiLp.ext fun μ => ?_
    have h3 (ν : Fin 4) : component (A + s • φ - A₀) ν (r y).1 (r y).2 =
        component (A - A₀) ν (r y).1 (r y).2 + s • component φ ν (r y).1 (r y).2 :=
      ν.cases (add_sub_right_comm _ _ _) fun a => add_sub_right_comm _ _ _
    simp [readPath, h3, Finset.sum_add_distrib, Finset.smul_sum, smul_comm s]
  rw [h.deformation_eq_readValue hs hz.1 hφ hx (hA x hx),
    ← h.readValue_deriv hx (hv.congr_of_eventuallyEq (.of_forall fun s => (e6 s).symm))]
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · exact (indicator_of_mem hx _).trans (add_zero (divergence G A φ (r x).1 (r x).2)).symm
  · have h3 (a : Fin 3) : (cobordismOperator V G P A φ (r x).1).2 a (r x).2 = _ :=
      indicator_of_mem hx _
    simp [readValue, h3, Finset.sum_add_distrib, smul_add]

/-- **The linearised equations** over the orbifold. -/
theorem IsCobordism.isReadAs_operator (h : IsCobordism V G A₀ R F r) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) {Q : Family F Unit} (hQ : Q.metric () = 1)
    {P : ℝ → Form → Form} (hP : IsPathTermOf F V R A₀ r P (Q.term ())) {A : PairPath}
    {a : X → FormSpace} (ha : F.theory.IsField a)
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) :
    IsReadAs F V G R r (cobordismOperator V G P A) (Q.operator () a) := by
  intro φ hφ
  have : T2Space X := .of_injective_continuous h.injective h.continuous
  refine ⟨fun t x hx => ⟨indicator_of_notMem hx _, fun k => indicator_of_notMem hx _⟩, ?_⟩
  obtain ⟨u, hu, hc, e⟩ := h.exists_isSmooth_readPath hφ
  have e' : (fun x => InstantonKnot.toForm (u x)) = readPath R r φ := funext e
  obtain ⟨K, hK⟩ := hu.exists_isJet hc
  obtain ⟨S, -, hS, -⟩ := Q.exists_perturbation ()
  obtain ⟨L, hL, h1⟩ := Q.exists_operator_eq () ha hC
  have hφ' := QuaternionBundle.isConnection_toForm (F := F) hu
  refine ⟨K, ?_⟩
  have h2 : eLpNorm (fun x => InstantonKnot.toForm (u x)) 2 T.volume ≠ ⊤ := by
    rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => InstantonKnot.toForm.norm_map (u x)),
      ← eLpNorm_congr_ae hK.fst_ae_eq]
    exact Lp.eLpNorm_ne_top _
  filter_upwards [h.ae_mem, hK.fst_ae_eq, (hL 0 K u hK).1,
    Perturbation.ae_majorant_ne_top (P := S) hφ'.1 h2] with x hx e1 e2 e3
  have e4 : InstantonKnot.toForm ((L (0, K)).1 x) =
      F.deformation a (fun x => InstantonKnot.toForm (u x)) x +
        S.deriv a (fun x => InstantonKnot.toForm (u x)) x :=
    e2.unique (Family.hasDerivAt_sliceEquation (fun _ => by rw [hQ]; rfl) hS ha.1 hφ' e3)
  refine ⟨(congrArg InstantonKnot.toForm e1).trans (e x), ?_⟩
  have e5 := Perturbation.hasDerivAt_toFun ha.1 hφ' x e3
  rw [h1, e4, h.readValue_cobordismOperator hP ha.1 hA hφ' (fun y _ => e y)
    (h.isSmoothOver_component hφ) hx (by rwa [← hS])]

end FurtherProofs.Orbifold
