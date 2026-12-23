/-
Local gauges of a bundle given by transition functions, and the forms of a connection in them,
read in charts.
-/
import Canon.Gauge.MatrixBundle
import Canon.Lemmas.Gauge.Patching.LimitCocycle
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Local gauges

A local gauge of a bundle `P` on a set `U` is a family `σ i` with values in the group and
`σ i * g i j = σ j`: a section over `U`.  In it a connection has the form
`σ A σ⁻¹ - dσ σ⁻¹`, and two local gauges differ by a transition function `g` with
`dg = g β - α g` for the two forms.  These are the data of which Uhlenbeck's compactness theorem
takes limits.

## Main definitions

* `Gauge.MatrixBundle.IsLocalGauge`, `Gauge.MatrixBundle.gaugeTransition`: local gauges and their
  transition functions.
* `Gauge.MatrixBundle.Connection.gaugedForm`: the form of a connection in a local gauge, in a
  chart.

## Main results

* `Gauge.MatrixBundle.Connection.fderiv_gaugeTransition`: the equation of the transition
  functions.
* `Gauge.MatrixBundle.Connection.gaugedForm_change_chart`: the change of chart.
-/

open Set
open scoped Manifold ContDiff Topology Ring

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.MatrixBundle

universe w

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] {G : Submonoid 𝔸} {P : MatrixBundle.{w} I M G} {U V : Set M}
  {σ τ : P.ι → M → 𝔸} {x : M} {z : E}

variable (P) in
/-- The functions `σ i` are a local gauge of the bundle on `U`: smooth, with values in the group,
and `σ i * g i j = σ j`. -/
structure IsLocalGauge (U : Set M) (σ : P.ι → M → 𝔸) : Prop where
  contMDiffOn : ∀ i, ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ (σ i) (U ∩ P.baseSet i)
  mem : ∀ i, ∀ x ∈ U ∩ P.baseSet i, σ i x ∈ G
  mul_eq : ∀ i j, ∀ x ∈ U ∩ (P.baseSet i ∩ P.baseSet j), σ i x * P.transition i j x = σ j x

omit [CompleteSpace 𝔸] [I.Boundaryless] in
/-- The transition functions to one member of the cover are a local gauge on it. -/
theorem isLocalGauge_transition (j : P.ι) : P.IsLocalGauge (P.baseSet j) (P.transition j) :=
  ⟨fun i => P.contMDiffOn_transition j i, fun i y hy => P.transition_mem j i y hy,
    fun i k y hy => P.transition_mul j i k y ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩⟩

omit [CompleteSpace 𝔸] [I.Boundaryless] in
/-- A local gauge restricts to smaller sets. -/
theorem IsLocalGauge.mono (hσ : P.IsLocalGauge U σ) (hVU : V ⊆ U) : P.IsLocalGauge V σ :=
  ⟨fun i => (hσ.contMDiffOn i).mono (inter_subset_inter_left _ hVU),
    fun i y hy => hσ.mem i y ⟨hVU hy.1, hy.2⟩,
    fun i j y hy => hσ.mul_eq i j y ⟨hVU hy.1, hy.2⟩⟩

omit [CompleteSpace 𝔸] [I.Boundaryless] in
/-- A local gauge multiplied by a smooth function with values in the group is one. -/
theorem IsLocalGauge.mul_left (hU : IsOpen U) (hσ : P.IsLocalGauge U σ) {h : M → 𝔸}
    (hh : ∀ y ∈ U, h y ∈ G) (hhs : ∀ y ∈ U, ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ h y) :
    P.IsLocalGauge U fun i y => h y * σ i y := by
  refine ⟨fun i y hy => ?_, fun i y hy => G.mul_mem (hh y hy.1) (hσ.mem i y hy),
    fun i j y hy => ?_⟩
  · exact ((contDiff_mul (𝕜 := ℝ) (𝔸 := 𝔸)).contDiffAt.comp_contMDiffAt
      ((hhs y hy.1).prodMk_space ((hσ.contMDiffOn i).contMDiffAt
        ((hU.inter (P.isOpen_baseSet i)).mem_nhds hy)))).contMDiffWithinAt
  · rw [mul_assoc, hσ.mul_eq i j y hy]

variable (P) in
/-- The function that carries the local gauge `τ` to the local gauge `σ`. -/
def gaugeTransition (σ τ : P.ι → M → 𝔸) (y : M) : 𝔸 :=
  σ (P.exists_mem y).choose y * (τ (P.exists_mem y).choose y)⁻¹ʳ

omit [CompleteSpace 𝔸] [I.Boundaryless] in
/-- The transition function of two local gauges is computed in any trivialisation. -/
theorem gaugeTransition_eq (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) (hσ : P.IsLocalGauge U σ)
    (hτ : P.IsLocalGauge V τ) {y : M} {i : P.ι} (hy : y ∈ U ∩ V) (hi : y ∈ P.baseSet i) :
    P.gaugeTransition σ τ y = σ i y * (τ i y)⁻¹ʳ := by
  unfold gaugeTransition
  generalize (P.exists_mem y).choose_spec = hj
  revert hj
  generalize (P.exists_mem y).choose = j
  intro hj
  have huj := (hG _ (hτ.mem j y ⟨hy.2, hj⟩)).1
  have hui := (hG _ (hτ.mem i y ⟨hy.2, hi⟩)).1
  refine huj.mul_right_cancel ?_
  rw [Ring.inverse_mul_cancel_right _ _ huj, ← hτ.mul_eq i j y ⟨hy.2, hi, hj⟩, ← mul_assoc,
    Ring.inverse_mul_cancel_right _ _ hui, hσ.mul_eq i j y ⟨hy.1, hi, hj⟩]

omit [CompleteSpace 𝔸] [I.Boundaryless] in
/-- The transition function of two local gauges has values in the group. -/
theorem gaugeTransition_mem (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) (hσ : P.IsLocalGauge U σ)
    (hτ : P.IsLocalGauge V τ) {y : M} (hy : y ∈ U ∩ V) : P.gaugeTransition σ τ y ∈ G := by
  obtain ⟨i, hi⟩ := P.exists_mem y
  rw [gaugeTransition_eq hG hσ hτ hy hi]
  exact G.mul_mem (hσ.mem i y ⟨hy.1, hi⟩) (hG _ (hτ.mem i y ⟨hy.2, hi⟩)).2

omit [CompleteSpace 𝔸] [I.Boundaryless] in
/-- Transition functions of local gauges form a cocycle. -/
theorem gaugeTransition_mul (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) {W : Set M}
    {ρ : P.ι → M → 𝔸} (hσ : P.IsLocalGauge U σ) (hτ : P.IsLocalGauge V τ)
    (hρ : P.IsLocalGauge W ρ) {y : M} (hy : y ∈ U ∩ V ∩ W) :
    P.gaugeTransition σ τ y * P.gaugeTransition τ ρ y = P.gaugeTransition σ ρ y := by
  obtain ⟨i, hi⟩ := P.exists_mem y
  rw [gaugeTransition_eq hG hσ hτ hy.1 hi, gaugeTransition_eq hG hτ hρ ⟨hy.1.2, hy.2⟩ hi,
    gaugeTransition_eq hG hσ hρ ⟨hy.1.1, hy.2⟩ hi, ← mul_assoc,
    Ring.inverse_mul_cancel_right _ _ (hG _ (hτ.mem i y ⟨hy.1.2, hi⟩)).1]

omit [I.Boundaryless] in
/-- The transition function of two local gauges is smooth. -/
theorem contMDiffAt_gaugeTransition (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) (hU : IsOpen U)
    (hV : IsOpen V) (hσ : P.IsLocalGauge U σ) (hτ : P.IsLocalGauge V τ) {y : M}
    (hy : y ∈ U ∩ V) : ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (P.gaugeTransition σ τ) y := by
  obtain ⟨i, hi⟩ := P.exists_mem y
  have hn : U ∩ V ∩ P.baseSet i ∈ 𝓝 y :=
    ((hU.inter hV).inter (P.isOpen_baseSet i)).mem_nhds ⟨hy, hi⟩
  have h1 : ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (σ i) y :=
    ((hσ.contMDiffOn i).mono fun z hz => ⟨hz.1.1, hz.2⟩).contMDiffAt hn
  have h2 : ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (τ i) y :=
    ((hτ.contMDiffOn i).mono fun z hz => ⟨hz.1.2, hz.2⟩).contMDiffAt hn
  obtain ⟨u, hu⟩ := (hG _ (hτ.mem i y ⟨hy.2, hi⟩)).1
  have h3 : ContDiffAt ℝ ∞ Ring.inverse (τ i y) := hu ▸ contDiffAt_ringInverse ℝ u
  refine (((contDiff_mul (𝕜 := ℝ) (𝔸 := 𝔸)).contDiffAt.comp_contMDiffAt
    (h1.prodMk_space (h3.comp_contMDiffAt h2))).congr_of_eventuallyEq
    (Filter.eventually_of_mem hn fun w hw => ?_))
  exact gaugeTransition_eq hG hσ hτ hw.1 hw.2

namespace Connection

omit [CompleteSpace 𝔸] in
/-- The derivative of a map read in the chart at `x`, in terms of its differential. -/
theorem fderiv_comp_extChartAt_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hz : z ∈ (extChartAt I x).target)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f ((extChartAt I x).symm z)) (v : E) :
    fderiv ℝ (f ∘ (extChartAt I x).symm) z v =
      NormedSpace.fromTangentSpace (f ((extChartAt I x).symm z))
        (mfderiv I 𝓘(ℝ, F) f ((extChartAt I x).symm z) (tangentCoordChange I x
          ((extChartAt I x).symm z) ((extChartAt I x).symm z) v)) := by
  have h := Manifold.fderivWithin_writtenInExtChartAt (I' := 𝓘(ℝ, F)) (x₀ := x) hz
    (by rw [extChartAt_model_space_eq_id]; trivial) hf
  have h1 : writtenInExtChartAt I 𝓘(ℝ, F) x f = f ∘ (extChartAt I x).symm := by
    funext w; simp only [writtenInExtChartAt, extChartAt_model_space_eq_id]; rfl
  rw [h1, ModelWithCorners.range_eq_univ, fderivWithin_univ] at h
  rw [h]
  simp only [ContinuousLinearMap.comp_apply]
  exact tangentCoordChange_self (I := 𝓘(ℝ, F)) (by simp)

/-- The form of a connection in the `i`-th trivialisation, read in the chart at `x`, as a linear
map. -/
def chartForm (A : P.Connection) (i : P.ι) (x : M) (z : E) : E →L[ℝ] 𝔸 :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1)).symm
    (Manifold.formInChartB I x (A.form i) z)

omit [CompleteSpace 𝔸] [I.Boundaryless] in
/-- The value of a form read in a chart. -/
theorem chartForm_apply (A : P.Connection) (i : P.ι) (x : M) (z v : E) :
    A.chartForm i x z v = A.form i ((extChartAt I x).symm z)
      ![(tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z) v :
        TangentSpace I ((extChartAt I x).symm z))] := by
  show Manifold.formInChartB I x (A.form i) z (fun _ => v) = _
  rw [Manifold.formInChart_apply]
  refine congrArg _ ?_
  funext k
  fin_cases k
  rfl

/-- The form `σ A σ⁻¹ - dσ σ⁻¹` in the chart at `x`, computed in the `i`-th trivialisation. -/
def gaugedFormAt (A : P.Connection) (σ : P.ι → M → 𝔸) (x : M) (i : P.ι) (z : E) : E →L[ℝ] 𝔸 :=
  (ContinuousLinearMap.mul ℝ 𝔸 (σ i ((extChartAt I x).symm z))).comp
      (((ContinuousLinearMap.mul ℝ 𝔸).flip (σ i ((extChartAt I x).symm z))⁻¹ʳ).comp
        (A.chartForm i x z)) -
    ((ContinuousLinearMap.mul ℝ 𝔸).flip (σ i ((extChartAt I x).symm z))⁻¹ʳ).comp
      (fderiv ℝ (σ i ∘ (extChartAt I x).symm) z)

/-- The form of a connection in a local gauge, read in the chart at `x`. -/
def gaugedForm (A : P.Connection) (σ : P.ι → M → 𝔸) (x : M) (z : E) : E →L[ℝ] 𝔸 :=
  A.gaugedFormAt σ x (P.exists_mem ((extChartAt I x).symm z)).choose z

omit [CompleteSpace 𝔸] [I.Boundaryless] in
/-- The form in a local gauge applied to a vector. -/
theorem gaugedFormAt_apply (A : P.Connection) (σ : P.ι → M → 𝔸) (x : M) (i : P.ι) (z v : E) :
    A.gaugedFormAt σ x i z v = σ i ((extChartAt I x).symm z) * (A.chartForm i x z v *
      (σ i ((extChartAt I x).symm z))⁻¹ʳ) -
        fderiv ℝ (σ i ∘ (extChartAt I x).symm) z v * (σ i ((extChartAt I x).symm z))⁻¹ʳ := by
  simp [gaugedFormAt]

omit [I.Boundaryless] [CompleteSpace 𝔸] in
/-- A function that is smooth on an open set is differentiable in every chart there. -/
theorem differentiableAt_comp_symm [I.Boundaryless] {f : M → 𝔸} {O : Set M} (hO : IsOpen O)
    (hf : ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ f O) (hz : z ∈ (extChartAt I x).target)
    (hzO : (extChartAt I x).symm z ∈ O) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt I x).symm) z :=
  contMDiffAt_iff_contDiffAt.1 ((hf.contMDiffAt (hO.mem_nhds hzO)).comp z
    ((contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hz)))

omit [CompleteSpace 𝔸] in
/-- The form in a local gauge does not depend on the trivialisation in which it is computed. -/
theorem gaugedForm_eq (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) (A : P.Connection) (hU : IsOpen U)
    (hσ : P.IsLocalGauge U σ) (hz : z ∈ (extChartAt I x).target)
    (hy : (extChartAt I x).symm z ∈ U) {j : P.ι}
    (hj : (extChartAt I x).symm z ∈ P.baseSet j) :
    A.gaugedForm σ x z = A.gaugedFormAt σ x j z := by
  unfold gaugedForm
  generalize (P.exists_mem ((extChartAt I x).symm z)).choose_spec = hi
  revert hi
  generalize (P.exists_mem ((extChartAt I x).symm z)).choose = i
  intro hi
  set y := (extChartAt I x).symm z
  have hbi := P.isOpen_baseSet i
  have hbj := P.isOpen_baseSet j
  have hg := (differentiableAt_comp_symm (hbi.inter hbj) (P.contMDiffOn_transition i j) hz
    ⟨hi, hj⟩).differentiableAt (by simp)
  have hs := (differentiableAt_comp_symm (hU.inter hbi) (hσ.contMDiffOn i) hz
    ⟨hy, hi⟩).differentiableAt (by simp)
  have hfd : fderiv ℝ (σ j ∘ (extChartAt I x).symm) z =
      σ i y • fderiv ℝ (P.transition i j ∘ (extChartAt I x).symm) z +
        MulOpposite.op (P.transition i j y) • fderiv ℝ (σ i ∘ (extChartAt I x).symm) z := by
    refine ((hs.hasFDerivAt.mul' hg.hasFDerivAt).congr_of_eventuallyEq ?_).fderiv
    filter_upwards [(continuousOn_extChartAt_symm x).isOpen_inter_preimage
      (isOpen_extChartAt_target x) (hU.inter (hbi.inter hbj)) |>.mem_nhds ⟨hz, hy, hi, hj⟩] with w hw
    exact (hσ.mul_eq i j _ hw.2).symm
  have hgu : IsUnit (σ i y) := (hG _ (hσ.mem i y ⟨hy, hi⟩)).1
  have hju : IsUnit (σ j y) := (hG _ (hσ.mem j y ⟨hy, hj⟩)).1
  have hij : σ i y * P.transition i j y = σ j y := hσ.mul_eq i j y ⟨hy, hi, hj⟩
  have hcancel : P.transition i j y * (σ j y)⁻¹ʳ = (σ i y)⁻¹ʳ := by
    refine hgu.mul_left_cancel ?_
    rw [← mul_assoc, hij, Ring.mul_inverse_cancel _ hju, Ring.mul_inverse_cancel _ hgu]
  have hji : σ j y * P.transition j i y = σ i y := hσ.mul_eq j i y ⟨hy, hj, hi⟩
  ext v
  have hA : A.chartForm j x z v = P.transition j i y * A.chartForm i x z v * P.transition i j y +
      P.transition j i y * fderiv ℝ (P.transition i j ∘ (extChartAt I x).symm) z v := by
    rw [chartForm_apply, chartForm_apply,
      fderiv_comp_extChartAt_symm hz (((P.contMDiffOn_transition i j).contMDiffAt
        ((hbi.inter hbj).mem_nhds ⟨hi, hj⟩)).mdifferentiableAt (by simp))]
    exact A.compatible i j y ⟨hi, hj⟩ _
  rw [gaugedFormAt_apply, gaugedFormAt_apply, hA, hfd]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [add_mul, add_mul, mul_add, ← mul_assoc (σ j y) _ (σ j y)⁻¹ʳ,
    mul_assoc (P.transition j i y) (A.chartForm i x z v), ← mul_assoc (σ j y) (P.transition j i y),
    hji, mul_assoc (σ i y) _ (σ j y)⁻¹ʳ, mul_assoc (A.chartForm i x z v), hcancel,
    mul_assoc (P.transition j i y) _ (σ j y)⁻¹ʳ, ← mul_assoc (σ j y) (P.transition j i y), hji,
    mul_assoc (fderiv ℝ (σ i ∘ (extChartAt I x).symm) z v) (P.transition i j y), hcancel,
    mul_assoc (σ i y) (fderiv ℝ (P.transition i j ∘ (extChartAt I x).symm) z v)]
  abel

/-- **The equation of the transition functions**: `dg = g β - α g` for the forms `α` and `β` of a
connection in two local gauges. -/
theorem fderiv_gaugeTransition (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) (A : P.Connection)
    (hU : IsOpen U) (hV : IsOpen V) (hσ : P.IsLocalGauge U σ) (hτ : P.IsLocalGauge V τ)
    (hz : z ∈ (extChartAt I x).target) (hy : (extChartAt I x).symm z ∈ U ∩ V) :
    fderiv ℝ (P.gaugeTransition σ τ ∘ (extChartAt I x).symm) z =
      GaugePatching.transitionRhs (P.gaugeTransition σ τ ((extChartAt I x).symm z),
        A.gaugedForm σ x z, A.gaugedForm τ x z) := by
  obtain ⟨i, hi⟩ := P.exists_mem ((extChartAt I x).symm z)
  set y := (extChartAt I x).symm z
  have hbi := P.isOpen_baseSet i
  have hs := (differentiableAt_comp_symm (hU.inter hbi) (hσ.contMDiffOn i) hz
    ⟨hy.1, hi⟩).differentiableAt (by simp)
  have ht := (differentiableAt_comp_symm (hV.inter hbi) (hτ.contMDiffOn i) hz
    ⟨hy.2, hi⟩).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (P.gaugeTransition σ τ ∘ (extChartAt I x).symm) z :=
    (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_gaugeTransition hG hU hV hσ hτ hy).comp z
      ((contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hz)))).differentiableAt (by simp)
  have hτu : IsUnit (τ i y) := (hG _ (hτ.mem i y ⟨hy.2, hi⟩)).1
  have hfd : fderiv ℝ (σ i ∘ (extChartAt I x).symm) z =
      P.gaugeTransition σ τ y • fderiv ℝ (τ i ∘ (extChartAt I x).symm) z +
        MulOpposite.op (τ i y) • fderiv ℝ (P.gaugeTransition σ τ ∘ (extChartAt I x).symm) z := by
    refine ((hg.hasFDerivAt.mul' ht.hasFDerivAt).congr_of_eventuallyEq ?_).fderiv
    filter_upwards [(continuousOn_extChartAt_symm x).isOpen_inter_preimage
      (isOpen_extChartAt_target x) ((hU.inter hV).inter hbi) |>.mem_nhds ⟨hz, hy, hi⟩] with w hw
    show σ i ((extChartAt I x).symm w) = _
    rw [Pi.mul_apply, Function.comp_apply, Function.comp_apply,
      gaugeTransition_eq hG hσ hτ hw.2.1 hw.2.2,
      Ring.inverse_mul_cancel_right _ _ (hG _ (hτ.mem i _ ⟨hw.2.1.2, hw.2.2⟩)).1]
  have hg' : P.gaugeTransition σ τ y = σ i y * (τ i y)⁻¹ʳ := gaugeTransition_eq hG hσ hτ hy hi
  rw [A.gaugedForm_eq hG hU hσ hz hy.1 hi, A.gaugedForm_eq hG hV hτ hz hy.2 hi]
  ext v
  rw [GaugePatching.transitionRhs_apply, gaugedFormAt_apply, gaugedFormAt_apply, hfd]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  set D := fderiv ℝ (P.gaugeTransition σ τ ∘ (extChartAt I x).symm) z v
  set T := fderiv ℝ (τ i ∘ (extChartAt I x).symm) z v
  set a := A.chartForm i x z v
  set g := P.gaugeTransition σ τ y
  set t := τ i y
  have hsg : σ i y = g * t := by rw [hg', Ring.inverse_mul_cancel_right _ _ hτu]
  have hsi : (σ i y)⁻¹ʳ * g = t⁻¹ʳ := by
    refine (hG _ (hσ.mem i y ⟨hy.1, hi⟩)).1.mul_left_cancel ?_
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hG _ (hσ.mem i y ⟨hy.1, hi⟩)).1, one_mul, hg']
  rw [sub_mul, mul_assoc (σ i y), mul_assoc a, mul_assoc (g * T + D * t), hsi, hsg, add_mul,
    Ring.mul_inverse_cancel_right _ _ hτu, mul_sub, mul_assoc g t, mul_assoc g T]
  abel

omit [CompleteSpace 𝔸] in
/-- The change of chart of the form in a local gauge. -/
theorem gaugedForm_change_chart (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) (A : P.Connection)
    (hU : IsOpen U) (hσ : P.IsLocalGauge U σ) {c : M} (hz : z ∈ (extChartAt I x).target)
    (hy : (extChartAt I x).symm z ∈ U) (hc : (extChartAt I x).symm z ∈ (extChartAt I c).source) :
    A.gaugedForm σ x z =
      (A.gaugedForm σ c (extChartAt I c ((extChartAt I x).symm z))).comp
        (fderiv ℝ (extChartAt I c ∘ (extChartAt I x).symm) z) := by
  obtain ⟨i, hi⟩ := P.exists_mem ((extChartAt I x).symm z)
  set w := extChartAt I c ((extChartAt I x).symm z)
  have hw : (extChartAt I c).symm w = (extChartAt I x).symm z := (extChartAt I c).left_inv hc
  have hwt : w ∈ (extChartAt I c).target := (extChartAt I c).map_source hc
  rw [A.gaugedForm_eq hG hU hσ hz hy hi,
    A.gaugedForm_eq hG hU hσ hwt (hw.symm ▸ hy) (hw.symm ▸ hi)]
  have hcs : (extChartAt I x).symm z ∈ (chartAt H c).source := by
    rwa [← extChartAt_source I]
  have hd : ∀ v, fderiv ℝ (extChartAt I c ∘ (extChartAt I x).symm) z v =
      tangentCoordChange I ((extChartAt I x).symm z) c ((extChartAt I x).symm z)
        (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z) v) := by
    intro v
    rw [fderiv_comp_extChartAt_symm hz
      ((contMDiffAt_extChartAt' (n := ∞) hcs).mdifferentiableAt (by simp)),
      Manifold.mfderiv_extChartAt_eq_tangentCoordChange hcs]
    rfl
  have hsmd : MDifferentiableAt I 𝓘(ℝ, 𝔸) (σ i) ((extChartAt I x).symm z) :=
    ((hσ.contMDiffOn i).contMDiffAt ((hU.inter (P.isOpen_baseSet i)).mem_nhds
      ⟨hy, hi⟩)).mdifferentiableAt (by simp)
  have key : ∀ v, tangentCoordChange I c ((extChartAt I x).symm z) ((extChartAt I x).symm z)
      (fderiv ℝ (extChartAt I c ∘ (extChartAt I x).symm) z v) =
      tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z) v := by
    intro v
    rw [hd, tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hc⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  ext v
  rw [ContinuousLinearMap.comp_apply, gaugedFormAt_apply, gaugedFormAt_apply, chartForm_apply,
    chartForm_apply, fderiv_comp_extChartAt_symm hz hsmd,
    fderiv_comp_extChartAt_symm hwt (hw.symm ▸ hsmd)]
  simp only [hw, key]
  generalize (extChartAt I c).symm w = y' at hw ⊢
  subst hw
  rfl

end Connection

end Gauge.MatrixBundle
