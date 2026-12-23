/-
The form of a connection in a unitary local gauge, in the coordinates of a smooth chart.
-/
import Canon.Lemmas.Gauge.ChartBridge.Chart
import Canon.Lemmas.Gauge.MatrixBundle.SpecialUnitaryCurve
import Canon.Lemmas.Gauge.Patching.LocalGauges
import Canon.Lemmas.Gauge.RadialGauge.Conjugation

/-!
# A connection in a local gauge along a chart

Let `σ` be a local gauge with unitary values on `U`.  In the coordinates of a smooth chart `e` a
connection has there one form, `σ a σ⋆ + σ ∂σ⋆` computed in any trivialisation; its curvature
is the curvature of the connection conjugated by `σ`.  A unitary function of the coordinates
changes the gauge and transforms this form.

## Main definitions

* `Gauge.ChartBridge.coordGaugedForm`: the form of a connection in a local gauge along a chart.

## Main results

* `Gauge.ChartBridge.coordGaugedForm_eq`: it does not depend on the trivialisation.
* `Gauge.ChartBridge.curvature_coordGaugedForm`: its curvature.
* `Gauge.ChartBridge.gaugedForm_extChartAt`: its relation to the form read in a preferred chart.
* `Gauge.ChartBridge.isLocalGauge_mul`, `Gauge.ChartBridge.coordGaugedForm_mul`: change of gauge.
* `Gauge.ChartBridge.coordGaugedForm_mem_lieAlgebra`: for `SU(N)` its values lie in the Lie
  algebra.
-/

open Set Filter
open scoped Manifold ContDiff Topology Ring
open Gauge.CurvatureEstimates (Space basisVec pd)
open Gauge.RadialGauge (transformed conj)

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace Gauge.ChartBridge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M] {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]
  {G : Submonoid 𝔸} {P : MatrixBundle.{w} (𝓡 n) M G}
  {e : OpenPartialHomeomorph M (Space n)} {σ : P.ι → M → 𝔸} {U : Set M} {z : Space n}

/-- The form of a connection in the local gauge `σ`, in the coordinates of the chart `e`. -/
def coordGaugedForm (A : P.Connection) (σ : P.ι → M → 𝔸) (e : OpenPartialHomeomorph M (Space n))
    (p : Fin n) (z : Space n) : 𝔸 :=
  transformed (fun y => star (σ (P.exists_mem (e.symm z)).choose (e.symm y)))
    (coordForm e (A.form (P.exists_mem (e.symm z)).choose) p) (basisVec p) z

variable [StarModule ℝ 𝔸] [ContinuousStar 𝔸] (hG : ∀ a ∈ G, a ∈ unitary 𝔸)

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] [StarRing 𝔸] [IsManifold (𝓡 n) ∞ M] in
/-- A function that is smooth on an open set is smooth in the coordinates of a smooth chart. -/
theorem IsSmoothChart.contDiffAt_comp_symm (he : IsSmoothChart e) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} {O : Set M} (hO : IsOpen O)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, F) ∞ f O) (hz : z ∈ e.target) (hzO : e.symm z ∈ O) :
    ContDiffAt ℝ ∞ (fun y => f (e.symm y)) z :=
  contMDiffAt_iff_contDiffAt.1 ((hf.contMDiffAt (hO.mem_nhds hzO)).comp z (he.contMDiffAt_symm hz))

omit [StarRing 𝔸] in
/-- The adjoint of a smooth function is smooth. -/
theorem contDiff_star [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] {m : WithTop ℕ∞} :
    ContDiff ℝ m (star : 𝔸 → 𝔸) :=
  (starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).contDiff

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
include hG in
/-- The transition functions of a bundle of unitary elements are adjoint to one another. -/
theorem transition_eq_star {i j : P.ι} {x : M} (hx : x ∈ P.baseSet i ∩ P.baseSet j) :
    P.transition j i x = star (P.transition i j x) := by
  have h := P.transition_mul i j i x ⟨hx, hx.1⟩
  rw [P.transition_self i x hx.1] at h
  calc P.transition j i x = star (P.transition i j x) * P.transition i j x * P.transition j i x := by
        rw [(Unitary.mem_iff.1 (hG _ (P.transition_mem i j x hx))).1, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

include hG in
/-- The form does not depend on the trivialisation in which it is computed. -/
theorem coordGaugedForm_eq (he : IsSmoothChart e) (A : P.Connection) (hU : IsOpen U)
    (hσ : P.IsLocalGauge U σ) (hz : z ∈ e.target) (hy : e.symm z ∈ U) {j : P.ι}
    (hj : e.symm z ∈ P.baseSet j) (p : Fin n) :
    coordGaugedForm A σ e p z =
      transformed (fun y => star (σ j (e.symm y))) (coordForm e (A.form j) p) (basisVec p) z := by
  unfold coordGaugedForm
  generalize (P.exists_mem (e.symm z)).choose_spec = hi
  revert hi
  generalize (P.exists_mem (e.symm z)).choose = i
  intro hi
  have hij : IsOpen (U ∩ (P.baseSet i ∩ P.baseSet j)) :=
    hU.inter ((P.isOpen_baseSet i).inter (P.isOpen_baseSet j))
  have hg : DifferentiableAt ℝ (fun y => P.transition i j (e.symm y)) z :=
    (he.contDiffAt_comp_symm hij ((P.contMDiffOn_transition i j).mono fun _ h => h.2) hz
      ⟨hy, hi, hj⟩).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun y => star (σ j (e.symm y))) z :=
    ((he.contDiffAt_comp_symm hij ((hσ.contMDiffOn j).mono fun _ h => ⟨h.1, h.2.2⟩) hz
      ⟨hy, hi, hj⟩).differentiableAt (by simp)).star
  have hrel : ∀ x ∈ U ∩ (P.baseSet i ∩ P.baseSet j),
      star (σ i x) = P.transition i j x * star (σ j x) := by
    intro x hx
    rw [← hσ.mul_eq i j x hx, star_mul, ← mul_assoc,
      (Unitary.mem_iff.1 (hG _ (P.transition_mem i j x hx.2))).2, one_mul]
  have hev : (fun y => star (σ i (e.symm y))) =ᶠ[𝓝 z]
      fun y => P.transition i j (e.symm y) * star (σ j (e.symm y)) :=
    (e.continuousAt_symm hz).eventually (hij.mem_nhds ⟨hy, hi, hj⟩) |>.mono fun y h => hrel _ h
  simp only [transformed]
  rw [hev.fderiv_eq, RadialGauge.fderiv_mul_apply hg hs, hrel _ ⟨hy, hi, hj⟩,
    coordForm_compatible he A i j p hz ⟨hi, hj⟩, transition_eq_star hG (i := i) (j := j) ⟨hi, hj⟩]
  simp only [star_mul, star_star, pd]
  have hu := (Unitary.mem_iff.1 (hG _ (P.transition_mem i j _ ⟨hi, hj⟩))).1
  simp only [mul_add, add_mul, mul_assoc]
  rw [← mul_assoc (star (P.transition i j (e.symm z))) (P.transition i j (e.symm z)), hu, one_mul]
  abel

include hG in
/-- The form in a local gauge along a smooth chart is smooth. -/
theorem contDiffOn_coordGaugedForm (he : IsSmoothChart e) (A : P.Connection) (hU : IsOpen U)
    (hσ : P.IsLocalGauge U σ) (p : Fin n) :
    ContDiffOn ℝ ∞ (coordGaugedForm A σ e p) (e.target ∩ e.symm ⁻¹' U) := by
  intro z hz
  obtain ⟨i, hi⟩ := P.exists_mem (e.symm z)
  have hUi := hU.inter (P.isOpen_baseSet i)
  have hu : ContDiffAt ℝ ∞ (fun y => star (σ i (e.symm y))) z :=
    contDiff_star.contDiffAt.comp z (he.contDiffAt_comp_symm hUi (hσ.contMDiffOn i) hz.1 ⟨hz.2, hi⟩)
  have ha : ContDiffAt ℝ ∞ (coordForm e (A.form i) p) z :=
    (contDiffOn_coordForm he A i p).contDiffAt
      ((e.symm.isOpen_inter_preimage (P.isOpen_baseSet i)).mem_nhds ⟨hz.1, hi⟩)
  have hd : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fun y => star (σ i (e.symm y))) y (basisVec p)) z :=
    (hu.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  refine (((((contDiff_star.contDiffAt.comp z hu).mul ha).mul hu).add ((contDiff_star.contDiffAt.comp z hu).mul hd)).congr_of_eventuallyEq
    (eventually_of_mem ((e.symm.isOpen_inter_preimage hUi).mem_nhds ⟨hz.1, hz.2, hi⟩)
      fun y hy => ?_)).contDiffWithinAt
  exact coordGaugedForm_eq hG he A hU hσ hy.1 hy.2.1 hy.2.2 p

include hG in
/-- **In a local gauge the curvature is conjugated.** -/
theorem curvature_coordGaugedForm (he : IsSmoothChart e) (A : P.Connection) (hU : IsOpen U)
    (hσ : P.IsLocalGauge U σ) (hz : z ∈ e.target) (hy : e.symm z ∈ U) {i : P.ι}
    (hi : e.symm z ∈ P.baseSet i) (p q : Fin n) :
    pd p (coordGaugedForm A σ e q) z - pd q (coordGaugedForm A σ e p) z +
        (coordGaugedForm A σ e p z * coordGaugedForm A σ e q z -
          coordGaugedForm A σ e q z * coordGaugedForm A σ e p z) =
      σ i (e.symm z) * coordTwoForm e (A.curvature i) p q z * star (σ i (e.symm z)) := by
  have hUi := hU.inter (P.isOpen_baseSet i)
  set O := e.target ∩ e.symm ⁻¹' (U ∩ P.baseSet i) with hO
  have hOo : IsOpen O := e.symm.isOpen_inter_preimage hUi
  have hzO : z ∈ O := ⟨hz, hy, hi⟩
  have hu : ContDiffOn ℝ 2 (fun y => star (σ i (e.symm y))) O := fun y hy =>
    ((contDiff_star.contDiffAt.comp y
      (he.contDiffAt_comp_symm hUi (hσ.contMDiffOn i) hy.1 hy.2)).of_le
        ENat.LEInfty.out).contDiffWithinAt
  have ha : ∀ r, DifferentiableAt ℝ (coordForm e (A.form i) r) z := fun r =>
    ((contDiffOn_coordForm he A i r).contDiffAt
      ((e.symm.isOpen_inter_preimage (P.isOpen_baseSet i)).mem_nhds ⟨hz, hi⟩)).differentiableAt
        (by simp)
  have heq : ∀ r, coordGaugedForm A σ e r =ᶠ[𝓝 z]
      transformed (fun y => star (σ i (e.symm y))) (coordForm e (A.form i) r) (basisVec r) :=
    fun r => eventually_of_mem (hOo.mem_nhds hzO) fun y hy =>
      coordGaugedForm_eq hG he A hU hσ hy.1 hy.2.1 hy.2.2 r
  have h := RadialGauge.curvature_transformed hOo hu (ha p) (ha q)
    (fun y hy => Unitary.star_mem (hG _ (hσ.mem i _ hy.2))) hzO (basisVec p) (basisVec q)
  rw [pd, pd, (heq q).fderiv_eq, (heq p).fderiv_eq, (heq p).self_of_nhds, (heq q).self_of_nhds, h,
    coordTwoForm_curvature he A i p q hz hi]
  simp only [conj, star_star, pd]

/-- A function of the coordinates with values in the group changes the local gauge. -/
theorem isLocalGauge_mul (he : IsSmoothChart e) (hσ : P.IsLocalGauge U σ) {V : Set (Space n)}
    {v : Space n → 𝔸} (hv : ContDiffOn ℝ ∞ v V) (hvG : ∀ y ∈ V, star (v y) ∈ G) :
    P.IsLocalGauge (U ∩ (e.source ∩ e ⁻¹' V)) fun i x => star (v (e x)) * σ i x := by
  refine ⟨fun i => ?_, fun i x hx => G.mul_mem (hvG _ hx.1.2.2) (hσ.mem i x ⟨hx.1.1, hx.2⟩),
    fun i j x hx => by rw [mul_assoc, hσ.mul_eq i j x ⟨hx.1.1, hx.2⟩]⟩
  have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ, 𝔸) ∞ (fun x => star (v (e x)))
      (U ∩ (e.source ∩ e ⁻¹' V) ∩ P.baseSet i) :=
    (contDiff_star.comp_contDiffOn hv).contMDiffOn.comp (he.contMDiffOn.mono fun _ hx => hx.1.2.1)
      fun _ hx => hx.1.2.2
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := 𝔸) (n := ∞)).contMDiff.comp_contMDiffOn
    (h1.prodMk_space ((hσ.contMDiffOn i).mono fun _ hx => ⟨hx.1.1, hx.2⟩))

include hG in
/-- In the changed gauge the form is the transformed one. -/
theorem coordGaugedForm_mul (he : IsSmoothChart e) (A : P.Connection) (hU : IsOpen U)
    (hσ : P.IsLocalGauge U σ) {V : Set (Space n)} (hV : IsOpen V) {v : Space n → 𝔸}
    (hv : ContDiffOn ℝ ∞ v V) (hvG : ∀ y ∈ V, star (v y) ∈ G)
    (hz : z ∈ e.target) (hy : e.symm z ∈ U) (hzV : z ∈ V)
    (p : Fin n) :
    coordGaugedForm A (fun i x => star (v (e x)) * σ i x) e p z =
      transformed v (coordGaugedForm A σ e p) (basisVec p) z := by
  obtain ⟨i, hi⟩ := P.exists_mem (e.symm z)
  have hW : IsOpen (U ∩ (e.source ∩ e ⁻¹' V)) := hU.inter (e.isOpen_inter_preimage hV)
  have hzW : e.symm z ∈ U ∩ (e.source ∩ e ⁻¹' V) :=
    ⟨hy, e.map_target hz, by simpa [e.right_inv hz] using hzV⟩
  have hUi := hU.inter (P.isOpen_baseSet i)
  have hu : DifferentiableAt ℝ (fun y => star (σ i (e.symm y))) z :=
    ((he.contDiffAt_comp_symm hUi (hσ.contMDiffOn i) hz ⟨hy, hi⟩).differentiableAt (by simp)).star
  have hev : (fun y => star (star (v (e (e.symm y))) * σ i (e.symm y))) =ᶠ[𝓝 z]
      fun y => star (σ i (e.symm y)) * v y :=
    eventually_of_mem (e.open_target.mem_nhds hz) fun y hy => by
      show star (star (v (e (e.symm y))) * σ i (e.symm y)) = star (σ i (e.symm y)) * v y
      rw [star_mul, star_star, e.right_inv hy]
  rw [coordGaugedForm_eq hG he A hW (isLocalGauge_mul he hσ hv hvG) hz hzW hi]
  simp only [transformed]
  rw [hev.fderiv_eq, coordGaugedForm_eq hG he A hU hσ hz hy hi]
  simp only [transformed]
  rw [RadialGauge.fderiv_mul_apply hu ((hv.contDiffAt (hV.mem_nhds hzV)).differentiableAt (by simp)),
    e.right_inv hz]
  have huu := (Unitary.mem_iff.1 (Unitary.star_mem (hG _ (hσ.mem i _ ⟨hy, hi⟩)))).1
  simp only [star_mul, star_star] at huu ⊢
  simp only [mul_add, add_mul, mul_assoc]
  rw [← mul_assoc (σ i (e.symm z)) (star (σ i (e.symm z))), huu, one_mul]
  abel

include hG in
/-- Along a preferred chart the form is that of `Gauge.MatrixBundle.Connection.gaugedForm`. -/
theorem gaugedForm_extChartAt (he : IsSmoothChart e) (A : P.Connection) (hU : IsOpen U)
    (hσ : P.IsLocalGauge U σ) (hinv : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G)
    (hz : z ∈ e.target) (hy : e.symm z ∈ U) {x : M}
    (hx : e.symm z ∈ (extChartAt (𝓡 n) x).source) (p : Fin n) :
    coordGaugedForm A σ e p z = A.gaugedForm σ x (extChartAt (𝓡 n) x (e.symm z))
      (fderiv ℝ (fun y => extChartAt (𝓡 n) x (e.symm y)) z (basisVec p)) := by
  obtain ⟨i, hi⟩ := P.exists_mem (e.symm z)
  set w := extChartAt (𝓡 n) x (e.symm z) with hwdef
  have hw : (extChartAt (𝓡 n) x).symm w = e.symm z := (extChartAt (𝓡 n) x).left_inv hx
  have hwt : w ∈ (extChartAt (𝓡 n) x).target := (extChartAt (𝓡 n) x).map_source hx
  have hxs : e.symm z ∈ (chartAt (Space n) x).source := by rwa [← extChartAt_source (𝓡 n)]
  have hUi := hU.inter (P.isOpen_baseSet i)
  have hsmd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, 𝔸) (σ i) (e.symm z) :=
    ((hσ.contMDiffOn i).contMDiffAt (hUi.mem_nhds ⟨hy, hi⟩)).mdifferentiableAt (by simp)
  have hsy : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm z :=
    (he.contMDiffAt_symm hz).mdifferentiableAt (by simp)
  have hphi : fderiv ℝ (fun y => extChartAt (𝓡 n) x (e.symm y)) z (basisVec p) =
      tangentCoordChange (𝓡 n) (e.symm z) x (e.symm z) (frame e p z) := by
    rw [← mfderiv_eq_fderiv,
      show (fun y => extChartAt (𝓡 n) x (e.symm y)) = extChartAt (𝓡 n) x ∘ e.symm from rfl,
      ((contMDiffAt_extChartAt' (n := ∞) hxs).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp z hsy.hasMFDerivAt |>.mfderiv,
      ← Manifold.mfderiv_extChartAt_eq_tangentCoordChange hxs]
    rfl
  have hback : tangentCoordChange (𝓡 n) x (e.symm z) (e.symm z)
      (fderiv ℝ (fun y => extChartAt (𝓡 n) x (e.symm y)) z (basisVec p)) = frame e p z := by
    rw [hphi]
    exact (tangentCoordChange_comp
      ⟨⟨mem_extChartAt_source _, hx⟩, mem_extChartAt_source _⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source _))
  have hd : pd p (fun y => σ i (e.symm y)) z =
      NormedSpace.fromTangentSpace (σ i (e.symm z))
        (mfderiv (𝓡 n) 𝓘(ℝ, 𝔸) (σ i) (e.symm z) (frame e p z)) := by
    rw [pd, ← mfderiv_eq_fderiv, show (fun y => σ i (e.symm y)) = σ i ∘ e.symm from rfl,
      (hsmd.hasMFDerivAt.comp z hsy.hasMFDerivAt).mfderiv]
    rfl
  rw [coordGaugedForm_eq hG he A hU hσ hz hy hi,
    A.gaugedForm_eq hinv hU hσ hwt (hw.symm ▸ hy) (hw.symm ▸ hi),
    MatrixBundle.Connection.gaugedFormAt_apply, MatrixBundle.Connection.chartForm_apply,
    MatrixBundle.Connection.fderiv_comp_extChartAt_symm hwt (hw.symm ▸ hsmd)]
  generalize hyy : (extChartAt (𝓡 n) x).symm w = y'
  rw [hw] at hyy
  subst hyy
  rw [hback, ← hd]
  have hgu := hG _ (hσ.mem i _ ⟨hy, hi⟩)
  have hinvs : (σ i (e.symm z))⁻¹ʳ = star (σ i (e.symm z)) :=
    Ring.inverse_unit (⟨σ i (e.symm z), star (σ i (e.symm z)), (Unitary.mem_iff.1 hgu).2,
      (Unitary.mem_iff.1 hgu).1⟩ : 𝔸ˣ)
  have hst := RadialGauge.fderiv_star_apply_of_unitary (e.symm.isOpen_inter_preimage hUi)
    ((he.contDiffAt_comp_symm hUi (hσ.contMDiffOn i) hz ⟨hy, hi⟩).differentiableAt (by simp))
    (fun y hy => hG _ (hσ.mem i _ hy.2)) ⟨hz, hy, hi⟩ (basisVec p)
  simp only [transformed, pd, star_star, hinvs] at hst ⊢
  rw [hst, mul_neg, ← mul_assoc, ← mul_assoc, (Unitary.mem_iff.1 hgu).2, one_mul, sub_eq_add_neg,
    mul_assoc (σ i (e.symm z))]
  rfl

end Gauge.ChartBridge

section SpecialUnitary

open scoped Matrix.Norms.L2Operator

namespace Gauge.ChartBridge

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- For `SU(N)` the form in a local gauge along a chart has values in the Lie algebra. -/
theorem coordGaugedForm_mem_lieAlgebra
    {P : MatrixBundle.{w} (𝓡 n) M (Matrix.specialUnitaryGroup (Fin N) ℂ)}
    {e : OpenPartialHomeomorph M (Space n)} (he : IsSmoothChart e) (A : P.Connection)
    {U : Set M} (hU : IsOpen U) {σ : P.ι → M → Matrix (Fin N) (Fin N) ℂ}
    (hσ : P.IsLocalGauge U σ) {z : Space n} (hz : z ∈ e.target) (hy : e.symm z ∈ U) (p : Fin n) :
    coordGaugedForm A σ e p z ∈ Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin N) ℂ) := by
  obtain ⟨i, hi⟩ := P.exists_mem (e.symm z)
  rw [coordGaugedForm_eq (fun a (ha : a ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) =>
    (Matrix.mem_specialUnitaryGroup_iff.1 ha).1) he A hU hσ hz hy hi]
  have hUi := hU.inter (P.isOpen_baseSet i)
  have hgi := hσ.mem i _ ⟨hy, hi⟩
  refine Matrix.add_mem_lieAlgebra
    (Matrix.conj_mem_lieAlgebra (Matrix.star_mem_specialUnitary hgi)
      (A.mem_lieAlgebra i _ hi _)) ?_
  have hu : DifferentiableAt ℝ (fun y => star (σ i (e.symm y))) z :=
    ((he.contDiffAt_comp_symm hUi (hσ.contMDiffOn i) hz ⟨hy, hi⟩).differentiableAt (by simp)).star
  have hline : HasDerivAt (fun t : ℝ => z + t • basisVec p) (basisVec p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec p)).const_add z
  have hc := hu.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hmem : ∀ᶠ t in 𝓝[univ] (0 : ℝ), star (σ i (e.symm (z + t • basisVec p))) ∈
      Matrix.specialUnitaryGroup (Fin N) ℂ := by
    rw [nhdsWithin_univ]
    have hcont : ContinuousAt (fun t : ℝ => z + t • basisVec p) 0 := hline.continuousAt
    have hO : e.target ∩ e.symm ⁻¹' (U ∩ P.baseSet i) ∈ 𝓝 (z + (0 : ℝ) • basisVec p) := by
      simpa using (e.symm.isOpen_inter_preimage hUi).mem_nhds ⟨hz, hy, hi⟩
    filter_upwards [hcont.preimage_mem_nhds hO] with t ht
    exact Matrix.star_mem_specialUnitary (hσ.mem i _ ht.2)
  have h := Matrix.logDeriv_mem_lieAlgebra uniqueDiffWithinAt_univ (mem_univ 0)
    hc.hasDerivWithinAt hmem
  simpa using h

end Gauge.ChartBridge

end SpecialUnitary
