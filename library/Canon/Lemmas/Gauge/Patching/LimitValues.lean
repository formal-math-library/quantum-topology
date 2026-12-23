/-
Values of gauged forms and of their limits in the Lie algebra.
-/
import Canon.Lemmas.Gauge.MatrixBundle.SpecialUnitaryCurve
import Canon.Lemmas.Gauge.Patching.LocalGauges
import Canon.Lemmas.Gauge.Patching.LimitCocycle

/-!
# Values in the Lie algebra

The form of a connection in a local gauge of an `SU(n)` or `SO(n)` bundle has values in the Lie
algebra, and so has a limit of such forms, the Lie algebra of a closed group being closed.

## Main results

* `Gauge.isClosed_lieAlgebra`: the Lie algebra of a closed group is closed.
* `Gauge.MatrixBundle.Connection.gaugedForm_mem_lieAlgebra`: values of gauged forms.
* `Gauge.MatrixBundle.Connection.limit_mem_lieAlgebra`: values of their limits.
-/

open Set Filter
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator Ring

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- The Lie algebra of a closed group is closed. -/
theorem isClosed_lieAlgebra {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {G : Submonoid 𝔸} (hG : IsClosed (G : Set 𝔸)) : IsClosed (lieAlgebra G) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [lieAlgebra, ofPred_forall]
  exact isClosed_iInter fun t =>
    hG.preimage (NormedSpace.exp_continuous.comp (continuous_const_smul t))

namespace MatrixBundle.Connection

open SmoothConvergence

attribute [local instance] Matrix.normedAlgebraReal

universe w

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {m : Type} [Fintype m] [DecidableEq m] {𝕜 : Type}
  [RCLike 𝕜] {P : MatrixBundle.{w} I M (Matrix.specialUnitaryGroup m 𝕜)}

/-- The form of a connection in a local gauge has values in the Lie algebra. -/
theorem gaugedForm_mem_lieAlgebra (A : P.Connection) {U : Set M} {σ : P.ι → M → Matrix m m 𝕜}
    (hU : IsOpen U) (hσ : P.IsLocalGauge U σ) {x : M} {z : E}
    (hz : z ∈ (extChartAt I x).target) (hy : (extChartAt I x).symm z ∈ U) (v : E) :
    A.gaugedForm σ x z v ∈ lieAlgebra (Matrix.specialUnitaryGroup m 𝕜) := by
  have hG : ∀ a ∈ Matrix.specialUnitaryGroup m 𝕜,
      IsUnit a ∧ a⁻¹ʳ ∈ Matrix.specialUnitaryGroup m 𝕜 :=
    fun a ha => ⟨Matrix.isUnit_of_mem_specialUnitary ha, by
      rw [Matrix.inverse_eq_star ha]; exact Matrix.star_mem_specialUnitary ha⟩
  obtain ⟨i, hi⟩ := P.exists_mem ((extChartAt I x).symm z)
  rw [A.gaugedForm_eq hG hU hσ hz hy hi]
  set y := (extChartAt I x).symm z
  set s := σ i y
  set f : E → Matrix m m 𝕜 := σ i ∘ (extChartAt I x).symm
  have hopen := hU.inter (P.isOpen_baseSet i)
  have hs : s ∈ Matrix.specialUnitaryGroup m 𝕜 := hσ.mem i y ⟨hy, hi⟩
  have hf₀ : ContDiffAt ℝ ∞ (σ i ∘ (extChartAt I x).symm) z :=
    differentiableAt_comp_symm hopen (hσ.contMDiffOn i) hz ⟨hy, hi⟩
  have hf : DifferentiableAt ℝ f z := hf₀.differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hcurve : HasDerivAt (fun t : ℝ => f (z + t • v) * star s) (fderiv ℝ f z v * star s) 0 :=
    (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).mul_const (star s)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f (z + t • v) * star s ∈ Matrix.specialUnitaryGroup m 𝕜 := by
    have hO : IsOpen ((extChartAt I x).target ∩
        (extChartAt I x).symm ⁻¹' (U ∩ P.baseSet i)) :=
      (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hopen
    filter_upwards [hline.continuousAt.preimage_mem_nhds
      (hO.mem_nhds (by rw [zero_smul, add_zero]; exact ⟨hz, hy, hi⟩))] with t ht
    exact mul_mem (hσ.mem i _ ht.2) (Matrix.star_mem_specialUnitary hs)
  have hlog := Matrix.logDeriv_mem_lieAlgebra uniqueDiffWithinAt_univ (mem_univ (0 : ℝ))
    hcurve.hasDerivWithinAt (by rwa [nhdsWithin_univ])
  have h0 : f (z + (0 : ℝ) • v) * star s = 1 := by
    rw [zero_smul, add_zero]
    exact Matrix.mem_unitaryGroup_iff.1 hs.1
  rw [h0, star_one, one_mul] at hlog
  have hconj := Matrix.conj_mem_lieAlgebra (Matrix.star_mem_specialUnitary hs)
    (A.mem_lieAlgebra i y hi ![(tangentCoordChange I x y y v : TangentSpace I y)])
  rw [star_star] at hconj
  rw [gaugedFormAt_apply, chartForm_apply, Matrix.inverse_eq_star hs, ← mul_assoc, sub_eq_add_neg]
  refine Matrix.add_mem_lieAlgebra hconj ?_
  rw [Matrix.mem_lieAlgebra_specialUnitary_iff] at hlog ⊢
  exact ⟨by rw [star_neg, hlog.1], by rw [Matrix.trace_neg, hlog.2, neg_zero]⟩

/-- A limit of forms in local gauges has values in the Lie algebra. -/
theorem limit_mem_lieAlgebra {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → P.Connection}
    {U : Set M} {σ : ι → P.ι → M → Matrix m m 𝕜} (hU : IsOpen U)
    (hσ : ∀ᶠ n in l, P.IsLocalGauge U (σ n)) {x : M} {α : E → E →L[ℝ] Matrix m m 𝕜} {z : E}
    (hα : TendstoNear l (fun n => (A n).gaugedForm (σ n) x) α z)
    (hz : z ∈ (extChartAt I x).target) (hy : (extChartAt I x).symm z ∈ U) (v : E) :
    α z v ∈ lieAlgebra (Matrix.specialUnitaryGroup m 𝕜) := by
  have hclosed : IsClosed (Matrix.specialUnitaryGroup m 𝕜 : Set (Matrix m m 𝕜)) := by
    rw [show (Matrix.specialUnitaryGroup m 𝕜 : Set (Matrix m m 𝕜)) =
        {a | a * star a = 1} ∩ {a | a.det = 1} from Set.ext fun a => by
      simp [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]]
    exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  exact (isClosed_lieAlgebra hclosed).mem_of_tendsto
    (((ContinuousLinearMap.apply ℝ (Matrix m m 𝕜) v).continuous.tendsto _).comp
      hα.tendsto_apply)
    (hσ.mono fun n hn => (A n).gaugedForm_mem_lieAlgebra hU hn hz hy v)

end MatrixBundle.Connection

end Gauge
