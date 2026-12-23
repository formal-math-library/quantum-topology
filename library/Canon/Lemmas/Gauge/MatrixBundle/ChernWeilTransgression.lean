/-
Chern–Weil on bundles by transition functions: the integral of `tr (F ∧ F)` does not depend on
the connection.
-/
import Canon.Gauge.MatrixBundle.TraceFormSq
import Canon.Manifold.Integral
import Canon.Lemmas.Gauge.ChernSimons.MulForm
import Canon.Lemmas.Gauge.EnergyQuantization.Transgression
import Canon.Lemmas.Gauge.EnergyQuantization.WedgeTrace
import Canon.Lemmas.Gauge.Patching.LocalGauges
import Canon.Lemmas.Gauge.RadialGauge.Conjugation
import Canon.Lemmas.Manifold.CechDeRham.IntegralForms
import Canon.Lemmas.Manifold.Integral.InteriorStokes

/-!
# Chern–Weil for bundles over four-manifolds

In a chart and a trivialisation the form `tr (F ∧ F)` of a connection is the density of
`Gauge.EnergyQuantization.pontryagin`, and for two connections the transgression
`Gauge.EnergyQuantization.transTerm` glues to a three-form on the manifold whose differential is
the difference of the two forms.

## Main results

* `Gauge.MatrixBundle.Connection.isSmoothForm_traceFormSq`: `tr (F ∧ F)` is a smooth form.
* `Gauge.MatrixBundle.Connection.integral_traceFormSq_eq`: its integral is the same for all
  connections of the bundle.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
open Gauge.CurvatureEstimates (Space basisVec pd)
open Gauge.EnergyQuantization

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace Gauge

/-- A map into alternating maps on `ℝⁿ` is smooth when its values on the standard vectors are. -/
theorem contDiffOn_alternating_basisVec {n k : ℕ} {s : Set (Space n)}
    {F : Space n → Space n [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ l : Fin k → Fin n, ContDiffOn ℝ ∞ (fun y => F y fun i => basisVec (l i)) s) :
    ContDiffOn ℝ ∞ F s := by
  let val : (Space n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ((Fin k → Fin n) → ℝ) :=
    ContinuousLinearMap.pi fun l =>
      ContinuousAlternatingMap.apply ℝ (Space n) ℝ fun i => basisVec (l i)
  have hinj : Function.Injective val := fun p q hpq =>
    ContinuousAlternatingMap.toContinuousMultilinearMap_injective
      (ContinuousMultilinearMap.toMultilinearMap_injective
        (Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
          fun l => by simpa [val] using congrFun hpq l))
  obtain ⟨L, hL⟩ := val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  refine ((LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun l => h l : ContDiffOn ℝ ∞ (fun y => val (F y)) s)).congr fun y _ => ?_
  exact (DFunLike.congr_fun hL (F y)).symm

/-- A four-form on `ℝ⁴` is smooth when its value on the standard frame is. -/
theorem contDiffOn_fourForm {s : Set (Space 4)} {F : Space 4 → Space 4 [⋀^Fin 4]→L[ℝ] ℝ}
    (h : ContDiffOn ℝ ∞ (fun y => F y fun i => basisVec i) s) : ContDiffOn ℝ ∞ F s := by
  refine contDiffOn_alternating_basisVec fun l => ?_
  by_cases hl : Function.Injective l
  · set σ := Equiv.ofBijective l (Finite.injective_iff_bijective.1 hl)
    refine (h.const_smul ((Equiv.Perm.sign σ : ℤ) : ℝ)).congr fun y _ => ?_
    have := (F y).toAlternatingMap.map_perm (fun i => basisVec i) σ
    rw [Units.smul_def, zsmul_eq_mul] at this
    exact this
  · refine contDiffOn_const.congr (f := fun _ => (0 : ℝ)) fun y _ => ?_
    exact (F y).toAlternatingMap.map_eq_zero_of_not_injective _ fun hi =>
      hl fun p q hpq => hi (congrArg _ hpq)

end Gauge

namespace Gauge.MatrixBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 4) M] [IsManifold (𝓡 4) ∞ M]
  {N : ℕ} {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)}
  {i j : P.ι} {x₀ : M} {z : Space 4}

/-- Two four-forms on a four-manifold agree at a point if they agree on the frame of the chart
at the point. -/
theorem fourForm_ext {η η' : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ} {x : M}
    (h : Manifold.formInChartB (𝓡 4) x η (extChartAt (𝓡 4) x x) (fun k => basisVec k) =
      Manifold.formInChartB (𝓡 4) x η' (extChartAt (𝓡 4) x x) (fun k => basisVec k)) :
    η x = η' x := by
  rw [Manifold.formInChart_extChartAt_self η x, Manifold.formInChart_extChartAt_self η' x] at h
  exact ContinuousAlternatingMap.toAlternatingMap_injective
    (Module.Basis.ext_alternating (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis fun l hl => by
      set σ := Equiv.ofBijective l (Finite.injective_iff_bijective.1 hl)
      have hl' : (fun k => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (l k)) =
          (fun k => (basisVec k : Space 4)) ∘ σ := by funext k; simp [σ]
      refine (congrArg _ hl').trans (Eq.trans ?_ (congrArg _ hl').symm)
      refine ((η x).toAlternatingMap.map_perm _ σ).trans ?_
      refine Eq.trans ?_ ((η' x).toAlternatingMap.map_perm _ σ).symm
      exact congrArg _ h)

/-- The real part of the trace. -/
abbrev traceRe (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℝ ℂ))

/-- The real part of the trace does not see the order of two factors. -/
theorem traceRe_mul_comm (p q : Matrix (Fin N) (Fin N) ℂ) :
    traceRe N (p * q) = traceRe N (q * p) := by
  simp [traceRe, Matrix.trace_mul_comm p q]

/-- The domains of the trivialisations in a chart are open. -/
theorem isOpen_chartDomain_four (i : P.ι) (x₀ : M) : IsOpen (P.chartDomain i x₀) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
    (P.isOpen_baseSet i)

/-- Two members of the cover differ by a unitary function with inverse `g j i`. -/
theorem transition_mem_unitary_and_star {y : M} (hy : y ∈ P.baseSet i ∩ P.baseSet j) :
    P.transition i j y ∈ unitary (Matrix (Fin N) (Fin N) ℂ) ∧
      star (P.transition i j y) = P.transition j i y := by
  have hu := (Matrix.mem_specialUnitaryGroup_iff.1 (P.transition_mem i j y hy)).1
  refine ⟨hu, ?_⟩
  have h1 : P.transition i j y * P.transition j i y = 1 := by
    rw [P.transition_mul i j i y ⟨hy, hy.1⟩, P.transition_self i y hy.1]
  rw [← mul_one (star _), ← h1, ← mul_assoc, (Unitary.mem_iff.1 hu).1, one_mul]

namespace Connection

variable (A A₀ A₁ : P.Connection)

/-- The components of the local form of a connection in a chart. -/
def chartCoeff (i : P.ι) (x₀ : M) (p : Fin 4) (z : Space 4) : Matrix (Fin N) (Fin N) ℂ :=
  Manifold.formInChartB (𝓡 4) x₀ (A.form i) z ![basisVec p]

/-- The components are smooth. -/
theorem contDiffOn_chartCoeff (i : P.ι) (x₀ : M) (p : Fin 4) :
    ContDiffOn ℝ ∞ (A.chartCoeff i x₀ p) (P.chartDomain i x₀) :=
  ((ContinuousAlternatingMap.apply ℝ (Space 4) (Matrix (Fin N) (Fin N) ℂ)
    ![basisVec p]).contDiff).comp_contDiffOn (A.smoothOn i x₀)

/-- The curvature read in a chart is the curvature of the components. -/
theorem formInChartB_curvature (hz : z ∈ P.chartDomain i x₀) (p q : Fin 4) :
    Manifold.formInChartB (𝓡 4) x₀ (A.curvature i) z ![basisVec p, basisVec q] =
      formCurv (A.chartCoeff i x₀) p q z := by
  set y := (extChartAt (𝓡 4) x₀).symm z
  have hy : y ∈ P.baseSet i := hz.2
  have hd : DifferentiableWithinAt ℝ (Manifold.formInChartB (𝓡 4) y (A.form i)) (range (𝓡 4))
      (extChartAt (𝓡 4) y y) := by
    have hmem : extChartAt (𝓡 4) y y ∈ P.chartDomain i y :=
      ⟨mem_extChartAt_target y, by simpa using hy⟩
    exact (((A.smoothOn i y).contDiffAt ((isOpen_chartDomain_four i y).mem_nhds hmem)).differentiableAt
      (by simp)).differentiableWithinAt
  have hdz : DifferentiableAt ℝ (Manifold.formInChartB (𝓡 4) x₀ (A.form i)) z :=
    ((A.smoothOn i x₀).contDiffAt ((isOpen_chartDomain_four i x₀).mem_nhds hz)).differentiableAt
      (by simp)
  have h0 : Fin.removeNth (0 : Fin 2) ![basisVec p, basisVec q] = ![basisVec q] := by
    funext k; fin_cases k; rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![basisVec p, basisVec q] = ![basisVec p] := by
    funext k; fin_cases k; rfl
  rw [Connection.curvature, Manifold.formInChart_add, Pi.add_apply,
    Manifold.formInChart_extDeriv_of_differentiableWithinAt x₀ hz.1 hd,
    ModelWithCorners.range_eq_univ, extDerivWithin_univ, Manifold.formInChart_wedgeOne,
    ContinuousAlternatingMap.add_apply, _root_.extDeriv_apply hdz, Fin.sum_univ_two,
    Manifold.wedgeOneAt_apply, Fin.sum_univ_two, h0, h1]
  simp [formCurv, pd, chartCoeff, sub_eq_add_neg]
  rfl

/-- On an overlap the components change by the gauge action of the transition function. -/
theorem chartCoeff_change (hi : z ∈ P.chartDomain i x₀) (hj : z ∈ P.chartDomain j x₀) (p : Fin 4) :
    A.chartCoeff j x₀ p z =
      gaugeAct (P.transition i j ∘ (extChartAt (𝓡 4) x₀).symm) (A.chartCoeff i x₀) p z := by
  set y := (extChartAt (𝓡 4) x₀).symm z
  have hy : y ∈ P.baseSet i ∩ P.baseSet j := ⟨hi.2, hj.2⟩
  have hf := ((P.contMDiffOn_transition i j).contMDiffAt
    (((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).mem_nhds hy)).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have e : ∀ k : P.ι, A.chartCoeff k x₀ p z = A.form k y
      ![(tangentCoordChange (𝓡 4) x₀ y y (basisVec p) : TangentSpace (𝓡 4) y)] := fun k => by
    rw [chartCoeff, Manifold.formInChart_apply]
    congr 1
    funext m
    fin_cases m
    rfl
  show _ = star (P.transition i j y) * A.chartCoeff i x₀ p z * P.transition i j y +
    star (P.transition i j y) *
      fderiv ℝ (P.transition i j ∘ (extChartAt (𝓡 4) x₀).symm) z (basisVec p)
  rw [fderiv_comp_extChartAt_symm hi.1 hf, (transition_mem_unitary_and_star hy).2, e, e]
  exact A.compatible i j y hy _

/-- On an overlap the curvature of the components is conjugated. -/
theorem formCurv_change (hi : z ∈ P.chartDomain i x₀) (hj : z ∈ P.chartDomain j x₀) (p q : Fin 4) :
    formCurv (A.chartCoeff j x₀) p q z =
      P.transition j i ((extChartAt (𝓡 4) x₀).symm z) * formCurv (A.chartCoeff i x₀) p q z *
        P.transition i j ((extChartAt (𝓡 4) x₀).symm z) := by
  set W := P.chartDomain i x₀ ∩ P.chartDomain j x₀
  have hW : IsOpen W := (isOpen_chartDomain_four i x₀).inter (isOpen_chartDomain_four j x₀)
  set u := P.transition i j ∘ (extChartAt (𝓡 4) x₀).symm
  have hu : ContDiffOn ℝ ∞ u W := contMDiffOn_iff_contDiffOn.1
    ((P.contMDiffOn_transition i j).comp
      ((contMDiffOn_extChartAt_symm x₀).mono fun y hy => hy.1.1) fun y hy => ⟨hy.1.2, hy.2.2⟩)
  have huU : ∀ y ∈ W, u y ∈ unitary (Matrix (Fin N) (Fin N) ℂ) := fun y hy =>
    (transition_mem_unitary_and_star ⟨hy.1.2, hy.2.2⟩).1
  have hev : ∀ m k, pd k (A.chartCoeff j x₀ m) z =
      fderiv ℝ (RadialGauge.transformed u (A.chartCoeff i x₀ m) (basisVec m)) z (basisVec k) :=
    fun m k => by
      rw [pd, Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hW.mem_nhds ⟨hi, hj⟩)
        fun y hy => A.chartCoeff_change hy.1 hy.2 m)]
      rfl
  have hd : ∀ m, DifferentiableAt ℝ (A.chartCoeff i x₀ m) z := fun m =>
    ((A.contDiffOn_chartCoeff i x₀ m).contDiffAt
      ((isOpen_chartDomain_four i x₀).mem_nhds hi)).differentiableAt (by simp)
  have h := RadialGauge.curvature_transformed hW (hu.of_le (WithTop.coe_le_coe.2 le_top)) (hd p)
    (hd q) huU ⟨hi, hj⟩ (basisVec p) (basisVec q)
  rw [formCurv, hev, hev, A.chartCoeff_change hi hj, A.chartCoeff_change hi hj,
    ← (transition_mem_unitary_and_star ⟨hi.2, hj.2⟩).2]
  exact h

/-- On an overlap the second Chern density is unchanged. -/
theorem pontryagin_change (hi : z ∈ P.chartDomain i x₀) (hj : z ∈ P.chartDomain j x₀) :
    pontryagin (traceRe N) (A.chartCoeff j x₀) z =
      pontryagin (traceRe N) (A.chartCoeff i x₀) z :=
  pontryagin_conj (traceRe N) traceRe_mul_comm
    (by rw [P.transition_mul i j i _ ⟨⟨hi.2, hj.2⟩, hi.2⟩, P.transition_self i _ hi.2])
    fun p q => A.formCurv_change hi hj p q

/-- On an overlap the transgression is unchanged. -/
theorem transTerm_change (hi : z ∈ P.chartDomain i x₀) (hj : z ∈ P.chartDomain j x₀)
    (p q r : Fin 4) :
    transTerm (traceRe N) (A₀.chartCoeff j x₀) (A₁.chartCoeff j x₀) z p q r =
      transTerm (traceRe N) (A₀.chartCoeff i x₀) (A₁.chartCoeff i x₀) z p q r := by
  refine transTerm_conj (traceRe N) traceRe_mul_comm
    (by rw [P.transition_mul i j i _ ⟨⟨hi.2, hj.2⟩, hi.2⟩, P.transition_self i _ hi.2])
    (fun m => ?_) (fun a b => A₀.formCurv_change hi hj a b)
    (fun a b => A₁.formCurv_change hi hj a b) p q r
  rw [A₀.chartCoeff_change hi hj, A₁.chartCoeff_change hi hj]
  simp only [gaugeAct, Function.comp_apply, (transition_mem_unitary_and_star ⟨hi.2, hj.2⟩).2]
  noncomm_ring

/-- The form `tr (F ∧ F)` on the coordinate frame is the second Chern density of the components
in any trivialisation. -/
theorem formInChartB_traceFormSq (hz : z ∈ P.chartDomain i x₀) :
    Manifold.formInChartB (𝓡 4) x₀ A.traceFormSq z (fun k => basisVec k) =
      pontryagin (traceRe N) (A.chartCoeff i x₀) z := by
  set y := (extChartAt (𝓡 4) x₀).symm z with hy
  set i₀ := (P.exists_mem y).choose with hi₀
  have hz₀ : z ∈ P.chartDomain i₀ x₀ := ⟨hz.1, (P.exists_mem y).choose_spec⟩
  rw [A.pontryagin_change hz₀ hz, Manifold.formInChart_apply]
  show traceRe N (Manifold.wedgeAt (E := Space 4) (A.curvature i₀ y) (A.curvature i₀ y)
    fun k => tangentCoordChange (𝓡 4) x₀ y y (basisVec k)) = _
  refine (map_wedgeAt_two_two (traceRe N)
    (show Space 4 [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ from A.curvature i₀ y) _).trans ?_
  rw [pontryagin]
  congr 1
  refine congrArg alt4 ?_
  funext a b c d
  rw [← A.formInChartB_curvature hz₀, ← A.formInChartB_curvature hz₀,
    Manifold.formInChart_apply, Manifold.formInChart_apply, ← hy]
  congr 3 <;> funext k <;> fin_cases k <;> rfl

/-- **The form `tr (F ∧ F)` of a connection is smooth.** -/
theorem isSmoothForm_traceFormSq : Manifold.IsSmoothForm (𝓡 4) A.traceFormSq := by
  intro x₀ z hz
  obtain ⟨i, hi⟩ := P.exists_mem ((extChartAt (𝓡 4) x₀).symm z)
  have hU := isOpen_chartDomain_four i x₀
  refine ContDiffAt.contDiffWithinAt ((contDiffOn_fourForm (s := P.chartDomain i x₀) ?_
    ).contDiffAt (hU.mem_nhds ⟨hz, hi⟩))
  refine ContDiffOn.congr ?_ fun y hy => A.formInChartB_traceFormSq hy
  simp only [pontryagin, alt4, alt3]
  have hF := fun p q => contDiffOn_formCurv (U := P.chartDomain i x₀) hU
    (A.contDiffOn_chartCoeff i x₀) p q
  have hp : ∀ a b c d, ContDiffOn ℝ ∞ (fun y => traceRe N (formCurv (A.chartCoeff i x₀) a b y *
      formCurv (A.chartCoeff i x₀) c d y)) (P.chartDomain i x₀) := fun a b c d =>
    (traceRe N).contDiff.comp_contDiffOn ((hF a b).mul (hF c d))
  fun_prop

/-- The curvature of a connection in the trivialisation chosen at each point. -/
def chosenCurvature (x : M) : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  A.curvature (P.exists_mem x).choose x

/-- The difference of two connections in the trivialisation chosen at each point. -/
def chosenDifference (x : M) : TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  A₁.form (P.exists_mem x).choose x - A₀.form (P.exists_mem x).choose x

/-- The transgression form of two connections. -/
def transgression : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 3]→L[ℝ] ℝ :=
  Manifold.wedgeOne (𝓡 4) (mulForm (traceRe N)) (chosenDifference A₀ A₁)
      (A₀.chosenCurvature + A₁.chosenCurvature) -
    (1 / 3 : ℝ) • Manifold.wedgeOne (𝓡 4) (mulForm (traceRe N)) (chosenDifference A₀ A₁)
      (Manifold.wedgeOne (𝓡 4) (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ))
        (chosenDifference A₀ A₁) (chosenDifference A₀ A₁))

/-- The transgression form on coordinate vectors, in any trivialisation. -/
theorem formInChartB_transgression (hz : z ∈ P.chartDomain i x₀) (p q r : Fin 4) :
    Manifold.formInChartB (𝓡 4) x₀ (transgression A₀ A₁) z
        ![basisVec p, basisVec q, basisVec r] =
      alt3 (transTerm (traceRe N) (A₀.chartCoeff i x₀) (A₁.chartCoeff i x₀) z) p q r := by
  set y := (extChartAt (𝓡 4) x₀).symm z with hy
  set i₀ := (P.exists_mem y).choose with hi₀
  have hz₀ : z ∈ P.chartDomain i₀ x₀ := ⟨hz.1, (P.exists_mem y).choose_spec⟩
  have hch : alt3 (transTerm (traceRe N) (A₀.chartCoeff i x₀) (A₁.chartCoeff i x₀) z) p q r =
      alt3 (transTerm (traceRe N) (A₀.chartCoeff i₀ x₀) (A₁.chartCoeff i₀ x₀) z) p q r := by
    simp only [alt3, transTerm_change A₀ A₁ hz₀ hz]
  set T : Space 4 → TangentSpace (𝓡 4) y := fun v => tangentCoordChange (𝓡 4) x₀ y y v
  have hc : ∀ a, chosenDifference A₀ A₁ y ![T (basisVec a)] =
      A₁.chartCoeff i₀ x₀ a z - A₀.chartCoeff i₀ x₀ a z := fun a => by
    rw [chartCoeff, chartCoeff, Manifold.formInChart_apply, Manifold.formInChart_apply, ← hy]
    show A₁.form i₀ y _ - A₀.form i₀ y _ = _
    congr 2 <;> funext k <;> fin_cases k <;> rfl
  have hF : ∀ (A : P.Connection) a b, A.chosenCurvature y ![T (basisVec a), T (basisVec b)] =
      formCurv (A.chartCoeff i₀ x₀) a b z := fun A a b => by
    rw [← A.formInChartB_curvature hz₀, Manifold.formInChart_apply, ← hy]
    show A.curvature i₀ y _ = _
    congr 1
    funext k; fin_cases k <;> rfl
  have hv : (fun k => (tangentCoordChange (𝓡 4) x₀ y y
      (![basisVec p, basisVec q, basisVec r] k) : TangentSpace (𝓡 4) y)) =
      ![T (basisVec p), T (basisVec q), T (basisVec r)] := by
    funext k; fin_cases k <;> rfl
  rw [hch, Manifold.formInChart_apply, ← hy, hv]
  simp only [transgression, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    Manifold.wedgeOne_apply_two, Manifold.wedgeOne_apply_one, ContinuousAlternatingMap.add_apply,
    mulForm_apply, ContinuousLinearMap.mul_apply', hc, hF, alt3, transTerm]
  have hskew : ∀ (A : P.Connection) a b, formCurv (A.chartCoeff i₀ x₀) b a z =
      -formCurv (A.chartCoeff i₀ x₀) a b z := fun A a b => by simp only [formCurv]; abel
  simp only [hskew _ p q, hskew _ p r, hskew _ q r, smul_eq_mul, mul_sub, mul_add, sub_mul,
    map_sub, map_add, mul_neg, map_neg, mul_assoc]
  ring

/-- The transgression form is smooth. -/
theorem isSmoothForm_transgression : Manifold.IsSmoothForm (𝓡 4) (transgression A₀ A₁) := by
  intro x₀ z hz
  obtain ⟨i, hi⟩ := P.exists_mem ((extChartAt (𝓡 4) x₀).symm z)
  have hU := isOpen_chartDomain_four i x₀
  refine ContDiffAt.contDiffWithinAt ((contDiffOn_alternating_basisVec
    (s := P.chartDomain i x₀) fun l => ?_).contDiffAt (hU.mem_nhds ⟨hz, hi⟩))
  refine ContDiffOn.congr (f := fun y => alt3 (transTerm (traceRe N) (A₀.chartCoeff i x₀)
    (A₁.chartCoeff i x₀) y) (l 0) (l 1) (l 2)) ?_ fun y hy => ?_
  · exact (((((contDiffOn_transTerm (traceRe N) hU (A₀.contDiffOn_chartCoeff i x₀)
      (A₁.contDiffOn_chartCoeff i x₀) (l 0) (l 1) (l 2)).add
      (contDiffOn_transTerm (traceRe N) hU (A₀.contDiffOn_chartCoeff i x₀)
        (A₁.contDiffOn_chartCoeff i x₀) (l 1) (l 2) (l 0))).add
      (contDiffOn_transTerm (traceRe N) hU (A₀.contDiffOn_chartCoeff i x₀)
        (A₁.contDiffOn_chartCoeff i x₀) (l 2) (l 0) (l 1))).sub
      (contDiffOn_transTerm (traceRe N) hU (A₀.contDiffOn_chartCoeff i x₀)
        (A₁.contDiffOn_chartCoeff i x₀) (l 1) (l 0) (l 2))).sub
      (contDiffOn_transTerm (traceRe N) hU (A₀.contDiffOn_chartCoeff i x₀)
        (A₁.contDiffOn_chartCoeff i x₀) (l 0) (l 2) (l 1))).sub
      (contDiffOn_transTerm (traceRe N) hU (A₀.contDiffOn_chartCoeff i x₀)
        (A₁.contDiffOn_chartCoeff i x₀) (l 2) (l 1) (l 0))
  · refine Eq.trans (congrArg _ ?_) (formInChartB_transgression A₀ A₁ hy (l 0) (l 1) (l 2))
    funext k; fin_cases k <;> rfl

/-- **The differential of the transgression form** is the difference of the forms `tr (F ∧ F)`. -/
theorem extDeriv_transgression :
    Manifold.extDeriv (𝓡 4) (transgression A₀ A₁) =
      show (x : M) → TangentSpace (𝓡 4) x [⋀^Fin (3 + 1)]→L[ℝ] ℝ from
        A₁.traceFormSq - A₀.traceFormSq := by
  funext x
  obtain ⟨i, hi⟩ := P.exists_mem x
  set z := extChartAt (𝓡 4) x x
  have hz : z ∈ P.chartDomain i x := ⟨mem_extChartAt_target x, by simpa [z] using hi⟩
  have hU := isOpen_chartDomain_four i x
  have hsm := isSmoothForm_transgression A₀ A₁
  refine fourForm_ext (η := Manifold.extDeriv (𝓡 4) (transgression A₀ A₁))
    (η' := A₁.traceFormSq - A₀.traceFormSq) (x := x) ?_
  have hd : DifferentiableAt ℝ (Manifold.formInChartB (𝓡 4) x (transgression A₀ A₁)) z :=
    ((hsm x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds hz.1)).differentiableAt (by simp)
  show Manifold.formInChartB (𝓡 4) x (Manifold.extDeriv (𝓡 4) (transgression A₀ A₁)) z
      (fun k => basisVec k) =
    Manifold.formInChartB (𝓡 4) x (A₁.traceFormSq - A₀.traceFormSq) z (fun k => basisVec k)
  rw [Manifold.formInChart_sub, Pi.sub_apply, Manifold.formInChart_extDeriv hsm x hz.1,
    ModelWithCorners.range_eq_univ, extDerivWithin_univ, _root_.extDeriv_apply hd]
  show _ = Manifold.formInChartB (𝓡 4) x A₁.traceFormSq z (fun k => basisVec k) -
    Manifold.formInChartB (𝓡 4) x A₀.traceFormSq z (fun k => basisVec k)
  rw [A₁.formInChartB_traceFormSq hz, A₀.formInChartB_traceFormSq hz,
    ← alt4_pd_transTerm (traceRe N) hU (A₀.contDiffOn_chartCoeff i x)
      (A₁.contDiffOn_chartCoeff i x) traceRe_mul_comm hz,
    alt4_pd_eq fun j k l => ((contDiffOn_transTerm (traceRe N) hU (A₀.contDiffOn_chartCoeff i x)
      (A₁.contDiffOn_chartCoeff i x) j k l).contDiffAt (hU.mem_nhds hz)).differentiableAt
        (by simp)]
  have hG : ∀ (m : Fin 4) (a b c : Fin 4),
      pd m (fun y => alt3 (fun p q r => transTerm (traceRe N) (A₀.chartCoeff i x)
        (A₁.chartCoeff i x) y p q r) a b c) z =
      fderiv ℝ (fun y => Manifold.formInChartB (𝓡 4) x (transgression A₀ A₁) y
        ![basisVec a, basisVec b, basisVec c]) z (basisVec m) := fun m a b c => by
    rw [pd, Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hU.mem_nhds hz)
      fun y hy => (formInChartB_transgression A₀ A₁ hy a b c).symm)]
  rw [hG, hG, hG, hG, Fin.sum_univ_four]
  have r0 : Fin.removeNth (0 : Fin 4) (fun k : Fin 4 => (basisVec k : Space 4)) =
      ![basisVec 1, basisVec 2, basisVec 3] := by funext k; fin_cases k <;> rfl
  have r1 : Fin.removeNth (1 : Fin 4) (fun k : Fin 4 => (basisVec k : Space 4)) =
      ![basisVec 0, basisVec 2, basisVec 3] := by funext k; fin_cases k <;> rfl
  have r2 : Fin.removeNth (2 : Fin 4) (fun k : Fin 4 => (basisVec k : Space 4)) =
      ![basisVec 0, basisVec 1, basisVec 3] := by funext k; fin_cases k <;> rfl
  have r3 : Fin.removeNth (3 : Fin 4) (fun k : Fin 4 => (basisVec k : Space 4)) =
      ![basisVec 0, basisVec 1, basisVec 2] := by funext k; fin_cases k <;> rfl
  rw [r0, r1, r2, r3]
  simp [sub_eq_add_neg]

variable [CompactSpace M] [T2Space M]

/-- **Chern–Weil.**  The integral of `tr (F ∧ F)` is the same for all connections of a bundle
over a closed oriented four-manifold. -/
theorem integral_traceFormSq_eq (o : Manifold.Orientation (𝓡 4) M) :
    Manifold.integral (𝓡 4) o A₀.traceFormSq = Manifold.integral (𝓡 4) o A₁.traceFormSq := by
  let β : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ :=
    Manifold.extDeriv (𝓡 4) (transgression A₀ A₁)
  let α : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ := A₀.traceFormSq
  have hα : Manifold.IsSmoothForm (𝓡 4) α := A₀.isSmoothForm_traceFormSq
  have hβ : Manifold.IsSmoothForm (𝓡 4) β := (isSmoothForm_transgression A₀ A₁).extDeriv
  have h0 : Manifold.integral (𝓡 4) o β = 0 :=
    Manifold.integral_extDeriv_eq_zero o (by rw [finrank_euclideanSpace_fin])
      (isSmoothForm_transgression A₀ A₁)
  have hsum : (show (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ from A₁.traceFormSq) =
      α + β := by
    show _ = α + Manifold.extDeriv (𝓡 4) (transgression A₀ A₁)
    rw [extDeriv_transgression]
    exact (add_sub_cancel α _).symm
  show Manifold.integral (𝓡 4) o α = Manifold.integral (𝓡 4) o
    (show (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ from A₁.traceFormSq)
  rw [hsum, CechDeRham.integral_add o hα hβ, h0, add_zero]

end Connection

end Gauge.MatrixBundle

end
