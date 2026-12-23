/-
The trivialisation round a puncture in which an anti-self-dual connection of finite energy extends.
-/
import Canon.Lemmas.Gauge.ChartBridge.ChartSystem
import Canon.Lemmas.Gauge.ChartBridge.Density
import Canon.Lemmas.Gauge.ChartBridge.DensityConvergence
import Canon.Lemmas.Gauge.MatrixBundle.SpecialUnitaryCurve
import Canon.Lemmas.Gauge.Patching.PuncturedBundle
import Canon.Lemmas.Gauge.RemovableSingularity.Final

/-!
# Trivialisations round the punctures

A cocycle with values in `SU(2)` and anti-self-dual connection forms with integrable energy is
given on a punctured neighbourhood of a point and is trivial on the coordinate annuli round it.
Then it has a trivialisation on a punctured neighbourhood in which the forms extend smoothly
over the point, and the extension is anti-self-dual.  In Uhlenbeck's compactness theorem these
are the data round a bubble point of which `GaugePatching.FillingData` makes the limit bundle.

## Main definitions

* `Gauge.Compactness.IsPunctureFilling`: the trivialisation and the form round a puncture.

## Main results

* `Gauge.Compactness.exists_gauge_extends_puncture`: the change of gauge in the coordinates of
  a chart orthonormal at the puncture.
* `Gauge.Compactness.exists_isPunctureFilling`: the theorem.
-/

open Set Metric Filter Module MeasureTheory
open scoped Manifold ContDiff Topology Ring Bundle Matrix.Norms.L2Operator
open Gauge.CurvatureEstimates (Space basisVec pd)
open GaugePatching (IsTrivialisation)
open Gauge.ChartBridge (coordForm coordTwoForm frame gram IsPositiveAt IsSmoothChart formDensity)
open Gauge.RadialGauge (transformed)
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.Compactness

/-! ### Changes of gauge in components -/

section Transformed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝔸 : Type*} [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]
  {g u u' A : E → 𝔸} {x : E}

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
/-- Two changes of gauge in turn are the change of gauge by the product. -/
theorem transformed_mul (hg : DifferentiableAt ℝ g x) (hu : DifferentiableAt ℝ u x)
    (hgx : g x ∈ unitary 𝔸) (v : E) :
    transformed (fun y => g y * u y) A v x = transformed u (transformed g A v) v x := by
  simp only [transformed, RadialGauge.fderiv_mul_apply hg hu, star_mul, mul_add, add_mul,
    mul_assoc]
  rw [← mul_assoc (star (g x)) (g x), (Unitary.mem_iff.1 hgx).1, one_mul]
  abel

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
/-- The changed form depends only on the change of gauge near the point. -/
theorem transformed_congr (h : u =ᶠ[𝓝 x] u') (v : E) :
    transformed u A v x = transformed u' A v x := by
  simp only [transformed, h.fderiv_eq, h.eq_of_nhds]

/-- The inverse change of gauge gives the form back. -/
theorem transformed_transformed_star (hu : DifferentiableAt ℝ u x)
    (hu' : ∀ᶠ y in 𝓝 x, u y ∈ unitary 𝔸) (v : E) :
    transformed u (transformed (fun y => star (u y)) A v) v x = A x := by
  rw [← transformed_mul hu.star hu (Unitary.star_mem hu'.self_of_nhds) v,
    transformed_congr (u' := fun _ => (1 : 𝔸))
      (hu'.mono fun y hy => (Unitary.mem_iff.1 hy).1) v]
  simp [transformed]

end Transformed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 4) M] [IsManifold (𝓡 4) ∞ M]
  {κ : Type*}

/-- The functions `τ` trivialise the cocycle `trans` on the open set `W`, with values in `SU(2)`,
and carry the forms `form` to the one form `B`, which is smooth and anti-self-dual on all of
`W`. -/
structure IsPunctureFilling
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4)
      (fun x : M => TangentSpace (𝓡 4) x))
    (o : Manifold.Orientation (𝓡 4) M) (U : κ → Set M)
    (trans : κ → κ → M → Matrix (Fin 2) (Fin 2) ℂ)
    (form : κ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (W : Set M) (τ : κ → M → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  contMDiffOn_triv : ∀ a, ContMDiffOn (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (τ a) (W ∩ U a)
  triv_mem : ∀ a, ∀ x ∈ W ∩ U a, τ a x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  triv_mul : ∀ a b, ∀ x ∈ W ∩ (U a ∩ U b), τ a x * trans a b x = τ b x
  smoothOn_innerForm : ∀ x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 4) x₀ B)
    ((extChartAt (𝓡 4) x₀).target ∩ (extChartAt (𝓡 4) x₀).symm ⁻¹' W)
  innerForm_mem : ∀ x ∈ W, ∀ v, B x v ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)
  innerForm_compatible : ∀ a, ∀ x ∈ W ∩ U a, ∀ v : TangentSpace (𝓡 4) x,
    form a x ![v] = (τ a x)⁻¹ʳ * B x ![v] * τ a x +
      (τ a x)⁻¹ʳ * NormedSpace.fromTangentSpace (τ a x)
        (mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (τ a) x v)
  antiSelfDual : ∀ x ∈ W, Manifold.hodgeStar g o 2
    (Manifold.extDeriv (𝓡 4) B + Manifold.wedgeOne (𝓡 4)
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) B B) x =
    -((Manifold.extDeriv (𝓡 4) B + Manifold.wedgeOne (𝓡 4)
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) B B) x)

/-! ### The form in a trivialisation, in coordinates -/

/-- The curvature in coordinates is conjugated by a change of gauge. -/
theorem curvature_of_eq_transformed {P : Set (Space 4)} (hP : IsOpen P)
    {u : Space 4 → Matrix (Fin 2) (Fin 2) ℂ} (hu : ContDiffOn ℝ ∞ u P)
    (huU : ∀ y ∈ P, u y ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ))
    {A B : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ i, ∀ y ∈ P, DifferentiableAt ℝ (A i) y)
    (hB : ∀ i, ∀ y ∈ P, B i y = transformed u (A i) (basisVec i) y) {y : Space 4} (hy : y ∈ P)
    (i j : Fin 4) :
    pd i (B j) y - pd j (B i) y + (B i y * B j y - B j y * B i y) =
      star (u y) * ((pd i (A j) y - pd j (A i) y + (A i y * A j y - A j y * A i y)) * u y) := by
  have h := RadialGauge.curvature_transformed hP (hu.of_le ENat.LEInfty.out) (hA i y hy) (hA j y hy)
    huU hy (basisVec i) (basisVec j)
  rw [CurvatureEstimates.pd_congr hP (hB i) hy, CurvatureEstimates.pd_congr hP (hB j) hy,
    hB i y hy, hB j y hy, ← mul_assoc]
  exact h

variable {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4)
    (fun x : M => TangentSpace (𝓡 4) x)} {o : Manifold.Orientation (𝓡 4) M}
  {U : κ → Set M} {trans : κ → κ → M → Matrix (Fin 2) (Fin 2) ℂ}
  {form : κ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
  {e : OpenPartialHomeomorph M (Space 4)}

/-- In a trivialisation of the cocycle the connection forms are, in coordinates, one smooth form
with values in the Lie algebra. -/
theorem exists_coordForm_of_isTrivialisation (he : IsSmoothChart e) (hU : ∀ a, IsOpen (U a))
    (hform : ∀ a x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 4) x₀ (form a))
      ((extChartAt (𝓡 4) x₀).target ∩ (extChartAt (𝓡 4) x₀).symm ⁻¹' U a))
    (hform_mem : ∀ a, ∀ x ∈ U a, ∀ v,
      form a x v ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hcompat : ∀ a b, ∀ x ∈ U a ∩ U b, ∀ v : TangentSpace (𝓡 4) x,
      form b x ![v] = trans b a x * form a x ![v] * trans a b x +
        trans b a x * NormedSpace.fromTangentSpace (trans a b x)
          (mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (trans a b) x v))
    {P : Set (Space 4)} (hP : IsOpen P) (hPe : P ⊆ e.target)
    (hcov : ∀ y ∈ P, ∃ a, e.symm y ∈ U a) {T : κ → Space 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsTrivialisation (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (fun a => e.target ∩ e.symm ⁻¹' U a) (fun a b y => trans a b (e.symm y)) P T) :
    ∃ B : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ, (∀ p, ContDiffOn ℝ ∞ (B p) P) ∧
      (∀ p, ∀ y ∈ P, B p y ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) ∧
      ∀ a p, ∀ y ∈ P, e.symm y ∈ U a →
        B p y = transformed (fun z => star (T a z)) (coordForm e (form a) p) (basisVec p) y := by
  classical
  set Q : κ → Set (Space 4) := fun a => P ∩ (e.target ∩ e.symm ⁻¹' U a)
  have hQ : ∀ a, IsOpen (Q a) := fun a => hP.inter (e.symm.isOpen_inter_preimage (hU a))
  have hun : ∀ a, ∀ z ∈ Q a, T a z ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := fun a z hz =>
    (Matrix.mem_specialUnitaryGroup_iff.1 (hT.mem a z hz)).1
  have hTd : ∀ a, ∀ z ∈ Q a, DifferentiableAt ℝ (T a) z := fun a z hz =>
    ((hT.contDiffOn a).contDiffAt ((hQ a).mem_nhds hz)).differentiableAt (by simp)
  have htr : ∀ a b, ∀ z ∈ Q a ∩ Q b, trans a b (e.symm z) = star (T a z) * T b z := by
    intro a b z hz
    rw [← hT.mul_eq a b z ⟨hz.1.1, hz.1.2, hz.2.2⟩, ← mul_assoc,
      (Unitary.mem_iff.1 (hun a z hz.1)).1, one_mul]
  have hsm : ∀ a p, ∀ z ∈ Q a, ContDiffAt ℝ ∞ (coordForm e (form a) p) z := fun a p z hz =>
    he.contDiffAt_coordForm hz.2.1
      (ChartBridge.contDiffWithinAt_formInChartB_of_contDiffOn (hU a) (hform a) hz.2.2) p
  have key : ∀ a b p, ∀ y ∈ Q a ∩ Q b,
      transformed (fun z => star (T b z)) (coordForm e (form b) p) (basisVec p) y =
        transformed (fun z => star (T a z)) (coordForm e (form a) p) (basisVec p) y := by
    intro a b p y hy
    set t : Space 4 → Matrix (Fin 2) (Fin 2) ℂ := fun z => star (T a z) * T b z with ht
    have htd : DifferentiableAt ℝ t y := (hTd a y hy.1).star.mul (hTd b y hy.2)
    have htu : t y ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
      mul_mem (Unitary.star_mem (hun a y hy.1)) (hun b y hy.2)
    have hye : y ∈ e.target := hy.1.2.1
    have hex : e (e.symm y) = y := e.right_inv hye
    have hev : trans a b =ᶠ[𝓝 (e.symm y)] t ∘ e := by
      filter_upwards [(e.isOpen_inter_preimage ((hQ a).inter (hQ b))).mem_nhds
        ⟨e.map_target hye, by simpa [hex] using hy⟩] with x hx
      have h := htr a b (e x) hx.2
      rw [e.left_inv hx.1] at h
      exact h
    have hedm : MDifferentiableAt (𝓡 4) (𝓡 4) e (e.symm y) :=
      ((he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (e.map_target hye)))).mdifferentiableAt
        (by simp)
    have hd : HasMFDerivAt (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (trans a b) (e.symm y)
        ((fderiv ℝ t y).comp (mfderiv (𝓡 4) (𝓡 4) e (e.symm y))) := by
      refine HasMFDerivAt.congr_of_eventuallyEq ?_ hev
      have h1 : HasMFDerivAt (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) t (e (e.symm y))
          (fderiv ℝ t y) := by
        rw [hex]
        exact htd.hasFDerivAt.hasMFDerivAt
      exact h1.comp _ hedm.hasMFDerivAt
    have hA : coordForm e (form b) p y = transformed t (coordForm e (form a) p) (basisVec p) y := by
      have hmf : NormedSpace.fromTangentSpace (trans a b (e.symm y))
          (mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (trans a b) (e.symm y) (frame e p y)) =
            fderiv ℝ t y (basisVec p) := by
        rw [hd.mfderiv]
        exact congrArg (fderiv ℝ t y) (he.mfderiv_frame hye p)
      refine (hcompat a b _ ⟨hy.1.2.2, hy.2.2.2⟩ (frame e p y)).trans ?_
      rw [hmf, htr a b y hy, htr b a y ⟨hy.2, hy.1⟩]
      simp only [transformed, ht, star_mul, star_star]
      rfl
    calc transformed (fun z => star (T b z)) (coordForm e (form b) p) (basisVec p) y
        = transformed (fun z => star (T b z))
            (transformed t (coordForm e (form a) p) (basisVec p)) (basisVec p) y := by
          simp only [transformed]
          rw [hA]
          rfl
      _ = transformed (fun z => t z * star (T b z)) (coordForm e (form a) p) (basisVec p) y :=
          (transformed_mul htd (hTd b y hy.2).star htu _).symm
      _ = _ := transformed_congr (Filter.eventually_of_mem ((hQ b).mem_nhds hy.2) fun z hz => by
          simp only [ht]
          rw [mul_assoc, (Unitary.mem_iff.1 (hun b z hz)).2, mul_one]) _
  let B : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ := fun p y =>
    if h : ∃ a, e.symm y ∈ U a then
      transformed (fun z => star (T h.choose z)) (coordForm e (form h.choose) p) (basisVec p) y
    else 0
  have hB : ∀ a p, ∀ y ∈ P, e.symm y ∈ U a →
      B p y = transformed (fun z => star (T a z)) (coordForm e (form a) p) (basisVec p) y := by
    intro a p y hy ha
    have h : ∃ a, e.symm y ∈ U a := ⟨a, ha⟩
    simp only [B, dif_pos h]
    exact key a _ p y ⟨⟨hy, hPe hy, ha⟩, hy, hPe hy, h.choose_spec⟩
  refine ⟨B, fun p y hy => ?_, fun p y hy => ?_, hB⟩
  · obtain ⟨a, ha⟩ := hcov y hy
    have hyQ : y ∈ Q a := ⟨hy, hPe hy, ha⟩
    have hu : ContDiffAt ℝ ∞ (fun z => star (T a z)) y :=
      ChartBridge.contDiff_star.contDiffAt.comp y
        ((hT.contDiffOn a).contDiffAt ((hQ a).mem_nhds hyQ))
    have hd : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun z => star (T a z)) z (basisVec p)) y :=
      (hu.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
    have hsu := ChartBridge.contDiff_star.contDiffAt.comp y hu
    exact ((((hsu.mul (hsm a p y hyQ)).mul hu).add (hsu.mul hd)).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hQ a).mem_nhds hyQ)
        fun z hz => hB a p z hz.1 hz.2.2)).contDiffWithinAt
  · obtain ⟨a, ha⟩ := hcov y hy
    rw [hB a p y hy ha]
    exact RemovableSingularity.transformed_mem_lieAlgebra (A := coordForm e (form a) p) (hQ a)
      (fun z hz => (hTd a z hz).star.differentiableWithinAt)
      (fun z hz => Matrix.star_mem_specialUnitary (hT.mem a z hz))
      ⟨hy, hPe hy, ha⟩ (hform_mem a _ ha _) _

/-! ### The energy in coordinates -/

open CurvatureEstimates in
/-- The squared curvature in coordinates is at most the square of the trace of the Gram matrix
times the energy density. -/
theorem covNormSq_le_trace_sq_mul (he : IsSmoothChart e) {y : Space 4} (hy : y ∈ e.target)
    (F : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ))
    {a : Fin 4 → Space 4 → Space 3}
    (ha : ∀ p q, su2Matrix (curv su2Bracket a p q y) =
      star u * (coordTwoForm e F p q y * u)) :
    covNormSq su2Bracket a 0 y ≤
      (∑ p, gram g e y p p) ^ 2 * formDensity g (e.symm y) (F (e.symm y)) := by
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) (e.symm y)) :=
    inferInstanceAs (FiniteDimensional ℝ (Space 4))
  set b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) (e.symm y))
  obtain ⟨D, hD⟩ := he.exists_frame_basis hy
  let K : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (LinearMap.mulLeft ℝ (star u)).comp (LinearMap.mulRight ℝ u)
  let F₁ := (ChartBridge.pairMap (F (e.symm y))).compr₂ K
  let F₂ := F₁.compr₂ (su2Coord : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Space 3)
  have hF₂ : ∀ p q, F₂ (D p) (D q) = curv su2Bracket a p q y := fun p q => by
    show su2Coord (star u * (F (e.symm y) ![D p, D q] * u)) = _
    rw [hD, hD]
    exact (congrArg su2Coord (ha p q).symm).trans (su2Coord_su2Matrix _)
  have hF : F₂.compr₂ su2Matrix.toLinearMap = F₁ := D.ext fun p => D.ext fun q => by
    show su2Matrix (F₂ (D p) (D q)) = star u * (F (e.symm y) ![D p, D q] * u)
    rw [hF₂, ha, hD, hD]
    rfl
  have hsum : ∀ v w, ‖F₂ v w‖ ^ 2 = 2⁻¹ * ∑ p, ∑ q, ‖F (e.symm y) ![v, w] p q‖ ^ 2 := fun v w => by
    have h : su2Matrix (F₂ v w) = star u * (F (e.symm y) ![v, w] * u) :=
      LinearMap.congr_fun (LinearMap.congr_fun hF v) w
    rw [← ChartBridge.sum_norm_sq_conj (Unitary.star_mem hu), star_star, mul_assoc, ← h,
      sum_norm_sq_su2Matrix]
    ring
  have h := ChartBridge.sum_norm_sq_le_gram_mul F₂ b fun p => D p
  have hcov : covNormSq su2Bracket a 0 y = ∑ p, ∑ q, ‖F₂ (D p) (D q)‖ ^ 2 := by
    simp only [covNormSq, covTensor, hF₂]
    rw [← (finTwoArrowEquiv (Fin 4)).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  rw [hcov]
  refine h.trans (le_of_eq ?_)
  simp only [hsum, Finset.mul_sum, hD, formDensity]
  rfl

/-- A function integrable for the volume measure is integrable in the coordinates of a smooth
chart on every ball with closure in the target. -/
theorem integrableOn_comp_symm [MeasurableSpace M] [BorelSpace M] (he : IsSmoothChart e)
    {d : M → ℝ} {N : Set M} (hd : IntegrableOn d N (Riemannian.volumeMeasure g)) {r : ℝ}
    (hre : closedBall (0 : Space 4) r ⊆ e.target)
    (hrN : MapsTo e.symm (ball (0 : Space 4) r) N) :
    IntegrableOn (fun y => d (e.symm y)) (ball 0 r) := by
  set S := e.source ∩ e ⁻¹' ball 0 r
  set ρ := fun y => √(gram g e y).det
  set ν : Measure (Space 4) :=
    (volume.restrict e.target).withDensity fun y => ENNReal.ofReal (ρ y)
  have hS : MeasurableSet S := (e.isOpen_inter_preimage isOpen_ball).measurableSet
  have hSN : S ⊆ N := fun x hx => e.left_inv hx.1 ▸ hrN hx.2
  have hm : AEMeasurable e.symm ν := (e.continuousOn_symm.aemeasurable
    e.open_target.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have h1 : IntegrableOn d S (ν.map e.symm) := by
    rw [← ChartBridge.volumeMeasure_restrict_source g he]
    exact (hd.mono_set hSN).mono_measure Measure.restrict_le_self
  rw [IntegrableOn, Measure.restrict_map_of_aemeasurable hm hS] at h1
  have h1' := (integrable_map_measure h1.aestronglyMeasurable
    (hm.mono_measure Measure.restrict_le_self)).1 h1
  have hsub : ball (0 : Space 4) r ⊆ e.target := ball_subset_closedBall.trans hre
  have h2 : IntegrableOn (fun y => d (e.symm y)) (ball 0 r) ν :=
    h1'.mono_measure (Measure.restrict_mono (fun y (hy : y ∈ ball (0 : Space 4) r) =>
      (⟨e.map_target (hsub hy), by simpa [e.right_inv (hsub hy)] using hy⟩ :
        e.symm y ∈ S)) le_rfl)
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_closedBall (0 : Space 4) r).exists_isMinOn
    ⟨0, mem_closedBall_self hr.le⟩ ((ChartBridge.continuousOn_sqrt_det_gram g he).mono hre)
  have hc : 0 < ρ y₀ := Real.sqrt_pos.2 (he.inv_gram_spec g (hre hy₀)).2.2
  have hle : volume.restrict (ball (0 : Space 4) r) ≤
      (ENNReal.ofReal (ρ y₀))⁻¹ • ν.restrict (ball 0 r) := by
    rw [restrict_withDensity measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.2 hsub]
    calc volume.restrict (ball (0 : Space 4) r)
        = (ENNReal.ofReal (ρ y₀))⁻¹ •
          (volume.restrict (ball 0 r)).withDensity fun _ => ENNReal.ofReal (ρ y₀) := by
          rw [withDensity_const, smul_smul, ENNReal.inv_mul_cancel (by simpa using hc)
            ENNReal.ofReal_ne_top, one_smul]
      _ ≤ _ := by
          refine Measure.le_iff.2 fun T _ => ?_
          simp only [Measure.smul_apply, smul_eq_mul]
          gcongr
          refine withDensity_mono (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
          exact ENNReal.ofReal_le_ofReal (hmin (ball_subset_closedBall hy))
  exact (h2.smul_measure (by simpa using hc)).mono_measure hle

/-! ### Over the puncture -/

omit [IsManifold (𝓡 4) ∞ M] in
/-- A change of gauge given on the coordinate frame holds on every tangent vector. -/
theorem apply_eq_of_coordForm (he : IsSmoothChart e) {y : Space 4} (hy : y ∈ e.target)
    {η B : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    {τ : M → Matrix (Fin 2) (Fin 2) ℂ} (hτ : MDifferentiableAt (𝓡 4)
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) τ (e.symm y))
    (h : ∀ p, coordForm e η p y = star (τ (e.symm y)) * coordForm e B p y * τ (e.symm y) +
      star (τ (e.symm y)) * fderiv ℝ (fun z => τ (e.symm z)) y (basisVec p))
    (v : TangentSpace (𝓡 4) (e.symm y)) :
    η (e.symm y) ![v] = star (τ (e.symm y)) * B (e.symm y) ![v] * τ (e.symm y) +
      star (τ (e.symm y)) * NormedSpace.fromTangentSpace (τ (e.symm y))
        (mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) τ (e.symm y) v) := by
  obtain ⟨D, hD⟩ := he.exists_frame_basis hy
  set c := star (τ (e.symm y))
  let L₁ : TangentSpace (𝓡 4) (e.symm y) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm (η (e.symm y))
  let L₀ : TangentSpace (𝓡 4) (e.symm y) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm (B (e.symm y))
  let L₂ : TangentSpace (𝓡 4) (e.symm y) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (ContinuousLinearMap.mul ℝ _ c).comp
      (((ContinuousLinearMap.mul ℝ _).flip (τ (e.symm y))).comp L₀) +
    (ContinuousLinearMap.mul ℝ _ c).comp
      (mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) τ (e.symm y))
  have hvec : ∀ (w : TangentSpace (𝓡 4) (e.symm y))
      (μ : TangentSpace (𝓡 4) (e.symm y) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      (ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm μ w = μ ![w] :=
    fun w μ => congrArg μ (funext fun i => by fin_cases i; rfl)
  have hL₂ : ∀ w, L₂ w = c * B (e.symm y) ![w] * τ (e.symm y) +
      c * NormedSpace.fromTangentSpace (τ (e.symm y))
        (mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) τ (e.symm y) w) := fun w => by
    simp only [L₂, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.flip_apply, L₀, hvec, mul_assoc]
    rfl
  have hL : L₁.toLinearMap = L₂.toLinearMap := D.ext fun p => by
    show L₁ (D p) = L₂ (D p)
    rw [hL₂, hD]
    refine (hvec _ _).trans ((h p).trans ?_)
    rw [← mfderiv_eq_fderiv, show (fun z => τ (e.symm z)) = τ ∘ e.symm from rfl,
      (hτ.hasMFDerivAt.comp y
        ((he.contMDiffAt_symm hy).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    rfl
  exact ((hvec v _).symm.trans (LinearMap.congr_fun hL v)).trans (hL₂ v)

/-- The coordinate equation of anti-self-duality on a punctured ball holds at the centre, for
a smooth form. -/
theorem antiSelfDual_of_punctured {δ : ℝ} (hδ : 0 < δ)
    {G : Fin 4 → Fin 4 → Space 4 → ℝ} {ρ : Space 4 → ℝ}
    (hG : ∀ i j, ContinuousOn (G i j) (ball 0 δ)) (hρ : ContinuousOn ρ (ball 0 δ))
    {B : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (ball 0 δ))
    (heq : ∀ y ∈ ball (0 : Space 4) δ \ {0}, ∀ p q, ρ y • ∑ r, ∑ l, (G p r y * G q l y) •
        (pd r (B l) y - pd l (B r) y + (B r y * B l y - B l y * B r y)) =
      -CurvatureEstimates.dualForm
        (fun i j => pd i (B j) y - pd j (B i) y + (B i y * B j y - B j y * B i y)) p q)
    {y : Space 4} (hy : y ∈ ball 0 δ) (p q : Fin 4) :
    ρ y • ∑ r, ∑ l, (G p r y * G q l y) •
        (pd r (B l) y - pd l (B r) y + (B r y * B l y - B l y * B r y)) =
      -CurvatureEstimates.dualForm
        (fun i j => pd i (B j) y - pd j (B i) y + (B i y * B j y - B j y * B i y)) p q := by
  by_cases hy0 : y = 0
  swap
  · exact heq y ⟨hy, hy0⟩ p q
  subst hy0
  set D : Space 4 → Matrix (Fin 2) (Fin 2) ℂ := fun y => ρ y • ∑ r, ∑ l, (G p r y * G q l y) •
    (pd r (B l) y - pd l (B r) y + (B r y * B l y - B l y * B r y)) +
    CurvatureEstimates.dualForm
      (fun i j => pd i (B j) y - pd j (B i) y + (B i y * B j y - B j y * B i y)) p q with hDdef
  have hcd : ∀ r l, ContinuousOn
      (fun y => pd r (B l) y - pd l (B r) y + (B r y * B l y - B l y * B r y)) (ball 0 δ) :=
    fun r l =>
    (((CurvatureEstimates.contDiffOn_pd isOpen_ball (hB l) r).continuousOn.sub
      (CurvatureEstimates.contDiffOn_pd isOpen_ball (hB r) l).continuousOn).add
      (((hB r).continuousOn.mul (hB l).continuousOn).sub
        ((hB l).continuousOn.mul (hB r).continuousOn)))
  have hDc : ContinuousOn D (ball 0 δ) := by
    refine (hρ.smul (continuousOn_finsetSum _ fun r _ => continuousOn_finsetSum _ fun l _ =>
      ((hG p r).mul (hG q l)).smul (hcd r l))).add ?_
    simp only [CurvatureEstimates.dualForm]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hcd i j).fun_const_smul _
  have h1 : Tendsto D (𝓝[≠] (0 : Space 4)) (𝓝 (D 0)) :=
    ((hDc.continuousAt (ball_mem_nhds 0 hδ)).tendsto).mono_left nhdsWithin_le_nhds
  have h2 : D =ᶠ[𝓝[≠] (0 : Space 4)] fun _ => 0 :=
    eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hδ))
      self_mem_nhdsWithin) fun z hz => by
      simp only [hDdef]
      rw [heq z ⟨hz.1, hz.2⟩ p q, neg_add_cancel]
  have := Module.punctured_nhds_neBot ℝ (Space 4) 0
  exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2.symm))

omit [IsManifold (𝓡 4) ∞ M] in
/-- A cocycle trivial on every annulus of a coordinate ball is trivial on the punctured ball. -/
theorem exists_trivialisation_puncturedBall (hU : ∀ a, IsOpen (U a)) {s : M}
    (he : IsSmoothChart e) (hs : s ∈ e.source) (hes : e s = 0) {R : ℝ} (hR : 0 < R)
    (hball : ball 0 R ⊆ e.target)
    (hcov : ∀ x ∈ e.source ∩ e ⁻¹' ball 0 R, x ≠ s → ∃ a, x ∈ U a) (hsU : ∀ a, s ∉ U a)
    (htriv : ∀ r, 0 < r → r < R → ∃ τ, IsTrivialisation (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (fun a => e.target ∩ e.symm ⁻¹' U a) (fun a b y => trans a b (e.symm y))
      {y : Space 4 | r < ‖y‖ ∧ ‖y‖ < R} τ) :
    ∃ τ : κ → M → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ a, ContMDiffOn (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (τ a)
        (e.source ∩ e ⁻¹' ball 0 R ∩ U a)) ∧
      (∀ a, ∀ x ∈ e.source ∩ e ⁻¹' ball 0 R ∩ U a,
        τ a x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ a b, ∀ x ∈ e.source ∩ e ⁻¹' ball 0 R ∩ (U a ∩ U b), τ a x * trans a b x = τ b x := by
  have hGu : ∀ a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ,
      IsUnit a ∧ a⁻¹ʳ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := fun a ha =>
    ⟨Matrix.isUnit_of_mem_specialUnitary ha,
      (Matrix.inverse_eq_star ha).symm ▸ Matrix.star_mem_specialUnitary ha⟩
  have hcov' : {y : Space 4 | y ≠ 0 ∧ ‖y‖ < R} ⊆ ⋃ a, e.target ∩ e.symm ⁻¹' U a := by
    intro y hy
    have hye : y ∈ e.target := hball (mem_ball_zero_iff.2 hy.2)
    obtain ⟨a, ha⟩ := hcov (e.symm y) ⟨e.map_target hye, by
      simpa [e.right_inv hye] using hy.2⟩ fun h => hy.1 (by rw [← e.right_inv hye, h, hes])
    exact mem_iUnion.2 ⟨a, hye, ha⟩
  obtain ⟨τ₀, hτ₀⟩ := GaugePatching.exists_isTrivialisation_punctured hGu
    (fun a => e.symm.isOpen_inter_preimage (hU a)) hR hcov' htriv
  set W₀ := e.source ∩ e ⁻¹' ball 0 R
  let τ : κ → M → Matrix (Fin 2) (Fin 2) ℂ := fun a x => τ₀ a (e x)
  have hmaps : ∀ a, ∀ x ∈ W₀ ∩ U a,
      e x ∈ {y : Space 4 | y ≠ 0 ∧ ‖y‖ < R} ∩ (e.target ∩ e.symm ⁻¹' U a) := fun a x hx =>
    ⟨⟨fun h => hsU a (e.injOn hx.1.1 hs (h.trans hes.symm) ▸ hx.2), by simpa using hx.1.2⟩,
      e.map_source hx.1.1, by simpa [e.left_inv hx.1.1] using hx.2⟩
  have hτs : ∀ a, ContMDiffOn (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (τ a) (W₀ ∩ U a) :=
    fun a => (hτ₀.contDiffOn a).contMDiffOn.comp (he.contMDiffOn.mono fun x hx => hx.1.1) (hmaps a)
  have hτm : ∀ a, ∀ x ∈ W₀ ∩ U a, τ a x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := fun a x hx =>
    hτ₀.mem a _ (hmaps a x hx)
  have hτg : ∀ a b, ∀ x ∈ W₀ ∩ (U a ∩ U b), τ a x * trans a b x = τ b x := fun a b x hx => by
    have h := hτ₀.mul_eq a b (e x)
      ⟨(hmaps a x ⟨hx.1, hx.2.1⟩).1, (hmaps a x ⟨hx.1, hx.2.1⟩).2, (hmaps b x ⟨hx.1, hx.2.2⟩).2⟩
    rwa [e.left_inv hx.1.1] at h
  exact ⟨τ, hτs, hτm, hτg⟩

/-- In the coordinates of a chart orthonormal at the puncture the forms, in a trivialisation on a
punctured ball, become smooth and anti-self-dual over the centre after a change of gauge. -/
theorem exists_gauge_extends_puncture [MeasurableSpace M] [BorelSpace M] (hU : ∀ a, IsOpen (U a))
    (hform : ∀ a x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 4) x₀ (form a))
      ((extChartAt (𝓡 4) x₀).target ∩ (extChartAt (𝓡 4) x₀).symm ⁻¹' U a))
    (hform_mem : ∀ a, ∀ x ∈ U a, ∀ v,
      form a x v ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hcompat : ∀ a b, ∀ x ∈ U a ∩ U b, ∀ v : TangentSpace (𝓡 4) x,
      form b x ![v] = trans b a x * form a x ![v] * trans a b x +
        trans b a x * NormedSpace.fromTangentSpace (trans a b x)
          (mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (trans a b) x v))
    (hASD : ∀ a, ∀ x ∈ U a, Manifold.hodgeStar g o 2
      (Manifold.extDeriv (𝓡 4) (form a) + Manifold.wedgeOne (𝓡 4)
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (form a) (form a)) x =
      -((Manifold.extDeriv (𝓡 4) (form a) + Manifold.wedgeOne (𝓡 4)
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (form a) (form a)) x))
    {d : M → ℝ} {N : Set M} (hd : IntegrableOn d N (Riemannian.volumeMeasure g))
    (hdens : ∀ a, ∀ x ∈ U a, d x = formDensity g x
      ((Manifold.extDeriv (𝓡 4) (form a) + Manifold.wedgeOne (𝓡 4)
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (form a) (form a)) x))
    {e₁ : OpenPartialHomeomorph M (Space 4)} (he₁ : IsSmoothChart e₁) {R₁ R₂ : ℝ} (hR₂ : 0 < R₂)
    (hR₂R₁ : closedBall (0 : Space 4) R₂ ⊆ ball 0 R₁) (hball₁ : ball 0 R₁ ⊆ e₁.target)
    (hgram : gram g e₁ 0 = 1) (hpos₁ : ∀ y ∈ ball (0 : Space 4) R₁, IsPositiveAt o e₁ y)
    (hR₂N : MapsTo e₁.symm (ball (0 : Space 4) R₂) N)
    (hcovP : ∀ y ∈ ball (0 : Space 4) R₂ \ {0}, ∃ a, e₁.symm y ∈ U a)
    {T : κ → Space 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsTrivialisation (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (fun a => e₁.target ∩ e₁.symm ⁻¹' U a) (fun a b y => trans a b (e₁.symm y))
      (ball (0 : Space 4) R₂ \ {0}) T) :
    ∃ δ > 0, δ < R₂ ∧ ∃ (u : Space 4 → Matrix (Fin 2) (Fin 2) ℂ)
      (a' : Fin 4 → Space 4 → Space 3),
      ContDiffOn ℝ ∞ u (ball 0 δ \ {0}) ∧
      (∀ y ∈ ball (0 : Space 4) δ \ {0}, u y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ p, ContDiffOn ℝ ∞ (a' p) (ball 0 δ)) ∧
      (∀ a p, ∀ y ∈ ball (0 : Space 4) δ \ {0}, e₁.symm y ∈ U a →
        CurvatureEstimates.su2Matrix (a' p y) =
          transformed (fun z => star (T a z) * u z) (coordForm e₁ (form a) p) (basisVec p) y) ∧
      ∀ y ∈ ball (0 : Space 4) δ, ∀ p q, √(gram g e₁ y).det • ∑ r, ∑ l,
        ((gram g e₁ y)⁻¹ p r * (gram g e₁ y)⁻¹ q l) •
          (pd r (fun z => CurvatureEstimates.su2Matrix (a' l z)) y -
            pd l (fun z => CurvatureEstimates.su2Matrix (a' r z)) y +
            (CurvatureEstimates.su2Matrix (a' r y) * CurvatureEstimates.su2Matrix (a' l y) -
              CurvatureEstimates.su2Matrix (a' l y) * CurvatureEstimates.su2Matrix (a' r y))) =
        -CurvatureEstimates.dualForm (fun i j =>
          pd i (fun z => CurvatureEstimates.su2Matrix (a' j z)) y -
            pd j (fun z => CurvatureEstimates.su2Matrix (a' i z)) y +
            (CurvatureEstimates.su2Matrix (a' i y) * CurvatureEstimates.su2Matrix (a' j y) -
              CurvatureEstimates.su2Matrix (a' j y) * CurvatureEstimates.su2Matrix (a' i y)))
            p q := by
  have hun : ∀ {a : Matrix (Fin 2) (Fin 2) ℂ}, a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
      a ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := fun ha =>
    (Matrix.mem_specialUnitaryGroup_iff.1 ha).1
  have htarget₂ : closedBall (0 : Space 4) R₂ ⊆ e₁.target := hR₂R₁.trans hball₁
  have hgram₁ : ∀ p q, ContDiffOn ℝ ∞ (fun y => gram g e₁ y p q) (ball 0 R₁) := fun p q =>
    (he₁.contDiffOn_gram g p q).mono hball₁
  set P : Set (Space 4) := ball 0 R₂ \ {0}
  have hP : IsOpen P := isOpen_ball.sdiff isClosed_singleton
  have hPc : ∀ y ∈ P, y ∈ closedBall (0 : Space 4) R₂ := fun y hy => ball_subset_closedBall hy.1
  have hPe : P ⊆ e₁.target := fun y hy => htarget₂ (hPc y hy)
  -- the form there
  have hQ : ∀ a, IsOpen (P ∩ (e₁.target ∩ e₁.symm ⁻¹' U a)) := fun a =>
    hP.inter (e₁.symm.isOpen_inter_preimage (hU a))
  obtain ⟨A, hAs, hAm, hA⟩ :=
    exists_coordForm_of_isTrivialisation he₁ hU hform hform_mem hcompat hP hPe hcovP hT
  let F : κ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun a =>
    Manifold.extDeriv (𝓡 4) (form a) + Manifold.wedgeOne (𝓡 4)
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (form a) (form a)
  have hF : ∀ a p q, ∀ y ∈ P, e₁.symm y ∈ U a →
      pd p (A q) y - pd q (A p) y + (A p y * A q y - A q y * A p y) =
        star (star (T a y)) *
          (coordTwoForm e₁ (F a) p q y * star (T a y)) := by
    intro a p q y hy ha
    have hη : ∀ z ∈ P ∩ (e₁.target ∩ e₁.symm ⁻¹' U a), ContDiffWithinAt ℝ ∞
        (Manifold.formInChartB (𝓡 4) (e₁.symm z) (form a)) (range (𝓡 4))
        (extChartAt (𝓡 4) (e₁.symm z) (e₁.symm z)) := fun z hz =>
      ChartBridge.contDiffWithinAt_formInChartB_of_contDiffOn (hU a) (hform a) hz.2.2
    rw [he₁.coordTwoForm_extDeriv_add_wedgeOne (hPe hy) (hη y ⟨hy, hPe hy, ha⟩)]
    exact curvature_of_eq_transformed (hQ a)
      (ChartBridge.contDiff_star.comp_contDiffOn (hT.contDiffOn a))
      (fun z hz => Unitary.star_mem (hun (hT.mem a z hz)))
      (fun i z hz => (he₁.contDiffAt_coordForm hz.2.1 (hη z hz) i).differentiableAt (by simp))
      (fun i z hz => hA a i z hz.1 hz.2.2) ⟨hy, hPe hy, ha⟩ p q
  let ρ : Space 4 → ℝ := fun y => √(gram g e₁ y).det
  let G : Fin 4 → Fin 4 → Space 4 → ℝ := fun i j y => (gram g e₁ y)⁻¹ i j
  have hAeq : ∀ y ∈ P, ∀ p q, ρ y • ∑ r, ∑ l, (G p r y * G q l y) •
      (pd r (A l) y - pd l (A r) y + (A r y * A l y - A l y * A r y)) =
      -CurvatureEstimates.dualForm
        (fun i j => pd i (A j) y - pd j (A i) y + (A i y * A j y - A j y * A i y)) p q := by
    intro y hy p q
    obtain ⟨a, ha⟩ := hcovP y hy
    simp only [fun i j => hF a i j y hy ha]
    exact ChartBridge.antiSelfDual_map
      ((LinearMap.mulLeft ℝ (star (star (T a y)))).comp
        (LinearMap.mulRight ℝ (star (T a y))))
      ((ChartBridge.hodgeStar_eq_neg_iff_chart g o (hpos₁ y (hR₂R₁ (hPc y hy))) (F a)).1
        (hASD a _ ha)) p q
  -- finite energy
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space 4) R₂).exists_bound_of_continuousOn
    (f := fun y => (∑ p, gram g e₁ y p p) ^ 2)
    ((continuousOn_finsetSum _ fun p _ => ((hgram₁ p p).continuousOn.mono hR₂R₁)).pow 2)
  have hint : IntegrableOn
      (CurvatureEstimates.covNormSq CurvatureEstimates.su2Bracket
        (fun p y => CurvatureEstimates.su2Coord (A p y)) 0) P := by
    have hd' := ((integrableOn_comp_symm he₁ hd htarget₂
      hR₂N).mono_set (s := P) sdiff_subset).const_mul C
    refine hd'.mono' ?_ (ae_restrict_of_forall_mem hP.measurableSet fun y hy => ?_)
    · exact (CurvatureEstimates.contDiffOn_covNormSq hP
        (fun i => CurvatureEstimates.contDiffOn_su2Coord (hAs i)) 0).continuousOn
        |>.aestronglyMeasurable hP.measurableSet
    · obtain ⟨a, ha⟩ := hcovP y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (CurvatureEstimates.covNormSq_nonneg _ _)]
      refine (covNormSq_le_trace_sq_mul (g := g) he₁ (hPe hy) (F a)
        (Unitary.star_mem (hun (hT.mem a y ⟨hy, hPe hy, ha⟩))) fun p q =>
          (ChartBridge.su2Matrix_curv_su2Coord hP hAs hAm hy p q).trans (hF a p q y hy ha)).trans ?_
      show _ ≤ C * d (e₁.symm y)
      rw [hdens a _ ha]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC y (hPc y hy))) (by
        simp only [formDensity]
        positivity)
  -- the singularity is removed
  have hinv := ChartBridge.contDiffOn_inv_gram g o hpos₁ hgram₁
  obtain ⟨δ, hδ, hδR, u, a', hu, huG, ha's, ha'⟩ :=
    RemovableSingularity.exists_gauge_extends_of_antiSelfDual isOpen_ball
      (G := G) (H := fun i j y => gram g e₁ y i j) (ρ := ρ) hinv.1 hgram₁ hinv.2
      (fun y hy => (Real.sqrt_pos.2 ((hpos₁ y hy).det_gram_pos g o)).ne')
      (fun i j y hy => (hpos₁ y hy).inv_gram_symm g o i j)
      (fun y hy ξ hξ => (hpos₁ y hy).inv_gram_pos g o hξ)
      (fun y hy k p => (hpos₁ y hy).sum_gram_mul_inv g o k p)
      (fun i j => by simp [G, hgram, Matrix.one_apply]) (by simp [ρ, hgram])
      hR₂ (ball_subset_closedBall.trans hR₂R₁)
      (fun i => CurvatureEstimates.contDiffOn_su2Coord (hAs i))
      (fun y hy => (ChartBridge.antiSelfDual_su2Coord_iff hP hAs hAm hy _ _).2 (hAeq y hy)) hint
  set P' : Set (Space 4) := ball 0 δ \ {0}
  have hP' : IsOpen P' := isOpen_ball.sdiff isClosed_singleton
  have hP'P : P' ⊆ P := sdiff_subset_sdiff_left (ball_subset_ball hδR.le)
  have hδc : ball (0 : Space 4) δ ⊆ closedBall 0 R₂ :=
    (ball_subset_ball hδR.le).trans ball_subset_closedBall
  let B' : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ := fun p y =>
    CurvatureEstimates.su2Matrix (a' p y)
  have hB' : ∀ p, ∀ y ∈ P', B' p y = transformed u (A p) (basisVec p) y := fun p y hy => by
    refine (ha' p y hy).symm.trans ?_
    simp only [transformed, CurvatureEstimates.su2Matrix_su2Coord (hAm p y (hP'P hy))]
  have hB'd : ∀ p, ContDiffOn ℝ ∞ (B' p) (ball 0 δ) := fun p =>
    CurvatureEstimates.su2Matrix.toContinuousLinearMap.contDiff.comp_contDiffOn (ha's p)
  have hδR₁ : ball (0 : Space 4) δ ⊆ ball 0 R₁ := hδc.trans hR₂R₁
  refine ⟨δ, hδ, hδR, u, a', hu, huG, ha's, fun a p y hy ha => ?_,
    fun y hy => antiSelfDual_of_punctured (G := G) (ρ := ρ) hδ
      (fun i j => (hinv.1 i j).continuousOn.mono hδR₁)
      (hinv.2.continuousOn.mono hδR₁) hB'd (fun z hz p q => by
        have hc : ∀ i j, pd i (B' j) z - pd j (B' i) z + (B' i z * B' j z - B' j z * B' i z) =
            star (u z) * ((pd i (A j) z - pd j (A i) z + (A i z * A j z - A j z * A i z)) * u z) :=
          curvature_of_eq_transformed hP' hu (fun w hw => hun (huG w hw))
            (fun i w hw => CurvatureEstimates.differentiableAt_of_contDiffOn hP (hAs i) (hP'P hw))
            hB' hz
        simp only [hc]
        exact ChartBridge.antiSelfDual_map
          ((LinearMap.mulLeft ℝ (star (u z))).comp (LinearMap.mulRight ℝ (u z)))
          (hAeq z (hP'P hz)) p q) hy⟩
  have hy2 : y ∈ P ∩ (e₁.target ∩ e₁.symm ⁻¹' U a) := ⟨hP'P hy, hPe (hP'P hy), ha⟩
  refine (hB' p y hy).trans ?_
  rw [transformed_mul (((hT.contDiffOn a).contDiffAt ((hQ a).mem_nhds hy2)).differentiableAt
    (by simp)).star ((hu.contDiffAt (hP'.mem_nhds hy)).differentiableAt (by simp))
    (Unitary.star_mem (hun (hT.mem a y hy2)))]
  simp only [transformed]
  rw [hA a p y (hP'P hy) ha]
  rfl

/-- **The trivialisation round a puncture.**  Let a cocycle with values in `SU(2)` be given on
open sets which cover a punctured coordinate ball at `s` and do not contain `s`, let it be
trivial on every annulus of the ball, and let its connection forms be anti-self-dual with energy
density integrable near `s`.  Then on a neighbourhood of `s` there is a trivialisation in which
the forms extend smoothly and anti-self-dually over `s`. -/
theorem exists_isPunctureFilling [MeasurableSpace M] [BorelSpace M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4)
      (fun x : M => TangentSpace (𝓡 4) x))
    (o : Manifold.Orientation (𝓡 4) M) {U : κ → Set M} (hU : ∀ a, IsOpen (U a))
    {trans : κ → κ → M → Matrix (Fin 2) (Fin 2) ℂ}
    {form : κ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hform : ∀ a x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 4) x₀ (form a))
      ((extChartAt (𝓡 4) x₀).target ∩ (extChartAt (𝓡 4) x₀).symm ⁻¹' U a))
    (hform_mem : ∀ a, ∀ x ∈ U a, ∀ v,
      form a x v ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hcompat : ∀ a b, ∀ x ∈ U a ∩ U b, ∀ v : TangentSpace (𝓡 4) x,
      form b x ![v] = trans b a x * form a x ![v] * trans a b x +
        trans b a x * NormedSpace.fromTangentSpace (trans a b x)
          (mfderiv (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (trans a b) x v))
    (hASD : ∀ a, ∀ x ∈ U a, Manifold.hodgeStar g o 2
      (Manifold.extDeriv (𝓡 4) (form a) + Manifold.wedgeOne (𝓡 4)
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (form a) (form a)) x =
      -((Manifold.extDeriv (𝓡 4) (form a) + Manifold.wedgeOne (𝓡 4)
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (form a) (form a)) x))
    {s : M} {d : M → ℝ} {N : Set M} (hN : N ∈ 𝓝 s)
    (hd : IntegrableOn d N (Riemannian.volumeMeasure g))
    (hdens : ∀ a, ∀ x ∈ U a, d x = formDensity g x
      ((Manifold.extDeriv (𝓡 4) (form a) + Manifold.wedgeOne (𝓡 4)
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (form a) (form a)) x))
    {e : OpenPartialHomeomorph M (Space 4)} (he : ChartBridge.IsSmoothChart e)
    (hs : s ∈ e.source) (hes : e s = 0) {R : ℝ} (hR : 0 < R) (hball : ball 0 R ⊆ e.target)
    (hcov : ∀ x ∈ e.source ∩ e ⁻¹' ball 0 R, x ≠ s → ∃ a, x ∈ U a) (hsU : ∀ a, s ∉ U a)
    (htriv : ∀ r, 0 < r → r < R → ∃ τ, IsTrivialisation (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (fun a => e.target ∩ e.symm ⁻¹' U a) (fun a b y => trans a b (e.symm y))
      {y : Space 4 | r < ‖y‖ ∧ ‖y‖ < R} τ) :
    ∃ (W : Set M) (τ : κ → M → Matrix (Fin 2) (Fin 2) ℂ)
      (B : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      IsOpen W ∧ s ∈ W ∧ W ⊆ e.source ∩ e ⁻¹' ball 0 R ∧
      IsPunctureFilling g o U trans form W τ B := by
  classical
  have hun : ∀ {a : Matrix (Fin 2) (Fin 2) ℂ}, a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
      a ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := fun ha =>
    (Matrix.mem_specialUnitaryGroup_iff.1 ha).1
  obtain ⟨τ, hτs, hτm, hτg⟩ :=
    exists_trivialisation_puncturedBall hU he hs hes hR hball hcov hsU htriv
  set W₀ := e.source ∩ e ⁻¹' ball 0 R
  have hW₀ : IsOpen W₀ := e.isOpen_inter_preimage isOpen_ball
  -- a chart orthonormal at the puncture
  obtain ⟨e₁, R₁, hR₁, he₁, hs₁, he₁s, hball₁, hgram, hpos⟩ :=
    ChartBridge.exists_oriented_chart g o s
  have h0s : e₁.symm 0 = s := by rw [← he₁s, e₁.left_inv hs₁]
  obtain ⟨R₂, hR₂, hR₂sub⟩ : ∃ R₂ > 0, closedBall (0 : Space 4) R₂ ⊆
      ball 0 R₁ ∩ e₁.symm ⁻¹' (W₀ ∩ N) :=
    nhds_basis_closedBall.mem_iff.1 (inter_mem (ball_mem_nhds 0 hR₁)
      ((e₁.continuousAt_symm (hball₁ (mem_closedBall_self hR₁.le))).preimage_mem_nhds
        (inter_mem (h0s.symm ▸ hW₀.mem_nhds ⟨hs, by simp [hes, hR]⟩) (h0s.symm ▸ hN))))
  have hR₂R₁ : closedBall (0 : Space 4) R₂ ⊆ ball 0 R₁ := fun y hy => (hR₂sub hy).1
  have htarget₂ : closedBall (0 : Space 4) R₂ ⊆ e₁.target :=
    (hR₂R₁.trans ball_subset_closedBall).trans hball₁
  have hpos₁ : ∀ y ∈ ball (0 : Space 4) R₁, IsPositiveAt o e₁ y := fun y hy =>
    hpos y (ball_subset_closedBall hy)
  set P : Set (Space 4) := ball 0 R₂ \ {0}
  have hP : IsOpen P := isOpen_ball.sdiff isClosed_singleton
  have hPc : ∀ y ∈ P, y ∈ closedBall (0 : Space 4) R₂ := fun y hy => ball_subset_closedBall hy.1
  have hPe : P ⊆ e₁.target := fun y hy => htarget₂ (hPc y hy)
  have hPW : ∀ y ∈ P, e₁.symm y ∈ W₀ := fun y hy => (hR₂sub (hPc y hy)).2.1
  have hcovP : ∀ y ∈ P, ∃ a, e₁.symm y ∈ U a := fun y hy => hcov _ (hPW y hy) fun h => hy.2
    (show y = 0 by rw [← e₁.right_inv (hPe hy), h, he₁s])
  have hQ : ∀ a, IsOpen (P ∩ (e₁.target ∩ e₁.symm ⁻¹' U a)) := fun a =>
    hP.inter (e₁.symm.isOpen_inter_preimage (hU a))
  have hT : IsTrivialisation (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (fun a => e₁.target ∩ e₁.symm ⁻¹' U a) (fun a b y => trans a b (e₁.symm y)) P
      (fun a y => τ a (e₁.symm y)) :=
    ⟨fun a y hy => (he₁.contDiffAt_comp_symm (hW₀.inter (hU a)) (hτs a) hy.2.1
        ⟨hPW y hy.1, hy.2.2⟩).contDiffWithinAt,
      fun a y hy => hτm a _ ⟨hPW y hy.1, hy.2.2⟩,
      fun a b y hy => hτg a b _ ⟨hPW y hy.1, hy.2.1.2, hy.2.2.2⟩⟩
  obtain ⟨δ, hδ, hδR, u, a', hu, huG, ha's, ha', hB'eq⟩ :=
    exists_gauge_extends_puncture hU hform hform_mem hcompat hASD hd hdens he₁ hR₂ hR₂R₁
      (ball_subset_closedBall.trans hball₁) hgram hpos₁
      (fun y hy => (hR₂sub (ball_subset_closedBall hy)).2.2) hcovP hT
  set P' : Set (Space 4) := ball 0 δ \ {0}
  have hP' : IsOpen P' := isOpen_ball.sdiff isClosed_singleton
  have hP'P : P' ⊆ P := sdiff_subset_sdiff_left (ball_subset_ball hδR.le)
  have hδc : ball (0 : Space 4) δ ⊆ closedBall 0 R₂ :=
    (ball_subset_ball hδR.le).trans ball_subset_closedBall
  have hδR₁ : ball (0 : Space 4) δ ⊆ ball 0 R₁ := hδc.trans hR₂R₁
  let B' : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ := fun p y =>
    CurvatureEstimates.su2Matrix (a' p y)
  -- the form on the whole ball
  set W := e₁.source ∩ e₁ ⁻¹' ball 0 δ
  have hW : IsOpen W := e₁.isOpen_inter_preimage isOpen_ball
  have hWy : ∀ x ∈ W, e₁ x ∈ closedBall (0 : Space 4) R₂ := fun x hx => hδc hx.2
  have hWW₀ : W ⊆ W₀ := fun x hx => e₁.left_inv hx.1 ▸ (hR₂sub (hWy x hx)).2.1
  have hWP : ∀ a, ∀ x ∈ W ∩ U a, e₁ x ∈ P' := fun a x hx => ⟨hx.1.2, fun h => hsU a
    (e₁.injOn hx.1.1 hs₁ ((mem_singleton_iff.1 h).trans he₁s.symm) ▸ hx.2)⟩
  let b : Space 4 → Space 4 [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun y =>
    ContinuousAlternatingMap.ofSubsingleton ℝ (Space 4) (Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)
      (CurvatureEstimates.su2Matrix.toContinuousLinearMap.comp
        (∑ p, (EuclideanSpace.proj p).smulRight (a' p y)))
  have hb : ContDiffOn ℝ ∞ b (ball 0 δ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space 4)
      (F := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiffOn_const.clm_comp (ContDiffOn.sum fun p _ =>
        contDiffOn_const.smulRight (ha's p)))
  have hbv : ∀ p y, b y ![basisVec p] = B' p y := fun p y => by
    show CurvatureEstimates.su2Matrix
      ((∑ q, (EuclideanSpace.proj q).smulRight (a' q y)) (basisVec p)) = _
    simp [B', basisVec, Finset.sum_ite_eq', PiLp.single_apply]
  let B := GaugePatching.chartForm (I := 𝓡 4) (e₁ : M → Space 4) b
  have hφ : ContMDiffOn (𝓡 4) 𝓘(ℝ, Space 4) ∞ e₁ W := he₁.contMDiffOn.mono inter_subset_left
  have hBs : ∀ x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 4) x₀ B)
      ((extChartAt (𝓡 4) x₀).target ∩ (extChartAt (𝓡 4) x₀).symm ⁻¹' W) :=
    GaugePatching.contDiffOn_formInChartB_chartForm hW isOpen_ball hφ (fun x hx => hx.2) hb
  have hcoord : ∀ p, ∀ y ∈ ball (0 : Space 4) δ, coordForm e₁ B p y = B' p y := fun p y hy => by
    have hye := htarget₂ (hδc hy)
    show B (e₁.symm y) ![frame e₁ p y] = _
    rw [GaugePatching.chartForm_apply, he₁.mfderiv_frame hye p, e₁.right_inv hye, hbv]
  have hsm : ∀ a, ContMDiffOn (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun x => star (u (e₁ x)) * τ a x) (W ∩ U a) := fun a => by
    have h1 : ContMDiffOn (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
        (fun x => star (u (e₁ x))) (W ∩ U a) :=
      (ChartBridge.contDiff_star.comp_contDiffOn hu).contMDiffOn.comp
        (hφ.mono inter_subset_left) (hWP a)
    have hm := (contDiff_mul (𝕜 := ℝ) (𝔸 := Matrix (Fin 2) (Fin 2) ℂ) (n := ∞)).contMDiff
    exact hm.comp_contMDiffOn (h1.prodMk_space ((hτs a).mono fun z hz => ⟨hWW₀ hz.1, hz.2⟩))
  have hτm' : ∀ a, ∀ x ∈ W ∩ U a,
      star (u (e₁ x)) * τ a x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := fun a x hx =>
    Submonoid.mul_mem _ (Matrix.star_mem_specialUnitary (huG _ (hWP a x hx)))
      (hτm a x ⟨hWW₀ hx.1, hx.2⟩)
  refine ⟨W, fun a x => star (u (e₁ x)) * τ a x, B, hW,
    ⟨hs₁, by simpa [he₁s] using hδ⟩, hWW₀, hsm, hτm',
    fun a b x hx => by rw [mul_assoc, hτg a b x ⟨hWW₀ hx.1, hx.2⟩],
    hBs, fun x _ => GaugePatching.chartForm_mem fun w =>
      CurvatureEstimates.su2Matrix_mem_lieAlgebra _, fun a x hx => ?_, fun x hx => ?_⟩
  · -- the rule of change
    obtain ⟨y, hye, rfl⟩ : ∃ y ∈ e₁.target, e₁.symm y = x :=
      ⟨e₁ x, e₁.map_source hx.1.1, e₁.left_inv hx.1.1⟩
    have hyP : y ∈ P' := by simpa [e₁.right_inv hye] using hWP a _ hx
    set τ' : M → Matrix (Fin 2) (Fin 2) ℂ := fun x => star (u (e₁ x)) * τ a x
    set T' : Space 4 → Matrix (Fin 2) (Fin 2) ℂ := fun z => star (u z) * τ a (e₁.symm z) with hT'
    have hy2 : y ∈ P ∩ (e₁.target ∩ e₁.symm ⁻¹' U a) := ⟨hP'P hyP, hye, hx.2⟩
    have hTy : DifferentiableAt ℝ (fun z => τ a (e₁.symm z)) y :=
      ((hT.contDiffOn a).contDiffAt ((hQ a).mem_nhds hy2)).differentiableAt (by simp)
    have huy : DifferentiableAt ℝ u y :=
      (hu.contDiffAt (hP'.mem_nhds hyP)).differentiableAt (by simp)
    have hT'd : DifferentiableAt ℝ T' y := huy.star.mul hTy
    have hT'u : ∀ᶠ z in 𝓝 y, T' z ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
      eventually_of_mem (inter_mem (hP'.mem_nhds hyP) ((hQ a).mem_nhds hy2)) fun z hz =>
        mul_mem (Unitary.star_mem (hun (huG z hz.1))) (hun (hT.mem a z hz.2))
    have hτ'd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) τ' (e₁.symm y) :=
      ((hsm a).contMDiffAt ((hW.inter (hU a)).mem_nhds hx)).mdifferentiableAt (by simp)
    have hev : (fun z => τ' (e₁.symm z)) =ᶠ[𝓝 y] T' := by
      filter_upwards [e₁.open_target.mem_nhds hye] with z hz
      simp only [τ', T', e₁.right_inv hz]
    intro v
    rw [Matrix.inverse_eq_star (hτm' a _ hx)]
    refine apply_eq_of_coordForm he₁ hye hτ'd (fun p => ?_) v
    rw [hev.fderiv_eq, show τ' (e₁.symm y) = T' y from hev.self_of_nhds, hcoord p y hyP.1]
    show _ = transformed T' (B' p) (basisVec p) y
    have h1 : B' p y =
        transformed (fun z => star (T' z)) (coordForm e₁ (form a) p) (basisVec p) y := by
      refine (ha' a p y hyP hx.2).trans ?_
      simp only [hT', star_mul, star_star]
    rw [← transformed_transformed_star (A := coordForm e₁ (form a) p) hT'd hT'u (basisVec p)]
    simp only [transformed] at h1 ⊢
    rw [h1]
  · -- anti-self-duality
    obtain ⟨y, hye, rfl⟩ : ∃ y ∈ e₁.target, e₁.symm y = x :=
      ⟨e₁ x, e₁.map_source hx.1, e₁.left_inv hx.1⟩
    have hy : y ∈ ball (0 : Space 4) δ := by simpa [e₁.right_inv hye] using hx.2
    refine (ChartBridge.hodgeStar_eq_neg_iff_chart g o (hpos₁ y (hδR₁ hy)) _).2 ?_
    have hη := ChartBridge.contDiffWithinAt_formInChartB_of_contDiffOn hW hBs hx
    simp only [fun r l => he₁.coordTwoForm_extDeriv_add_wedgeOne hye hη r l,
      fun i j => CurvatureEstimates.pd_congr (i := i) isOpen_ball (hcoord j) hy, hcoord _ y hy]
    exact hB'eq y hy

end Gauge.Compactness

end
