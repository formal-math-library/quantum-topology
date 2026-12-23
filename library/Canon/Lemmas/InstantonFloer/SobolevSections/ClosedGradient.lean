/-
The covariant derivative of 1-forms over the cylinder on the 3-sphere is a closable operator.
-/
import Canon.Lemmas.InstantonFloer.QuaternionForm
import Canon.Lemmas.InstantonFloer.SobolevSections.Adjoints
import Canon.Lemmas.InstantonFloer.SobolevSections.Gradient
import Canon.Lemmas.InstantonFloer.SobolevSections.Riemannian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Matrix.Order

/-!
# The covariant derivative is closable

The covariant derivative of smooth 1-forms with compact support has an adjoint.  So when such forms
tend to zero in a weighted space and their covariant derivatives converge there, the derivatives
tend to zero.

## Main results

* `SingularInstanton.SobolevData.hasAdjoint_gradient`: the adjoint of the covariant derivative.
* `SingularInstanton.SobolevData.tendsto_gradientEnergy`: the covariant derivative is closable.
-/

open scoped Quaternion ContDiff RealInnerProductSpace ENNReal Topology Kronecker
open MeasureTheory Filter Metric

noncomputable section

namespace SingularInstanton

variable {W : Set ℍ[ℝ]}

/-- The derivative along a vector of the frame `(∂/∂t, e₁, e₂, e₃)`. -/
def alongFrame {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin 4)
    (f : ℝ → ℍ[ℝ] → F) (t : ℝ) (x : ℍ[ℝ]) : F :=
  Fin.cases (deriv (fun s => f s x) t) (fun a => frameDeriv a (f t) x) μ

/-- The component of a 1-form on a vector of the frame `(∂/∂t, e₁, e₂, e₃)`. -/
def formComponent (φ : PairPath) (ν : Fin 4) : ℝ → ℍ[ℝ] → ℍ[ℝ] :=
  Fin.cases (fun t x => (φ t).1 x) (fun a t x => (φ t).2 a x) ν

/-- The coefficients of the brackets of the vector fields of the frame. -/
def frameBracket (μ ν σ : Fin 4) : ℝ :=
  Fin.cases 0 (fun a => Fin.cases 0 (fun b => Fin.cases 0 (fun c =>
    ⟪imUnit a * imUnit b - imUnit b * imUnit a, imUnit c⟫) σ) ν) μ

/-- The inner product of `∇_μ e_ν` and `e_ρ` for the metric `G`, by the formula of Koszul. -/
def koszul (G : Gram4) (μ ν ρ : Fin 4) (t : ℝ) (x : ℍ[ℝ]) : ℝ :=
  (alongFrame μ (fun s y => G s y ν ρ) t x + alongFrame ν (fun s y => G s y μ ρ) t x -
    alongFrame ρ (fun s y => G s y μ ν) t x + ∑ σ, (frameBracket μ ν σ * G t x σ ρ -
      frameBracket ν ρ σ * G t x σ μ + frameBracket ρ μ σ * G t x σ ν)) / 2

/-- The vector of the frame `(∂/∂t, e₁, e₂, e₃)` at a point. -/
def frameVector (μ : Fin 4) (x : ℍ[ℝ]) : ℝ × ℍ[ℝ] := Fin.cases (1, 0) (fun a => (0, x * imUnit a)) μ

/-- The derivatives along the frame through the derivative. -/
theorem alongFrame_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → ℍ[ℝ] → F}
    {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hd : DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2)) (t, x)) (μ : Fin 4) :
    alongFrame μ f t x =
      fderiv ℝ (fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2)) (t, x) (frameVector μ x) := by
  refine Fin.cases ?_ (fun a => ?_) μ
  · have h := hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    refine (h.congr_of_eventuallyEq (.of_forall fun s => ?_)).deriv
    simp [hx]
  · have h : HasFDerivAt (fun y : ℍ[ℝ] => f t (‖y‖⁻¹ • y)) _ x :=
      hd.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    show frameDeriv a (f t) x = _
    rw [← frameDeriv_radial a (f t) hx, frameDeriv_eq_of_hasFDerivAt a h]
    simp [frameVector]

/-- The derivatives along the frame of a function that is smooth over an open part are smooth. -/
theorem contDiffAt_alongFrame {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : ℝ → Set ℍ[ℝ]} (hW : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
    (hW1 : ∀ t, ∀ x ∈ W t, ‖x‖ = 1)
    {f : ℝ → ℍ[ℝ] → F} (hf : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖⁻¹ • p.2 ∈ W p.1 →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) p) (μ : Fin 4) (p : ℝ × ℍ[ℝ])
    (hp : ‖p.2‖⁻¹ • p.2 ∈ W p.1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => alongFrame μ f q.1 (‖q.2‖⁻¹ • q.2)) p := by
  have hp0 : p.2 ≠ 0 := fun h => by simpa [h] using hW1 _ _ hp
  have hr : ‖(radial p).2‖⁻¹ • (radial p).2 = (radial p).2 := by
    rw [show ‖(radial p).2‖ = 1 from norm_inv_norm_smul hp0, inv_one, one_smul]
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) (radial p) :=
    (hf (radial p) (by rw [hr]; exact hp)).fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun q => frameVector μ (radial q).2) p := by
    refine Fin.cases contDiffAt_const (fun a => ?_) μ
    exact contDiffAt_const.prodMk ((contDiffAt_radial hp0).snd.mul contDiffAt_const)
  refine ((h1.comp p (contDiffAt_radial hp0)).clm_apply h2).congr_of_eventuallyEq ?_
  filter_upwards [hW.mem_nhds hp] with q hq
  have hq1 := hW1 _ _ hq
  refine alongFrame_eq_fderiv hq1 ((hf (q.1, ‖q.2‖⁻¹ • q.2) ?_).differentiableAt (by simp)) μ
  show ‖‖q.2‖⁻¹ • q.2‖⁻¹ • ‖q.2‖⁻¹ • q.2 ∈ W q.1
  rw [hq1, inv_one, one_smul]
  exact hq

/-- The bracket of a smooth function and a test function is a test function. -/
private theorem bracket_mem_testFunctions {a f : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (ha : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖⁻¹ • p.2 ∈ W →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => a q.1 (‖q.2‖⁻¹ • q.2)) p) (hf : f ∈ testFunctions W) :
    (fun t x => ⁅a t x, f t x⁆) ∈ testFunctions W := by
  obtain ⟨h1, -, K, hK, hKW, h0⟩ := hf
  refine ⟨?_, fun t x => by simp [Ring.lie_def]; ring, K, hK, hKW,
    fun t x hx => by simp [Ring.lie_def, h0 t x hx]⟩
  intro p hp
  by_cases h : (p.1, ‖p.2‖⁻¹ • p.2) ∈ K
  · have h2 := (ha p (hKW _ h)).contDiffWithinAt (s := {p : ℝ × ℍ[ℝ] | p.2 ≠ 0})
    simp only [Ring.lie_def]
    exact (h2.mul (h1 p hp)).sub ((h1 p hp).mul h2)
  · have hU : ∀ᶠ q in 𝓝 p, radial q ∈ Kᶜ :=
      (contDiffAt_radial hp).continuousAt.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds h)
    refine ((contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq
      (hU.mono fun q hq => ?_)).contDiffWithinAt
    show ⁅a q.1 (‖q.2‖⁻¹ • q.2), f q.1 (‖q.2‖⁻¹ • q.2)⁆ = 0
    rw [h0 _ _ hq, Ring.lie_def, mul_zero, zero_mul, sub_zero]

namespace HasAdjoint

variable {R : PairPath → ℝ → ℍ[ℝ] → ℍ[ℝ]}

/-- The component of a 1-form on a vector of the frame. -/
theorem component (ν : Fin 4) : HasAdjoint W fun φ => formComponent φ ν :=
  Fin.cases fst snd ν

/-- The derivative along a vector of the frame. -/
theorem along (h : HasAdjoint W R) (μ : Fin 4) : HasAdjoint W fun φ => alongFrame μ (R φ) :=
  Fin.cases h.deriv h.frameDeriv μ

theorem sum_four {R : Fin 4 → PairPath → ℝ → ℍ[ℝ] → ℍ[ℝ]} (h : ∀ μ, HasAdjoint W (R μ)) :
    HasAdjoint W fun φ t x => ∑ μ, R μ φ t x := by
  simp only [Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

/-- The bracket with a smooth function. -/
private theorem bracket (h : HasAdjoint W R) {a : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (ha : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖⁻¹ • p.2 ∈ W →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => a q.1 (‖q.2‖⁻¹ • q.2)) p) :
    HasAdjoint W fun φ t x => ⁅a t x, R φ t x⁆ := by
  refine ⟨fun φ hφ => bracket_mem_testFunctions ha (h.mapsTo φ hφ), fun η hη => ?_⟩
  obtain ⟨η', h1, h2⟩ := h.exists_adjoint _ (bracket_mem_testFunctions
    (a := fun t x => -a t x) (fun p hp => (ha p hp).neg) hη)
  refine ⟨η', h1, fun φ hφ => (integral_congr_ae (.of_forall fun p => ?_)).trans (h2 φ hφ)⟩
  simp [Ring.lie_def, Quaternion.inner_def]
  ring

end HasAdjoint

/-- The derivatives along the frame of a difference. -/
theorem alongFrame_sub {f g : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hf : f ∈ testFunctions W) (hg : g ∈ testFunctions W)
    (μ : Fin 4) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    alongFrame μ (fun s y => f s y - g s y) t x = alongFrame μ f t x - alongFrame μ g t x := by
  refine Fin.cases ?_ (fun a => ?_) μ
  · exact deriv_sub ((contDiff_line hf hx).1.differentiable (by simp) t)
      ((contDiff_line hg hx).1.differentiable (by simp) t)
  · have h := ((hasDerivAt_comp_frameCurve_of_smoothOn (smoothOn_of_mem_testFunctions hf t) a hx
      0).sub (hasDerivAt_comp_frameCurve_of_smoothOn (smoothOn_of_mem_testFunctions hg t) a hx
        0)).deriv
    rwa [frameCurve_zero] at h

section Tensor

/-- The inner product of tensors of order two for the matrix `M` on each index. -/
def tensorInner (M : Matrix (Fin 4) (Fin 4) ℝ) (X Y : Fin 4 → Fin 4 → ℍ[ℝ]) : ℝ :=
  ∑ μ, ∑ μ', ∑ ν, ∑ ν', M μ μ' * M ν ν' * ⟪X μ ν, Y μ' ν'⟫

variable {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.PosDef) (X Y : Fin 4 → Fin 4 → ℍ[ℝ])
include hM

theorem tensorInner_nonneg : 0 ≤ tensorInner M X X := by
  have h := sum_inner_nonneg (hM.posSemidef.kronecker hM.posSemidef)
    fun i : Fin 4 × Fin 4 => X i.1 i.2
  simp only [Fintype.sum_prod_type, Matrix.kronecker_apply] at h
  exact h.trans_eq (Finset.sum_congr rfl fun μ _ => Finset.sum_comm)

theorem tensorInner_comm : tensorInner M X Y = tensorInner M Y X := by
  have h (μ ν) : M μ ν = M ν μ := congrFun (congrFun hM.isHermitian ν) μ
  unfold tensorInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun μ' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ν' _ => by
    rw [h μ' μ, h ν' ν, real_inner_comm]

theorem tensorInner_self_le : tensorInner M X X ≤
    tensorInner M (fun μ ν => X μ ν - Y μ ν) (fun μ ν => X μ ν - Y μ ν) +
      2 * tensorInner M X Y := by
  have h : tensorInner M (fun μ ν => X μ ν - Y μ ν) (fun μ ν => X μ ν - Y μ ν) =
      tensorInner M X X - tensorInner M X Y - tensorInner M Y X + tensorInner M Y Y := by
    simp only [tensorInner, inner_sub_left, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [tensorInner_comm hM Y X] at h
  linarith [tensorInner_nonneg hM Y]

end Tensor

namespace SobolevData

variable {S : SobolevData} {G : Gram4}

/-- The determinant of a smooth matrix is smooth. -/
private theorem contDiffAt_det {M : ℝ × ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ} {p : ℝ × ℍ[ℝ]}
    (hM : ∀ μ ν, ContDiffAt ℝ ∞ (fun q => M q μ ν) p) : ContDiffAt ℝ ∞ (fun q => (M q).det) p := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun k _ => hM _ _)

section Metric

variable (hS : S.IsRiemannian G) {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖⁻¹ • p.2 ∈ S.slice p.1)
include hS hp

theorem IsRiemannian.contDiffAt_gram (μ ν : Fin 4) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => G q.1 (‖q.2‖⁻¹ • q.2) μ ν) p :=
  (hS.2.2.1 μ ν).contDiffAt (hS.1.mem_nhds hp)

theorem IsRiemannian.contDiffAt_density :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => S.density q.1 (‖q.2‖⁻¹ • q.2)) p := by
  simp only [hS.2.2.2.1]
  exact (contDiffAt_det fun μ ν => hS.contDiffAt_gram hp μ ν).sqrt (hS.2.1 _ _ hp).2.det_pos.ne'

theorem IsRiemannian.contDiffAt_gram_inv (μ ν : Fin 4) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => (G q.1 (‖q.2‖⁻¹ • q.2))⁻¹ μ ν) p := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((contDiffAt_det fun μ ν => hS.contDiffAt_gram hp μ ν).inv
    (hS.2.1 _ _ hp).2.det_pos.ne').mul (contDiffAt_det fun k l => ?_)
  by_cases h : k = ν
  · simp only [h, Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne h]
    exact hS.contDiffAt_gram hp k l

theorem IsRiemannian.contDiffAt_koszul (μ ν ρ : Fin 4) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => koszul G μ ν ρ q.1 (‖q.2‖⁻¹ • q.2)) p := by
  have h (κ μ ν) : ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] =>
      alongFrame κ (fun s y => G s y μ ν) q.1 (‖q.2‖⁻¹ • q.2)) p :=
    contDiffAt_alongFrame hS.1 (fun t x hx => (hS.2.1 t x hx).1)
      (fun q hq => hS.contDiffAt_gram hq μ ν) κ p hp
  exact ((((h μ ν ρ).add (h ν μ ρ)).sub (h ρ μ ν)).add (ContDiffAt.sum fun σ _ =>
    ((contDiffAt_const.mul (hS.contDiffAt_gram hp σ ρ)).sub (contDiffAt_const.mul
      (hS.contDiffAt_gram hp σ μ))).add (contDiffAt_const.mul
        (hS.contDiffAt_gram hp σ ν)))).div_const 2

end Metric

/-- The covariant derivative of a 1-form, for the metric `G` and the connection `A`. -/
def gradient (G : Gram4) (A φ : PairPath) (μ ν : Fin 4) (t : ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  alongFrame μ (formComponent φ ν) t x + ⁅formComponent A μ t x, formComponent φ ν t x⁆ -
    ∑ ρ, ∑ σ, (koszul G μ ν σ t x * (G t x)⁻¹ σ ρ) • formComponent φ ρ t x

/-- The square of the norm of the covariant derivative in the weighted space. -/
def gradientEnergy (S : SobolevData) (G : Gram4) (A : PairPath) (ε : ℝ) (φ : PairPath) : ℝ≥0∞ :=
  ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin 4), ENNReal.ofReal (Real.exp (2 * ε * p.1) *
    S.density p.1 (toQuaternion p.2) * tensorInner (G p.1 (toQuaternion p.2))⁻¹
      (fun μ ν => gradient G A φ μ ν p.1 (toQuaternion p.2))
        fun μ ν => gradient G A φ μ ν p.1 (toQuaternion p.2)) ∂cylinderMeasure

/-- The covariant derivative of a 1-form is zero where the 1-form is zero nearby. -/
private theorem gradient_eq_zero {φ A : PairPath} {μ ν : Fin 4} {t : ℝ} {x : ℍ[ℝ]}
    (h1 : ∀ ν : Fin 4, ∀ᶠ p : ℝ × ℍ[ℝ] in 𝓝 (t, x), formComponent φ ν p.1 p.2 = 0) :
    gradient G A φ μ ν t x = 0 := by
  have h2 (ν : Fin 4) : formComponent φ ν t x = 0 := (h1 ν).self_of_nhds
  have h3 : alongFrame μ (formComponent φ ν) t x = 0 := by
    refine Fin.cases ?_ (fun a => ?_) μ
    · have h : (fun s => formComponent φ ν s x) =ᶠ[𝓝 t] fun _ => 0 :=
        (Continuous.prodMk_left x).continuousAt.eventually (h1 ν)
      exact h.deriv_eq.trans (deriv_const _ _)
    · have h : formComponent φ ν t =ᶠ[𝓝 x] fun _ => 0 :=
        (Continuous.prodMk_right t).continuousAt.eventually (h1 ν)
      have h4 : HasFDerivAt (formComponent φ ν t) (0 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) x :=
        (hasFDerivAt_const 0 x).congr_of_eventuallyEq h
      exact (frameDeriv_eq_of_hasFDerivAt a h4).trans (by simp)
  simp [gradient, h2, h3, Ring.lie_def]

/-- The covariant derivative of a 1-form with compact support is zero outside the slices. -/
theorem gradient_eq_zero_of_notMem {φ : PairPath} (hφ : φ ∈ S.testSections) {A : PairPath}
    {μ ν : Fin 4} {t : ℝ} {x : ℍ[ℝ]} (hx : x ∉ S.slice t) : gradient G A φ μ ν t x = 0 := by
  obtain ⟨-, -, -, K, hK, hKW, h0⟩ := hφ
  refine gradient_eq_zero fun ν => ?_
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hx (hKW _ h)] with p hp
  exact Fin.cases (h0 p.1 p.2 hp).1 (fun a => (h0 p.1 p.2 hp).2 a) ν

/-- The smooth 1-forms with compact support in the slices are test pairs. -/
private theorem mem_testPairs {φ : PairPath} (hφ : φ ∈ S.testSections) :
    φ ∈ testPairs (⋃ t, S.slice t) := by
  obtain ⟨h1, h2, h3, K, hK, hKW, h0⟩ := hφ
  have hKW' : ∀ p ∈ K, p.2 ∈ ⋃ t, S.slice t := fun p hp => Set.mem_iUnion.2 ⟨p.1, hKW p hp⟩
  exact ⟨⟨h1, fun t x => (h3 t x).1, K, hK, hKW', fun t x hx => (h0 t x hx).1⟩, fun a =>
    ⟨h2 a, fun t x => (h3 t x).2 a, K, hK, hKW', fun t x hx => (h0 t x hx).2 a⟩⟩

/-- A smooth function with compact support over the slices. -/
private def IsCut (S : SobolevData) (χ : ℝ × ℍ[ℝ] → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ ∃ L : Set (ℝ × ℍ[ℝ]), IsCompact L ∧
    (∀ p ∈ L, ‖p.2‖⁻¹ • p.2 ∈ S.slice p.1) ∧ ∀ p, p ∉ L → χ p = 0

/-- There is a cutoff function that is one near a compact set over the slices. -/
private theorem exists_isCut_of_isCompact
    (hU : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ S.slice p.1}) {K : Set (ℝ × ℍ[ℝ])}
    (hK : IsCompact K) (hKU : ∀ p ∈ K, ‖p.2‖⁻¹ • p.2 ∈ S.slice p.1) :
    ∃ χ : ℝ × ℍ[ℝ] → ℝ, IsCut S χ ∧ ∀ q ∈ K, ∀ᶠ r in 𝓝 q, χ r = 1 := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨fun _ => 0, ⟨contDiff_const, ∅, isCompact_empty, fun _ h => False.elim h,
      fun _ _ => rfl⟩, fun _ h => False.elim h⟩
  · rintro s t hst ⟨χ, h, h1⟩
    exact ⟨χ, h, fun q hq => h1 q (hst hq)⟩
  · rintro s t ⟨χ, ⟨h, L, hL, hLU, h0⟩, h1⟩ ⟨ψ, ⟨g, M, hM, hMU, g0⟩, g1⟩
    refine ⟨fun q => χ q + ψ q - χ q * ψ q, ⟨(h.add g).sub (h.mul g), L ∪ M, hL.union hM,
      fun q hq => hq.elim (hLU q) (hMU q), fun q hq => ?_⟩, fun q hq => ?_⟩
    · have h2 := h0 q fun h => hq (Or.inl h)
      have h3 := g0 q fun h => hq (Or.inr h)
      simp [h2, h3]
    · rcases hq with hq | hq
      · filter_upwards [h1 q hq] with r hr
        simp only [hr]
        ring
      · filter_upwards [g1 q hq] with r hr
        simp only [hr]
        ring
  · intro x hx
    obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (hKU x hx))
    let f : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    refine ⟨ball x (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hr)), f,
      ⟨f.contDiff, closedBall x r, isCompact_closedBall x r, fun q hq => hrU hq, fun q hq => ?_⟩,
      fun q hq => ?_⟩
    · have h : r < dist q x := not_le.1 fun h => hq (mem_closedBall.2 h)
      exact f.zero_of_le_dist h.le
    · filter_upwards [isOpen_ball.mem_nhds hq] with y hy
      exact f.one_of_mem_closedBall (ball_subset_closedBall hy)

/-- The product of a cutoff function and a function that is smooth over the slices is smooth. -/
private theorem contDiffAt_cut {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : ℝ × ℍ[ℝ] → ℝ} (hχ : IsCut S χ) {g : ℝ × ℍ[ℝ] → F}
    (hg : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖⁻¹ • p.2 ∈ S.slice p.1 → ContDiffAt ℝ ∞ g p) {p : ℝ × ℍ[ℝ]}
    (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ (fun q => χ (q.1, ‖q.2‖⁻¹ • q.2) • g q) p := by
  obtain ⟨h1, L, hL, hLU, h0⟩ := hχ
  by_cases h : (p.1, ‖p.2‖⁻¹ • p.2) ∈ L
  · have h2 : ‖‖p.2‖⁻¹ • p.2‖⁻¹ • ‖p.2‖⁻¹ • p.2 ∈ S.slice p.1 := hLU _ h
    have h3 : ‖‖p.2‖⁻¹ • p.2‖ = 1 := norm_inv_norm_smul hp
    rw [h3, inv_one, one_smul] at h2
    exact (h1.contDiffAt.comp p (contDiffAt_radial hp)).smul (hg p h2)
  · have hU : ∀ᶠ q in 𝓝 p, radial q ∈ Lᶜ :=
      (contDiffAt_radial hp).continuousAt.eventually_mem (hL.isClosed.isOpen_compl.mem_nhds h)
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq (hU.mono fun q hq => ?_)
    show χ (q.1, ‖q.2‖⁻¹ • q.2) • g q = 0
    rw [h0 (q.1, ‖q.2‖⁻¹ • q.2) hq, zero_smul]

/-- The product of a function and a 1-form. -/
private def cutForm (χ : ℝ × ℍ[ℝ] → ℝ) (φ : PairPath) : PairPath :=
  fun t => ⟨fun x => χ (t, x) • (φ t).1 x, fun a x => χ (t, x) • (φ t).2 a x⟩

private theorem formComponent_sub_cutForm {χ : ℝ × ℍ[ℝ] → ℝ} (φ : PairPath) {p : ℝ × ℍ[ℝ]}
    (h : χ p = 1) (ν : Fin 4) : formComponent (φ - cutForm χ φ) ν p.1 p.2 = 0 := by
  have h1 : formComponent (φ - cutForm χ φ) ν p.1 p.2 =
      formComponent φ ν p.1 p.2 - χ p • formComponent φ ν p.1 p.2 :=
    Fin.cases rfl (fun _ => rfl) ν
  rw [h1, h, one_smul, sub_self]

private theorem integralAgainst_cutForm (χ : ℝ × ℍ[ℝ] → ℝ) (η φ : PairPath) :
    integralAgainst η (cutForm χ φ) = integralAgainst (cutForm χ η) φ := by
  unfold integralAgainst
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp [cutForm, valueAt, real_inner_smul_left, real_inner_smul_right]

private theorem ne_zero_of_mem (hS : S.IsRiemannian G) {p : ℝ × ℍ[ℝ]}
    (hp : ‖p.2‖⁻¹ • p.2 ∈ ⋃ t, S.slice t) : p.2 ≠ 0 := by
  obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hp
  exact fun h => by simpa [h] using (hS.2.1 t _ ht).1

/-- The product of a cutoff function and a test pair has compact support in the slices. -/
private theorem cutForm_mem (hS : S.IsRiemannian G) {χ : ℝ × ℍ[ℝ] → ℝ} (hχ : IsCut S χ)
    {φ : PairPath} (hφ : φ ∈ testPairs (⋃ t, S.slice t)) : cutForm χ φ ∈ S.testSections := by
  obtain ⟨h1, L, hL, hLU, h0⟩ := hχ
  have hm (ν : Fin 4) : (fun t x => χ (t, x) • formComponent φ ν t x) ∈
      testFunctions (⋃ t, S.slice t) :=
    ((HasAdjoint.component ν).smul (c := fun t x => χ (t, x)) fun p hp =>
      h1.contDiffAt.comp p (contDiffAt_radial (ne_zero_of_mem hS hp))).mapsTo φ hφ
  have hz {f : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hf : f ∈ testFunctions (⋃ t, S.slice t)) (t : ℝ) (x : ℍ[ℝ])
      (hx : ‖x‖ ≠ 1) : f t x = 0 := by
    obtain ⟨-, -, K, -, hK, k0⟩ := hf
    refine k0 t x fun h => hx ?_
    obtain ⟨s, hs⟩ := Set.mem_iUnion.1 (hK _ h)
    exact (hS.2.1 s _ hs).1
  refine ⟨(hm 0).1, fun a => (hm a.succ).1,
    fun t x => ⟨(hm 0).2.1 t x, fun a => (hm a.succ).2.1 t x⟩, L ∩ {p | ‖p.2‖ = 1},
    hL.inter_right (isClosed_eq continuous_snd.norm continuous_const), fun p hp => ?_,
    fun t x hx => ?_⟩
  · have h2 : ‖p.2‖⁻¹ • p.2 ∈ S.slice p.1 := hLU p hp.1
    rwa [show ‖p.2‖ = 1 from hp.2, inv_one, one_smul] at h2
  · have key (ν : Fin 4) : χ (t, x) • formComponent φ ν t x = 0 := by
      by_cases h : (t, x) ∈ L
      · exact hz (hm ν) t x fun hn => hx ⟨h, hn⟩
      · rw [h0 _ h, zero_smul]
    exact ⟨key 0, fun a => key a.succ⟩

/-- There is a cutoff function that is one near the support of a 1-form. -/
private theorem exists_isCut (hS : S.IsRiemannian G) (A : PairPath) {φ : PairPath}
    (hφ : φ ∈ S.testSections) : ∃ χ : ℝ × ℍ[ℝ] → ℝ, IsCut S χ ∧ ∀ (t : ℝ) (x : ℍ[ℝ]),
      (∀ᶠ p in 𝓝 (t, x), χ p = 1) ∨ ∀ μ ν, gradient G A φ μ ν t x = 0 := by
  obtain ⟨-, -, -, K, hK, hKW, h0⟩ := hφ
  have hKU : ∀ p ∈ K, ‖p.2‖⁻¹ • p.2 ∈ S.slice p.1 := fun p hp => by
    have h := hKW p hp
    rwa [(hS.2.1 _ _ h).1, inv_one, one_smul]
  obtain ⟨χ, hχ, h1⟩ := exists_isCut_of_isCompact hS.1 hK hKU
  refine ⟨χ, hχ, fun t x => ?_⟩
  by_cases h : (t, x) ∈ K
  · exact Or.inl (h1 _ h)
  · refine Or.inr fun μ ν => gradient_eq_zero fun ν => ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h] with p hp
    exact Fin.cases (h0 p.1 p.2 hp).1 (fun a => (h0 p.1 p.2 hp).2 a) ν

/-- The covariant derivative of a difference. -/
theorem gradient_sub {φ ψ : PairPath} (hφ : φ ∈ S.testSections) (hψ : ψ ∈ S.testSections)
    (G : Gram4) (A : PairPath) (μ ν : Fin 4) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    gradient G A (φ - ψ) μ ν t x = gradient G A φ μ ν t x - gradient G A ψ μ ν t x := by
  have h (ν : Fin 4) : formComponent (φ - ψ) ν =
      fun s y => formComponent φ ν s y - formComponent ψ ν s y :=
    Fin.cases rfl (fun _ => rfl) ν
  have h1 := alongFrame_sub ((HasAdjoint.component ν).mapsTo φ (mem_testPairs hφ))
    ((HasAdjoint.component ν).mapsTo ψ (mem_testPairs hψ)) μ t hx
  simp only [gradient, h, h1, Ring.lie_def, mul_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]
  abel

/-- The covariant derivative with its indices raised by the metric, times the density of the
weighted space. -/
def dualGradient (S : SobolevData) (G : Gram4) (A : PairPath) (ε : ℝ) (φ : PairPath) (μ ν : Fin 4)
    (t : ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ μ', ∑ ν', (Real.exp (2 * ε * t) * S.density t x *
    ((G t x)⁻¹ μ μ' * (G t x)⁻¹ ν ν')) • gradient G A φ μ' ν' t x

/-- The integrand of the inner product of two covariant derivatives in the weighted space. -/
theorem sum_inner_dualGradient (A : PairPath) (ε : ℝ) (φ ψ : PairPath) (t : ℝ) (x : ℍ[ℝ]) :
    ∑ μ, ∑ ν, ⟪dualGradient S G A ε φ μ ν t x, gradient G A ψ μ ν t x⟫ =
      Real.exp (2 * ε * t) * S.density t x * tensorInner (G t x)⁻¹
        (fun μ ν => gradient G A ψ μ ν t x) fun μ ν => gradient G A φ μ ν t x := by
  simp only [dualGradient, tensorInner, sum_inner, real_inner_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun μ' _ =>
    Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ν' _ => ?_)
  rw [real_inner_comm, mul_assoc]

variable (hS : S.IsRiemannian G) {A : PairPath} (hA : IsSmoothSection S.slice A)
include hS hA

/-- The covariant derivative of 1-forms has an adjoint over every set in the slices. -/
theorem hasAdjoint_gradient (hW : ∀ t, W ⊆ S.slice t) (μ ν : Fin 4) :
    HasAdjoint W fun φ => gradient G A φ μ ν := by
  have hA' (p : ℝ × ℍ[ℝ]) (hp : ‖p.2‖⁻¹ • p.2 ∈ W) :
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => formComponent A μ q.1 (‖q.2‖⁻¹ • q.2)) p :=
    Fin.cases (hA.1.contDiffAt (hS.1.mem_nhds (hW p.1 hp)))
      (fun a => (hA.2.1 a).contDiffAt (hS.1.mem_nhds (hW p.1 hp))) μ
  exact (((HasAdjoint.component ν).along μ).add ((HasAdjoint.component ν).bracket hA')).sub
    (HasAdjoint.sum_four fun ρ => HasAdjoint.sum_four fun σ => (HasAdjoint.component ρ).smul
      (c := fun t x => koszul G μ ν σ t x * (G t x)⁻¹ σ ρ)
        fun p hp => (hS.contDiffAt_koszul (hW p.1 hp) μ ν σ).mul
          (hS.contDiffAt_gram_inv (hW p.1 hp) σ ρ))

/-- The dual of the covariant derivative has an adjoint over every set in the slices. -/
theorem hasAdjoint_dualGradient (hW : ∀ t, W ⊆ S.slice t) (ε : ℝ) (μ ν : Fin 4) :
    HasAdjoint W fun φ => dualGradient S G A ε φ μ ν := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => Real.exp (2 * ε * p.1) := by fun_prop
  exact HasAdjoint.sum_four fun μ' => HasAdjoint.sum_four fun ν' =>
    (hasAdjoint_gradient hS hA hW μ' ν').smul
      (c := fun t x => Real.exp (2 * ε * t) * S.density t x *
        ((G t x)⁻¹ μ μ' * (G t x)⁻¹ ν ν')) fun p hp =>
          (h.contDiffAt.mul (hS.contDiffAt_density (hW p.1 hp))).mul
            ((hS.contDiffAt_gram_inv (hW p.1 hp) μ μ').mul
              (hS.contDiffAt_gram_inv (hW p.1 hp) ν ν'))

/-- The product of a cutoff function and the covariant derivative has an adjoint. -/
private theorem hasAdjoint_cut_gradient {χ : ℝ × ℍ[ℝ] → ℝ} (hχ : IsCut S χ) {c : ℝ → ℍ[ℝ] → ℝ}
    (hc : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖⁻¹ • p.2 ∈ S.slice p.1 →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => c q.1 (‖q.2‖⁻¹ • q.2)) p) (μ ν : Fin 4) :
    HasAdjoint (⋃ t, S.slice t)
      fun φ t x => (χ (t, x) • c t x) • gradient G A φ μ ν t x := by
  have hA' (p : ℝ × ℍ[ℝ]) (hp : ‖p.2‖⁻¹ • p.2 ∈ S.slice p.1) :
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => formComponent A μ q.1 (‖q.2‖⁻¹ • q.2)) p :=
    Fin.cases (hA.1.contDiffAt (hS.1.mem_nhds hp))
      (fun a => (hA.2.1 a).contDiffAt (hS.1.mem_nhds hp)) μ
  have e : (fun (φ : PairPath) (t : ℝ) (x : ℍ[ℝ]) =>
      (χ (t, x) • c t x) • gradient G A φ μ ν t x) = fun φ t x =>
        (χ (t, x) • c t x) • alongFrame μ (formComponent φ ν) t x +
          ⁅χ (t, x) • c t x • formComponent A μ t x, formComponent φ ν t x⁆ -
          ∑ ρ, ∑ σ, (χ (t, x) • (c t x * (koszul G μ ν σ t x * (G t x)⁻¹ σ ρ))) •
            formComponent φ ρ t x := by
    funext φ t x
    simp only [gradient, Ring.lie_def, smul_sub, smul_add, Finset.smul_sum, smul_smul,
      smul_eq_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [e]
  exact ((((HasAdjoint.component ν).along μ).smul (c := fun t x => χ (t, x) • c t x)
    fun p hp => contDiffAt_cut hχ hc (ne_zero_of_mem hS hp)).add
      ((HasAdjoint.component ν).bracket
        (a := fun t x => χ (t, x) • c t x • formComponent A μ t x) fun p hp =>
          contDiffAt_cut hχ (fun q hq => (hc q hq).smul (hA' q hq)) (ne_zero_of_mem hS hp))).sub
    (HasAdjoint.sum_four fun ρ => HasAdjoint.sum_four fun σ => (HasAdjoint.component ρ).smul
      (c := fun t x => χ (t, x) • (c t x * (koszul G μ ν σ t x * (G t x)⁻¹ σ ρ)))
        fun p hp => contDiffAt_cut hχ (fun q hq => (hc q hq).mul
          ((hS.contDiffAt_koszul hq μ ν σ).mul (hS.contDiffAt_gram_inv hq σ ρ)))
            (ne_zero_of_mem hS hp))

/-- The covariant derivative of a smooth 1-form with compact support is a test function. -/
private theorem gradient_mem {φ : PairPath} (hφ : φ ∈ S.testSections) (μ ν : Fin 4) :
    gradient G A φ μ ν ∈ testFunctions (⋃ t, S.slice t) := by
  obtain ⟨χ, hχ, h1⟩ := exists_isCut hS A hφ
  have h := (hasAdjoint_cut_gradient hS hA hχ (c := fun _ _ => 1)
    (fun _ _ => contDiffAt_const) μ ν).mapsTo φ (mem_testPairs hφ)
  have e : gradient G A φ μ ν =
      fun t x => (χ (t, x) • (1 : ℝ)) • gradient G A φ μ ν t x := by
    funext t x
    rcases h1 t x with h2 | h2
    · have h3 : χ (t, x) = 1 := h2.self_of_nhds
      simp only [h3, one_smul]
    · simp only [h2, smul_zero]
  rw [e]
  exact h

/-- The dual of the covariant derivative of a smooth 1-form with compact support is a test
function. -/
private theorem dualGradient_mem (ε : ℝ) {φ : PairPath} (hφ : φ ∈ S.testSections) (μ ν : Fin 4) :
    dualGradient S G A ε φ μ ν ∈ testFunctions (⋃ t, S.slice t) := by
  obtain ⟨χ, hχ, h1⟩ := exists_isCut hS A hφ
  have he : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => Real.exp (2 * ε * p.1) := by fun_prop
  have h := (HasAdjoint.sum_four fun μ' => HasAdjoint.sum_four fun ν' =>
    hasAdjoint_cut_gradient hS hA hχ (c := fun t x => Real.exp (2 * ε * t) * S.density t x *
      ((G t x)⁻¹ μ μ' * (G t x)⁻¹ ν ν')) (fun p hp =>
        (he.contDiffAt.mul (hS.contDiffAt_density hp)).mul
          ((hS.contDiffAt_gram_inv hp μ μ').mul (hS.contDiffAt_gram_inv hp ν ν')))
            μ' ν').mapsTo φ (mem_testPairs hφ)
  have e : dualGradient S G A ε φ μ ν = fun t x => ∑ μ', ∑ ν',
      (χ (t, x) • (Real.exp (2 * ε * t) * S.density t x *
        ((G t x)⁻¹ μ μ' * (G t x)⁻¹ ν ν'))) • gradient G A φ μ' ν' t x := by
    funext t x
    rcases h1 t x with h2 | h2
    · have h3 : χ (t, x) = 1 := h2.self_of_nhds
      simp only [dualGradient, h3, one_smul]
    · simp only [dualGradient, h2, smul_zero]
  rw [e]
  exact h

/-- The inner product of the covariant derivatives of smooth 1-forms with compact support. -/
theorem integrable_dualGradient (ε : ℝ) {φ ψ : PairPath} (hφ : φ ∈ S.testSections)
    (hψ : ψ ∈ S.testSections) : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
      ∑ μ, ∑ ν, ⟪dualGradient S G A ε φ μ ν p.1 (toQuaternion p.2),
        gradient G A ψ μ ν p.1 (toQuaternion p.2)⟫) cylinderMeasure := by
  exact integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ =>
    integrable_inner_testFunctions (dualGradient_mem hS hA ε hφ μ ν) (gradient_mem hS hA hψ μ ν)

/-- The norm of the covariant derivative of a smooth 1-form with compact support. -/
theorem gradientEnergy_eq (ε : ℝ) {φ : PairPath} (hφ : φ ∈ S.testSections) :
    S.gradientEnergy G A ε φ = ENNReal.ofReal (∫ p : ℝ × EuclideanSpace ℝ (Fin 4),
      ∑ μ, ∑ ν, ⟪dualGradient S G A ε φ μ ν p.1 (toQuaternion p.2),
        gradient G A φ μ ν p.1 (toQuaternion p.2)⟫ ∂cylinderMeasure) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_dualGradient hS hA ε hφ hφ)]
  · exact lintegral_congr fun p => congrArg ENNReal.ofReal (sum_inner_dualGradient A ε φ φ _ _).symm
  · refine .of_forall fun p => ?_
    dsimp only [Pi.zero_apply]
    rw [sum_inner_dualGradient]
    by_cases hp : toQuaternion p.2 ∈ S.slice p.1
    · rw [hS.2.2.2.1]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
        (tensorInner_nonneg (hS.2.1 _ _ hp).2.inv _)
    · simp [tensorInner, gradient_eq_zero_of_notMem hφ hp]

/-- **The covariant derivative is closable**: when smooth 1-forms with compact support tend to zero
and their covariant derivatives converge, the derivatives tend to zero. -/
theorem tendsto_gradientEnergy {ε : ℝ} {φ : ℕ → PairPath} (hφ : ∀ n, φ n ∈ S.testSections)
    (h1 : Tendsto (fun n => S.normSq S.norm ε (toClass (φ n))) atTop (𝓝 0))
    (h2 : Tendsto (fun n : ℕ × ℕ => S.gradientEnergy G A ε (φ n.1 - φ n.2)) atTop (𝓝 0)) :
    Tendsto (fun n => S.gradientEnergy G A ε (φ n)) atTop (𝓝 0) := by
  have hN := hS.isQuadratic_norm
  have hd (n m) : φ n - φ m ∈ S.testSections := by
    have h := add_smul_mem_testSections (hφ n) (hφ m) (-1)
    rwa [neg_one_smul, ← sub_eq_add_neg] at h
  let I (φ ψ : PairPath) : ℝ := ∫ p : ℝ × EuclideanSpace ℝ (Fin 4),
    ∑ μ, ∑ ν, ⟪dualGradient S G A ε φ μ ν p.1 (toQuaternion p.2),
      gradient G A ψ μ ν p.1 (toQuaternion p.2)⟫ ∂cylinderMeasure
  have h3 (n : ℕ) : Tendsto (fun m => I (φ n) (φ m)) atTop (𝓝 0) := by
    obtain ⟨χ, hχ, hχ1⟩ := exists_isCut hS A (hφ n)
    choose η hη h using fun μ ν => (hasAdjoint_cut_gradient hS hA hχ (c := fun _ _ => 1)
      (fun _ _ => contDiffAt_const) μ ν).exists_adjoint _ (dualGradient_mem hS hA ε (hφ n) μ ν)
    have hη' (μ ν) : cutForm χ (η μ ν) ∈ S.testSections := cutForm_mem hS hχ (hη μ ν)
    have h7 (m : ℕ) (μ ν : Fin 4) : ∫ p : ℝ × EuclideanSpace ℝ (Fin 4),
        ⟪dualGradient S G A ε (φ n) μ ν p.1 (toQuaternion p.2),
          gradient G A (φ m) μ ν p.1 (toQuaternion p.2)⟫ ∂cylinderMeasure =
        integralAgainst (cutForm χ (η μ ν)) (φ m) := by
      have hc := cutForm_mem hS hχ (mem_testPairs (hφ m))
      refine ((integral_congr_ae (ae_norm_eq_one.mono fun p hp => ?_)).trans
        (h μ ν _ (mem_testPairs hc))).trans (integralAgainst_cutForm χ (η μ ν) (φ m))
      rcases hχ1 p.1 (toQuaternion p.2) with h9 | h9
      · have h10 : gradient G A (φ m - cutForm χ (φ m)) μ ν p.1 (toQuaternion p.2) = 0 :=
          gradient_eq_zero fun κ => h9.mono fun q hq => formComponent_sub_cutForm (φ m) hq κ
        rw [gradient_sub (hφ m) hc G A μ ν p.1 hp, sub_eq_zero] at h10
        have h11 : χ (p.1, toQuaternion p.2) = 1 := h9.self_of_nhds
        simp only [h10, h11, one_smul]
      · simp only [dualGradient, h9, smul_zero, Finset.sum_const_zero, inner_zero_left]
    have h4 (m) : I (φ n) (φ m) =
        ∑ μ, ∑ ν, integralAgainst (cutForm χ (η μ ν)) (ofClass (toClass (φ m))) := by
      have h5 (μ ν) := integrable_inner_testFunctions (dualGradient_mem hS hA ε (hφ n) μ ν)
        (gradient_mem hS hA (hφ m) μ ν)
      refine (integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => h5 μ ν).trans
        (Finset.sum_congr rfl fun μ _ => (integral_finsetSum _ fun ν _ => h5 μ ν).trans
          (Finset.sum_congr rfl fun ν _ => (h7 m μ ν).trans (integralAgainst_congr _
            (valueAt_ofClass_toClass (aestronglyMeasurable_of_test (hφ m)))).symm))
    have h5 (μ ν) := tendsto_integralAgainst (ε := ε) hN (hη' μ ν)
      (a := fun m => toClass (φ m)) (u := 0) (by rw [hN.normSq_zero]; exact ENNReal.zero_lt_top)
        (by simpa only [sub_zero] using h1)
    have h6 (μ ν) : integralAgainst (cutForm χ (η μ ν)) (ofClass 0) = 0 := by
      have h0 : S.normSq S.norm ε 0 < ⊤ := by rw [hN.normSq_zero]; exact ENNReal.zero_lt_top
      have h := integralAgainst_add_smul hN (hη' μ ν) h0 h0 1
      rw [one_smul ℝ (0 : SectionClass), add_zero, one_mul] at h
      exact left_eq_add.1 h
    simp only [h4]
    simpa [h6] using tendsto_finsetSum Finset.univ fun μ _ =>
      tendsto_finsetSum Finset.univ fun ν _ => h5 μ ν
  have h4 (n m) : I (φ n) (φ n) ≤ I (φ n - φ m) (φ n - φ m) + 2 * I (φ n) (φ m) := by
    have h5 {n m} := integrable_dualGradient hS hA ε (hφ n) (hφ m)
    have h6 := integrable_dualGradient hS hA ε (hd n m) (hd n m)
    rw [← integral_const_mul, ← integral_add h6 (h5.const_mul 2)]
    refine integral_mono_ae h5 (h6.add (h5.const_mul 2)) (ae_norm_eq_one.mono fun p hp => ?_)
    simp only [sum_inner_dualGradient]
    simp only [gradient_sub (hφ n) (hφ m) _ _ _ _ _ hp]
    by_cases hx : toQuaternion p.2 ∈ S.slice p.1
    · have hM := (hS.2.1 p.1 _ hx).2.inv
      have h7 := tensorInner_self_le hM
        (fun μ ν => gradient G A (φ n) μ ν p.1 (toQuaternion p.2))
          fun μ ν => gradient G A (φ m) μ ν p.1 (toQuaternion p.2)
      rw [tensorInner_comm hM (fun μ ν => gradient G A (φ m) μ ν p.1 (toQuaternion p.2))]
      rw [hS.2.2.2.1]
      refine (mul_le_mul_of_nonneg_left h7 (mul_nonneg (Real.exp_pos (2 * ε * p.1)).le
        (Real.sqrt_nonneg _))).trans_eq ?_
      ring
    · simp [tensorInner, gradient_eq_zero_of_notMem (hφ _) hx]
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨⟨a, b⟩, hab⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 h2 δ hδ)
  filter_upwards [eventually_ge_atTop a] with n hn
  have h5 : Tendsto (fun m => δ + ENNReal.ofReal (2 * I (φ n) (φ m))) atTop (𝓝 δ) := by
    simpa using tendsto_const_nhds (x := δ) |>.add (ENNReal.tendsto_ofReal ((h3 n).const_mul 2))
  refine ge_of_tendsto h5 ((eventually_ge_atTop b).mono fun m hm => ?_)
  rw [gradientEnergy_eq hS hA ε (hφ n)]
  refine (ENNReal.ofReal_le_ofReal (h4 n m)).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [← gradientEnergy_eq hS hA ε (hd n m)]
  exact add_le_add_left (hab (n, m) ⟨hn, hm⟩) _

end SobolevData

end SingularInstanton
