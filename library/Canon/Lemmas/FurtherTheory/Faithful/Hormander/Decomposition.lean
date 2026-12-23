import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Elliptic
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.GaugeAnalysis.WebElliptic.CoreRange

/-!
# The decomposition of the smooth sections of a positive line bundle

On a closed manifold the `∂̄`-Laplacian of a power of a positive line bundle is elliptic and
symmetric. So the holomorphic sections form a finite dimensional space, every smooth section
orthogonal to them is a Laplacian, and every smooth section is the sum of a holomorphic section and
a Laplacian.

## Main definitions

* `FurtherTheory.Faithful.PositiveLine.innerCore`: the inner product of the smooth sections.

## Main results

* `FurtherTheory.Faithful.PositiveLine.exists_laplacian_eq`: solutions of the equation `Δf = v`.
* `FurtherTheory.Faithful.PositiveLine.finiteDimensional_holomorphicSections`: finite dimension.
* `FurtherTheory.Faithful.PositiveLine.exists_sub_laplacian_mem`: the decomposition.
-/

open MeasureTheory Filter Matrix Manifold
open scoped Manifold ContDiff ComplexConjugate ComplexOrder InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.Faithful

variable {n m : ℕ}

/-- The pairing of `∂̄v` and `∂̄w` is Hermitian. -/
theorem conj_dbarPairing {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ} (h : (levi φ z).IsHermitian)
    (v w : (Fin m → ℂ) → ℂ) : conj (dbarPairing φ v w z) = dbarPairing φ w v z := by
  have h1 : ((levi φ z)ᵀ⁻¹)ᴴ = (levi φ z)ᵀ⁻¹ := h.transpose.inv
  set x := fun c => dBar (Pi.single c 1) v z
  set y := fun c => dBar (Pi.single c 1) w z
  have h2 : dbarPairing φ v w z = ((levi φ z)ᵀ⁻¹ *ᵥ x) ⬝ᵥ star y := rfl
  have h3 : dbarPairing φ w v z = ((levi φ z)ᵀ⁻¹ *ᵥ y) ⬝ᵥ star x := rfl
  rw [h2, h3, starRingEnd_apply, ← Matrix.dotProduct_star, Matrix.star_mulVec, h1,
    dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]

namespace PositiveLine

variable {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {L : PositiveLine n m M P} (k : ℕ)

/-- The pairing of sections is Hermitian. -/
theorem conj_inner (f g : P → ℂ) (p : M) : conj (L.inner f g p) = L.inner g f p := by
  rw [inner, inner, map_mul, Complex.conj_conj, mul_comm]

/-- The pairing of `∂̄f` and `∂̄g` is Hermitian. -/
theorem conj_dbarInner (f g : P → ℂ) (p : M) :
    conj (L.dbarInner k f g p) = L.dbarInner k g f p := by
  rw [dbarInner, dbarInner, map_mul, Complex.conj_ofReal, conj_dbarPairing
    (L.posDef_levi p _ ((L.chart p).map_source (L.mem_source p))).isHermitian]

/-- The Hermitian metric of the `k`-th power times a positive function, as a real metric. -/
def lineMetric (L : PositiveLine n m M P) {r : M → ℝ} (hr : ∀ p, 0 < r p) :
    Bundle.RiemannianMetric (L.lineCore k).Fiber where
  inner p := (r p * Real.exp (-(k * L.weight p (L.chart p p)))) •
    (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
  symm p v w := congrArg _ (real_inner_comm (F := ℂ) _ _)
  pos p v hv := mul_pos (mul_pos (hr p) (Real.exp_pos _)) (real_inner_self_pos (F := ℂ).2 hv)
  continuousAt p :=
    (continuous_const.mul (continuous_id.inner (𝕜 := ℝ) (E := ℂ) continuous_id)).continuousAt
  isVonNBounded p := by
    set c := r p * Real.exp (-(k * L.weight p (L.chart p p)))
    have hc : 0 < c := mul_pos (hr p) (Real.exp_pos _)
    refine (NormedSpace.isVonNBounded_closedBall ℝ ℂ (Real.sqrt c⁻¹)).subset
      fun (v : ℂ) (hv : c * ⟪v, v⟫_ℝ < 1) => ?_
    rw [real_inner_self_eq_norm_sq, mul_comm, ← lt_div_iff₀ hc, one_div] at hv
    exact mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le hv.le)

theorem lineMetric_apply {r : M → ℝ} (hr : ∀ p, 0 < r p) (f g : L.smoothSections k) (p : M) :
    (L.lineMetric k hr).inner p ((L.lineEquiv k f).1 p) ((L.lineEquiv k g).1 p) =
      r p * (L.inner f.1 g.1 p).re := by
  rw [L.inner_eq k f.2 g.2 (L.mem_source p), Complex.re_ofReal_mul, ← mul_assoc]
  exact congrArg _ (real_inner_comm (F := ℂ) _ _)


variable [T2Space M]

theorem lineLaplacian_lineEquiv [MeasurableSpace M] [BorelSpace M] (ν : L.Density)
    (f : L.smoothSections k) :
    lineLaplacian k ν (L.lineEquiv k f) = L.lineEquiv k (laplacian ν k f) := by
  simp [lineLaplacian]

variable [CompactSpace M] [IsManifold (𝓡 n) ∞ M]

/-- The `∂̄`-Laplacian is symmetric. -/
theorem integral_inner_laplacian_right [MeasurableSpace M] [BorelSpace M] (ν : L.Density)
    (f g : L.smoothSections k) :
    ∫ p, L.inner f.1 (laplacian ν k g).1 p ∂ν.measure =
      ∫ p, L.dbarInner k f.1 g.1 p ∂ν.measure := by
  simp only [← conj_inner (laplacian ν k g).1, ← conj_dbarInner k g.1, integral_conj,
    integral_inner_laplacian]

/-- A smooth section orthogonal to the holomorphic ones is the Laplacian of a smooth section. -/
theorem exists_laplacian_eq [MeasurableSpace M] [BorelSpace M] (ν : L.Density)
    (v : L.smoothSections k)
    (hv : ∀ g ∈ L.holomorphicSections k, ∫ p, L.inner v.1 g p ∂ν.measure = 0) :
    ∃ f, laplacian ν k f = v := by
  obtain ⟨G⟩ := FloerAnalysis.exists_riemannianMetric (M := M) (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨ν', hν'⟩ := L.exists_density_eq_volumeMeasure G
  have hr : ∀ p, 0 < densityRatio ν ν' p := fun p => Real.exp_pos _
  have : ∀ x, IsTopologicalAddGroup ((L.lineCore k).Fiber x) := fun _ =>
    inferInstanceAs (IsTopologicalAddGroup ℂ)
  have : ∀ x, ContinuousConstSMul ℝ ((L.lineCore k).Fiber x) := fun _ =>
    inferInstanceAs (ContinuousConstSMul ℝ ℂ)
  have key : ∀ f g : L.smoothSections k, ∫ p, (L.lineMetric k hr).inner p ((L.lineEquiv k f).1 p)
      ((L.lineEquiv k g).1 p) ∂Riemannian.volumeMeasure G =
        (∫ p, L.inner f.1 g.1 p ∂ν.measure).re := fun f g => by
    have hc : Continuous fun p => (densityRatio ν ν' p : ℂ) * L.inner f.1 g.1 p :=
      (Complex.continuous_ofReal.comp (contMDiff_densityRatio ν ν').continuous).mul
        (continuous_inner f.2 g.2)
    rw [integral_eq_integral_densityRatio_mul ν ν' (continuous_inner f.2 g.2)]
    refine Eq.trans ?_ (integral_re (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)))
    rw [hν']
    exact integral_congr_ae (ae_of_all _ fun p => (L.lineMetric_apply k hr f g p).trans
      (Complex.re_ofReal_mul _ _).symm)
  have hsmooth : ∀ s t : L.LineSections k, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun p =>
      (L.lineMetric k hr).inner p (s.1 p) (t.1 p) := fun s t => by
    obtain ⟨f, rfl⟩ := (L.lineEquiv k).surjective s
    obtain ⟨g, rfl⟩ := (L.lineEquiv k).surjective t
    exact ((contMDiff_densityRatio ν ν').mul (Complex.reCLM.contMDiff.comp
      (contMDiff_inner f.2 g.2))).congr (L.lineMetric_apply k hr f g)
  have hsymm : ∀ s t : L.LineSections k,
      ∫ p, (L.lineMetric k hr).inner p ((lineLaplacian k ν s).1 p) (t.1 p)
        ∂Riemannian.volumeMeasure G =
      ∫ p, (L.lineMetric k hr).inner p (s.1 p) ((lineLaplacian k ν t).1 p)
        ∂Riemannian.volumeMeasure G := fun s t => by
    obtain ⟨f, rfl⟩ := (L.lineEquiv k).surjective s
    obtain ⟨g, rfl⟩ := (L.lineEquiv k).surjective t
    rw [lineLaplacian_lineEquiv, lineLaplacian_lineEquiv, key, key, integral_inner_laplacian,
      integral_inner_laplacian_right]
  obtain ⟨s, hs⟩ := GaugeAnalysis.exists_apply_eq_of_symm G (L.lineMetric k hr) hsmooth
    one_le_two (isEllipticOperator_lineLaplacian k ν) hsymm (L.lineEquiv k v) fun u hu => by
      obtain ⟨f, rfl⟩ := (L.lineEquiv k).surjective u
      rw [lineLaplacian_lineEquiv, LinearEquiv.map_eq_zero_iff, laplacian_eq_zero_iff] at hu
      rw [key, ← Complex.conj_re, ← integral_conj]
      simp only [conj_inner, hv _ hu, Complex.zero_re]
  refine ⟨(L.lineEquiv k).symm s, (L.lineEquiv k).injective ?_⟩
  rw [← lineLaplacian_lineEquiv, LinearEquiv.apply_symm_apply, hs]

/-- The holomorphic sections of a power form a finite dimensional space. -/
theorem finiteDimensional_holomorphicSections (L : PositiveLine n m M P) :
    FiniteDimensional ℂ (L.holomorphicSections k) := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨G⟩ := FloerAnalysis.exists_riemannianMetric (M := M) (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨ν, hν⟩ := L.exists_density_eq_volumeMeasure G
  obtain ⟨T, hT, -⟩ := EllipticPatch.exists_atlas_isAdapted G one_le_two
    (isEllipticOperator_lineLaplacian k ν) (isEllipticOperator_lineLaplacian k ν)
  have : FiniteDimensional ℝ (LinearMap.ker (lineLaplacian k ν)) :=
    EllipticPatch.Atlas.IsAdapted.finiteDimensional_ker (m := 1) hT
  have hle : L.holomorphicSections k ≤ L.smoothSections k := fun _ h => h.1
  have : FiniteDimensional ℝ (L.holomorphicSections k) :=
    Module.Finite.of_injective (((L.lineEquiv k).toLinearMap ∘ₗ
      (Submodule.inclusion hle).restrictScalars ℝ).codRestrict (LinearMap.ker (lineLaplacian k ν))
        fun f => by
          refine LinearMap.mem_ker.2 ((lineLaplacian_lineEquiv k ν _).trans ?_)
          rw [LinearEquiv.map_eq_zero_iff, laplacian_eq_zero_iff]
          exact f.2)
      fun f g h => Submodule.inclusion_injective hle
        ((L.lineEquiv k).injective (congrArg Subtype.val h))
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ _

variable [MeasurableSpace M] [BorelSpace M] (ν : L.Density)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The pointwise product of two smooth sections is integrable. -/
theorem integrable_inner {f g : P → ℂ} (hf : f ∈ L.smoothSections k) (hg : g ∈ L.smoothSections k) :
    Integrable (L.inner f g) ν.measure :=
  (continuous_inner hf hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The square norm of a section. -/
theorem inner_self (f : P → ℂ) (p : M) : L.inner f f p = (‖f (L.lift p)‖ ^ 2 : ℝ) := by
  rw [inner, Complex.mul_conj', Complex.ofReal_pow]

/-- The integral of the pointwise product is an inner product on the smooth sections. -/
@[reducible]
def innerCore : InnerProductSpace.Core ℂ (L.smoothSections k) where
  inner f g := ∫ p, L.inner g.1 f.1 p ∂ν.measure
  conj_inner_symm f g := by
    rw [← integral_conj]
    simp only [conj_inner]
  re_inner_nonneg f := by
    simp only [inner_self, integral_complex_ofReal]
    exact integral_nonneg fun p => sq_nonneg _
  add_left f g h := by
    rw [← integral_add (integrable_inner k ν h.2 f.2) (integrable_inner k ν h.2 g.2)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp [inner, mul_add]
  smul_left f g c := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp [inner, mul_left_comm]
  definite f hf := by
    have h1 : Continuous fun p => ‖f.1 (L.lift p)‖ ^ 2 :=
      (Complex.continuous_re.comp (continuous_inner f.2 f.2)).congr fun p => by
        rw [Function.comp_apply, inner_self, Complex.ofReal_re]
    simp only [inner_self, integral_complex_ofReal, Complex.ofReal_eq_zero] at hf
    have h2 := (h1.ae_eq_iff_eq ν.measure continuous_const).1 ((integral_eq_zero_iff_of_nonneg
      (fun p => sq_nonneg _) (h1.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).1 hf)
    refine Subtype.ext (funext fun q => ?_)
    rw [f.2.1 _ q (L.mem_source _), coeff, sq_eq_zero_iff.1 (congrFun h2 _) |> norm_eq_zero.1,
      zero_div, zero_mul]
    rfl

/-- Every smooth section is the sum of a holomorphic one and a Laplacian. -/
theorem exists_sub_laplacian_mem (f : L.smoothSections k) :
    ∃ u, (f - laplacian ν k u).1 ∈ L.holomorphicSections k := by
  let _ : NormedAddCommGroup (L.smoothSections k) := (innerCore k ν).toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (L.smoothSections k) := .ofCore (innerCore k ν).toCore
  have := L.finiteDimensional_holomorphicSections k
  have hle : L.holomorphicSections k ≤ L.smoothSections k := fun _ h => h.1
  obtain ⟨_, ⟨h, rfl⟩, v, hv, rfl⟩ :=
    (LinearMap.range (Submodule.inclusion hle)).exists_add_mem_mem_orthogonal f
  obtain ⟨u, rfl⟩ := exists_laplacian_eq k ν v fun g hg => hv _ ⟨⟨g, hg⟩, rfl⟩
  exact ⟨u, by rw [add_sub_cancel_right]; exact h.2⟩

end PositiveLine

end FurtherTheory.Faithful
