import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Adjoint

/-!
# The `∂̄`-Laplacian of a positive line bundle

In a chart the operator `∂̄* ∂̄` is minus the divergence of the gradient of type `(1, 0)`. Its
double commutator with functions is a multiplication, by the square norm of the differential for a
real function, so that it is elliptic of order two. On a closed manifold its kernel consists of the
holomorphic sections.

## Main definitions

* `FurtherTheory.Faithful.PositiveLine.laplacian`: the operator on the smooth sections of a power.

## Main results

* `FurtherTheory.Faithful.weightedDiv_dbarGrad_commutator`: the double commutator.
* `FurtherTheory.Faithful.PositiveLine.laplacian_eq_zero_iff`: the kernel.
-/

open MeasureTheory Filter Matrix
open scoped Manifold ContDiff ComplexConjugate ComplexOrder Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {m : ℕ} {φ ψ : (Fin m → ℂ) → ℝ} {a b u v : (Fin m → ℂ) → ℂ} {W V : (Fin m → ℂ) → Fin m → ℂ}
  {z : Fin m → ℂ}

/-- The divergence of a sum. -/
theorem weightedDiv_add (hW : DifferentiableAt ℝ W z) (hV : DifferentiableAt ℝ V z) :
    weightedDiv ψ (fun y => W y + V y) z = weightedDiv ψ W z + weightedDiv ψ V z := by
  rw [weightedDiv, weightedDiv, weightedDiv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := wirtinger_add (c := -Complex.I) (e := Pi.single a 1) (differentiableAt_pi.1 hW a)
    (differentiableAt_pi.1 hV a)
  simp only [weightedHol, Pi.add_apply, dHol, h]
  ring

/-- Where two functions agree near a point, so do their gradients. -/
theorem dbarGrad_congr (h : u =ᶠ[𝓝 z] v) : dbarGrad φ u z = dbarGrad φ v z := by
  simp only [dbarGrad, dBar, wirtinger_congr h]

/-- The gradient of a product. -/
theorem dbarGrad_mul (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    dbarGrad φ (fun y => u y * v y) z = u z • dbarGrad φ v z + v z • dbarGrad φ u z := by
  rw [dbarGrad, dbarGrad, dbarGrad, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
  congr 1
  funext c
  rw [dBar, wirtinger_mul hu hv, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The gradient of a sum. -/
theorem dbarGrad_add (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    dbarGrad φ (fun y => u y + v y) z = dbarGrad φ u z + dbarGrad φ v z := by
  rw [dbarGrad, dbarGrad, dbarGrad, ← Matrix.mulVec_add]
  congr 1
  funext c
  rw [dBar, wirtinger_add hu hv, Pi.add_apply]

/-- The `∂̄`-Laplacian of a product, up to sign. -/
theorem weightedDiv_dbarGrad_mul (hφ : ContDiffAt ℝ ∞ φ z) (hl : IsUnit (levi φ z))
    (ha : ContDiffAt ℝ ∞ a z) (hu : ContDiffAt ℝ ∞ u z) :
    weightedDiv ψ (dbarGrad φ fun y => a y * u y) z =
      a z * weightedDiv ψ (dbarGrad φ u) z + dHol (dbarGrad φ u z) a z +
        u z * weightedDiv ψ (dbarGrad φ a) z + dHol (dbarGrad φ a z) u z := by
  have hda := ha.differentiableAt (by simp)
  have hdu := hu.differentiableAt (by simp)
  have hWa := (contDiffAt_dbarGrad hφ ha hl).differentiableAt (by simp)
  have hWu := (contDiffAt_dbarGrad hφ hu hl).differentiableAt (by simp)
  have h : (dbarGrad φ fun y => a y * u y) =ᶠ[𝓝 z] fun y =>
      a y • dbarGrad φ u y + u y • dbarGrad φ a y := by
    filter_upwards [(ha.of_le (m := 1) (by simp)).eventually (by simp),
      (hu.of_le (m := 1) (by simp)).eventually (by simp)] with y hay huy
    exact dbarGrad_mul (hay.differentiableAt (by simp)) (huy.differentiableAt (by simp))
  rw [weightedDiv_congr h, weightedDiv_add (W := fun y => a y • dbarGrad φ u y)
    (V := fun y => u y • dbarGrad φ a y) (hda.smul hWu) (hdu.smul hWa), weightedDiv_smul hWu hda,
    weightedDiv_smul hWa hdu]
  ring

/-- The derivative of type `(1, 0)` is additive in the vector. -/
theorem dHol_vector_add (e e' : Fin m → ℂ) (f : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) :
    dHol (e + e') f z = dHol e f z + dHol e' f z := by
  simp only [dHol, wirtinger, smul_add, map_add]
  ring

/-- The double commutator of the `∂̄`-Laplacian with two functions is a multiplication. -/
theorem weightedDiv_dbarGrad_commutator (hφ : ContDiffAt ℝ ∞ φ z) (hl : IsUnit (levi φ z))
    (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z) (hu : ContDiffAt ℝ ∞ u z) :
    weightedDiv ψ (dbarGrad φ fun y => a y * (b y * u y)) z -
        b z * weightedDiv ψ (dbarGrad φ fun y => a y * u y) z -
        a z * (weightedDiv ψ (dbarGrad φ fun y => b y * u y) z -
          b z * weightedDiv ψ (dbarGrad φ u) z) =
      (dHol (dbarGrad φ b z) a z + dHol (dbarGrad φ a z) b z) * u z := by
  have hdb := hb.differentiableAt (by simp)
  have hdu := hu.differentiableAt (by simp)
  rw [weightedDiv_dbarGrad_mul hφ hl ha (hb.mul hu), weightedDiv_dbarGrad_mul hφ hl ha hu,
    dbarGrad_mul hdb hdu, dHol_vector_add, dHol_smul, dHol_smul,
    show dHol (dbarGrad φ a z) (fun y => b y * u y) z = _ from wirtinger_mul hdb hdu]
  simp only [smul_eq_mul]
  ring

/-- For a real function the multiplication is by the square norm of its differential. -/
theorem dHol_dbarGrad_ofReal {α : (Fin m → ℂ) → ℝ} :
    dHol (dbarGrad φ (fun y => (α y : ℂ)) z) (fun y => (α y : ℂ)) z =
      dbarPairing φ (fun y => (α y : ℂ)) (fun y => (α y : ℂ)) z := by
  rw [dHol_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := wirtinger_conj Complex.I (Pi.single c 1) (fun y => (α y : ℂ)) z
  simp only [Complex.conj_ofReal, Complex.conj_I] at h
  rw [smul_eq_mul, dBar, h, Complex.conj_conj]

/-- A differentiable function without derivatives of type `(0, 1)` is holomorphic. -/
theorem differentiableAt_of_dBar_eq_zero (hu : DifferentiableAt ℝ u z)
    (h : ∀ c, dBar (Pi.single c 1) u z = 0) : DifferentiableAt ℂ u z := by
  have h1 : ∀ e, fderiv ℝ u z (Complex.I • e) = Complex.I * fderiv ℝ u z e := fun e => by
    have h2 : dBar e u z = 0 := by
      rw [dBar_eq_sum]
      exact Finset.sum_eq_zero fun c _ => by rw [h, smul_zero]
    rw [dBar, wirtinger, smul_eq_mul, smul_eq_mul, mul_eq_zero, or_iff_right (by norm_num)] at h2
    linear_combination (-Complex.I) * h2 + fderiv ℝ u z (Complex.I • e) * Complex.I_mul_I
  refine (differentiableAt_iff_restrictScalars ℝ hu).2 ⟨LinearMap.toContinuousLinearMap
    { toFun := fderiv ℝ u z
      map_add' := map_add _
      map_smul' := fun a e => ?_ }, ?_⟩
  · rw [fderiv_complex_smul, h1, RingHom.id_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im a]
    ring
  · ext e
    rfl

/-- The square norm of `∂̄v` is positive where `∂̄v` does not vanish. -/
theorem dbarPairing_self_pos (h : (levi φ z).PosDef)
    (hv : (fun c => dBar (Pi.single c 1) v z) ≠ 0) : 0 < dbarPairing φ v v z := by
  have h1 := h.transpose.inv.dotProduct_mulVec_pos hv
  rwa [dotProduct_comm] at h1

/-- The square norm of `∂̄v` is not negative. -/
theorem dbarPairing_self_nonneg (h : (levi φ z).PosDef) : 0 ≤ dbarPairing φ v v z := by
  by_cases hv : (fun c => dBar (Pi.single c 1) v z) = 0
  · have h0 : dbarGrad φ v z = 0 := by rw [dbarGrad, hv, Matrix.mulVec_zero]
    simp [dbarPairing, h0]
  · exact (dbarPairing_self_pos h hv).le

/-- The `∂̄`-Laplacian of a constant multiple, up to sign. -/
theorem weightedDiv_dbarGrad_const_mul (hφ : ContDiffAt ℝ ∞ φ z) (hl : IsUnit (levi φ z))
    (hu : ContDiffAt ℝ ∞ u z) (c : ℂ) :
    weightedDiv ψ (dbarGrad φ fun y => c * u y) z = c * weightedDiv ψ (dbarGrad φ u) z := by
  have h0 : (dbarGrad φ fun _ => c) = fun _ => 0 := funext fun y => by
    have h : (fun b => dBar (Pi.single b 1) (fun _ : Fin m → ℂ => c) y) = 0 :=
      funext fun b => dBar_eq_zero (differentiableAt_const c) _
    rw [dbarGrad, h, Matrix.mulVec_zero]
  rw [weightedDiv_dbarGrad_mul (a := fun _ => c) hφ hl contDiffAt_const hu, h0]
  simp [weightedDiv, weightedHol, wirtinger]

/-- The `∂̄`-Laplacian of a sum, up to sign. -/
theorem weightedDiv_dbarGrad_add (hφ : ContDiffAt ℝ ∞ φ z) (hl : IsUnit (levi φ z))
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    weightedDiv ψ (dbarGrad φ fun y => u y + v y) z =
      weightedDiv ψ (dbarGrad φ u) z + weightedDiv ψ (dbarGrad φ v) z := by
  have h : (dbarGrad φ fun y => u y + v y) =ᶠ[𝓝 z] fun y => dbarGrad φ u y + dbarGrad φ v y := by
    filter_upwards [(hu.of_le (m := 1) (by simp)).eventually (by simp),
      (hv.of_le (m := 1) (by simp)).eventually (by simp)] with y hy hy'
    exact dbarGrad_add (hy.differentiableAt (by simp)) (hy'.differentiableAt (by simp))
  rw [weightedDiv_congr h, weightedDiv_add
    ((contDiffAt_dbarGrad hφ hu hl).differentiableAt (by simp))
    ((contDiffAt_dbarGrad hφ hv hl).differentiableAt (by simp))]

namespace PositiveLine

variable {n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {L : PositiveLine n m M P} [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The `∂̄`-Laplacian of sections of the `k`-th power. -/
def laplacian (ν : L.Density) (k : ℕ) : L.smoothSections k →ₗ[ℂ] L.smoothSections k where
  toFun f := ⟨adjSection ν k (L.grad k f.1), (L.isField_grad k f.2).adjSection_mem ν⟩
  map_add' f g := Subtype.ext (funext fun p => by
    have hz := (L.chart (L.proj p)).map_source (L.mem_source (L.proj p))
    have hn := (L.chart (L.proj p)).open_target.mem_nhds hz
    have h := weightedDiv_dbarGrad_add
      (ψ := fun y => k * L.weight (L.proj p) y - ν.log (L.proj p) y)
      ((L.contDiffOn_weight _).contDiffAt hn) (L.posDef_levi _ _ hz).isUnit
      ((f.2.2 _).contDiffAt hn) ((g.2.2 _).contDiffAt hn)
    have e : L.coeff k (f + g : L.smoothSections k) (L.proj p) =
      fun z => L.coeff k f.1 (L.proj p) z + L.coeff k g.1 (L.proj p) z := funext fun z => by
        simp [coeff, add_div]
    show adjCoeff ν k _ _ _ * _ = adjCoeff ν k _ _ _ * _ + adjCoeff ν k _ _ _ * _
    rw [← add_mul]
    congr 1
    rw [adjCoeff, adjCoeff, adjCoeff, grad, grad, grad, e, h, neg_add])
  map_smul' c f := Subtype.ext (funext fun p => by
    have hz := (L.chart (L.proj p)).map_source (L.mem_source (L.proj p))
    have hn := (L.chart (L.proj p)).open_target.mem_nhds hz
    have h := weightedDiv_dbarGrad_const_mul
      (ψ := fun y => k * L.weight (L.proj p) y - ν.log (L.proj p) y)
      ((L.contDiffOn_weight _).contDiffAt hn) (L.posDef_levi _ _ hz).isUnit
      ((f.2.2 _).contDiffAt hn) c
    have e : L.coeff k (c • f : L.smoothSections k) (L.proj p) =
      fun z => c * L.coeff k f.1 (L.proj p) z := funext fun z => by
        simp [coeff, mul_div_assoc]
    show adjCoeff ν k _ _ _ * _ = c * (adjCoeff ν k _ _ _ * _)
    rw [← mul_assoc]
    congr 1
    rw [adjCoeff, adjCoeff, grad, grad, e, h, mul_neg])

omit [T2Space M] in
/-- A smooth measure charges every open set. -/
instance (ν : L.Density) : ν.measure.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ h0 => ?_⟩
  have hV : IsOpen ((L.chart x).source ∩ U) := (L.chart x).open_source.inter hU
  have h1 : ν.measure.restrict (L.chart x).source ((L.chart x).source ∩ U) = 0 :=
    nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans
      ((measure_mono Set.inter_subset_right).trans h0.le))
  have hlog : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (ν.log x z)))
      (volume.restrict (L.chart x).target) :=
    ((Real.continuous_exp.comp_continuousOn (ν.contDiffOn_log x).continuousOn).aemeasurable
      (L.chart x).open_target.measurableSet).ennreal_ofReal
  rw [ν.restrict_source x, Measure.map_apply_of_aemeasurable (ν.aemeasurable_symm x)
    hV.measurableSet, withDensity_apply_eq_zero' hlog,
    Measure.restrict_apply' (L.chart x).open_target.measurableSet] at h1
  have h2 : IsOpen ((L.chart x).target ∩ (L.chart x).symm ⁻¹' ((L.chart x).source ∩ U)) :=
    (L.chart x).isOpen_inter_preimage_symm hV
  have h3 : L.chart x x ∈ (L.chart x).target ∩ (L.chart x).symm ⁻¹' ((L.chart x).source ∩ U) := by
    refine ⟨(L.chart x).map_source (L.mem_source x), ?_⟩
    rw [Set.mem_preimage, (L.chart x).left_inv (L.mem_source x)]
    exact ⟨L.mem_source x, hx⟩
  refine (h2.measure_pos volume ⟨_, h3⟩).ne' (measure_mono_null ?_ h1)
  exact fun z hz => ⟨⟨by simp [Real.exp_pos], hz.2⟩, hz.1⟩

variable [CompactSpace M] [IsManifold (𝓡 n) ∞ M] (ν : L.Density) {k : ℕ}

/-- The weak form of the `∂̄`-Laplacian. -/
theorem integral_inner_laplacian (f g : L.smoothSections k) :
    ∫ p, L.inner (laplacian ν k f).1 g.1 p ∂ν.measure = ∫ p, L.dbarInner k f.1 g.1 p ∂ν.measure :=
  (L.isField_grad k f.2).integral_inner_adjSection ν g.2

/-- The kernel of the `∂̄`-Laplacian consists of the holomorphic sections. -/
theorem laplacian_eq_zero_iff (f : L.smoothSections k) :
    laplacian ν k f = 0 ↔ f.1 ∈ L.holomorphicSections k := by
  constructor
  · intro h
    have h1 := integral_inner_laplacian ν f f
    have hc : Continuous (L.dbarInner k f.1 f.1) := (L.isField_grad k f.2).continuous_fieldInner f.2
    have h2 : ∀ p, 0 ≤ (L.dbarInner k f.1 f.1 p).re := fun p => by
      rw [dbarInner, Complex.re_ofReal_mul]
      exact mul_nonneg (Real.exp_pos _).le (Complex.nonneg_iff.1 (dbarPairing_self_nonneg
        (L.posDef_levi p _ ((L.chart p).map_source (L.mem_source p))))).1
    have hint : ∀ {E : Type} [NormedAddCommGroup E] {φ : M → E}, Continuous φ →
        Integrable φ ν.measure := fun hφ =>
      hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h3 : ∀ p, (L.dbarInner k f.1 f.1 p).re = 0 := by
      have hre := Complex.continuous_re.comp hc
      have h4 : ∫ p, (L.dbarInner k f.1 f.1 p).re ∂ν.measure = 0 := by
        refine (Complex.reCLM.integral_comp_comm (hint hc)).trans ?_
        rw [← h1, h]
        simp [inner]
      exact congrFun ((hre.ae_eq_iff_eq ν.measure continuous_const).1
        ((integral_eq_zero_iff_of_nonneg h2 (hint hre)).1 h4))
    refine ⟨f.2, fun x z hz => DifferentiableAt.differentiableWithinAt ?_⟩
    have hn := (L.chart x).open_target.mem_nhds hz
    refine differentiableAt_of_dBar_eq_zero (((f.2.2 x).contDiffAt hn).differentiableAt (by simp))
      fun c => by_contra fun hc => ?_
    have h4 := dbarPairing_self_pos (L.posDef_levi x z hz) (v := L.coeff k f.1 x)
      fun h0 => hc (congrFun h0 c)
    have h5 := h3 ((L.chart x).symm z)
    rw [L.dbarInner_eq k f.2 f.2 ((L.chart x).map_target hz), (L.chart x).right_inv hz,
      Complex.re_ofReal_mul] at h5
    exact (mul_pos (Real.exp_pos _) (Complex.pos_iff.1 h4).1).ne' h5
  · intro h
    refine Subtype.ext (funext fun p => ?_)
    have hz := (L.chart (L.proj p)).map_source (L.mem_source (L.proj p))
    have h0 : L.grad k f.1 (L.proj p) =ᶠ[𝓝 (L.chart (L.proj p) (L.proj p))] fun _ => 0 := by
      filter_upwards [(L.chart (L.proj p)).open_target.mem_nhds hz] with z hz
      have h : (fun c => dBar (Pi.single c 1) (L.coeff k f.1 (L.proj p)) z) = 0 := funext fun c =>
        dBar_eq_zero ((h.2 _).differentiableAt ((L.chart (L.proj p)).open_target.mem_nhds hz)) _
      rw [grad, dbarGrad, h, Matrix.mulVec_zero]
    show adjCoeff ν k _ _ _ * _ = 0
    rw [adjCoeff, weightedDiv_congr h0]
    simp [weightedDiv, weightedHol, wirtinger]

end PositiveLine

end FurtherTheory.Faithful
