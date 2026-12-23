/-
The pair increment of two paths carried by an orientation preserving map of surfaces.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.PushIndependence
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Canon.Lemmas.HeegaardFloer.Degree
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Transport of the pair increment

An injective smooth map of Riemann surfaces that preserves orientations need not be holomorphic,
but it does not change the pair increment of two paths.  Near a common point of the paths the
quotient of the differences of coordinates after and before the map stays in a disc that does not
hold zero, so the quotient of the two glued differences has a real part of one sign against a
continuous function without zeros, which a partition of unity gives on the whole rectangle.

## Main results

* `FloerAnalysis.IND.pairIncrement_map`: the increment of the carried paths.
* `FloerTheory.AbsoluteGrading.crossCount_map`, `FloerTheory.AbsoluteGrading.pairing_mapDomain`: the
  crossing counts and the pairing of carried chains, for pushes that agree through the map.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Filter Complex HeegaardFloer HeegaardFloer.ModelDisk SymmetricProductSpace Increment
open scoped Manifold ContDiff Topology ComplexConjugate

/-! ### Maps of the plane -/

/-- A real linear map of positive determinant turns the quotient with its argument only within a
disc that does not hold zero. -/
theorem exists_center_of_det_pos {L : ℂ →L[ℝ] ℂ} (hL : 0 < L.det) :
    ∃ P : ℂ, ∃ r < ‖P‖, ∀ v : ℂ, v ≠ 0 → ‖L v / v - P‖ ≤ r := by
  rw [clm_det, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hL
  refine ⟨clmHol L, ‖clmAnti L‖, lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith),
    fun v hv => ?_⟩
  rw [clm_apply, div_sub' hv, show clmHol L * v + clmAnti L * conj v - v * clmHol L =
    clmAnti L * conj v by ring, norm_div, norm_mul, Complex.norm_conj, mul_div_assoc,
    div_self (norm_ne_zero_iff.2 hv), mul_one]

/-- Near a point where a map of the plane has positive Jacobian, its quotients of differences and
its derivatives stay in a disc that does not hold zero. -/
theorem exists_center_nhds {h : ℂ → ℂ} {w : ℂ} (hh : ContDiffAt ℝ 1 h w)
    (hdet : 0 < (fderiv ℝ h w).det) : ∃ P : ℂ, ∃ r < ‖P‖,
      (∀ᶠ x : ℂ × ℂ in 𝓝 (w, w), x.1 ≠ x.2 → ‖(h x.2 - h x.1) / (x.2 - x.1) - P‖ ≤ r) ∧
        ∀ᶠ u in 𝓝 w, ∀ v : ℂ, v ≠ 0 → ‖fderiv ℝ h u v / v - P‖ ≤ r := by
  obtain ⟨P, r, hr, hP⟩ := exists_center_of_det_pos hdet
  set ε := (‖P‖ - r) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  set L := fderiv ℝ h w
  -- a value near that of `L` is near the centre
  have key : ∀ v y : ℂ, v ≠ 0 → ‖y - L v‖ ≤ ε * ‖v‖ → ‖y / v - P‖ ≤ r + ε := fun v y hv hy => by
    rw [show y / v - P = (L v / v - P) + (y - L v) / v by ring]
    refine (norm_add_le _ _).trans (add_le_add (hP v hv) ?_)
    rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 hv)]
  refine ⟨P, r + ε, by simp only [ε]; linarith, ?_, ?_⟩
  · have h1 := (hh.hasStrictFDerivAt one_ne_zero).isLittleO.def hε
    have hswap : Tendsto Prod.swap (𝓝 (w, w)) (𝓝 (w, w)) := continuous_swap.tendsto (w, w)
    filter_upwards [hswap.eventually h1] with x hx hne
    exact key _ _ (sub_ne_zero.2 hne.symm) hx
  · filter_upwards [Metric.tendsto_nhds.1 (hh.continuousAt_fderiv one_ne_zero) ε hε] with u hu v hv
    refine key _ _ hv ?_
    rw [← sub_apply]
    exact ((fderiv ℝ h u - L).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (dist_eq_norm (fderiv ℝ h u) L ▸ hu.le) (norm_nonneg v))

/-- A number nearer to `p` than zero is has positive real part against it. -/
theorem re_conj_mul_pos {p y : ℂ} (h : ‖y - p‖ < ‖p‖) : 0 < (conj p * y).re := by
  have h2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub] at h2
  rw [mul_comm]
  nlinarith [Complex.normSq_nonneg y]

/-- A function with positive real part round a rectangle has increment zero. -/
theorem rectIncrement_re_pos {F : ℝ × ℝ → ℂ} {a b c d : ℝ}
    (hF : ContinuousOn F (rectEdges a b c d)) (h0 : ∀ p ∈ rectEdges a b c d, 0 < (F p).re) :
    rectIncrement F a b c d = 0 := by
  have hor : ∀ {t : ℝ}, t = c ∨ t = d →
      increment (fun x => F (x, t)) a b = log (F (b, t)) - log (F (a, t)) := fun {t} ht => by
    have hm := mapsTo_horizontal (a := a) (b := b) (c := c) (d := d) ht
    exact increment_eq (L := fun x => log (F (x, t)))
      ((hF.comp (by fun_prop) hm).clog fun x hx => Or.inl (h0 _ (hm hx)))
      fun x hx => exp_log fun e => by simpa [e] using h0 _ (hm hx)
  have ver : ∀ {x : ℝ}, x = a ∨ x = b →
      increment (fun t => F (x, t)) c d = log (F (x, d)) - log (F (x, c)) := fun {x} hx => by
    have hm := mapsTo_vertical (a := a) (b := b) (c := c) (d := d) hx
    exact increment_eq (L := fun t => log (F (x, t)))
      ((hF.comp (by fun_prop) hm).clog fun t ht => Or.inl (h0 _ (hm ht)))
      fun t ht => exp_log fun e => by simpa [e] using h0 _ (hm ht)
  unfold rectIncrement
  rw [hor (Or.inl rfl), hor (Or.inr rfl), ver (Or.inl rfl), ver (Or.inr rfl)]
  ring

/-- Multiplications by complex numbers multiply the determinant by squares of their moduli. -/
theorem det_mul_comp_mul (c c' : ℂ) (L : ℂ →L[ℝ] ℂ) :
    ((ContinuousLinearMap.mul ℝ ℂ c).comp (L.comp (ContinuousLinearMap.mul ℝ ℂ c'))).det =
      Complex.normSq c * L.det * Complex.normSq c' := by
  have hc : ∀ e : ℂ, (ContinuousLinearMap.mul ℝ ℂ e).det = Complex.normSq e := fun e => by
    rw [det_eq_im_conj_mul]
    simp [Complex.normSq_apply]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, LinearMap.det_comp]
  change (ContinuousLinearMap.mul ℝ ℂ c).det * (L.det * (ContinuousLinearMap.mul ℝ ℂ c').det) = _
  rw [hc, hc, mul_assoc]

/-! ### Maps of surfaces in charts -/

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  {f : S → T} {p : S} {φ φ' : OpenPartialHomeomorph S ℂ} {ψ ψ' : OpenPartialHomeomorph T ℂ}

omit [RiemannSurface S] in
/-- The derivative over the reals of a change of charts is multiplication by the slope. -/
theorem hasFDerivAt_changeCoord (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hp : p ∈ φ.source) (hp' : p ∈ φ'.source) :
    HasFDerivAt (φ' ∘ φ.symm) (ContinuousLinearMap.mul ℝ ℂ (chartSlope φ φ' p p)) (φ p) := by
  have h := (differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas hφ hφ' hp hp').1.hasDerivAt
  rw [← chartSlope_self] at h
  refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [mul_comm]

omit [RiemannSurface S] [RiemannSurface T] in
/-- In charts of the two atlases the derivatives differ by the derivatives of the changes. -/
theorem fderiv_chart_change (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f p)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T) (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T)
    (hp : p ∈ φ.source) (hp' : p ∈ φ'.source) (hq : f p ∈ ψ.source) (hq' : f p ∈ ψ'.source) :
    fderiv ℝ (ψ' ∘ f ∘ φ'.symm) (φ' p) =
      (ContinuousLinearMap.mul ℝ ℂ (chartSlope ψ ψ' (f p) (f p))).comp
        ((fderiv ℝ (ψ ∘ f ∘ φ.symm) (φ p)).comp
          (ContinuousLinearMap.mul ℝ ℂ (chartSlope φ' φ p p))) := by
  have hm : DifferentiableAt ℝ (ψ ∘ f ∘ φ.symm) (φ p) := by
    obtain ⟨-, h⟩ := (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le
      (by simp) (mem_maximalAtlas_real hφ))
      (IsManifold.maximalAtlas_subset_of_le (by simp) (mem_maximalAtlas_real hψ)) hp hq).1 hf
    have h' : ContDiffAt ℝ 1 (ψ ∘ f ∘ φ.symm) (φ p) := by
      simpa [Function.comp_def, contDiffWithinAt_univ] using h
    exact h'.differentiableAt (by simp)
  have h1 : HasFDerivAt (ψ ∘ f ∘ φ.symm) (fderiv ℝ (ψ ∘ f ∘ φ.symm) (φ p)) ((φ ∘ φ'.symm) (φ' p)) := by
    simpa [φ'.left_inv hp'] using hm.hasFDerivAt
  have h2 := h1.comp (φ' p) (hasFDerivAt_changeCoord hφ' hφ hp' hp)
  have h3 : HasFDerivAt (ψ' ∘ ψ.symm) (ContinuousLinearMap.mul ℝ ℂ (chartSlope ψ ψ' (f p) (f p)))
      (((ψ ∘ f ∘ φ.symm) ∘ φ ∘ φ'.symm) (φ' p)) := by
    simpa [φ'.left_inv hp', φ.left_inv hp] using hasFDerivAt_changeCoord hψ hψ' hq hq'
  refine ((h3.comp (φ' p) h2).congr_of_eventuallyEq ?_).fderiv
  have hsym : ContinuousAt φ'.symm (φ' p) := φ'.continuousAt_symm (φ'.map_source hp')
  have hev1 : ∀ᶠ u in 𝓝 (φ' p), φ'.symm u ∈ φ.source :=
    hsym.eventually_mem (φ.open_source.mem_nhds (by rwa [φ'.left_inv hp']))
  have hev2 : ∀ᶠ u in 𝓝 (φ' p), f (φ'.symm u) ∈ ψ.source :=
    (hf.continuousAt.comp_of_eq hsym (φ'.left_inv hp')).eventually_mem
      (ψ.open_source.mem_nhds (by simpa [φ'.left_inv hp'] using hq))
  filter_upwards [hev1, hev2] with u hu hu'
  simp [φ.left_inv hu, ψ.left_inv hu']

/-- In all charts an orientation preserving map has positive Jacobian. -/
theorem det_fderiv_chart_pos (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f p)
    (hfo : IsOrientationPreservingOn f {p})
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T)
    (hp : p ∈ φ.source) (hq : f p ∈ ψ.source) :
    0 < (fderiv ℝ (ψ ∘ f ∘ φ.symm) (φ p)).det := by
  have h0 : fderiv ℝ (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ) := by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt, Function.comp_def]
  rw [fderiv_chart_change hf (IsManifold.chart_mem_maximalAtlas p) hφ
    (IsManifold.chart_mem_maximalAtlas (f p)) hψ (mem_chart_source ℂ p) hp
    (mem_chart_source ℂ (f p)) hq, det_mul_comp_mul, h0]
  exact mul_pos (mul_pos (Complex.normSq_pos.2
    (chartSlope_ne_zero (IsManifold.chart_mem_maximalAtlas (f p)) hψ (mem_chart_source ℂ _) hq
      (mem_chart_source ℂ _) hq)) (hfo p rfl))
    (Complex.normSq_pos.2 (chartSlope_ne_zero hφ (IsManifold.chart_mem_maximalAtlas p) hp
      (mem_chart_source ℂ p) hp (mem_chart_source ℂ p)))

omit [RiemannSurface S] in
/-- The transition of the resultants of two tuples of one point is the slope. -/
theorem pairSlope_single {E : Type*} (P Q : E → S)
    (φ φ' : IsManifold.maximalAtlas 𝓘(ℂ) ω S) (x : E) :
    pairSlope (fun x => single (P x)) (fun x => single (Q x)) φ φ' x =
      chartSlope φ.1 φ'.1 (P x) (Q x) := by
  simp [pairSlope, single, pairProd_mk]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The resultant of two tuples of one point is the difference of the coordinates. -/
theorem resultant_single (φ : OpenPartialHomeomorph S ℂ) (p q : S) :
    resultant φ (single p) (single q) = φ q - φ p := by
  simp [resultant, single, pairProd_mk]

omit [RiemannSurface S] in
/-- The parameters at which two points lie in one chart. -/
theorem mem_chartDomain_single {E : Type*} {P Q : E → S}
    {φ : IsManifold.maximalAtlas 𝓘(ℂ) ω S} {x : E} :
    x ∈ chartDomain (fun x => single (P x)) (fun x => single (Q x)) φ ↔
      P x ∈ φ.1.source ∧ Q x ∈ φ.1.source := by
  simp [chartDomain, mem_points_single]

/-! ### The increment -/

variable [Nonempty S] [Nonempty T] {γ δ : ℝ → S} {a b c d' : ℝ}

/-- **Orientation preserving maps keep the pair increment.** -/
theorem pairIncrement_map {O : Set S} (hO : IsOpen O)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f O) (hfo : IsOrientationPreservingOn f O)
    (hinj : InjOn f O) (hγ : Continuous γ) (hδ : Continuous δ) (hγO : ∀ x, γ x ∈ O)
    (hδO : ∀ t, δ t ∈ O) (h : EndsApart γ δ a b c d') :
    pairIncrement (f ∘ γ) (f ∘ δ) a b c d' = pairIncrement γ δ a b c d' := by
  classical
  set K : Set (ℝ × ℝ) := uIcc a b ×ˢ uIcc c d'
  have hKE : rectEdges a b c d' ⊆ K := rectEdges_subset
  have hR := rect_subset_paramSquare (a := a) (b := b) (c := c) (d := d') le_rfl
  have hγ' : Continuous (f ∘ γ) := hf.continuousOn.comp_continuous hγ hγO
  have hδ' : Continuous (f ∘ δ) := hf.continuousOn.comp_continuous hδ hδO
  have hT : EndsApart (f ∘ γ) (f ∘ δ) a b c d' := fun x hx e =>
    h x hx (hinj (hγO _) (hδO _) e)
  obtain ⟨hFc, sS, hsS, hgS, hFS⟩ := pairFunction_spec hγ hδ (cornerBound a b c d')
  obtain ⟨hFc', sT, hsT, hgT, hFT⟩ := pairFunction_spec hγ' hδ' (cornerBound a b c d')
  set F := pairFunction γ δ (cornerBound a b c d') with hFdef
  set F' := pairFunction (f ∘ γ) (f ∘ δ) (cornerBound a b c d') with hF'def
  simp only [pairSlope_single, mem_chartDomain_single, pairLoc, resultant_single,
    Function.comp_apply] at hsS hgS hFS hsT hgT hFT
  -- the factor to follow
  set χ : S → IsManifold.maximalAtlas 𝓘(ℂ) ω S :=
    fun q => ⟨chartAt ℂ q, IsManifold.chart_mem_maximalAtlas q⟩
  set χ' : T → IsManifold.maximalAtlas 𝓘(ℂ) ω T :=
    fun q => ⟨chartAt ℂ q, IsManifold.chart_mem_maximalAtlas q⟩
  set w : K → ℂ := fun z =>
    if γ z.1.1 = δ z.1.2 then sT (χ' (f (γ z.1.1))) z.1 *
      fderiv ℝ ((χ' (f (γ z.1.1))).1 ∘ f ∘ (χ (γ z.1.1)).1.symm) ((χ (γ z.1.1)).1 (γ z.1.1))
        (sS (χ (γ z.1.1)) z.1)⁻¹
    else F' z.1 / F z.1 with hw
  have hat : ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (γ x) := fun x =>
    hf.contMDiffAt (hO.mem_nhds (hγO x))
  -- its value in any charts
  have hwdiag : ∀ (z : K) (φ : IsManifold.maximalAtlas 𝓘(ℂ) ω S)
      (ψ : IsManifold.maximalAtlas 𝓘(ℂ) ω T), γ z.1.1 = δ z.1.2 → γ z.1.1 ∈ φ.1.source →
      f (γ z.1.1) ∈ ψ.1.source →
      w z = sT ψ z.1 * fderiv ℝ (ψ.1 ∘ f ∘ φ.1.symm) (φ.1 (γ z.1.1)) (sS φ z.1)⁻¹ := by
    intro z φ ψ heq hp hq
    have hzR := hR z.2
    have hpχ : γ z.1.1 ∈ (χ (γ z.1.1)).1.source := mem_chart_source ℂ _
    have hqχ : f (γ z.1.1) ∈ (χ' (f (γ z.1.1))).1.source := mem_chart_source ℂ _
    simp only [hw, if_pos heq]
    rw [hgS φ (χ (γ z.1.1)) z.1 hzR ⟨hp, heq ▸ hp⟩ ⟨hpχ, heq ▸ hpχ⟩,
      hgT (χ' (f (γ z.1.1))) ψ z.1 hzR ⟨hqχ, heq ▸ hqχ⟩ ⟨hq, heq ▸ hq⟩, ← heq,
      fderiv_chart_change (hat _) (χ (γ z.1.1)).2 φ.2 (χ' (f (γ z.1.1))).2 ψ.2 hpχ hp hqχ hq]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.mul_apply']
    have h0 : chartSlope φ.1 (χ (γ z.1.1)).1 (γ z.1.1) (γ z.1.1) ≠ 0 :=
      chartSlope_ne_zero φ.2 (χ _).2 hp hpχ hp hpχ
    rw [mul_inv_rev, mul_inv_cancel_left₀ h0, mul_assoc]
  have hwoff : ∀ z : K, γ z.1.1 ≠ δ z.1.2 → w z = F' z.1 / F z.1 := fun z hne => if_neg hne
  have hF0 : ∀ z ∈ paramSquare (cornerBound a b c d'), γ z.1 ≠ δ z.2 → F z ≠ 0 := fun z hz hne =>
    glued_pair_ne_zero (pairFunction_spec hγ hδ _).2 hz hne
  -- locally constant choices
  have hloc : ∀ z₀ : K, ∃ p : ℂ, ∀ᶠ z in 𝓝 z₀, 0 < (conj p * w z).re := by
    intro z₀
    have hcont : ∀ {X : Type _} [TopologicalSpace X] {g : ℝ × ℝ → X},
        ContinuousWithinAt g K z₀.1 → ContinuousAt (fun z : K => g z.1) z₀ :=
      fun hg => (continuousWithinAt_iff_continuousAt_domRestrict _ z₀.2).1 hg
    have hF : ContinuousAt (fun z : K => F z.1) z₀ :=
      hcont ((hFc.mono hR) z₀.1 z₀.2)
    have hF' : ContinuousAt (fun z : K => F' z.1) z₀ :=
      hcont ((hFc'.mono hR) z₀.1 z₀.2)
    by_cases heq : γ z₀.1.1 = δ z₀.1.2
    · set φ := χ (γ z₀.1.1)
      set ψ := χ' (f (γ z₀.1.1))
      have hp : γ z₀.1.1 ∈ φ.1.source := mem_chart_source ℂ _
      have hq : f (γ z₀.1.1) ∈ ψ.1.source := mem_chart_source ℂ _
      set g := ψ.1 ∘ f ∘ φ.1.symm
      have hg : ContDiffAt ℝ 1 g (φ.1 (γ z₀.1.1)) := by
        obtain ⟨-, h⟩ := (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le
          (by simp) (mem_maximalAtlas_real φ.2))
          (IsManifold.maximalAtlas_subset_of_le (by simp) (mem_maximalAtlas_real ψ.2)) hp hq).1 (hat _)
        simpa [g, Function.comp_def, contDiffWithinAt_univ] using h
      obtain ⟨P, r, hr, hsec, hder⟩ := exists_center_nhds hg
        (det_fderiv_chart_pos (hat _) (fun x hx => hx ▸ hfo _ (hγO _)) φ.2 ψ.2 hp hq)
      have hs := hsS φ z₀.1 (hR z₀.2) ⟨hp, heq ▸ hp⟩
      have ht := hsT ψ z₀.1 (hR z₀.2) ⟨hq, heq ▸ hq⟩
      set U : K → ℂ := fun z => sT ψ z.1 / sS φ z.1
      have hU : ContinuousAt U z₀ := (hcont (ht.1.mono hR)).div (hcont (hs.1.mono hR)) hs.2
      refine ⟨U z₀ * P, ?_⟩
      have hU0 : U z₀ ≠ 0 := div_ne_zero ht.2 hs.2
      have hP : 0 < ‖P‖ - r := sub_pos.2 hr
      have hsmall : ∀ᶠ z in 𝓝 z₀, ‖U z - U z₀‖ * (‖P‖ + ‖P‖) < ‖U z₀‖ * (‖P‖ - r) := by
        have hc : Tendsto (fun z => ‖U z - U z₀‖ * (‖P‖ + ‖P‖)) (𝓝 z₀) (𝓝 0) := by
          simpa using ((hU.tendsto.sub_const (U z₀)).norm.mul_const (‖P‖ + ‖P‖))
        exact hc.eventually_lt_const (mul_pos (norm_pos_iff.2 hU0) hP)
      have hcγ : ContinuousAt (fun z : K => γ z.1.1) z₀ := by fun_prop
      have hcδ : ContinuousAt (fun z : K => δ z.1.2) z₀ := by fun_prop
      have hφc : ContinuousAt (fun z : K => φ.1 (γ z.1.1)) z₀ :=
        ContinuousAt.comp (x := z₀) (g := φ.1) (f := fun z : K => γ z.1.1)
          (φ.1.continuousAt hp) hcγ
      have hφd : ContinuousAt (fun z : K => φ.1 (δ z.1.2)) z₀ :=
        ContinuousAt.comp (x := z₀) (g := φ.1) (f := fun z : K => δ z.1.2)
          (φ.1.continuousAt (heq ▸ hp)) hcδ
      have hpair : Tendsto (fun z : K => (φ.1 (γ z.1.1), φ.1 (δ z.1.2))) (𝓝 z₀)
          (𝓝 (φ.1 (γ z₀.1.1), φ.1 (γ z₀.1.1))) := by
        have := (hφc.prodMk hφd).tendsto
        rwa [← heq] at this
      have hγ₀ := hcγ.eventually_mem (φ.1.open_source.mem_nhds hp)
      have hδ₀ := hcδ.eventually_mem (φ.1.open_source.mem_nhds (show δ z₀.1.2 ∈ _ from heq ▸ hp))
      have hγ₁ := (hγ'.continuousAt.comp (x := z₀) (f := fun z : K => z.1.1)
        (by fun_prop)).eventually_mem (ψ.1.open_source.mem_nhds hq)
      have hδ₁ := (hδ'.continuousAt.comp (x := z₀) (f := fun z : K => z.1.2)
        (by fun_prop)).eventually_mem (ψ.1.open_source.mem_nhds
          (show f (δ z₀.1.2) ∈ _ from heq ▸ hq))
      filter_upwards [hγ₀, hδ₀, hγ₁, hδ₁, hpair.eventually hsec, hφc.eventually hder, hsmall]
        with z h1 h2 h3 h4 h5 h6 h7
      have hsz := (hsS φ z.1 (hR z.2) ⟨h1, h2⟩).2
      obtain ⟨X, hwX, hX⟩ : ∃ X : ℂ, w z = U z * X ∧ ‖X - P‖ ≤ r := by
        by_cases hz : γ z.1.1 = δ z.1.2
        · refine ⟨fderiv ℝ g (φ.1 (γ z.1.1)) (sS φ z.1)⁻¹ / (sS φ z.1)⁻¹, ?_,
            h6 _ (inv_ne_zero hsz)⟩
          rw [hwdiag z φ ψ hz h1 h3, div_inv_eq_mul]
          simp only [U, g]
          field_simp
        · have hne : φ.1 (γ z.1.1) ≠ φ.1 (δ z.1.2) := fun e => hz (φ.1.injOn h1 h2 e)
          refine ⟨_, ?_, h5 hne⟩
          rw [hwoff z hz, hFS φ z.1 (hR z.2) ⟨h1, h2⟩, hFT ψ z.1 (hR z.2) ⟨h3, h4⟩]
          simp only [g, U, Function.comp_apply, φ.1.left_inv h1, φ.1.left_inv h2]
          exact mul_div_mul_comm _ _ _ _
      rw [hwX]
      refine re_conj_mul_pos ?_
      rw [show U z * X - U z₀ * P = (U z - U z₀) * X + U z₀ * (X - P) by ring, norm_mul]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_mul]
      have hX' : ‖X‖ ≤ ‖P‖ + ‖P‖ := by
        have := norm_sub_norm_le X P
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hX' (norm_nonneg (U z - U z₀)),
        mul_le_mul_of_nonneg_left hX (norm_nonneg (U z₀))]
    · refine ⟨F' z₀.1 / F z₀.1, ?_⟩
      have hne : ∀ᶠ z : K in 𝓝 z₀, γ z.1.1 ≠ δ z.1.2 := by
        filter_upwards [hF.eventually_ne (hF0 _ (hR z₀.2) heq)] with z hz e
        obtain ⟨ξ, hξ, h1⟩ := IsManifold.exists_mem_maximalAtlas_subset_source (𝕜 := ℂ) (E := ℂ)
          (n := ω) (M := S) (F := {γ z.1.1}) (finite_singleton _)
        rw [hFS ⟨ξ, hξ⟩ z.1 (hR z.2) ⟨h1 rfl, e ▸ h1 rfl⟩, e, sub_self, mul_zero] at hz
        exact hz rfl
      have hq : F' z₀.1 ≠ 0 := glued_pair_ne_zero (pairFunction_spec hγ' hδ' _).2 (hR z₀.2)
        fun e => heq (hinj (hγO _) (hδO _) e)
      have h0 : 0 < (conj (F' z₀.1 / F z₀.1) * (F' z₀.1 / F z₀.1)).re :=
        re_conj_mul_pos (by rw [sub_self, norm_zero]
                            exact norm_pos_iff.2 (div_ne_zero hq (hF0 _ (hR z₀.2) heq)))
      filter_upwards [hne, ((continuous_re.continuousAt).comp (continuousAt_const.mul
        (hF'.div hF (hF0 _ (hR z₀.2) heq)))).eventually (eventually_gt_nhds h0)] with z hz h1
      rw [hwoff z hz]
      exact h1
  -- glue them
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_uIcc.prod isCompact_uIcc)
  obtain ⟨G, hG⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun z : K => {p : ℂ | 0 < (conj p * w z).re})
    (fun z p hp q hq α β hα hβ hαβ => by
      simp only [Set.mem_ofPred_eq, Complex.real_smul, map_add, map_mul, Complex.conj_ofReal,
        add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul] at hp hq ⊢
      rcases hα.eq_or_lt with rfl | hα'
      · obtain rfl : β = 1 := by linarith
        linarith
      · nlinarith [mul_pos hα' hp, mul_nonneg hβ hq.le])
    hloc
  set G' : ℝ × ℝ → ℂ := fun z => if hz : z ∈ K then G ⟨z, hz⟩ else 1
  have hG'v : ∀ z : K, G' z.1 = G z := fun z => dif_pos z.2
  have hG'c : ContinuousOn G' K := continuousOn_iff_continuous_domRestrict.2
    (G.continuous.congr fun z => (hG'v z).symm)
  have hG'0 : ∀ z ∈ K, G' z ≠ 0 := fun z hz e => by
    have := hG ⟨z, hz⟩
    simp [← hG'v, e] at this
  have hE0 : ∀ z ∈ rectEdges a b c d', F z ≠ 0 := fun z hz => hF0 z (hR (hKE hz)) (h z hz)
  have hcE : ContinuousOn F (rectEdges a b c d') := hFc.mono (hKE.trans hR)
  have hcG : ContinuousOn G' (rectEdges a b c d') := hG'c.mono hKE
  have hGF : ∀ z ∈ rectEdges a b c d', G' z * F z ≠ 0 := fun z hz =>
    mul_ne_zero (hG'0 z (hKE hz)) (hE0 z hz)
  have hpos : ∀ z ∈ rectEdges a b c d', 0 < (F' z / (G' z * F z)).re := fun z hz => by
    have h1 := hG ⟨z, hKE hz⟩
    simp only [Set.mem_ofPred_eq, hwoff ⟨z, hKE hz⟩ (h z hz)] at h1
    rw [show F' z / (G' z * F z) = conj (G ⟨z, hKE hz⟩) * (F' z / F z) *
      ((Complex.normSq (G' z))⁻¹ : ℝ) by
        rw [← hG'v ⟨z, hKE hz⟩, Complex.ofReal_inv, ← Complex.mul_conj]
        field_simp [hG'0 z (hKE hz), hE0 z hz], Complex.re_mul_ofReal]
    exact mul_pos h1 (inv_pos.2 (Complex.normSq_pos.2 (hG'0 z (hKE hz))))
  have hcq : ContinuousOn (fun z => F' z / (G' z * F z)) (rectEdges a b c d') :=
    (hFc'.mono (hKE.trans hR)).div (hcG.mul hcE) hGF
  have hcm : ContinuousOn (fun z => G' z * F z) (rectEdges a b c d') := hcG.mul hcE
  rw [← pairIncrement_eq_square hγ' hδ' hT le_rfl, ← pairIncrement_eq_square hγ hδ h le_rfl,
    ← hFdef, ← hF'def, rectIncrement_congr (G := fun z => (F' z / (G' z * F z)) * (G' z * F z))
      fun z hz => (div_mul_cancel₀ _ (hGF z hz)).symm,
    rectIncrement_mul hcq (fun z hz e => by simpa [e] using hpos z hz) hcm hGF,
    rectIncrement_re_pos hcq hpos,
    rectIncrement_mul hcG (fun z hz => hG'0 z (hKE hz)) hcE hE0,
    rectIncrement_eq_zero hG'c hG'0, zero_add, zero_add]

end IND

end FloerAnalysis

namespace FloerTheory.AbsoluteGrading

open Set FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
open scoped Manifold ContDiff

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T] {f : S → T} {O : Set S}

/-- **Carried paths have the same crossing counts.** -/
theorem crossCount_map (hO : IsOpen O) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f O)
    (hfo : IsOrientationPreservingOn f O) (hinj : InjOn f O) {g : S → S} {g' : T → T}
    {γ δ : ℝ → S} (hg : Continuous g) (hγ : Continuous γ) (hδ : Continuous δ)
    (hγO : range γ ⊆ O) (hgδ : ∀ t, g (δ t) ∈ O) (hgg : ∀ t, g' (f (δ t)) = f (g (δ t)))
    (h : EndsApart γ (g ∘ δ) 0 1 0 1) : crossCount g' (f ∘ γ) (f ∘ δ) = crossCount g γ δ := by
  rw [crossCount, crossCount, show g' ∘ f ∘ δ = f ∘ g ∘ δ from funext hgg,
    pairIncrement_map hO hf hfo hinj hγ (hg.comp hδ) (fun x => hγO (mem_range_self x)) hgδ h]

variable {Φ : ℝ → S → S} {Φ' : ℝ → T → T} {V : S → ℂ} {W : Set S} {s : ℝ} {P Q : Chain S}

/-- **Carried chains have the same pairing**, if the pushes agree through the map on their paths. -/
theorem pairing_mapDomain (hO : IsOpen O) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f O)
    (hfo : IsOrientationPreservingOn f O) (hinj : InjOn f O) (hΦ : IsPush Φ V) (hs : s ≠ 0)
    (hP : IsPushable Φ s W P) (hQ : IsPushable Φ s W Q) (hPO : ∀ γ ∈ P.support, range γ ⊆ O)
    (hpush : ∀ u, |u| = |s| → ∀ δ ∈ Q.support, ∀ t,
      Φ u (δ t) ∈ O ∧ Φ' u (f (δ t)) = f (Φ u (δ t))) :
    pairing Φ' s (Finsupp.mapDomain (f ∘ ·) P) (Finsupp.mapDomain (f ∘ ·) Q) =
      pairing Φ s P Q := by
  rw [pairing_apply Φ s P Q]
  simp only [Finsupp.mapDomain, Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply,
    pairing_single_single]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ hγ => Finset.sum_congr rfl fun δ hδ => ?_
  have e : ∀ u, |u| = |s| → crossCount (Φ' u) (f ∘ γ) (f ∘ δ) = crossCount (Φ u) γ δ :=
    fun u hu => crossCount_map hO hf hfo hinj (continuous_push hΦ u) (hP γ hγ).continuous
      (hQ δ hδ).continuous (hPO γ hγ) (fun t => (hpush u hu δ hδ t).1)
      (fun t => (hpush u hu δ hδ t).2)
      (endsApart_push hΦ (fun h => hs (abs_eq_zero.1 (by rw [← hu, h, abs_zero])))
        ((hP γ hγ).mono hu.le) ((hQ δ hδ).mono hu.le))
  rw [pairWeight, pairWeight, e s rfl, e (-s) (abs_neg s)]

end FloerTheory.AbsoluteGrading

end
