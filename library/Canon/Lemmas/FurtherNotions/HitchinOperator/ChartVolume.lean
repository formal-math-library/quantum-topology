/-
The Liouville measure of a Kähler manifold in holomorphic coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.KahlerVolume
import Canon.Lemmas.Manifold.LiouvilleExists

/-!
# The Liouville measure in a holomorphic chart

The Liouville measure of a Kähler manifold has in every holomorphic chart the determinant of the
matrix of the metric as density, up to one constant.

## Main results

* `FurtherNotions.HitchinOperator.exists_forall_lintegral_holomorphicChart`
* `FurtherNotions.HitchinOperator.exists_lintegral_holomorphicChart`
-/

open FurtherTheory.Faithful MeasureTheory Module Set
open scoped ComplexOrder ContDiff ENNReal Manifold Topology

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- The Gram determinant of the imaginary part of a sesquilinear form, in a real basis. -/
theorem sqrt_det_gram_eq {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (Fin r → ℂ)) {H : Matrix (Fin r) (Fin r) ℂ} {B : ι → ι → ℝ} {s : ℝ}
    (h : ∀ i j, B i j = s * (H.mulVec (b i) ⬝ᵥ star (b j)).im) :
    √(Matrix.det (Matrix.of B)) =
      √((-s) ^ Fintype.card ι * (LinearMap.BilinForm.toMatrix b (reProduct r)).det) * ‖H.det‖ := by
  set A : (Fin r → ℂ) →ₗ[ℝ] Fin r → ℂ :=
    (Matrix.toLin' (Complex.I • H)).restrictScalars ℝ with hA
  have hdet : LinearMap.det A = ‖H.det‖ ^ 2 := by
    rw [hA, LinearMap.det_restrictScalars, Algebra.norm_complex_eq, LinearMap.det_toLin']
    simp [Complex.normSq_eq_norm_sq]
  have h1 : Matrix.of B = (-s) • LinearMap.BilinForm.toMatrix b ((reProduct r).comp A .id) := by
    ext i j
    have h2 : reProduct r (A (b i)) (b j) = -(H.mulVec (b i) ⬝ᵥ star (b j)).im := by
      show ((Complex.I • H).mulVec (b i) ⬝ᵥ star (b j)).re = _
      rw [Matrix.smul_mulVec, smul_dotProduct]
      simp
    simp [h, h2]
  rw [h1, Matrix.det_smul, LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix, LinearMap.toMatrix_id, Matrix.det_one, mul_one,
    hdet, mul_left_comm, mul_comm (‖H.det‖ ^ 2), Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

section Chart

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  (vol : Manifold.LiouvilleMeasure I Ω) {c : OpenPartialHomeomorph M E}
  (hc : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)

/-- The density of the Liouville measure in a chart. -/
def chartDensity (Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (c : OpenPartialHomeomorph M E) (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal √(Matrix.det fun i j => Ω (c.symm y)
    (mfderiv 𝓘(ℝ, E) I c.symm y (stdOrthonormalBasis ℝ E i))
    (mfderiv 𝓘(ℝ, E) I c.symm y (stdOrthonormalBasis ℝ E j)))

include hc

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] in
/-- The change to a chart of the atlas is differentiable, and the densities in the two charts differ
by its Jacobian. -/
theorem ofReal_abs_det_mul_density {x : M} {y : E} (hy : y ∈ c.target)
    (hx : c.symm y ∈ (extChartAt I x).source) :
    DifferentiableAt ℝ (extChartAt I x ∘ c.symm) y ∧
      ENNReal.ofReal |(fderiv ℝ (extChartAt I x ∘ c.symm) y).det| *
        Manifold.liouvilleDensity Ω x (extChartAt I x (c.symm y)) = chartDensity Ω c y := by
  have hs : MDifferentiableAt 𝓘(ℝ, E) I c.symm y :=
    (hc.contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) (c.symm y) :=
    (contMDiffAt_extChartAt' (n := ∞) (by rwa [← extChartAt_source I])).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (extChartAt I x ∘ c.symm) y := (ht.comp y hs).differentiableAt
  have hi : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x (c.symm y)) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) ((extChartAt I x).map_source hx)
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have he : c.symm =ᶠ[𝓝 y] (extChartAt I x).symm ∘ (extChartAt I x ∘ c.symm) := by
    filter_upwards [hs.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x).mem_nhds hx)] with w hw
      using ((extChartAt I x).left_inv hw).symm
  have h1 : ∀ u, mfderiv 𝓘(ℝ, E) I c.symm y u =
      mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x (c.symm y))
        (fderiv ℝ (extChartAt I x ∘ c.symm) y u) := fun u =>
    congrArg (fun T : E →L[ℝ] E => T u) (he.mfderiv_eq.trans
      (hi.hasMFDerivAt.comp y hd.hasFDerivAt.hasMFDerivAt).mfderiv)
  refine ⟨hd, ?_⟩
  rw [Manifold.liouvilleDensity, chartDensity, ← ENNReal.ofReal_mul (abs_nonneg _),
    (extChartAt I x).left_inv hx]
  refine congrArg ENNReal.ofReal ?_
  let B : E →L[ℝ] E →L[ℝ] ℝ := Ω (c.symm y)
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x (c.symm y))
  have key := Manifold.sqrt_det_gram_comp (stdOrthonormalBasis ℝ E).toBasis (B.bilinearComp A A)
    (fderiv ℝ (extChartAt I x ∘ c.symm) y)
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.bilinearComp_apply] at key
  exact key.symm.trans (congrArg (fun T : Matrix _ _ ℝ => √T.det) (funext fun i => funext fun j =>
    congrArg₂ (fun u v => B u v) (h1 _).symm (h1 _).symm))

/-- The Liouville measure of a small set, in any chart. -/
theorem measure_eq_lintegral_density {x : M} {s : Set M} (hs : MeasurableSet s)
    (hsc : s ⊆ c.source) (hsx : s ⊆ (extChartAt I x).source) :
    vol.μ s = ∫⁻ y in c.target ∩ c.symm ⁻¹' s, chartDensity Ω c y := by
  have hB : MeasurableSet (c.target ∩ c.symm ⁻¹' s) := by
    have h1 := (continuousOn_iff_continuous_domRestrict.1 c.continuousOn_symm).measurable hs
    convert c.open_target.measurableSet.subtype_image h1 using 1
    ext y
    simp [and_comm]
  have himage : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' s =
      (extChartAt I x ∘ c.symm) '' (c.target ∩ c.symm ⁻¹' s) := by
    rw [← (extChartAt I x).image_eq_target_inter_inv_preimage hsx, image_comp]
    congr 1
    ext p
    exact ⟨fun hp => ⟨c p, ⟨c.map_source (hsc hp), by rwa [mem_preimage, c.left_inv (hsc hp)]⟩,
      c.left_inv (hsc hp)⟩, fun ⟨y, hy, h⟩ => h ▸ hy.2⟩
  have h1 := congrArg (fun μ : Measure E => μ ((extChartAt I x).target ∩
    (extChartAt I x).symm ⁻¹' s)) (vol.map_chart x)
  have hm := Manifold.measurableSet_target_inter_preimage (I := I) x hs
  have h2 : extChartAt I x ⁻¹' ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' s) ∩
      (extChartAt I x).source = s := by
    ext p
    refine ⟨fun hp => ?_, fun hp => ⟨⟨(extChartAt I x).map_source (hsx hp), ?_⟩, hsx hp⟩⟩
    · have h3 := hp.1.2
      rwa [mem_preimage, (extChartAt I x).left_inv hp.2] at h3
    · rwa [mem_preimage, (extChartAt I x).left_inv (hsx hp)]
  rw [Measure.map_apply_of_aemeasurable ((continuousOn_extChartAt x).aemeasurable
      (isOpen_extChartAt_source x).measurableSet) hm,
    Measure.restrict_apply' (isOpen_extChartAt_source x).measurableSet, h2,
    withDensity_apply _ hm, Measure.restrict_restrict hm, inter_right_comm, inter_self] at h1
  rw [h1, himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB
    (f' := fun y => fderiv ℝ (extChartAt I x ∘ c.symm) y)
    (fun y hy => (ofReal_abs_det_mul_density (Ω := Ω) hc hy.1
      (hsx hy.2)).1.hasFDerivAt.hasFDerivWithinAt)
    (fun y hy z hz h => c.symm.injOn hy.1 hz.1 ((extChartAt I x).injOn (hsx hy.2) (hsx hz.2) h))]
  exact setLIntegral_congr_fun hB fun y hy => (ofReal_abs_det_mul_density hc hy.1 (hsx hy.2)).2

/-- **The Liouville measure in any chart.** -/
theorem lintegral_chart [LindelofSpace M]
    (hρ : AEMeasurable (chartDensity Ω c) (volume.restrict c.target)) {f : M → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x in c.source, f x ∂vol.μ = ∫⁻ y in c.target, f (c.symm y) * chartDensity Ω c y := by
  set ν := (volume.restrict c.target).withDensity (chartDensity Ω c) with hν
  have hsymm : AEMeasurable c.symm ν :=
    (c.continuousOn_symm.aemeasurable c.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  obtain ⟨t, ht, hU⟩ := LindelofSpace.elim_nhds_subcover (fun x : M => (extChartAt I x).source)
    fun x => extChartAt_source_mem_nhds x
  have h1 : vol.μ.restrict c.source = ν.map c.symm := by
    refine (Measure.ext_iff_of_biUnion_eq_univ ht hU).2 fun x _ => Measure.ext fun s hs => ?_
    have hx := (isOpen_extChartAt_source (I := I) x).measurableSet
    have h2 : s ∩ (extChartAt I x).source ∩ c.source ⊆ c.source := inter_subset_right
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, Measure.restrict_apply (hs.inter hx),
      measure_eq_lintegral_density vol hc ((hs.inter hx).inter c.open_source.measurableSet) h2
        (inter_subset_left.trans inter_subset_right), Measure.map_apply_of_aemeasurable hsymm
          (hs.inter hx), hν, withDensity_apply', Measure.restrict_restrict'
            c.open_target.measurableSet, inter_comm]
    congr 2
    ext y
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, c.map_target h.2⟩, h.2⟩⟩
  rw [h1, lintegral_map' hf.aemeasurable hsymm]
  exact (lintegral_withDensity_eq_lintegral_mul₀' hρ (hf.comp_aemeasurable hsymm)).trans
    (lintegral_congr fun y => mul_comm _ _)

end Chart

/-- The Gram determinant of the real part of the Hermitian product is positive. -/
theorem det_toMatrix_reProduct_pos {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (Fin r → ℂ)) : 0 < (LinearMap.BilinForm.toMatrix b (reProduct r)).det := by
  have h : ∀ u v, reProduct r u v = reProduct r v u := fun u v => by
    show (u ⬝ᵥ star v).re = (v ⬝ᵥ star u).re
    rw [← Complex.conj_re (v ⬝ᵥ star u)]
    simp [dotProduct, mul_comm]
  refine (Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_).det_pos
  · ext i j
    simp [h (b i)]
  · rw [star_trivial, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    have h0 : b.equivFun.symm x ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hx
    exact (Complex.pos_iff.1 (Matrix.dotProduct_self_star_pos_iff.2 h0)).1

section Holomorphic

variable {m r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {Ω₀ : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
  {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}

/-- **The Liouville measure of a Kähler manifold in a holomorphic chart**, with one constant for all
complex structures. -/
theorem exists_forall_lintegral_holomorphicChart (hm : m = 2 * r)
    (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w) (vol : Manifold.LiouvilleMeasure (𝓡 m) Ω) :
    ∃ a : ℝ, 0 < a ∧ ∀ J : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m),
      IsKahlerForm (𝓡 m) J Ω₀ → ∀ c : OpenPartialHomeomorph M (Fin r → ℂ),
        IsHolomorphicChart (𝓡 m) (fun x => J x) c → ∀ f : M → ℝ≥0∞, Measurable f →
          ∫⁻ x in c.source, f x ∂vol.μ = ∫⁻ z in c.target, f (c.symm z) *
            ENNReal.ofReal (a * ‖(kahlerMatrix (𝓡 m) Ω₀ c.symm z).det‖) := by
  let E := EuclideanSpace ℝ (Fin m)
  let L : E ≃L[ℝ] (Fin r → ℂ) := .ofFinrankEq (by simp [E, hm, finrank_real_of_complex])
  let b := (stdOrthonormalBasis ℝ E).toBasis.map L.toLinearEquiv
  set s := √((2 : ℝ) ^ Fintype.card (Fin (finrank ℝ E)) *
    (LinearMap.BilinForm.toMatrix b (reProduct r)).det) with hs
  set κ := (Measure.map L volume).addHaarScalarFactor (volume : Measure (Fin r → ℂ))
  have hs0 : 0 < s := Real.sqrt_pos.2 (mul_pos (by positivity) (det_toMatrix_reProduct_pos b))
  have hκ0 : 0 < κ := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨κ * s, mul_pos hκ0 hs0, fun J hK c hc f hf => ?_⟩
  let c' : OpenPartialHomeomorph M E := c.transHomeomorph L.symm.toHomeomorph
  have hc' : ContMDiffOn 𝓘(ℝ, E) (𝓡 m) ∞ c'.symm c'.target :=
    hc.contMDiffOn_symm.comp L.contDiff.contMDiff.contMDiffOn fun y hy => hy
  have hmem : ∀ y ∈ c'.target, L y ∈ c.target := fun y hy => hy
  have hρ : ∀ y ∈ c'.target, chartDensity Ω c' y =
      ENNReal.ofReal (s * ‖(kahlerMatrix (𝓡 m) Ω₀ c.symm (L y)).det‖) := fun y hy => by
    let A : (Fin r → ℂ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm (L y)
    obtain ⟨B, hB, -⟩ := hK.exists_bilin (c.symm (L y))
    have h1 : ∀ u, mfderiv 𝓘(ℝ, E) (𝓡 m) c'.symm y u = A (L u) := fun u =>
      congrArg (fun T : E →L[ℝ] E => T u) ((hc.contMDiffOn_symm.contMDiffAt
        (c.open_target.mem_nhds (hmem y hy))).mdifferentiableAt (by simp) |>.hasMFDerivAt.comp y
          L.hasFDerivAt.hasMFDerivAt).mfderiv
    have h2 := im_kahlerMatrix (Ω := Ω₀) (τ := c.symm) (z := L y) (B := B.bilinearComp A A)
      (fun u v => hB _ _) fun u v => by
        have h3 := hc.rawDeriv_symm_I_smul (hmem y hy)
        exact (congrArg₂ (fun a b => B a b) (h3 u) (h3 v)).trans
          ((hB _ _).symm.trans ((hK.map_J _ _ _).trans (hB _ _)))
    have h3 := sqrt_det_gram_eq b (H := (kahlerMatrix (𝓡 m) Ω₀ c.symm (L y)).transpose) (s := -2)
      (B := fun i j => Ω (c.symm (L y)) (A (b i)) (A (b j))) fun i j => by
        rw [h2]
        refine (hΩ _ _ _).trans ?_
        rw [hB]
        show _ = -2 * -(Real.pi * B (A (b i)) (A (b j)))
        ring
    rw [Matrix.det_transpose, neg_neg] at h3
    have h4 : ∀ i, mfderiv 𝓘(ℝ, E) (𝓡 m) c'.symm y (stdOrthonormalBasis ℝ E i) = A (b i) :=
      fun i => (h1 _).trans (congrArg (A ∘ L)
        (congrFun (stdOrthonormalBasis ℝ E).coe_toBasis i).symm)
    rw [hs, ← h3, chartDensity]
    exact congrArg (fun T : Matrix _ _ ℝ => ENNReal.ofReal √T.det) (funext fun i => funext fun j =>
      congrArg₂ (fun u v => (Ω (c.symm (L y)) : E →L[ℝ] E →L[ℝ] ℝ) u v) (h4 i) (h4 j))
  have hdet : ContinuousOn (fun z => ENNReal.ofReal
      (s * ‖(kahlerMatrix (𝓡 m) Ω₀ c.symm z).det‖)) c.target := fun z hz => by
    obtain ⟨σ, hσ, -, hσ'⟩ := hK.exists_form
    exact (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul (contDiffAt_det
      fun a b => contDiffAt_kahlerMatrix hσ hσ' (hc.isHolomorphicParam hz).contMDiffAt a
        b).continuousAt.norm)).continuousWithinAt
  have h1 := lintegral_chart vol hc' (((hdet.comp L.continuous.continuousOn hmem).aemeasurable
    c'.open_target.measurableSet).congr ((ae_restrict_mem c'.open_target.measurableSet).mono
      fun y hy => (hρ y hy).symm)) hf
  refine h1.trans ((setLIntegral_congr_fun c'.open_target.measurableSet fun y hy =>
    congrArg (f (c'.symm y) * ·) (hρ y hy)).trans ?_)
  have h3 : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have h4 := (h3.lintegral_map (μ := volume.restrict c'.target) fun z => f (c.symm z) *
    ENNReal.ofReal (s * ‖(kahlerMatrix (𝓡 m) Ω₀ c.symm z).det‖)).symm
  refine h4.trans ?_
  have h5 : Measure.map L (volume.restrict c'.target) = κ • volume.restrict c.target := by
    have h6 : c'.target = L ⁻¹' c.target := rfl
    rw [h6, ← h3.restrict_map, Measure.isAddLeftInvariant_eq_smul (Measure.map L volume) volume,
      Measure.restrict_smul]
  rw [h5, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ← lintegral_const_mul' _ _
    ENNReal.coe_ne_top]
  refine lintegral_congr fun z => ?_
  rw [mul_left_comm, mul_assoc, ENNReal.ofReal_mul κ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **The Liouville measure of a Kähler manifold in a holomorphic chart.** -/
theorem exists_lintegral_holomorphicChart
    {J : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hm : m = 2 * r)
    (hK : IsKahlerForm (𝓡 m) J Ω₀) (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w)
    (vol : Manifold.LiouvilleMeasure (𝓡 m) Ω) :
    ∃ a : ℝ, 0 < a ∧ ∀ c : OpenPartialHomeomorph M (Fin r → ℂ),
      IsHolomorphicChart (𝓡 m) (fun x => J x) c → ∀ f : M → ℝ≥0∞, Measurable f →
        ∫⁻ x in c.source, f x ∂vol.μ = ∫⁻ z in c.target, f (c.symm z) *
          ENNReal.ofReal (a * ‖(kahlerMatrix (𝓡 m) Ω₀ c.symm z).det‖) := by
  obtain ⟨a, ha, h⟩ := exists_forall_lintegral_holomorphicChart (r := r) hm hΩ vol
  exact ⟨a, ha, h J hK⟩

end Holomorphic

end FurtherNotions.HitchinOperator

end
