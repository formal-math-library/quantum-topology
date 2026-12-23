/-
The energy of a twisted curve off the support of the twist.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Sheets
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.DomainWinding

/-!
# Energy off the support

Off the support of the twist the multiplicities of a twisted curve count the preimages of its moving
map.  So the energy of a sheet there is at most a constant times the largest multiplicity.

## Main results

* `BorderedFloer.Isotopy.exists_norm_fderiv_sq_le`: the derivative against the area.
* `BorderedFloer.Isotopy.exists_lintegral_outside_le`: the bound.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal ComplexConjugate
open Set Filter MeasureTheory Complex HeegaardFloer FloerAnalysis CauchyTransform

noncomputable section

namespace BorderedFloer.Isotopy

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The derivative of a curve is bounded by its area.** -/
theorem exists_norm_fderiv_sq_le {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S]
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g)
    {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : S) (v : ℂ), v ≠ 0 →
      let w : ℂ := J t a v
      0 < (conj v * w).im) {e : S → G} (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) :
    ∃ K : ℝ≥0, ∀ (f : ℂ → S) (Ω : Set ℂ), IsSurfaceCurveOn J f id Ω → ∀ z ∈ Ω,
      DifferentiableAt ℝ (e ∘ f) z ∧
        ‖fderiv ℝ (e ∘ f) z‖ₑ ^ 2 ≤ K * ENNReal.ofReal (areaJacobian g f z) := by
  obtain ⟨T, hT0, hT⟩ := CurveArea.exists_uniform_taming hJ hpos
  obtain ⟨D, hD⟩ := Strips.exists_norm_mfderiv_sq_le g he
  refine ⟨2 * D * T.toNNReal, fun f Ω hf z hz => ?_⟩
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z :=
    (hf.smooth.contMDiffAt (hf.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  refine ⟨mdifferentiableAt_iff_differentiableAt.1
    (((he _).mdifferentiableAt one_ne_zero).comp z hmd), ?_⟩
  set a₁ : ℂ := derivAt f z 1
  set a₂ : ℂ := derivAt f z I
  obtain ⟨htame0, htame⟩ := hT z.re (Ioo_subset_Icc_self (hf.strip z hz)) (f z) a₁
  rw [show (J z.re (f z) a₁ : ℂ) = a₂ from (hf.equation z hz).symm] at htame htame0
  set Lz := fderiv ℝ (e ∘ f) z
  have hde : ∀ a : ℂ, Lz a = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, G) e (f z) (derivAt f z a) := fun a => by
    have h1 := mfderiv_comp z ((he (f z)).mdifferentiableAt one_ne_zero) hmd
    rw [mfderiv_eq_fderiv] at h1
    exact congrArg (fun L : ℂ →L[ℝ] G => L a) h1
  have hn2 : ‖Lz‖ ^ 2 ≤ (2 * D * T) * areaJacobian g f z := by
    have hop : ‖Lz‖ ≤ ‖Lz 1‖ + ‖Lz I‖ := Lz.opNorm_le_bound (by positivity) fun a => by
      calc ‖Lz a‖ = ‖a.re • Lz 1 + a.im • Lz I‖ := by
            rw [← map_smul, ← map_smul, ← map_add]; congr 2; simp
        _ ≤ |a.re| * ‖Lz 1‖ + |a.im| * ‖Lz I‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            simp [norm_smul]
        _ ≤ (‖Lz 1‖ + ‖Lz I‖) * ‖a‖ := by
            nlinarith [Complex.abs_re_le_norm a, Complex.abs_im_le_norm a, norm_nonneg (Lz 1),
              norm_nonneg (Lz I)]
    have hb : ∀ a : ℂ, ‖Lz a‖ ^ 2 ≤ D * (metricAt g (f z) 1 1 * normSq (derivAt f z a)) :=
      fun a => by rw [hde, ← inner_self_eq hg]; exact hD _ _
    have hJac : areaJacobian g f z = metricAt g (f z) 1 1 * (conj a₁ * a₂).im :=
      inner_I_mul_eq hg _ _ _
    rw [hJac]
    have hm0 : (0 : ℝ) ≤ D * metricAt g (f z) 1 1 := mul_nonneg D.2 (inner_one_pos _).le
    nlinarith [hb 1, hb I, hop, norm_nonneg Lz, sq_nonneg (‖Lz 1‖ - ‖Lz I‖),
      mul_le_mul_of_nonneg_left htame hm0]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    show ((2 * D * T.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 * D * T) by
      rw [← ENNReal.ofReal_coe_nnreal]
      simp [hT0.le],
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hn2

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}

/-- **The energy off the support** of a sheet of a twisted curve. -/
theorem exists_lintegral_outside_le
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {V : Set H.Surface} {J : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {e : H.Surface → G}
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) :
    ∃ C : ℝ≥0, ∀ (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ) (n : H.Surface → ℤ) (M : ℕ),
      IsSimpleCurve H J x y ρs Pm Pp E u v → H.IsDomain Pm Pp u v n →
      (∀ a ∉ H.alphaSet ∪ H.betaSet, n a ≤ M) → ∀ (Ω : Set ℂ) (σ : ℂ → X),
      IsSurfaceCurveOn (S := H.Surface) J (H.moving Pm Pp u v ∘ σ) id Ω → (∀ z ∈ Ω, v (σ z) = z) →
      ∫⁻ z in Ω ∩ {z | H.moving Pm Pp u v (σ z) ∉ H.twist.support},
        ‖fderiv ℝ (e ∘ H.moving Pm Pp u v ∘ σ) z‖ₑ ^ 2 ≤ C * M := by
  obtain ⟨A, hA⟩ := CurveArea.exists_lintegral_areaJacobian_le (g := g) hg
  obtain ⟨K, hK⟩ := exists_norm_fderiv_sq_le hg hJ.1 (fun t ht a v hv => (hJ.2 t ht).1 a v hv) he
  refine ⟨K * A, fun x y ρs X _ _ Pm Pp E u v n M h hn hM Ω σ hσ hv => ?_⟩
  set f := H.moving Pm Pp u v ∘ σ
  obtain ⟨B, hB, hBn⟩ := Adjunction.exists_countable_ncard h hJ hn
  set Ω' := Ω ∩ {z | H.moving Pm Pp u v (σ z) ∉ H.twist.support}
  have hΩ' : IsOpen Ω' :=
    hσ.smooth.continuousOn.isOpen_inter_preimage hσ.isOpen H.twist.isClosed_support.isOpen_compl
  have harea : ∫⁻ z in Ω', ENNReal.ofReal (areaJacobian g f z) ≤ M * A := by
    refine hA f Ω' _ M hΩ'.measurableSet (fun z hz => ?_)
      ((CurveArea.isChartNull_curves H.1).union (isChartNull_of_countable hB)) fun a ha => ?_
    · exact (hσ.smooth.contMDiffAt (hσ.isOpen.mem_nhds hz.1)).mdifferentiableAt (by simp)
    · by_cases has : a ∈ H.twist.support
      · rw [show Ω' ∩ f ⁻¹' {a} = ∅ from eq_empty_of_forall_notMem fun z hz =>
          hz.1.2 (by rw [show H.moving Pm Pp u v (σ z) = a from hz.2]; exact has)]
        simp
      have hac : a ∉ H.alphaSet ∪ H.betaSet := fun h' => ha (Or.inl h')
      have hfin := h.finite_fibre hJ fun h' => h'.elim hac has
      calc (Ω' ∩ f ⁻¹' {a}).encard ≤ (u ⁻¹' {a}).encard :=
            encard_le_encard_of_injOn (f := σ) (fun z hz => (moving_eq_iff has).1 hz.2)
              fun z hz z' hz' hzz => by rw [← hv z hz.1.1, ← hv z' hz'.1.1, hzz]
        _ = (u ⁻¹' {a}).ncard := (hfin.cast_ncard_eq).symm
        _ ≤ M := by
          have : ((u ⁻¹' {a}).ncard : ℤ) ≤ M :=
            hBn a (fun h' => h'.elim (fun h'' => h''.elim hac has) fun h'' => ha (.inr h'')) ▸
              hM a hac
          exact_mod_cast this
  calc ∫⁻ z in Ω', ‖fderiv ℝ (e ∘ f) z‖ₑ ^ 2
      ≤ ∫⁻ z in Ω', K * ENNReal.ofReal (areaJacobian g f z) :=
        setLIntegral_mono' hΩ'.measurableSet fun z hz => (hK f Ω hσ z hz.1).2
    _ = K * ∫⁻ z in Ω', ENNReal.ofReal (areaJacobian g f z) :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ K * (M * A) := by gcongr
    _ = _ := by
        push_cast
        ring

end BorderedFloer.Isotopy
