/-
The density of a twisted curve of a birth over the strip.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.BirthEdge
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.BranchEnergy
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.ChartTaming
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.CurveBranches
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.OutsideEnergy

/-!
# The density of a twisted curve

For a map `e` of the surface to a normed space there is a density on the strip that bounds the
derivative of the moving map on every sheet of a twisted curve of a birth, and whose square has
bounded integral for bounded multiplicities.  Off the box of the birth the multiplicities bound it,
in the box the energy in the chart does.

## Main definitions

* `BorderedFloer.Isotopy.IsDensity`: a density that bounds the derivatives.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.IsBirth.exists_density`: densities with bounded integral.
-/

open scoped Topology Manifold ContDiff ENNReal NNReal ComplexConjugate
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis CauchyTransform

noncomputable section

namespace BorderedFloer.Isotopy

section Chart

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
  (hφt : φ.target = univ)
include hφ hφt

/-- A chart onto the plane is over a box a function on the surface. -/
theorem exists_chart_extension [T2Space S] [SigmaCompactSpace S] (R : ℝ) :
    ∃ e : S → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e ∧ ∀ a ∈ φ.source, φ a ∈ box R → e =ᶠ[𝓝 a] φ := by
  classical
  have ht : ∀ z, z ∈ φ.target := fun z => hφt ▸ mem_univ z
  set C := φ.symm '' box (R + 1)
  have hC : IsClosed C := ((isCompact_box _).image_of_continuousOn
    (φ.continuousOn_symm.mono fun z _ => ht z)).isClosed
  have hCs : C ⊆ φ.source := by
    rintro _ ⟨z, -, rfl⟩
    exact φ.map_target (ht z)
  obtain ⟨e, he⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (F := ℂ)
    𝓘(ℝ, ℂ) (t := fun a => if a ∈ C then {φ a} else univ) (fun a => by
      split_ifs
      exacts [convex_singleton _, convex_univ]) fun a => by
      by_cases ha : a ∈ φ.source
      · refine ⟨φ.source, φ.open_source.mem_nhds ha, φ, contMDiffOn_of_mem_maximalAtlas hφ,
          fun b _ => ?_⟩
        split_ifs
        exacts [rfl, mem_univ _]
      · refine ⟨Cᶜ, hC.isOpen_compl.mem_nhds fun h => ha (hCs h), fun _ => 0, contMDiffOn_const,
          fun b hb => ?_⟩
        rw [if_neg hb]
        exact mem_univ _
  refine ⟨e, e.contMDiff, fun a ha haR => ?_⟩
  have h0 : ∀ᶠ b in 𝓝 a, b ∈ φ.source := φ.open_source.mem_nhds ha
  have h1 : ∀ᶠ b in 𝓝 a, b ∈ φ.source ∧ |(φ b).re| < R + 1 ∧ |(φ b).im| < R + 1 :=
    h0.and (((Complex.continuous_re.abs.continuousAt.comp (φ.continuousAt ha)).eventually_lt
        continuousAt_const (haR.1.trans_lt (lt_add_one R))).and
        ((Complex.continuous_im.abs.continuousAt.comp (φ.continuousAt ha)).eventually_lt
          continuousAt_const (haR.2.trans_lt (lt_add_one R))))
  filter_upwards [h1] with b hb
  have h2 := he b
  rw [if_pos ⟨φ b, ⟨hb.2.1.le, hb.2.2.le⟩, φ.left_inv hb.1⟩] at h2
  exact h2

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The derivative of a map of the surface against that in the chart. -/
theorem exists_norm_fderiv_sq_le_gradNorm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {e : S → G} (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) (m : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℂ → S) (z : ℂ), MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z →
      f z ∈ φ.source → φ (f z) ∈ box m →
        ‖fderiv ℝ (e ∘ f) z‖ ^ 2 ≤ K * gradNorm (fderiv ℝ (φ ∘ f) z) := by
  set F : ℂ → G := e ∘ φ.symm
  have hF : ContDiff ℝ 1 F := by
    refine contMDiff_iff_contDiff.1 (he.comp ?_)
    rw [← contMDiffOn_univ, ← hφt]
    exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).of_le (by simp)
  obtain ⟨b, hb⟩ := (isCompact_box m).bddAbove_image
    (hF.continuous_fderiv one_ne_zero).norm.continuousOn
  refine ⟨2 * b ^ 2, by positivity, fun f z hf hz hzm => ?_⟩
  have h1 : DifferentiableAt ℝ (φ ∘ f) z := mdifferentiableAt_iff_differentiableAt.1
    (((contMDiffAt_of_mem_maximalAtlas hφ hz).mdifferentiableAt (by simp)).comp z hf)
  have h2 : e ∘ f =ᶠ[𝓝 z] F ∘ (φ ∘ f) := by
    filter_upwards [hf.continuousAt.eventually_mem (φ.open_source.mem_nhds hz)] with w hw
    exact congrArg e (φ.left_inv hw).symm
  rw [h2.fderiv_eq, fderiv_comp z (hF.differentiable one_ne_zero _) h1]
  set L := fderiv ℝ (φ ∘ f) z
  have h3 : ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := L.opNorm_le_bound (by positivity) fun a => by
    calc ‖L a‖ = ‖a.re • L 1 + a.im • L Complex.I‖ := by
          rw [← map_smul, ← map_smul, ← map_add]; congr 2; simp
      _ ≤ |a.re| * ‖L 1‖ + |a.im| * ‖L Complex.I‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          simp
      _ ≤ (‖L 1‖ + ‖L Complex.I‖) * ‖a‖ := by
          nlinarith [Complex.abs_re_le_norm a, Complex.abs_im_le_norm a, norm_nonneg (L 1),
            norm_nonneg (L Complex.I)]
  have h4 : ‖L‖ ^ 2 ≤ 2 * gradNorm L := by
    rw [gradNorm, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg L, sq_nonneg (‖L 1‖ - ‖L Complex.I‖)]
  calc ‖(fderiv ℝ F ((φ ∘ f) z)).comp L‖ ^ 2 ≤ (b * ‖L‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) 2
        exact mul_le_mul_of_nonneg_right (hb (mem_image_of_mem _ hzm)) (norm_nonneg _)
    _ ≤ 2 * b ^ 2 * gradNorm L := by
        rw [mul_pow]
        nlinarith [sq_nonneg b]

end Chart

/-- Almost all points of the strip are inner points off finitely many heights. -/
theorem volume_sdiff_quietStrip {B : Set ℂ} (hB : B.Finite) :
    volume (planeStrip \ quietStrip B) = 0 := by
  have hre : ∀ c : ℝ, volume (Complex.re ⁻¹' {c}) = 0 := fun c => by
    have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
      (s := {c} ×ˢ (univ : Set ℝ)) ((measurableSet_singleton c).prod .univ).nullMeasurableSet
    have h1 : Complex.measurableEquivRealProd ⁻¹' ({c} ×ˢ (univ : Set ℝ)) = Complex.re ⁻¹' {c} := by
      ext z
      simp
    rw [h1] at h
    rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have him : volume (Complex.im ⁻¹' (Complex.im '' B)) = 0 := by
    have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
      (s := (univ : Set ℝ) ×ˢ (Complex.im '' B))
      (MeasurableSet.univ.prod (hB.image _).measurableSet).nullMeasurableSet
    have h1 : Complex.measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ (Complex.im '' B)) =
        Complex.im ⁻¹' (Complex.im '' B) := by
      ext z
      simp
    rw [h1] at h
    rw [h, Measure.volume_eq_prod, Measure.prod_prod, (hB.image _).measure_zero, mul_zero]
  refine measure_mono_null ?_ (measure_union_null (measure_union_null (hre 0) (hre 1)) him)
  rintro z ⟨⟨h0, h1⟩, hz⟩
  by_contra h
  simp only [mem_union, mem_preimage, mem_singleton_iff, not_or] at h
  exact hz ⟨⟨h0.lt_of_ne' h.1.1, h1.lt_of_ne h.1.2⟩, h.2⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X]

variable (H) in
/-- A density of a pair `(u, v)` for a map `e` of the surface: off the finite set `B` it bounds the
derivative of `e` along the moving map on all sheets over the strip. -/
structure IsDensity (e : H.Surface → G) (Pm Pp : Set X) (u : X → H.Surface) (v : X → ℂ)
    (B : Set ℂ) (ρ : ℂ → ℝ≥0∞) : Prop where
  /-- The exceptional set is finite. -/
  finite : B.Finite
  /-- The density is measurable. -/
  measurable : Measurable ρ
  /-- It bounds the derivatives on the sheets. -/
  exists_sheets : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B →
    ∃ r > 0, ∃ τ : Fin H.genus → ℂ → X,
      (∀ j, ∀ z ∈ Metric.ball w r, τ j z ∈ (𝓡∂ 2).interior X ∧ v (τ j z) = z ∧
        DifferentiableAt ℝ (fun a => e (H.moving Pm Pp u v (τ j a))) z ∧
        ‖fderiv ℝ (fun a => e (H.moving Pm Pp u v (τ j a))) z‖ₑ ≤ ρ z) ∧
      ∀ z ∈ Metric.ball w r, ∀ q ∉ Pm ∪ Pp, v q = z → ∃ j, q = τ j z

/-- **The density.** For a birth, an admissible path of structures, a map of the surface to a normed
space and a bound on the multiplicities there is a constant such that every twisted curve has a
density on the strip whose square has integral at most the constant. -/
theorem TwistedDiagram.IsBirth.exists_density [CompleteSpace G] (hH : H.IsBirth)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {V : Set H.Surface} {J : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {e : H.Surface → G}
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) (M : ℕ) :
    ∃ C : ℝ≥0, ∀ (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ) (n : H.Surface → ℤ),
      IsSimpleCurve H J x y ρs Pm Pp E u v → H.IsDomain Pm Pp u v n →
      (∀ a ∉ H.alphaSet ∪ H.betaSet, n a ≤ M) →
      ∃ (B : Set ℂ) (ρ : ℂ → ℝ≥0∞), IsDensity H e Pm Pp u v B ρ ∧
        ∫⁻ z in {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}, ρ z ^ 2 ≤ C := by
  obtain ⟨H₀, D, rfl⟩ := hH
  set φ := D.chart
  have hφt : ∀ z, z ∈ φ.target := fun z => D.target_eq ▸ mem_univ z
  obtain ⟨θ, R, hmR, hθc, hθ1, hθm, hθR, henergy⟩ := exists_branch_energy D.chart_mem D.target_eq
    (m := D.size + 1) (p := D.profile) (g := edgeLevel) D.contDiff_profile.continuous
    (fun x hx => D.profile_eq_zero (by linarith)) (fun x => (D.abs_profile_le x).trans (by simp))
    contDiff_edgeLevel (fun t => abs_le.2 ⟨by linarith [(edgeLevel_mem t).1], (edgeLevel_mem t).2⟩)
    hasCompactSupport_deriv_edgeLevel
  obtain ⟨c, hc, htame⟩ := exists_chart_taming hJ.1 (fun t ht a v hv => (hJ.2 t ht).1 a v hv)
    D.chart_mem D.planeDet_pos (isCompact_box R) fun z _ => hφt z
  obtain ⟨ē, hē, hēφ⟩ := exists_chart_extension D.chart_mem D.target_eq R
  obtain ⟨C₁, hC₁⟩ := exists_lintegral_outside_le (H := D.twisted) hg hJ (hē.of_le (by simp))
  obtain ⟨C₂, hC₂⟩ := exists_lintegral_outside_le (H := D.twisted) hg hJ he
  obtain ⟨K, hK, hKe⟩ := exists_norm_fderiv_sq_le_gradNorm D.chart_mem D.target_eq he (D.size + 1)
  obtain ⟨C₃, hC₃⟩ := henergy D.twisted.genus c (D.twisted.genus * (2 * (C₁ * M))) hc
    (by positivity)
  refine ⟨D.twisted.genus * (C₂ * M + K.toNNReal * C₃.toNNReal),
    fun x y ρs X _ _ Pm Pp E u v n h hn hM => ?_⟩
  have := h.source.1
  have := h.source.2
  set U := D.twisted.moving Pm Pp u v
  obtain ⟨B, hB, hBi, S, T, hS, hbr, hSc, hTc, hT⟩ := h.toIsCurveData.exists_branches hJ
    (φ := φ) D.puncture_notMem
  set S₀ : Set ℂ := {z | z.re ∈ Ioo (0 : ℝ) 1}
  have hS₀ : IsOpen S₀ := isOpen_Ioo.preimage Complex.continuous_re
  -- the values on the edges
  have hbd : ∀ z ∈ planeStrip \ B, z.re ∉ Ioo (0 : ℝ) 1 → ∀ j, U (S z j z) ∈ φ.source →
      U (S z j z) = D.twist z (u (S z j z)) ∧
        ((z.re = 1 ∧ u (S z j z) ∈ H₀.alphaSet) ∨ (z.re = 0 ∧ u (S z j z) ∈ H₀.betaSet)) := by
    intro z hz hzi j hs
    obtain ⟨C, -, hzC, hSC⟩ := hS z hz
    have hP := hSC.notMem j z hzC
    have hv := hSC.section_eq j z hzC
    have hU : U (S z j z) = D.twist z (u (S z j z)) := by
      show D.twisted.moving Pm Pp u v _ = _
      rw [TwistedDiagram.moving_of_notMem hP, hv]
    refine ⟨hU, ?_⟩
    have hE : S z j z ∉ E := fun hE => D.puncture_notMem (by
      rw [hU, (h.eq_puncture_iff _).2 hE, D.twist.toFun_of_notMem _ _ fun hp =>
        disjoint_left.1 D.twist.disjoint_support hp H₀.endChart_spec.1] at hs
      exact hs)
    have := h.boundary (S z j z) ⟨h.toIsCurveData.mem_boundary (by rwa [hv]), fun h' =>
      h'.elim hP hE⟩
    rwa [hv] at this
  have hedge : ∀ z : ℂ, (z.re = 0 ∨ z.re = 1) → z ∈ planeStrip \ B ∧ z.re ∉ Ioo (0 : ℝ) 1 := by
    intro z hz
    have h1 : z.re ∉ Ioo (0 : ℝ) 1 := fun h' => by rcases hz with h0 | h0 <;> simp [h0] at h'
    exact ⟨⟨by rcases hz with h0 | h0 <;> simp [planeStrip, h0], fun h' => h1 (hBi z h')⟩, h1⟩
  have hright : ∀ z : ℂ, z.re = 1 → ∀ j, U (S z j z) ∈ φ.source → (φ (U (S z j z))).im = 1 := by
    intro z hz j hs
    obtain ⟨hzB, hzi⟩ := hedge z (.inr hz)
    obtain ⟨hU, h1 | h1⟩ := hbd z hzB hzi j hs
    · rw [hU, D.twist.toFun_right z (by rw [hz]; norm_num)] at hs ⊢
      exact (D.mem_alphaSet_iff _ hs).1 h1.2
    · rw [h1.1] at hz
      exact absurd hz zero_ne_one
  have hleft : ∀ z : ℂ, z.re = 0 → ∀ j, U (S z j z) ∈ φ.source →
      (φ (U (S z j z))).im = edgeLevel z.im * D.profile (φ (U (S z j z))).re := by
    intro z hz j hs
    obtain ⟨hzB, hzi⟩ := hedge z (.inl hz)
    obtain ⟨hU, h1 | h1⟩ := hbd z hzB hzi j hs
    · rw [h1.1] at hz
      exact absurd hz one_ne_zero
    · have h2 : z = z.im * Complex.I := Complex.ext (by simp [hz]) (by simp)
      have h3 := D.im_twist z.im h1.2
      rw [← h2, ← hU] at h3
      exact h3 hs
  -- the parts over which a sheet leaves the support
  have hQo : IsOpen (quietStrip B) := hS₀.inter
    ((hB.image _).isClosed.isOpen_compl.preimage Complex.continuous_im)
  have hae : planeStrip =ᵐ[volume] quietStrip B := ae_eq_set.2 ⟨volume_sdiff_quietStrip hB,
    measure_mono_null (t := ∅) (fun z hz => hz.2 (Ioo_subset_Icc_self hz.1.1)) measure_empty⟩
  set Ω : Fin D.twisted.genus → Set ℂ := fun j =>
    quietStrip B ∩ {z | U (T j z) ∉ D.twisted.twist.support}
  have hΩ : ∀ j, MeasurableSet (Ω j) := fun j =>
    ((hTc j).smooth.continuousOn.isOpen_inter_preimage hQo
      D.twisted.twist.isClosed_support.isOpen_compl).measurableSet
  have hmd : ∀ j, ∀ z ∈ quietStrip B, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ T j) z :=
    fun j z hz => ((hTc j).smooth.contMDiffAt (hQo.mem_nhds hz)).mdifferentiableAt (by simp)
  -- the energy in the collar
  have hcollar : ∫⁻ z in planeStrip, ENNReal.ofReal
      (branchSum φ (fun q => θ q.2.1 * gradNorm q.2.2) (fun z j => U ∘ S z j) z) ≤
        ENNReal.ofReal (D.twisted.genus * (2 * (C₁ * M))) := by
    set Θ : ℂ × ℂ × (ℂ →L[ℝ] ℂ) → ℝ := fun q => θ q.2.1 * gradNorm q.2.2
    have hterm : ∀ j, ∀ z ∈ quietStrip B, ENNReal.ofReal (chartTerm φ Θ (U ∘ T j) z) ≤
        (Ω j).indicator (fun z => 2 * ‖fderiv ℝ (ē ∘ U ∘ T j) z‖ₑ ^ 2) z := by
      intro j z hz
      by_cases hs : (U ∘ T j) z ∈ φ.source
      swap
      · rw [chartTerm, if_neg hs, ENNReal.ofReal_zero]
        exact zero_le
      rw [chartTerm, if_pos hs, fderivWithin_of_mem_nhds (planeStrip_mem_nhds hz.1)]
      show ENNReal.ofReal (θ (φ ((U ∘ T j) z)) * gradNorm (fderiv ℝ (φ ∘ U ∘ T j) z)) ≤ _
      by_cases hR : φ ((U ∘ T j) z) ∈ box R
      swap
      · rw [hθR _ hR, zero_mul, ENNReal.ofReal_zero]
        exact zero_le
      by_cases hsup : U (T j z) ∈ D.disc
      · rw [show θ (φ ((U ∘ T j) z)) = 0 from hθm _ (D.chart_mem_box hsup), zero_mul,
          ENNReal.ofReal_zero]
        exact zero_le
      rw [indicator_of_mem (show z ∈ Ω j from ⟨hz, hsup⟩)]
      have h1 : ē ∘ U ∘ T j =ᶠ[𝓝 z] φ ∘ U ∘ T j :=
        (hmd j z hz).continuousAt.eventually (hēφ _ hs hR)
      rw [h1.fderiv_eq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (gradNorm_nonneg _) (hθ1 _).2).trans
        (gradNorm_le _))
    have hpt : ∀ z ∈ quietStrip B, ENNReal.ofReal (branchSum φ Θ (fun z j => U ∘ S z j) z) ≤
        ∑ j, (Ω j).indicator (fun z => 2 * ‖fderiv ℝ (ē ∘ U ∘ T j) z‖ₑ ^ 2) z := by
      intro z hz
      obtain ⟨-, π, hπ⟩ := hT z hz
      have h1 : branchSum φ Θ (fun z j => U ∘ S z j) z = ∑ j, chartTerm φ Θ (U ∘ T j) z := by
        rw [branchSum, ← Equiv.sum_comp π fun j => chartTerm φ Θ (U ∘ T j) z]
        exact Finset.sum_congr rfl fun j _ => chartTerm_congr (Ioo_subset_Icc_self hz.1)
          (((hπ j).fun_comp U).filter_mono nhdsWithin_le_nhds)
      rw [h1]
      refine (ENNReal.ofReal_sum_of_nonneg fun j _ => ?_).trans_le
        (Finset.sum_le_sum fun j _ => hterm j z hz)
      rw [chartTerm]
      split_ifs
      exacts [mul_nonneg (hθ1 _).1 (gradNorm_nonneg _), le_rfl]
    rw [setLIntegral_congr hae]
    refine (setLIntegral_mono' hQo.measurableSet hpt).trans ?_
    rw [lintegral_finsetSum _ fun j _ =>
      (((measurable_fderiv ℝ (ē ∘ U ∘ T j)).enorm.pow_const 2).const_mul 2).indicator (hΩ j)]
    refine (Finset.sum_le_card_nsmul _ _ (2 * (C₁ * M) : ℝ≥0∞) fun j _ => ?_).trans (le_of_eq ?_)
    · refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_indicator (hΩ j), lintegral_const_mul' _ _ (by simp)]
      gcongr
      exact hC₁ x y ρs X _ _ Pm Pp E u v n M h hn hM (quietStrip B) (T j) (hTc j)
        fun z hz => (hT z hz).1 j
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul C₁.coe_nonneg, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  obtain ⟨F, hFm, hF, hFb⟩ := hC₃ B (fun z j => U ∘ S z j) hB hBi hbr (fun z hz hzi j hs hR => by
      obtain ⟨Ω, hΩ, hc⟩ := hSc z hz hzi j
      have hzΩ := mem_of_mem_nhds hΩ
      exact htame _ z.re z (Ioo_subset_Icc_self hzi) ((hc.smooth.contMDiffAt hΩ).mdifferentiableAt
        (by simp)) (hc.equation z hzΩ) hs hR) hright hleft hcollar
  -- the density
  set O := S₀ \ B
  have hO : IsOpen O := hS₀.sdiff hB.isClosed
  set N : ℂ → ℝ≥0∞ := fun z => ∑ j, ‖fderiv ℝ (e ∘ U ∘ S z j) z‖ₑ ^ 2
  have hcd : ∀ w ∈ O, ∀ j, ∀ᶠ z in 𝓝 w, ContDiffAt ℝ 1 (e ∘ U ∘ S w j) z := fun w hw j => by
    obtain ⟨W, hW, hc⟩ := hSc w hw.2 hw.1 j
    filter_upwards [hc.isOpen.mem_nhds (mem_of_mem_nhds hW)] with z hz
    exact contMDiffAt_iff_contDiffAt.1 ((he _).comp z
      ((hc.smooth.contMDiffAt (hc.isOpen.mem_nhds hz)).of_le (by simp)))
  have hN : ∀ w ∈ O, ∀ᶠ z in 𝓝 w, N z = ∑ j, ‖fderiv ℝ (e ∘ U ∘ S w j) z‖ₑ ^ 2 := fun w hw => by
    have h1 := hbr.exists_perm w ⟨Ioo_subset_Icc_self hw.1, hw.2⟩
    rw [nhdsWithin_eq_nhds.2 (planeStrip_mem_nhds hw.1)] at h1
    filter_upwards [h1, hS₀.mem_nhds hw.1] with z ⟨π, hπ⟩ hz
    rw [← Equiv.sum_comp π fun j => ‖fderiv ℝ (e ∘ U ∘ S w j) z‖ₑ ^ 2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := hπ j
    rw [nhdsWithin_eq_nhds.2 (planeStrip_mem_nhds hz)] at h2
    rw [(h2.fun_comp e).fderiv_eq]
  have hNc : ContinuousOn N O := fun w hw => by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ (EventuallyEq.symm (hN w hw)))
    refine tendsto_finsetSum _ fun j _ => ?_
    exact (ENNReal.continuous_pow 2).continuousAt.comp
      ((hcd w hw j).self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.enorm
  refine ⟨B, O.indicator fun z => N z ^ (1 / 2 : ℝ), ⟨hB, ?_, fun w hw hwB => ?_⟩, ?_⟩
  · classical
    rw [← piecewise_eq_indicator]
    exact (ENNReal.continuous_rpow_const.comp_continuousOn hNc).measurable_piecewise
      continuousOn_const hO.measurableSet
  · have hw' : w ∈ O := ⟨hw, hwB⟩
    obtain ⟨C, hC, hwC, hSC⟩ := hS w ⟨Ioo_subset_Icc_self hw, hwB⟩
    rw [nhdsWithin_eq_nhds.2 (planeStrip_mem_nhds hw)] at hC
    have hN' := (hN w hw').and (eventually_all.2 (hcd w hw'))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_mem_set.2 hC).and
      ((eventually_mem_set.2 (hO.mem_nhds hw')).and hN'))
    refine ⟨r, hr, S w, fun j z hz => ?_, fun z hz q hq hqz => ?_⟩
    · obtain ⟨hzC, hzO, hNz, hd⟩ := hball z hz
      have hv := hSC.section_eq j z hzC
      refine ⟨?_, hv, (hd j).differentiableAt one_ne_zero, ?_⟩
      · rw [← ModelWithCorners.compl_boundary]
        intro hb
        have := h.toIsCurveData.isStripMap.boundary _ hb (hSC.notMem j z hzC)
        rw [hv] at this
        rcases this with h' | h'
        · exact absurd hzO.1.1 (by simp [h'])
        · exact absurd hzO.1.2 (by simp [h'])
      · rw [indicator_of_mem hzO, hNz, ← ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)) two_pos,
          ← ENNReal.rpow_mul]
        norm_num
        exact Finset.single_le_sum (f := fun i => ‖fderiv ℝ (e ∘ U ∘ S w i) z‖ₑ ^ 2)
          (fun i _ => zero_le) (Finset.mem_univ j)
    · obtain ⟨j, hj⟩ := hSC.fibre z (hball z hz).1 q hq hqz
      exact ⟨j, hj.symm⟩
  · have hae' : S₀ =ᵐ[volume] quietStrip B := ae_eq_set.2
      ⟨measure_mono_null (sdiff_subset_sdiff_left (preimage_mono Ioo_subset_Icc_self))
        (volume_sdiff_quietStrip hB), measure_mono_null (t := ∅) (fun z hz => hz.2 hz.1.1)
          measure_empty⟩
    have hpt : ∀ z ∈ quietStrip B, O.indicator (fun z => N z ^ (1 / 2 : ℝ)) z ^ 2 ≤
        ∑ j, ((Ω j).indicator (fun z => ‖fderiv ℝ (e ∘ U ∘ T j) z‖ₑ ^ 2) z +
          K.toNNReal * ENNReal.ofReal (F z)) := by
      intro z hz
      have hzO : z ∈ O := ⟨hz.1, fun h' => hz.2 (mem_image_of_mem _ h')⟩
      obtain ⟨-, π, hπ⟩ := hT z hz
      rw [indicator_of_mem hzO, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
      rw [← Equiv.sum_comp π]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : e ∘ U ∘ S z j =ᶠ[𝓝 z] e ∘ U ∘ T (π j) := (hπ j).fun_comp (e ∘ U)
      by_cases hsup : U (T (π j) z) ∈ D.disc
      · rw [← (hπ j).self_of_nhds] at hsup
        have hs := D.disc_subset hsup
        have hm := D.chart_mem_box hsup
        have h2 := (hKe (U ∘ S z j) z ((hmd (π j) z hz).congr_of_eventuallyEq
          ((hπ j).fun_comp U)) hs hm).trans
          (mul_le_mul_of_nonneg_left (hFb z hzO.2 hzO.1 j hs hm) hK)
        refine le_add_left ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul hK]
        rfl
      · rw [indicator_of_mem (show z ∈ Ω (π j) from ⟨hz, hsup⟩), h1.fderiv_eq]
        exact le_self_add
    rw [setLIntegral_congr hae']
    refine (setLIntegral_mono' hQo.measurableSet hpt).trans ?_
    have hm : ∀ j, Measurable fun z => (Ω j).indicator
        (fun z => ‖fderiv ℝ (e ∘ U ∘ T j) z‖ₑ ^ 2) z + K.toNNReal * ENNReal.ofReal (F z) := fun j =>
      (((measurable_fderiv ℝ (e ∘ U ∘ T j)).enorm.pow_const 2).indicator (hΩ j)).add
        (hFm.ennreal_ofReal.const_mul _)
    rw [lintegral_finsetSum _ fun j _ => hm j]
    refine (Finset.sum_le_card_nsmul _ _ (C₂ * M + K.toNNReal * C₃.toNNReal : ℝ≥0∞)
      fun j _ => ?_).trans (le_of_eq ?_)
    · rw [lintegral_add_right _ (hFm.ennreal_ofReal.const_mul _),
        lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine add_le_add ((setLIntegral_le_lintegral _ _).trans ?_) ?_
      · rw [lintegral_indicator (hΩ j)]
        exact hC₂ x y ρs X _ _ Pm Pp E u v n M h hn hM (quietStrip B) (T j) (hTc j)
          fun z hz => (hT z hz).1 j
      · gcongr
        have hsub : quietStrip B ⊆ planeStrip := fun z hz => Ioo_subset_Icc_self hz.1
        exact (lintegral_mono_set hsub).trans hF
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl

end BorderedFloer.Isotopy
