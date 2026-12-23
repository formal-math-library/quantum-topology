import Canon.Lemmas.Links2.HolomorphicPolygon.DiskClass
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# From the strip to the disk

## Main results

* `Published2.Links.HolomorphicPolygon.fderiv_euclideanField`: derivatives on the disk.
* `Published2.Links.HolomorphicPolygon.exists_transfer`,
  `Published2.Links.HolomorphicPolygon.exists_norm_le_transfer`: operators from `L^p` of the strip
  to `L^p` of the disk.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate ENNReal NNReal

open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open Metric Set Filter MeasureTheory
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (scaleBy triangleStrip triangleSections frameStructure)
open FarFloer.Signs

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon Published2.WhitneyPolygon

section Inverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Injective linear maps that depend continuously on a parameter have left inverses that do so. -/
theorem exists_continuousOn_leftInverse {Q : Type*} [TopologicalSpace Q] {S : Set Q}
    {G : Q → E →L[ℝ] F} (hG : ContinuousOn G S) (hinj : ∀ q ∈ S, Function.Injective (G q)) :
    ∃ L : Q → F →L[ℝ] E, ContinuousOn L S ∧ ∀ q ∈ S, ∀ w, L q (G q w) = w := by
  let ι := (toEuclidean : E ≃L[ℝ] _)
  let H : Q → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] F := fun q =>
    (G q).comp (ι.symm : _ →L[ℝ] E)
  have hH : ContinuousOn H S := hG.clm_comp continuousOn_const
  let A : Q → F →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun q =>
    ContinuousLinearMap.adjoint (H q)
  have hA : ContinuousOn A S := ContinuousLinearMap.adjoint.continuous.comp_continuousOn hH
  have hP : ContinuousOn (fun q => (A q).comp (H q)) S := hA.clm_comp hH
  have hunit : ∀ q ∈ S, IsUnit ((A q).comp (H q)) := fun q hq => by
    have hi : Function.Injective ((A q).comp (H q)) :=
      (injective_iff_map_eq_zero _).2 fun x hx => by
        have h : inner ℝ (H q x) (H q x) = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_left]
          exact (congrArg (inner ℝ · x) hx).trans (inner_zero_left x)
        exact ι.symm.injective (hinj q hq ((inner_self_eq_zero.1 h).trans (by simp)))
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨hi, (LinearMap.injective_iff_surjective (f := ((A q).comp (H q)).toLinearMap)).1 hi⟩
  refine ⟨fun q => (ι.symm : _ →L[ℝ] E).comp ((Ring.inverse ((A q).comp (H q))).comp (A q)),
    continuousOn_const.clm_comp (ContinuousOn.clm_comp (fun q hq => ?_) hA), fun q hq w => ?_⟩
  · obtain ⟨U, hU⟩ := hunit q hq
    exact ContinuousAt.comp_continuousWithinAt (hU ▸ NormedRing.inverse_continuousAt U) (hP q hq)
  · have h := DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hunit q hq)) (ι w)
    have h' : H q (ι w) = G q w := congrArg (G q) (ι.symm_apply_apply w)
    refine Eq.trans (congrArg ι.symm ?_) (ι.symm_apply_apply w)
    refine Eq.trans ?_ h
    exact congrArg (fun y => Ring.inverse ((A q).comp (H q)) (A q y)) h'.symm

end Inverse

/-- The measure of the triangle has densities on the open strip. -/
theorem puncturedMeasure_absolutelyContinuous :
    puncturedMeasure ({0} : Finset ℝ) ≪ volume.restrict openStrip := by
  rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_openStrip]
  exact ((withDensity_absolutelyContinuous _ _).trans
    Measure.restrict_le_self.absolutelyContinuous).restrict _

variable {d N : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {u : C(closedBall (0 : ℂ) 1, X)} {e : X → EuclideanSpace ℝ (Fin N)}

/-- The derivative on the disk of a field with smooth coordinates on the strip. -/
theorem fderiv_euclideanField {r : StripRep d X}
    (hmap : ∀ q ∈ triangleStrip, r.map q = diskExtension u (stripPoint q))
    (hG : ContDiffOn ℝ ∞ (euclideanFrame e r) triangleStrip)
    {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z)} {a : ℝ × ℝ → Fin d → ℂ}
    (ha : ContDiffOn ℝ ∞ a openStrip)
    (h : ∀ q ∈ openStrip, (show Fin d → ℂ from ξ (stripPoint q)) = r.frame q (a q)) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) :
    fderiv ℝ (euclideanField e (diskExtension u) ξ) (stripPoint q) =
      ((euclideanFrame e r q).comp (fderiv ℝ a q) +
        (fderiv ℝ (euclideanFrame e r) q).flip (a q)).comp
        ((equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
          (ContinuousLinearMap.mul ℝ ℂ (stripRate q)⁻¹)) := by
  set S : ℂ → ℝ × ℝ := fun z => equivRealProdCLM (stripInv z)
  set F := euclideanField e (diskExtension u) ξ
  have hn := isOpen_openStrip.mem_nhds hq
  have hz := stripPoint_mem_ball hq
  have hzn := isOpen_ball.mem_nhds hz
  have hF : ∀ q ∈ openStrip, F (stripPoint q) = euclideanFrame e r q (a q) := fun q hq =>
    euclideanField_stripPoint e (hmap _ (FarFloer.Signs.openStrip_subset_triangleStrip hq)) (h _ hq)
  have hSq : S (stripPoint q) = q := by
    simp only [S, stripPoint_eq,
      FloerAnalysis.stripInv_stripMap (Ioo_subset_Icc_self (re_symm_mem hq))]
    exact equivRealProdCLM.apply_symm_apply q
  have hGq := ((hG.mono FarFloer.Signs.openStrip_subset_triangleStrip).contDiffAt
    hn).differentiableAt (by simp)
  have haq := (ha.contDiffAt hn).differentiableAt (by simp)
  have hGa := hGq.hasFDerivAt.clm_apply haq.hasFDerivAt
  have hS : DifferentiableAt ℝ S (stripPoint q) := equivRealProdCLM.differentiableAt.comp _
    ((HeegaardFloer.differentiableOn_stripInv.differentiableAt hzn).restrictScalars ℝ)
  have hFd : DifferentiableAt ℝ F (stripPoint q) := by
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun z => euclideanFrame e r (S z) (a (S z)))
      ((show DifferentiableAt ℝ (fun q => euclideanFrame e r q (a q)) (S (stripPoint q)) by
        rw [hSq]; exact hGa.differentiableAt).comp (stripPoint q) hS) ?_
    filter_upwards [hzn] with z hz
    obtain ⟨h₁, h₂⟩ := exists_stripPoint_eq hz
    rw [← hF _ h₁, h₂]
  have hcomp : HasFDerivAt (fun q => euclideanFrame e r q (a q)) _ q :=
    (hFd.hasFDerivAt.comp q (hasFDerivAt_stripPoint hq)).congr_of_eventuallyEq
      (by filter_upwards [hn] with q hq using (hF q hq).symm)
  have heq := hcomp.unique hGa
  have hc := stripRate_ne_zero hq
  refine ContinuousLinearMap.ext fun t => Eq.trans (congrArg _ ?_)
    (DFunLike.congr_fun heq (equivRealProdCLM ((stripRate q)⁻¹ * t)))
  show t = stripRate q * equivRealProdCLM.symm (equivRealProdCLM ((stripRate q)⁻¹ * t))
  rw [ContinuousLinearEquiv.symm_apply_apply, mul_inv_cancel_left₀ hc]

section Transfer

variable {V W W' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A bounded continuous field of linear maps on the strip gives a bounded operator from `L^p` of
the strip to `L^p` of the disk. -/
theorem exists_transfer {C : ℝ × ℝ → V →L[ℝ] W} (hC : ContinuousOn C openStrip) {c : ℝ}
    (hc : ∀ q ∈ openStrip, ‖C q‖ ≤ c) :
    ∃ Λ : Lp V p (puncturedMeasure ({0} : Finset ℝ)) →L[ℝ] Lp W p (endMeasure triangleVertices),
      ∀ f, ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ), Λ f (stripPoint q) = C q (f q) := by
  obtain ⟨M, hM⟩ := exists_eLpNorm_endMeasure_le (F := W) p
  let S : ℂ → ℝ × ℝ := fun z => equivRealProdCLM (stripInv z)
  let g (f : Lp V p (puncturedMeasure ({0} : Finset ℝ))) (z : ℂ) : W := C (S z) (f (S z))
  have hS : ∀ q ∈ openStrip, S (stripPoint q) = q := fun q hq => by
    simp only [S, stripPoint_eq,
      FloerAnalysis.stripInv_stripMap (Ioo_subset_Icc_self (re_symm_mem hq))]
    exact equivRealProdCLM.apply_symm_apply q
  have hg (f) : g f ∘ stripPoint =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun q => C q (f q) := by
    filter_upwards [ae_mem_openStrip] with q hq
    rw [Function.comp_apply]
    show C (S (stripPoint q)) (f (S (stripPoint q))) = _
    rw [hS q hq]
  have hCm : AEStronglyMeasurable C (puncturedMeasure ({0} : Finset ℝ)) :=
    (hC.aestronglyMeasurable isOpen_openStrip.measurableSet).mono_ac
      puncturedMeasure_absolutelyContinuous
  have hle (f) : eLpNorm (g f) p (endMeasure triangleVertices) ≤
      M * (ENNReal.ofReal c * eLpNorm f p (puncturedMeasure ({0} : Finset ℝ))) := by
    refine (hM (g f)).1.trans (mul_le_mul_right ?_ _)
    rw [eLpNorm_congr_ae (hg f)]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ p
    filter_upwards [ae_mem_openStrip] with q hq
    exact (C q).le_of_opNorm_le (hc q hq) _
  have hmem (f) : MemLp (g f) p (endMeasure triangleVertices) :=
    ⟨aestronglyMeasurable_endMeasure_iff.2
      ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hCm.prodMk (Lp.aestronglyMeasurable f))).congr (hg f).symm),
      (hle f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)))⟩
  have hval (f) : ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ),
      (hmem f).toLp _ (stripPoint q) = C q (f q) := by
    filter_upwards [ae_endMeasure_iff.1 (hmem f).coeFn_toLp, hg f] with q h₁ h₂
    exact h₁.trans h₂
  let Λ : Lp V p (puncturedMeasure ({0} : Finset ℝ)) →ₗ[ℝ] Lp W p (endMeasure triangleVertices) :=
    { toFun f := (hmem f).toLp _
      map_add' f f' := by
        refine Lp.ext (ae_endMeasure_iff.2 ?_)
        filter_upwards [hval (f + f'), hval f, hval f', Lp.coeFn_add f f',
          ae_endMeasure_iff.1 (Lp.coeFn_add ((hmem f).toLp _) ((hmem f').toLp _))]
          with q h h₁ h₂ h₃ h₄
        rw [h, h₄, Pi.add_apply, h₁, h₂, h₃, Pi.add_apply, map_add]
      map_smul' a f := by
        refine Lp.ext (ae_endMeasure_iff.2 ?_)
        filter_upwards [hval (a • f), hval f, Lp.coeFn_smul a f,
          ae_endMeasure_iff.1 (Lp.coeFn_smul a ((hmem f).toLp _))] with q h h₁ h₂ h₃
        rw [h, RingHom.id_apply, h₃, Pi.smul_apply, h₁, h₂, Pi.smul_apply, map_smul] }
  refine ⟨Λ.mkContinuous (M * max c 0) fun f => ?_, hval⟩
  show ‖(hmem f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))) (hle f)).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal', mul_assoc]

/-- Two such operators together are bounded below when the fields are. -/
theorem exists_norm_le_transfer {C : ℝ × ℝ → V →L[ℝ] W} {C' : ℝ × ℝ → V →L[ℝ] W'}
    {Λ : Lp V p (puncturedMeasure ({0} : Finset ℝ)) →L[ℝ] Lp W p (endMeasure triangleVertices)}
    {Λ' : Lp V p (puncturedMeasure ({0} : Finset ℝ)) →L[ℝ] Lp W' p (endMeasure triangleVertices)}
    (h : ∀ f, ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ), Λ f (stripPoint q) = C q (f q))
    (h' : ∀ f, ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ), Λ' f (stripPoint q) = C' q (f q)) {b : ℝ}
    (hb : ∀ q ∈ openStrip, ∀ v, ‖v‖ ≤ b * (‖C q v‖ + ‖C' q v‖)) :
    ∃ B : ℝ≥0, ∀ f, ‖f‖ ≤ B * ‖(Λ f, Λ' f)‖ := by
  obtain ⟨M, hM⟩ := exists_eLpNorm_endMeasure_le (F := W) p
  obtain ⟨M', hM'⟩ := exists_eLpNorm_endMeasure_le (F := W') p
  refine ⟨Real.toNNReal b * (M + M'), fun f => ?_⟩
  have hm := (aestronglyMeasurable_endMeasure_iff.1 (Lp.aestronglyMeasurable (Λ f))).norm
  have hm' := (aestronglyMeasurable_endMeasure_iff.1 (Lp.aestronglyMeasurable (Λ' f))).norm
  have h₁ : ‖f‖ₑ ≤ ENNReal.ofReal b * (M * ‖Λ f‖ₑ + M' * ‖Λ' f‖ₑ) := by
    rw [Lp.enorm_def, Lp.enorm_def, Lp.enorm_def]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun q => ‖Λ f (stripPoint q)‖ +
      ‖Λ' f (stripPoint q)‖) (c := b) ?_ p).trans (mul_le_mul_right ?_ _)
    · filter_upwards [h f, h' f, ae_mem_openStrip] with q h₁ h₂ hq
      rw [h₁, h₂, Real.norm_of_nonneg (by positivity)]
      exact hb q hq _
    · refine (eLpNorm_add_le hm hm' Fact.out).trans (add_le_add ?_ ?_)
      · exact (eLpNorm_norm _).trans_le (hM (Λ f)).2
      · exact (eLpNorm_norm _).trans_le (hM' (Λ' f)).2
  have h₂ := ENNReal.toReal_mono (by finiteness) h₁
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_add (by finiteness)
    (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.coe_toReal, toReal_enorm, toReal_enorm] at h₂
  refine h₂.trans ?_
  rw [NNReal.coe_mul, NNReal.coe_add, Real.coe_toNNReal', mul_assoc, add_mul]
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

end Transfer

end Published2.Links.HolomorphicPolygon

end
