/-
Closed surfaces of genus one with two circles that cross once.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.ISO.DualPath
import Canon.Lemmas.FloerAnalysis.ISO.Witness
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.MINUS.Spanned
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusBlend
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.FloerAnalysis.Stab.CrossChart
import Canon.Lemmas.FloerAnalysis.Stab.Splitting
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Frames.Proofs.Transport
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.LINK.FreePair
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Handles.OnceCrossing
import Canon.Lemmas.Surface.SmoothClassification

/-!
# The standard torus with its two circles and a disc

Closed oriented surfaces of one genus are diffeomorphic, and on a connected surface the pairs of
circles that cross once are carried to one another by diffeomorphisms.  So a surface of genus one
with such a pair is the torus of two angles with its coordinate circles.  Off the circles the
torus is connected, so a coordinate disc there is carried to any other.

## Main results

* `FurtherProofs.FloerNaturality.exists_diffeomorph_of_genus`: surfaces of one genus.
* `FurtherProofs.FloerNaturality.exists_diffeomorph_pair`: surfaces with a pair of circles.
* `FurtherProofs.FloerNaturality.exists_torus_diffeomorph`: the torus with circles and disc.
-/

open FurtherProofs.DInvariant
open Set Metric Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open FloerAnalysis.PairBlend
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Two closed Riemann surfaces of one genus are diffeomorphic with positive Jacobian. -/
theorem exists_diffeomorph_of_genus {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hS' : Surface.IsOfType S' g 0 0) :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S',
      ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det := by
  have := SmoothEmbedding.isManifold_real S
  have := SmoothEmbedding.isManifold_real S'
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, ℂ) 1 S' := .of_le (n := ∞) (by simp)
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set ψ := L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ ψ.source := L.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target :=
    L.symm.contDiff.contMDiff.contMDiffOn
  have h : ∀ x : S, chartAt ℂ x x ∈ ψ.source := fun _ => mem_univ _
  have h' : ∀ x : S', chartAt ℂ x x ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold (𝓡 2) ∞ (Manifold.ModelChange ψ S h) :=
    Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' S h
  have : IsManifold (𝓡 2) ∞ (Manifold.ModelChange ψ S' h') :=
    Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' S' h'
  have : IsManifold (𝓡 2) 1 (Manifold.ModelChange ψ S h) := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 2) 1 (Manifold.ModelChange ψ S' h') := .of_le (n := ∞) (by simp)
  obtain ⟨oS, hoS⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S
  obtain ⟨oS', hoS'⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S'
  let d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Manifold.ModelChange ψ S h :=
    Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' S h
  let d' : S' ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Manifold.ModelChange ψ S' h' :=
    Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' S' h'
  set o := Manifold.ModelChange.orientation (h := h) (hψ.of_le (by simp)) (hψ'.of_le (by simp)) oS
  set o' :=
    Manifold.ModelChange.orientation (h := h') (hψ.of_le (by simp)) (hψ'.of_le (by simp)) oS'
  have hd : oS.Preserves o d := Manifold.ModelChange.preserves_equiv _ _ oS
  have hd' : oS'.Preserves o' d' := Manifold.ModelChange.preserves_equiv _ _ oS'
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_of_isOfType o o' (hS.of_homeomorph d.toHomeomorph)
    (hS'.of_homeomorph d'.toHomeomorph)
  refine ⟨(d.trans e).trans d'.symm, fun x =>
    FloerAnalysis.Surgery.det_mfderiv_pos_of_preserves hoS hoS' ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (f := ⇑e ∘ ⇑d) (hd'.diffeomorph_symm _)
    (Manifold.Orientation.PreservesAt.comp (he (d x)) (hd x) (e.mdifferentiable (by simp) _)
      (d.mdifferentiable (by simp) _))
    (d'.symm.mdifferentiable (by simp) _) ((d.trans e).mdifferentiable (by simp) _)

/-- **Pairs of circles that cross once** on a closed Riemann surface are carried to one another by
diffeomorphisms with positive Jacobian. -/
theorem exists_diffeomorph_pair {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {g : ℕ} (hS : Surface.IsOfType S g 0 0) {a b a' b' : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (ha' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a')
    (hb' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b') {x x' : S}
    (hx : range a ∩ range b = {x}) (hx' : range a' ∩ range b' = {x'})
    (h : ∀ s t, a s = b t → (conj (velocity a s) * velocity b t).im ≠ 0)
    (h' : ∀ s t, a' s = b' t → (conj (velocity a' s) * velocity b' t).im ≠ 0) :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
        e '' range a = range a' ∧ e '' range b = range b' := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨T, oS, o, d, -, hd, hoS, _, -⟩ := FloerTheory.AbsoluteGrading.exists_planeModel S hS
  obtain ⟨u, v, huv, hu, hv⟩ := FloerTheory.AbsoluteGrading.exists_meetsOnce' d ha hb hx h
  obtain ⟨u', v', huv', hu', hv'⟩ := FloerTheory.AbsoluteGrading.exists_meetsOnce' d ha' hb' hx' h'
  obtain ⟨φ, hφ, hφu, hφv⟩ := FloerTheory.AbsoluteGrading.exists_preserves_carry_pair' o huv huv'
  refine ⟨(d.trans φ).trans d.symm, fun x =>
    FloerAnalysis.Surgery.det_mfderiv_pos_of_preserves hoS hoS ?_, ?_, ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (f := ⇑φ ∘ ⇑d) (hd.diffeomorph_symm _)
      (Manifold.Orientation.PreservesAt.comp (hφ (d x)) (hd x) (φ.mdifferentiable (by simp) _)
        (d.mdifferentiable (by simp) _))
      (d.symm.mdifferentiable (by simp) _) ((d.trans φ).mdifferentiable (by simp) _)
  · show (⇑d.symm ∘ (⇑φ ∘ ⇑d)) '' _ = _
    rw [image_comp, image_comp, ← hu, hφu, hu', ← image_comp]
    simp
  · show (⇑d.symm ∘ (⇑φ ∘ ⇑d)) '' _ = _
    rw [image_comp, image_comp, ← hv, hφv, hv', ← image_comp]
    simp

/-- The torus of two angles without its two coordinate circles is connected. -/
theorem isPreconnected_compl_torusCircles :
    IsPreconnected (range torusLower ∪ range torusUpper)ᶜ := by
  have h : (range torusLower ∪ range torusUpper)ᶜ =
      (fun q : Circle × Circle => AngleTorus.mk q.1 q.2) '' ({1}ᶜ ×ˢ {1}ᶜ) := by
    refine Set.ext fun q => ⟨fun h => ⟨(q.1, q.2),
      ⟨fun h1 => h (Or.inr ⟨q.2, Prod.ext h1.symm rfl⟩),
        fun h2 => h (Or.inl ⟨q.1, Prod.ext rfl h2.symm⟩)⟩, rfl⟩, ?_⟩
    rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ (⟨t, ht⟩ | ⟨t, ht⟩)
    exacts [hv (congrArg Prod.snd ht).symm, hu (congrArg Prod.fst ht).symm]
  rw [h]
  exact (isPreconnected_compl_one.prod isPreconnected_compl_one).image _
    (AngleTorus.continuous_mk continuous_fst continuous_snd).continuousOn

/-- The two coordinate circles of the torus are smoothly embedded and cross once. -/
theorem torusCircles_crossOnce :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ torusLower ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ torusUpper ∧
      range torusLower ∩ range torusUpper = {AngleTorus.mk 1 1} ∧
      ∀ s t, (conj (velocity torusLower s) * velocity torusUpper t).im ≠ 0 := by
  have hl : ∀ s, velocity torusLower s = 1 := AngleTorus.deriv_chartAt_fst 1
  have hu : ∀ s, velocity torusUpper s = Complex.I := AngleTorus.deriv_chartAt_snd 1
  refine ⟨Grid.isSmoothEmbedding_of_velocity' (fun _ _ h => congrArg Prod.fst h)
    (AngleTorus.contMDiff_fst 1) fun s => by rw [hl]; exact one_ne_zero,
    Grid.isSmoothEmbedding_of_velocity' (fun _ _ h => congrArg Prod.snd h)
    (AngleTorus.contMDiff_snd 1) fun s => by rw [hu]; exact Complex.I_ne_zero, ?_,
    fun s t => by simp [hl, hu]⟩
  refine Set.ext fun q => ⟨?_, ?_⟩
  · rintro ⟨⟨s, rfl⟩, t, ht⟩
    exact Prod.ext (congrArg Prod.fst ht).symm rfl
  · rintro rfl
    exact ⟨⟨1, rfl⟩, 1, rfl⟩

/-- A round disc about the centre of the torus. -/
theorem isDisc_centredProj {r : ℝ} (hr : 0 < r) :
    BP.IsDisc (fun ζ : ℂ => centredProj (r * ζ)) (ball 0 (Real.pi / r)) := by
  have hs : ContDiff ℝ ∞ fun ζ : ℂ => (r : ℂ) * ζ := contDiff_const.mul contDiff_id
  have hz : ∀ ζ ∈ ball (0 : ℂ) (Real.pi / r), ‖(r : ℂ) * ζ‖ < Real.pi := fun ζ hζ => by
    rw [mem_ball_zero_iff, lt_div_iff₀ hr] at hζ
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm]
  refine ⟨isOpen_ball, (contMDiff_centredProj.comp hs.contMDiff).contMDiffOn,
    fun ζ hζ ξ hξ h => ?_, fun ζ _ => ?_⟩
  · obtain ⟨h1, h2⟩ := (mem_torusPeriods_iff _).1 ((centredProj_eq_iff _ _).1 h)
    have key : ∀ θ : ℝ, |θ| < 2 * Real.pi → Circle.exp θ = 1 → θ = 0 := fun θ hθ he => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 he
      rw [hm, abs_mul, abs_of_pos Real.two_pi_pos] at hθ
      have : |(m : ℝ)| < 1 := by
        by_contra hc
        exact hθ.not_ge (le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 hc))
      norm_cast at this
      rw [hm, Int.abs_lt_one_iff.1 this]
      simp
    have hd : ‖(r : ℂ) * ξ - r * ζ‖ < 2 * Real.pi :=
      (norm_sub_le _ _).trans_lt ((add_lt_add (hz ξ hξ) (hz ζ hζ)).trans_eq (two_mul _).symm)
    have h0 : (r : ℂ) * ξ - r * ζ = 0 := Complex.ext
      (key _ ((Complex.abs_re_le_norm _).trans_lt hd) h1)
      (key _ ((Complex.abs_im_le_norm _).trans_lt hd) h2)
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (sub_eq_zero.1 h0)).symm
  · have h1 : HasFDerivAt (fun ζ : ℂ => (r : ℂ) * ζ) (r • ContinuousLinearMap.id ℝ ℂ) ζ :=
      ((r • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt (x := ζ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp)
    have h2 := ((hasMFDerivAt_centredProj ((r : ℂ) * ζ)).comp ζ h1.hasMFDerivAt).mfderiv
    refine lt_of_lt_of_eq (b := (r • ContinuousLinearMap.id ℝ ℂ).det) ?_
      (congrArg ContinuousLinearMap.det h2).symm
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simp [hr]

/-- **Every torus with two circles meeting once is the standard one.** -/
theorem exists_torus_diffeomorph {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T]
    [RiemannSurface T] (hT : Surface.IsOfType T 1 0 0) {a b : Circle → T}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) {x : T} (hx : range a ∩ range b = {x})
    (hpos : ∀ s t : Circle, a s = b t →
      0 < ((starRingEnd ℂ) (velocity a s) * velocity b t).im)
    {w : OpenPartialHomeomorph T ℂ} (hw : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T)
    (hball : closedBall 0 1 ⊆ w.target)
    (hdisj : Disjoint (w.symm '' closedBall 0 1) (range a ∪ range b)) {r : ℝ} (hr : 0 < r)
    (hr' : r < Real.pi) :
    ∃ ψ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T,
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y : ℂ →L[ℝ] ℂ).det) ∧ ψ '' range torusLower = range a ∧
      ψ '' range torusUpper = range b ∧
      ∀ ζ ∈ closedBall (0 : ℂ) 1, ψ (centredProj (r * ζ)) = w.symm ζ := by
  have := SmoothEmbedding.isManifold_real T
  have := SmoothEmbedding.isManifold_real AngleTorus
  obtain ⟨e, he⟩ := exists_diffeomorph_of_genus hT Grid.isOfType_angleTorus'
  obtain ⟨hl, hu, hlu, hluv⟩ := torusCircles_crossOnce
  obtain ⟨φ, hφ, hφl, hφu⟩ := exists_diffeomorph_pair Grid.isOfType_angleTorus' hl hu
    (ha.diffeomorph_comp e) (hb.diffeomorph_comp e) hlu (x' := e x)
    (by rw [range_comp, range_comp, ← image_inter (f := ⇑e) e.injective, hx, image_singleton])
    (fun s t _ => hluv s t) fun s t hst => by
      have hst' : a s = b t := e.injective hst
      rw [MOV.velocity_comp ha.contMDiff e.contMDiff, MOV.velocity_comp hb.contMDiff e.contMDiff,
        hst']
      exact (MOV.im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (b t) : ℂ →L[ℝ] ℂ) (velocity a s)
        (velocity b t)).trans_ne (mul_ne_zero (he _).ne' (hpos s t hst').ne')
  set ψ := φ.trans e.symm
  have hψ : ∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y : ℂ →L[ℝ] ℂ).det := fun y =>
    BP.det_mfderiv_comp_pos (f := φ) (g := e.symm) (φ.mdifferentiable (by simp) y)
      (e.symm.mdifferentiable (by simp) _) (hφ y) (BP.det_mfderiv_symm_pos e he _)
  have hψa : ψ '' range torusLower = range a := by
    show (⇑e.symm ∘ ⇑φ) '' _ = _
    rw [image_comp, hφl, range_comp, ← image_comp]
    simp
  have hψb : ψ '' range torusUpper = range b := by
    show (⇑e.symm ∘ ⇑φ) '' _ = _
    rw [image_comp, hφu, range_comp, ← image_comp]
    simp
  have hU : IsOpen (range a ∪ range b)ᶜ :=
    ((isCompact_range ha.contMDiff.continuous).isClosed.union
      (isCompact_range hb.contMDiff.continuous).isClosed).isOpen_compl
  have hUc : IsPreconnected (range a ∪ range b)ᶜ := by
    rw [← hψa, ← hψb, ← image_union, ← image_compl_eq (f := ⇑ψ) ψ.bijective]
    exact isPreconnected_compl_torusCircles.image _ ψ.continuous.continuousOn
  have hD := isDisc_centredProj hr
  have hD' : BP.IsDisc (fun ζ : ℂ => ψ (centredProj (r * ζ))) (ball 0 (Real.pi / r)) :=
    ⟨hD.isOpen, ψ.contMDiff.comp_contMDiffOn hD.contMDiffOn,
      fun ζ hζ ξ hξ h => hD.injOn hζ hξ (ψ.injective h), fun ζ hζ =>
        BP.det_mfderiv_comp_pos (hD.mdifferentiableAt hζ) (ψ.mdifferentiable (by simp) _)
          (hD.det_pos ζ hζ) (hψ _)⟩
  have hW : BP.IsDisc w.symm w.target := by
    simpa using Link.isDisc_chart_symm' hw 0 one_ne_zero
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      centredProj (r * ζ) ∉ range torusLower ∪ range torusUpper := by
    intro ζ hζ h
    rw [mem_closedBall_zero_iff] at hζ
    have hlt : ‖(r : ℂ) * ζ‖ < Real.pi := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_right hr.le hζ).trans_lt hr'
    have key : ∀ θ : ℝ, |θ| < Real.pi → Circle.exp (θ + Real.pi) ≠ 1 := fun θ hθ he => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 he
      obtain ⟨h1, h2⟩ := abs_lt.1 hθ
      have h3 : (0 : ℝ) < m ∧ (m : ℝ) < 1 :=
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      norm_cast at h3
      omega
    rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
    · refine key _ ((Complex.abs_im_le_norm _).trans_lt hlt)
        (Eq.trans ?_ (congrArg Prod.snd hs).symm)
      show Circle.exp _ = Circle.exp _
      simp
    · refine key _ ((Complex.abs_re_le_norm _).trans_lt hlt)
        (Eq.trans ?_ (congrArg Prod.fst hs).symm)
      show Circle.exp _ = Circle.exp _
      simp
  obtain ⟨m, hmp, hm, hmw⟩ := BP.exists_diffeomorph_carrying_disc hU hUc hD' hW
    (fun ζ hζ => by
      rw [mem_closedBall_zero_iff] at hζ
      rw [mem_ball_zero_iff]
      exact hζ.trans_lt ((one_lt_div hr).2 hr')) hball
    (by
      rintro _ ⟨ζ, hζ, rfl⟩ h
      rw [← hψa, ← hψb, ← image_union] at h
      obtain ⟨y, hy, hyζ⟩ := h
      exact hmem ζ hζ (ψ.injective hyζ ▸ hy))
    (disjoint_left.1 hdisj)
  refine ⟨ψ.trans m, fun y => BP.det_mfderiv_comp_pos (f := ψ) (g := m)
    (ψ.mdifferentiable (by simp) y) (m.mdifferentiable (by simp) _) (hψ y) (hmp _), ?_, ?_, hmw⟩
  · show (⇑m ∘ ⇑ψ) '' _ = _
    rw [image_comp, hψa]
    exact (EqOn.image_eq fun y hy => hm y fun h => h (Or.inl hy)).trans (image_id _)
  · show (⇑m ∘ ⇑ψ) '' _ = _
    rw [image_comp, hψb]
    exact (EqOn.image_eq fun y hy => hm y fun h => h (Or.inr hy)).trans (image_id _)

end FurtherProofs.FloerNaturality

end
