import Canon.Lemmas.Links2.HolomorphicPolygon.StripOperators

/-!
# The linearised operator of a triangle

The linearised equation in a chart family along a holomorphic triangle is an operator on the strip.
It is onto exactly when the linearised operator `D_u : L^p_1(u) → L^p(Λ^{0,1} u)` on the disk is so.

## Main results

* `Published2.Links.HolomorphicPolygon.exists_linearisedOperator`
* `Published2.Links.HolomorphicPolygon.surjective_of_linearisedOperator`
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

section Abstract

variable {P A B F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- An operator on a space of classes, from one on their coordinates. -/
theorem exists_operator_of_coordinates {E : P →L[ℝ] A} {b : ℝ≥0} (hE : ∀ w, ‖w‖ ≤ b * ‖E w‖)
    (T : P →L[ℝ] B) {V : Submodule ℝ A} {W : Submodule ℝ B} (hV : ∀ x ∈ V, ∃ w, E w = x)
    (hW : ∀ w, T w ∈ W) : ∃ D : V →L[ℝ] W, ∀ x w, E w = x.1 → (D x).1 = T w := by
  have hanti : AntilipschitzWith b E := E.antilipschitz_of_bound hE
  let E' := E.equivRange hanti.injective (hanti.isClosed_range E.uniformContinuous)
  refine ⟨(T.comp ((E'.symm : _ →L[ℝ] P).comp (V.subtypeL.codRestrict E.range
    fun x => hV x.1 x.2))).codRestrict W fun x => hW _, fun x w hw => ?_⟩
  have h : E'.symm ⟨x.1, hV x.1 x.2⟩ = w := E'.symm_apply_eq.2 (Subtype.ext hw.symm)
  exact congrArg T h

omit [CompleteSpace P] [CompleteSpace A] in
/-- The values of an operator on a closure lie in a closed subspace when those on the generators
do. -/
theorem exists_eq_of_generators {T : P →L[ℝ] F} (hT : IsClosed (range T)) {Θ : F →L[ℝ] B} {b : ℝ≥0}
    (hΘ : ∀ f, ‖f‖ ≤ b * ‖Θ f‖) {S : Set A} {W : Submodule ℝ B}
    (D : (Submodule.span ℝ S).topologicalClosure →L[ℝ] W)
    (h : ∀ x, x.1 ∈ S → ∃ w, Θ (T w) = (D x).1) (x : (Submodule.span ℝ S).topologicalClosure) :
    ∃ w, Θ (T w) = (D x).1 := by
  have hanti : AntilipschitzWith b Θ := Θ.antilipschitz_of_bound hΘ
  let D' : (Submodule.span ℝ S).topologicalClosure →L[ℝ] B := W.subtypeL.comp D
  let M : Submodule ℝ (Submodule.span ℝ S).topologicalClosure :=
    ((Θ.comp T).toLinearMap.range).comap D'.toLinearMap
  have hM : IsClosed (M : Set (Submodule.span ℝ S).topologicalClosure) := by
    have h₁ : IsClosed (range fun w => Θ (T w)) := by
      have h₂ := (hanti.isClosedEmbedding Θ.uniformContinuous).isClosedMap _ hT
      rwa [← range_comp] at h₂
    exact h₁.preimage D'.continuous
  have hmap : IsClosed ((M.map (Submodule.span ℝ S).topologicalClosure.subtype :
      Submodule ℝ A) : Set A) :=
    (Submodule.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isClosedMap _ hM
  have hle : (Submodule.span ℝ S).topologicalClosure ≤
      M.map (Submodule.span ℝ S).topologicalClosure.subtype :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun y hy =>
      ⟨⟨y, Submodule.le_topologicalClosure _ (Submodule.subset_span hy)⟩, h _ hy, rfl⟩) hmap
  obtain ⟨x', hx', hxx⟩ := hle x.2
  rw [← Subtype.ext hxx]
  exact hx'

end Abstract

variable {d N : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p} {u : C(closedBall (0 : ℂ) 1, X)}
  {e : X → EuclideanSpace ℝ (Fin N)}

variable (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hu : IsSmoothTriangle Tα Tβ Tγ K x y v u) (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u)
  (hf : Punctured.rep ξ₀ ∈ triangleSections d)
  (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
  (hinj : ∀ x, Function.Injective
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x))
include hS hp hp' hc hu hξ₀ hf he hinj

omit he hinj in
/-- The coordinates of an infinitesimal deformation. -/
theorem exists_coordinates {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z)}
    (hξ : ξ ∈ deformations triangleVertices ![Tα, Tβ, Tγ] (diskExtension u)) :
    ∃ w : Punctured.PuncturedSections d isSpaced_zero p,
      ContDiffOn ℝ ∞ (Punctured.rep w) openStrip ∧
      ∀ q ∈ openStrip, (show Fin d → ℂ from ξ (stripPoint q)) =
        (triangleRep Φ K (Punctured.rep ξ₀)).frame q (Punctured.rep w q) := by
  obtain ⟨hr, -, -⟩ := triangleRep_spec hS hp hp' hc hu hξ₀ hf
  have hmap : ∀ q ∈ triangleStrip, (triangleRep Φ K (Punctured.rep ξ₀)).map q =
      diskExtension u (stripPoint q) := fun q hq => map_triangleRep_section hξ₀ hq
  have hfr := isFramedOn_triangle hr
  obtain ⟨K', k, hK', hk, hdec⟩ := exists_hasPuncturedDecay hr hu.1 hmap hξ
  obtain ⟨w, hw⟩ := Punctured.exists_section_of_decay (hC := isSpaced_zero) (p := p) hp' hK' hk hdec
  have hsub : openStrip ⊆ Punctured.puncturedStrip {0} := fun x hx =>
    Punctured.interior_strip_subset (Punctured.interior_strip_eq_openStrip ▸ hx)
  refine ⟨w, ((contDiffOn_fieldCoordinates hfr hmap hξ.1.1).mono
    FarFloer.Signs.openStrip_subset_triangleStrip).congr (hw.mono hsub), fun q hq => ?_⟩
  rw [hw (hsub hq)]
  exact frame_fieldCoordinates hfr ξ (FarFloer.Signs.openStrip_subset_triangleStrip hq)

omit he hinj in
/-- Every class on the strip is that of a right-hand side on the disk. -/
theorem exists_source (f : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) :
    ∃ η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z),
      f =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
        sourceClass (triangleRep Φ K (Punctured.rep ξ₀)) K η := by
  obtain ⟨hr, -, hfld⟩ := triangleRep_spec hS hp hp' hc hu hξ₀ hf
  have hfr := isFramedOn_triangle hr
  set r := triangleRep Φ K (Punctured.rep ξ₀)
  refine ⟨frameField (diskExtension u) r fun q => Punctured.unscale {0} q •
    scaleBy (conj (stripRate q))⁻¹ (frameStructure r K q) (f q), ?_⟩
  filter_upwards [ae_mem_openStrip] with q hq
  have hqt := FarFloer.Signs.openStrip_subset_triangleStrip hq
  have hA2 : frameStructure r K q * frameStructure r K q = -1 :=
    ContinuousLinearMap.ext (hfld.sq q hqt)
  have hc0 : conj (stripRate q) ≠ 0 := (map_ne_zero _).2 (stripRate_ne_zero hq)
  have h := DFunLike.congr_fun (scaleBy_mul_scaleBy hA2 (conj (stripRate q))
    (conj (stripRate q))⁻¹) (f q)
  rw [mul_inv_cancel₀ hc0] at h
  have h₁ : r.coframe q (frameField (diskExtension u) r (fun q => Punctured.unscale {0} q •
      scaleBy (conj (stripRate q))⁻¹ (frameStructure r K q) (f q)) (stripPoint q)) = _ :=
    (congrArg (r.coframe q) (frameField_stripPoint (diskExtension u) _ hqt)).trans
      (hfr.coframe_frame hqt _)
  rw [sourceClass, h₁, map_smul, smul_smul, (Punctured.scale_spec {0} q).2.2, one_smul]
  exact (h.trans (by simp [scaleBy])).symm

omit hinj in
/-- The class of a right-hand side of class `L^p` is in `L^p`. -/
theorem exists_eq_sourceClass (hinj : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x))
    {g : Lp (EuclideanSpace ℝ (Fin N)) p (endMeasure triangleVertices)}
    {η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z)}
    (hη : IsFormClass e (diskExtension u) g η) :
    ∃ f : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)),
      f =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
        sourceClass (triangleRep Φ K (Punctured.rep ξ₀)) K η := by
  obtain ⟨hr, -, hfld⟩ := triangleRep_spec hS hp hp' hc hu hξ₀ hf
  have hmap : ∀ q ∈ triangleStrip, (triangleRep Φ K (Punctured.rep ξ₀)).map q =
      diskExtension u (stripPoint q) := fun q hq => map_triangleRep_section hξ₀ hq
  have hfr := isFramedOn_triangle hr
  obtain ⟨C, hC⟩ := exists_sourceClass_le hS hp hp' hc hu hξ₀ hf he hinj
  obtain ⟨M, hM⟩ := exists_eLpNorm_endMeasure_le (F := EuclideanSpace ℝ (Fin N)) p
  have hη' : MemLp (fun z => (endScale triangleVertices z)⁻¹ •
      euclideanField e (diskExtension u) η z) p (endMeasure triangleVertices) :=
    (Lp.memLp g).ae_eq hη
  set r := triangleRep Φ K (Punctured.rep ξ₀)
  have hmem : MemLp (sourceClass r K η) p (puncturedMeasure ({0} : Finset ℝ)) := by
    refine ⟨?_, ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (ae_mem_openStrip.mono fun q hq => (hC η q hq).1) p).trans
        (mul_le_mul_right (hM fun z => (endScale triangleVertices z)⁻¹ •
          euclideanField e (diskExtension u) η z).2 _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hη'.2))⟩
    have hGi : ∀ q ∈ openStrip, Function.Injective (euclideanFrame e r q) := fun q hq =>
      (hinj _).comp (Function.LeftInverse.injective (g := r.coframe q) fun w =>
        hfr.coframe_frame (FarFloer.Signs.openStrip_subset_triangleStrip hq) w)
    obtain ⟨L, hL, hLG⟩ := exists_continuousOn_leftInverse
      ((contDiffOn_euclideanFrame hr he).continuousOn.mono
      FarFloer.Signs.openStrip_subset_triangleStrip) hGi
    have hB : ContinuousOn (fun q => (Punctured.unscale {0} q)⁻¹ •
        (scaleBy (conj (stripRate q)) (frameStructure r K q)).comp (L q)) openStrip := by
      have hrate : ContinuousOn (fun q => conj (stripRate q)) openStrip := fun q hq =>
        (Complex.continuous_conj.continuousAt.comp
          (contDiffAt_stripRate hq).continuousAt).continuousWithinAt
      have hlead : ContinuousOn (frameStructure r K) openStrip :=
        hfld.contDiffOn_lead.continuousOn.mono
        FarFloer.Signs.openStrip_subset_triangleStrip
      refine ContinuousOn.smul (ContinuousOn.inv₀ (fun q hq =>
        (contDiffAt_unscale {0} hq).continuousAt.continuousWithinAt) fun q _ h0 => ?_)
        (ContinuousOn.clm_comp (((Complex.continuous_re.comp_continuousOn hrate).smul
          continuousOn_const).add ((Complex.continuous_im.comp_continuousOn hrate).smul hlead)) hL)
      have := (Punctured.scale_spec {0} q).2.2
      rw [h0, mul_zero] at this
      exact zero_ne_one this
    have hBm : AEStronglyMeasurable _ (puncturedMeasure ({0} : Finset ℝ)) :=
      (hB.aestronglyMeasurable isOpen_openStrip.measurableSet).mono_ac
        puncturedMeasure_absolutelyContinuous
    have hs : Measurable fun q => endScale triangleVertices (stripPoint q) := by
      unfold endScale stripPoint
      fun_prop
    have hv := hs.aestronglyMeasurable.smul (aestronglyMeasurable_endMeasure_iff.1 hη'.1)
    refine (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hBm.prodMk hv)).congr ?_
    filter_upwards [ae_mem_openStrip] with q hq
    have hqt := FarFloer.Signs.openStrip_subset_triangleStrip hq
    obtain ⟨Cw, hCw, hw⟩ := exists_endScale_le
    have hl : endScale triangleVertices (stripPoint q) ≠ 0 := fun h0 => by
      have h₁ := (hw q hq).2
      rw [h0, zero_mul, mul_zero] at h₁
      have h₂ := Punctured.scale_spec {0} q
      nlinarith
    have hEF := euclideanField_stripPoint e (ξ := η) (hmap q hqt) (hfr.frame_coframe hqt _).symm
    have hval : endScale triangleVertices (stripPoint q) •
        ((endScale triangleVertices (stripPoint q))⁻¹ •
          euclideanField e (diskExtension u) η (stripPoint q)) = _ :=
      (smul_inv_smul₀ hl _).trans hEF
    refine (congrArg (fun y => (Punctured.unscale {0} q)⁻¹ •
      scaleBy (conj (stripRate q)) (frameStructure r K q) (L q y)) hval).trans ?_
    rw [hLG q hq]
    rfl
  exact ⟨hmem.toLp _, hmem.coeFn_toLp⟩

/-- **Where the linearised operator `D_u` is surjective, the equation on the strip is onto.** -/
theorem surjective_of_linearisedOperator
    (hF : (fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀).IsFredholm)
    {D : deformationSpace (d := d) p triangleVertices ![Tα, Tβ, Tγ] e (diskExtension u) →L[ℝ]
      formSpace (d := d) p triangleVertices e (diskExtension u)}
    (hD : IsLinearisedOperator K D) (h : Function.Surjective D) :
    Function.Surjective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀) := by
  obtain ⟨Θ, B, hΘB, hΘ⟩ := exists_formOperator hS hp hp' hc hu hξ₀ hf he hinj
  have : CompleteSpace (Punctured.PuncturedSections d isSpaced_zero p) :=
    Punctured.completeSpace_puncturedSections hp hp'
  have hgen : ∀ x : deformationSpace (d := d) p triangleVertices ![Tα, Tβ, Tγ] e (diskExtension u),
      x.1 ∈ {x | ∃ ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z),
        ξ ∈ deformations triangleVertices ![Tα, Tβ, Tγ] (diskExtension u) ∧
          IsSobolevClass e (diskExtension u) x ξ} →
        ∃ w, Θ (fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀ w) = (D x).1 := by
    rintro x ⟨ξ, hξ, hx⟩
    obtain ⟨w, hw, hwξ⟩ := exists_coordinates hS hp hp' hc hu hξ₀ hf hξ
    exact ⟨w, Lp.ext ((hΘ _ _ (fderiv_triangleEquation_ae_eq hS hp hp' hc hu hξ₀ hf hw hwξ)).trans
      (hD x ξ hξ hx).symm)⟩
  intro f
  obtain ⟨η, hη⟩ := exists_source hS hp hp' hc hu hξ₀ hf f
  obtain ⟨x, hx⟩ := h ⟨Θ f, η, hΘ f η hη⟩
  obtain ⟨w, hw⟩ := exists_eq_of_generators hF.isClosed_range hΘB D hgen x
  refine ⟨w, (Θ.antilipschitz_of_bound hΘB).injective (hw.trans ?_)⟩
  exact congrArg Subtype.val hx

omit he hinj in
/-- A vector field with coordinates of class `W^{1,p}` is a limit of smooth deformations. -/
theorem mem_deformationSpace
    (hF : (fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀).IsFredholm)
    (h : Function.Surjective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀))
    {E : Punctured.PuncturedSections d isSpaced_zero p →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin N)) p (endMeasure triangleVertices) ×
        Lp (ℂ →L[ℝ] EuclideanSpace ℝ (Fin N)) p (endMeasure triangleVertices)}
    (hE : ∀ (ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z))
      (w : Punctured.PuncturedSections d isSpaced_zero p),
      ContDiffOn ℝ ∞ (Punctured.rep w) openStrip →
      (∀ q ∈ openStrip, (show Fin d → ℂ from ξ (stripPoint q)) =
        (triangleRep Φ K (Punctured.rep ξ₀)).frame q (Punctured.rep w q)) →
      IsSobolevClass e (diskExtension u) (E w) ξ)
    (ν : Punctured.PuncturedSections d isSpaced_zero p) :
    E ν ∈ deformationSpace (d := d) p triangleVertices ![Tα, Tβ, Tγ] e (diskExtension u) := by
  obtain ⟨hr, -, -⟩ := triangleRep_spec hS hp hp' hc hu hξ₀ hf
  have hmap : ∀ q ∈ triangleStrip, (triangleRep Φ K (Punctured.rep ξ₀)).map q =
      diskExtension u (stripPoint q) := fun q hq => map_triangleRep_section hξ₀ hq
  have hreal := realises_triangleEquation hS hp hp' hc hf
    (exists_norm_rep_le hξ₀ hf hc.radius_pos) hF
  have : CompleteSpace (Punctured.PuncturedSections d isSpaced_zero p) :=
    Punctured.completeSpace_puncturedSections hp hp'
  set T := fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀
  set r := triangleRep Φ K (Punctured.rep ξ₀)
  obtain ⟨B', hB', hpre⟩ := T.exists_preimage_norm_le h
  have happ (n : ℕ) : ∃ g : triangleTargetSubmodule d,
      ‖triangleTargetEmb (p := p) hp' g - T ν‖ < 1 / ((n : ℝ) + 1) := by
    obtain ⟨g, hg⟩ := (denseRange_triangleTargetEmb (d := d) hp hp').exists_dist_lt (T ν)
      (Nat.one_div_pos_of_nat (n := n))
    exact ⟨g, by rwa [dist_comm, dist_eq_norm] at hg⟩
  choose g hg using happ
  choose δ hδ hδn using fun n => hpre (triangleTargetEmb (p := p) hp' (g n) - T ν)
  have hδ0 : Tendsto δ atTop (𝓝 0) := squeeze_zero_norm (fun n => (hδn n).trans
    (mul_le_mul_of_nonneg_left (hg n).le hB'.le)) (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B')
  have hlim : Tendsto (fun n => E (ν + δ n)) atTop (𝓝 (E ν)) := by
    have h₁ := (E.continuous.tendsto (ν + 0)).comp (tendsto_const_nhds.add hδ0)
    rwa [add_zero] at h₁
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim
    (Eventually.of_forall fun n => ?_)
  obtain ⟨ζ, hζ⟩ := hreal.regular (ν + δ n) (g n) (by rw [map_add, hδ, add_sub_cancel]; rfl)
  have hsol : Punctured.rep (ν + δ n) ∈ triangleSections d := by
    rw [← hζ]
    exact (rep_triangleSectionEmb hp hp' ζ).symm ▸ ζ.2
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨frameField (diskExtension u) r (Punctured.rep (ν + δ n)),
      frameField_mem_deformations hr hu.1 hmap hsol,
      hE _ _ (hsol.1.2.1.mono FarFloer.Signs.openStrip_subset_triangleStrip) fun q hq =>
        frameField_stripPoint _ _ (FarFloer.Signs.openStrip_subset_triangleStrip hq)⟩)

/-- **Along a regular triangle the linearised operator `D_u` exists and is surjective.** -/
theorem exists_linearisedOperator
    (hF : (fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀).IsFredholm)
    (h : Function.Surjective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀)) :
    ∃ D : deformationSpace (d := d) p triangleVertices ![Tα, Tβ, Tγ] e (diskExtension u) →L[ℝ]
        formSpace (d := d) p triangleVertices e (diskExtension u),
      IsLinearisedOperator K D ∧ Function.Surjective D := by
  obtain ⟨E, B, hEB, hE⟩ := exists_fieldOperator hS hp hp' hc hu hξ₀ hf he hinj
  obtain ⟨Θ, -, -, hΘ⟩ := exists_formOperator hS hp hp' hc hu hξ₀ hf he hinj
  have : CompleteSpace (Punctured.PuncturedSections d isSpaced_zero p) :=
    Punctured.completeSpace_puncturedSections hp hp'
  have hgen {x ξ} (hξ : ξ ∈ deformations triangleVertices ![Tα, Tβ, Tγ] (diskExtension u))
      (hx : IsSobolevClass e (diskExtension u) x ξ) : ∃ w, E w = x ∧
        IsFormClass e (diskExtension u) (Θ (fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀ w))
          (linearization K (diskExtension u) ξ) := by
    obtain ⟨w, hw, hwξ⟩ := exists_coordinates hS hp hp' hc hu hξ₀ hf hξ
    obtain ⟨h₁, h₂⟩ := hE ξ w hw hwξ
    exact ⟨w, Prod.ext (Lp.ext (h₁.trans hx.1.symm)) (Lp.ext (h₂.trans hx.2.symm)),
      hΘ _ _ (fderiv_triangleEquation_ae_eq hS hp hp' hc hu hξ₀ hf hw hwξ)⟩
  have hle : ∀ x ∈ deformationSpace (d := d) p triangleVertices ![Tα, Tβ, Tγ] e (diskExtension u),
      ∃ w, E w = x := fun x hx => by
    refine (Submodule.topologicalClosure_minimal (t := E.range) _ (Submodule.span_le.2 ?_)
      ((E.antilipschitz_of_bound hEB).isClosed_range E.uniformContinuous)) hx
    rintro y ⟨ξ, hξ, hy⟩
    exact (hgen hξ hy).imp fun w hw => hw.1
  obtain ⟨D, hD⟩ := exists_operator_of_coordinates hEB
    (Θ.comp (fderiv ℝ (triangleEquation (p := p) Φ K) ξ₀)) hle
    (W := formSpace (d := d) p triangleVertices e (diskExtension u)) fun w =>
      (exists_source hS hp hp' hc hu hξ₀ hf _).imp fun η hη => hΘ _ η hη
  refine ⟨D, fun x ξ hξ hx => ?_, fun ⟨g, η, hη⟩ => ?_⟩
  · obtain ⟨w, hw, hwξ⟩ := hgen hξ hx
    rw [hD x w hw]
    exact hwξ
  · obtain ⟨f, hfη⟩ := exists_eq_sourceClass hS hp hp' hc hu hξ₀ hf he hinj hη
    obtain ⟨ν, rfl⟩ := h f
    refine ⟨⟨E ν, mem_deformationSpace hS hp hp' hc hu hξ₀ hf hF h hE ν⟩,
      Subtype.ext ((hD _ ν rfl).trans (Lp.ext ?_))⟩
    exact (hΘ _ _ hfη).trans hη.symm

end Published2.Links.HolomorphicPolygon

end
