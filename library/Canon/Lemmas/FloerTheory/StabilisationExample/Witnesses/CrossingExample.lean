/-
A stabilisation datum at a point of a bigon, crossed once by a disc of index one.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.Lemmas.FloerTheory.SphereCircleClasses
import Canon.Lemmas.FloerTheory.StabilisationExample.Witnesses.BigonDiscs
import Canon.Lemmas.FloerAnalysis.Naturality.Plumbing
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Models.FloerAnalysis.SineBigonDifferential
import Canon.Models.FloerAnalysis.SineBigonGrading
import Canon.Models.FloerAnalysis.SphereCircleFingerData

/-!
# A point in general position that is crossed

On the diagram of genus one of `S² × S¹` whose circles meet twice every disc of index one runs
from the crossing at the angle `0` to the one at `π`.  A marked point of the upper bigon is then
in general position for every `Spin^c` structure and the complex structure, and the holomorphic
disc of the bigon crosses it once, positively: its multiplicity there and that of its class is one.

## Main results

* `FloerTheory.CrossingExample.exists_chart`: a small disc chart about a point of the torus.
* `FloerTheory.CrossingExample.exists_datum`: a datum at a point in the upper bigon.
* `FloerTheory.CrossingExample.isGeneralPosition`: its point is in general position.
* `FloerTheory.CrossingExample.exists_crossed`: a disc of index one crosses it once.
-/

open scoped Manifold ContDiff Real Topology
open Metric Set Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.SineBigon (single wave shape startGenerator finishGenerator)
open FloerAnalysis.SphereCircleFinger (lowerCurve upperCurve half)
open HeegaardFloer.SphereCircleModel (Space)

noncomputable section

namespace FloerTheory.CrossingExample

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The product of the sphere and the circle, based on the Heegaard torus outside the bigons. -/
abbrev manifold : BasedThreeManifold where
  carrier := Space
  connectedSpace := SphereCircleClasses.connectedSpace
  orientation := SphereCircleModel.orientation
  basepoint := SphereCircleFinger.inclusion SphereCircleFinger.torusBasepoint

/-- The diagram of genus one whose circles meet twice, based outside the bigons. -/
abbrev diagram : AnalyticDiagram manifold.orientation :=
  SphereCircleFinger.diagram SphereCircleFinger.inclusion_torusBasepoint_mem

/-- The complex structure as a path. -/
abbrev path : diagram.StructurePath := fun _ => complexStructure diagram.SymProduct

/-- The complex structure is nearly symmetric for the data of the diagram. -/
theorem isNearlySymmetric_path :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk diagram.nearDiagonal diagram.metric path :=
  ComplexStructurePath.isNearlySymmetricPathFor_smul_I
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact absurd (fun i j _ => Subsingleton.elim (α := Fin 1) i j) hp) _

/-- The circles of the diagram are the meridian and the sine wave. -/
theorem range_comp_lowerCurve : range ∘ lowerCurve = range ∘ TorusSlopes.flat := funext fun k =>
  (Equiv.mulRight half).surjective.range_comp (TorusSlopes.flat k)

/-- The upper circle is the sine wave. -/
theorem range_comp_upperCurve : range ∘ upperCurve = range ∘ wave 1 := funext fun k =>
  (Equiv.mulRight half).surjective.range_comp (wave 1 k)

/-- A point of the open bigon lies over `(0, π)`, strictly between the axis and the sine. -/
theorem exists_coordinates {q : AngleTorus} (hq : q ∈ shape '' ball 0 1) :
    ∃ x y : ℝ, x ∈ Ioo 0 π ∧ y ∈ Ioo 0 (Real.sin x) ∧
      q = AngleTorus.proj (x + y * Complex.I) := by
  obtain ⟨z, hz, rfl⟩ := hq
  have hz' := mem_ball_zero_iff.1 hz
  obtain ⟨h0, h1⟩ := SineBigon.height_mem hz'.le
  have hoff := SineBigon.shape_mem_offCurves hz'
  have hy0 : SineBigon.height z ≠ 0 := fun e => hoff (Or.inl (mem_iUnion.2 ⟨0,
    SineBigon.mem_range_flat.2 (by rw [SineBigon.shape_eq, e, Circle.exp_zero]; rfl)⟩))
  have hy1 : SineBigon.height z ≠ Real.sin (SineBigon.angle z) := fun e =>
    hoff (Or.inr (mem_iUnion.2 ⟨0, SineBigon.mem_range_wave.2 (by
      rw [SineBigon.shape_eq]
      show Circle.exp _ = Circle.exp ((Circle.exp (SineBigon.angle z) : ℂ).im)
      rw [e, Circle.coe_exp, Complex.exp_ofReal_mul_I_im])⟩))
  obtain ⟨hi1, hi2⟩ := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz')
  refine ⟨SineBigon.angle z, SineBigon.height z,
    ⟨?_, ?_⟩, ⟨lt_of_le_of_ne h0 hy0.symm, lt_of_le_of_ne h1 hy1⟩, rfl⟩ <;>
  · unfold SineBigon.angle
    nlinarith [Real.pi_pos]

/-- A marked point lies in the open upper bigon. -/
theorem exists_marked : ∃ b ∈ diagram.marked, b ∈ shape '' ball 0 1 := by
  have hsub : ∀ q, q ∉ (⋃ k, range (TorusSlopes.flat k) ∪ range (wave 1 k)) →
      q ∈ shape '' ball 0 1 ∪ (shape '' closedBall 0 1)ᶜ := by
    intro q hq
    by_cases h : q ∈ shape '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := h
      refine Or.inl ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h1 => ?_),
        rfl⟩
      rcases le_total 0 z.re with hre | hre
      · obtain ⟨t, ht, he⟩ := ModelDisk.exists_circlePt_of_re_nonneg (z := ⟨z, hz⟩) h1 hre
        exact hq (mem_iUnion.2 ⟨0, Or.inl (SineBigon.shape_mem_flat
          ⟨t, ht, (congrArg Subtype.val he).symm⟩)⟩)
      · obtain ⟨t, ht, he⟩ := ModelDisk.exists_circlePt_of_re_nonpos (z := ⟨z, hz⟩) h1 hre
        exact hq (mem_iUnion.2 ⟨0, Or.inr (SineBigon.shape_mem_wave
          ⟨t, by rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring]; exact ht,
            (congrArg Subtype.val he).symm⟩)⟩)
    · exact Or.inr h
  have hc : shape 0 ∉ ⋃ k, range (TorusSlopes.flat k) ∪ range (wave 1 k) := by
    intro h
    obtain ⟨k, h | h⟩ := mem_iUnion.1 h <;>
    · refine SineBigon.shape_mem_offCurves (z := 0) (by simp) ?_
      first
        | exact Or.inl (mem_iUnion.2 ⟨k, h⟩)
        | exact Or.inr (mem_iUnion.2 ⟨k, h⟩)
  have hmeets : MeetsEveryRegion (range ∘ TorusSlopes.flat) (range ∘ wave 1) diagram.marked := by
    rw [← range_comp_lowerCurve, ← range_comp_upperCurve]
    exact diagram.meetsEveryRegion
  obtain ⟨b, hb, hbc⟩ := hmeets (shape 0) hc
  refine ⟨b, hb, ?_⟩
  refine (isPreconnected_connectedComponentIn).subset_left_of_subset_union
    SineBigon.isOpen_shape_ball
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      SineBigon.continuousOn_shape).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
    (fun q hq => hsub q (connectedComponentIn_subset _ _ hq))
    ⟨shape 0, mem_connectedComponentIn hc, mem_image_of_mem _ (mem_ball_self one_pos)⟩ hbc

/-- In every neighbourhood of a point of the torus a chart has its closed unit disc about it. -/
theorem exists_chart {b : AngleTorus} {U : Set AngleTorus} (hU : IsOpen U) (hb : b ∈ U) :
    ∃ c : OpenPartialHomeomorph AngleTorus ℂ, c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω AngleTorus ∧
      closedBall 0 1 ⊆ c.target ∧ c.symm 0 = b ∧ c.symm '' closedBall 0 1 ⊆ U := by
  set e := chartAt ℂ b
  have h0 : e b = 0 := by
    rw [show e = AngleTorus.chart b from rfl, AngleTorus.chart_apply, AngleTorus.angleChart_apply,
      AngleTorus.angleChart_apply]
    simp
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hU) 0
    ⟨h0 ▸ e.map_source (mem_chart_source ℂ b), by
      show e.symm 0 ∈ U
      rw [← h0, e.left_inv (mem_chart_source ℂ b)]
      exact hb⟩
  have hR : ((2 / ρ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 / ρ : ℝ) ≠ 0)
  set c : OpenPartialHomeomorph AngleTorus ℂ :=
    e ≫ₕ (Homeomorph.mulLeft₀ ((2 / ρ : ℝ) : ℂ) hR).toOpenPartialHomeomorph
  have hsmall : ∀ z ∈ closedBall (0 : ℂ) 1, ((2 / ρ : ℝ) : ℂ)⁻¹ * z ∈ ball (0 : ℂ) ρ := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_div]
    calc ρ / 2 * ‖z‖ ≤ ρ / 2 * 1 := by gcongr; exact mem_closedBall_zero_iff.1 hz
      _ < ρ := by linarith
  refine ⟨c, Manifold.trans_mem_maximalAtlas_of_mem_groupoid (IsManifold.chart_mem_maximalAtlas b)
    ?_, fun z hz => ⟨trivial, (hsub (hsmall z hz)).1⟩, ?_, ?_⟩
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨(contDiff_const.mul contDiff_id).contDiffOn, (contDiff_const.mul contDiff_id).contDiffOn⟩
  · show e.symm (((2 / ρ : ℝ) : ℂ)⁻¹ * 0) = b
    rw [mul_zero, ← h0, e.left_inv (mem_chart_source ℂ b)]
  · rintro _ ⟨z, hz, rfl⟩
    exact (hsub (hsmall z hz)).2

/-- **A datum at a point of the upper bigon.** -/
theorem exists_datum : ∃ K : StabilisationDatum diagram path,
    K.chart.symm 0 ∈ shape '' ball 0 1 := by
  obtain ⟨b, hbm, hbs⟩ := exists_marked
  have hV := diagram.exists_isNearlySymmetric.choose_spec.1.2.2
  set U : Set AngleTorus := shape '' ball 0 1 ∩
    (fun q : AngleTorus => SymmetricProductSpace.mk fun _ : Fin 1 => q) ⁻¹' diagram.nearDiagonal
  have hU : IsOpen U := SineBigon.isOpen_shape_ball.inter
    (hV.1.preimage ((map_continuous SymmetricProductSpace.mk).comp
      (continuous_pi fun _ => continuous_id)))
  obtain ⟨c, hcm, hct, hc0, hcU⟩ := exists_chart hU
    ⟨hbs, hV.2.2.1 ⟨fun _ => b, ⟨(0 : Fin 1), hbm⟩, rfl⟩⟩
  have hdis : Disjoint (c.symm '' closedBall 0 1)
      ((⋃ i, range (diagram.lower i)) ∪ (⋃ i, range (diagram.upper i)) ∪ {diagram.basepoint}) := by
    rw [disjoint_left]
    intro q hq h
    obtain ⟨z, hz, rfl⟩ := (hcU hq).1
    rcases h with (h | h) | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact SineBigon.shape_mem_offCurves (mem_ball_zero_iff.1 hz)
        (Or.inl (mem_iUnion.2 ⟨i, (congrFun range_comp_lowerCurve i).le hi⟩))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact SineBigon.shape_mem_offCurves (mem_ball_zero_iff.1 hz)
        (Or.inr (mem_iUnion.2 ⟨i, (congrFun range_comp_upperCurve i).le hi⟩))
    · obtain ⟨hh0, hh1⟩ := SineBigon.height_mem_Icc (mem_ball_zero_iff.1 hz).le
      replace h : AngleTorus.mk (Circle.exp (SineBigon.angle z)) (Circle.exp (SineBigon.height z)) =
          AngleTorus.mk half half := (SineBigon.shape_eq z).symm.trans h
      refine GenusOneDiagrams.exp_ne_exp (x := SineBigon.height z) (y := π)
        (by linarith [Real.pi_gt_three]) ?_ (congrArg Prod.snd h)
      rw [abs_of_nonpos (by linarith [Real.pi_gt_three])]
      linarith [Real.pi_gt_three]
  have hsum : ∀ ε : Ioo (0 : ℝ) (1 / 4), ∃ (A : Type) (_ : TopologicalSpace A)
      (_ : ChartedSpace ℂ A) (_ : RiemannSurface A) (_ : Nonempty A)
      (e₁ : OpenPartialHomeomorph AngleTorus A) (e₂ : OpenPartialHomeomorph AngleTorus A),
      IsPlumbing c StabilisationExample.torusCoordinate ε.1 e₁ e₂ := fun ε =>
    exists_neckSum hcm (IsManifold.chart_mem_maximalAtlas (AngleTorus.mk 1 1)) hct
      StabilisationExample.closedBall_subset_target ε.2.1 (by linarith [ε.2.2])
  choose A hA₁ hA₂ hA₃ hA₄ e₁ e₂ he using hsum
  refine ⟨{
    chart := c
    chart_mem := hcm
    closedBall_subset := hct
    disjoint_disc := hdis
    mem_nearDiagonal := fun p ⟨k, hk⟩ => ?_
    Torus := AngleTorus
    topology := inferInstanceAs (TopologicalSpace AngleTorus)
    chartedSpace := inferInstanceAs (ChartedSpace ℂ AngleTorus)
    riemannSurface := inferInstanceAs (RiemannSurface AngleTorus)
    isOfType := Surface.isOfType_torus
    lowerCircle := StabilisationExample.newLower
    upperCircle := StabilisationExample.newUpper
    isSmoothEmbedding_lowerCircle := TorusCircles.isSmoothEmbedding_meridianCurve _ _
    isSmoothEmbedding_upperCircle := TorusCircles.isSmoothEmbedding_longitudeCurve _ _
    crossing := AngleTorus.mk (Circle.exp π) (Circle.exp π)
    inter_eq := StabilisationExample.range_newLower_inter_range_newUpper
    positive := fun s t _ => ?_
    torusChart := StabilisationExample.torusCoordinate
    torusChart_mem := IsManifold.chart_mem_maximalAtlas (AngleTorus.mk 1 1)
    closedBall_subset_torusChart := StabilisationExample.closedBall_subset_target
    disjoint_torusDisc := StabilisationExample.disjoint_disc_circles
    interp := fun _ => path
    contMDiffOn_interp := ((ComplexStructurePath.contMDiff_tangent_smul_I
      (X := diagram.SymProduct)).comp contMDiff_snd).contMDiffOn
    isNearlySymmetric_interp := fun _ => isNearlySymmetric_path
    interp_of_one_le := fun _ _ _ _ => rfl
    interp_of_le_half := fun _ _ _ _ => rfl
    ConnectedSum := A
    sumTopology := hA₁
    sumChartedSpace := hA₂
    sumRiemannSurface := hA₃
    nonemptyConnectedSum := hA₄
    oldPart := e₁
    newPart := e₂
    isPlumbing := he
    path := fun ε =>
      let _ := hA₁ ε
      let _ := hA₂ ε
      have := hA₃ ε
      have := hA₄ ε
      fun _ => complexStructure (SymmetricProductSpace (A ε) (diagram.genus + 1))
    isJoinedPath := fun ε => ?_ }, hc0.symm ▸ hbs⟩
  · obtain ⟨-, h⟩ := hcU hk
    have e : p = fun _ : Fin 1 => p k := funext fun i =>
      congrArg p (Subsingleton.elim (α := Fin 1) i k)
    rw [e]
    exact h
  · rw [StabilisationExample.newLower, StabilisationExample.newUpper,
      TorusCircles.velocity_meridianCurve, TorusCircles.velocity_longitudeCurve]
    simp
  · let _ := hA₁ ε
    let _ := hA₂ ε
    have := hA₃ ε
    have := hA₄ ε
    have hε : (ε : ℝ) < 1 := by linarith [ε.2.2]
    exact ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, fun _ _ =>
      ⟨fun p _ σ hp hy _ _ u hv => mfderiv_mk_joined_I (he ε).2.2.1 (he ε).2.2.2.1 σ
        (fun i j _ => Subsingleton.elim (α := Fin 1) i j)
        (fun k => mem_source_of_notMem_disc (he ε).1 ε.2.1 hε (hp k))
        (mem_source_of_notMem_disc (he ε).2.1 ε.2.1 hε hy) u hv, fun _ _ _ => rfl⟩⟩

variable (K : StabilisationDatum diagram path)

/-- **The point is in general position** for every structure: each disc of index one crosses it
transversally, if at all. -/
theorem isGeneralPosition (hK : K.chart.symm 0 ∈ shape '' ball 0 1)
    (s : Manifold.VectorFieldClass (𝓡 3) manifold.carrier) : K.IsGeneralPosition s := by
  obtain ⟨x₀, y₀, hx₀, hy₀, hσ⟩ := exists_coordinates hK
  suffices key : ∀ (a b : Fin 1 → Set AngleTorus) (x y : SymmetricProductSpace AngleTorus 1),
      a = range ∘ TorusSlopes.flat → b = range ∘ wave 1 →
      x ∈ torus a ∩ torus b → y ∈ torus a ∩ torus b →
      ∀ φ : WhitneyClass (torus a) (torus b) x y,
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 1) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) (torus a) (torus b) x y φ,
      ∀ ζ ∈ closedBall (0 : ℂ) 1,
        (∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = K.chart.symm 0) →
        ∃ ε : ℤ, IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ ε from
    fun x y => key _ _ _ _ range_comp_lowerCurve range_comp_upperCurve x.1.2 y.1.2
  rintro _ _ x y rfl rfl hx hy φ hφ u ⟨-, hW, -, hhol⟩ ζ hζ ⟨p, hp, k, hk⟩
  have hone := (SineBigon.isMaslovIndex_iff_height ⟨x, hx⟩ ⟨y, hy⟩ φ 1).1 ((hφ 1).2 rfl)
  have hxy : x = startGenerator.1 ∧ y = finishGenerator.1 := by
    rcases SineBigon.eq_upperGen_or_eq_lowerGen ⟨x, hx⟩ with e | e <;>
      rcases SineBigon.eq_upperGen_or_eq_lowerGen ⟨y, hy⟩ with e' | e' <;>
      rw [e, e'] at hone <;>
      simp [SineBigon.crossingHeight_upperGen, SineBigon.crossingHeight_lowerGen] at hone
    exact ⟨congrArg Subtype.val e, congrArg Subtype.val e'⟩
  obtain ⟨rfl, rfl⟩ := hxy
  have hmeet : diskExtension u ζ = single (AngleTorus.proj (x₀ + y₀ * Complex.I)) := by
    rw [← hp, ← hσ, ← hk]
    exact congrArg SymmetricProductSpace.mk (funext fun i => congrArg p (Subsingleton.elim i k))
  refine ⟨1, ?_⟩
  exact (congrArg (fun q => IsTransverseCrossing SymmetricProductSpace.mk q u ζ 1) hσ).mpr
    (BigonDiscs.isTransverseCrossing_bigon (fun _ _ _ => rfl) hW hhol hx₀ hy₀ hζ hmeet).1

/-- The class of the bigon has multiplicity one at each point of the bigon. -/
theorem hasClassMultiplicity_bigon {q : AngleTorus} (hq : q ∈ shape '' ball 0 1) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ TorusSlopes.flat) (range ∘ wave 1) q
      SineBigon.bigonClass n ↔ n = 1 := by
  obtain ⟨f, hf, hf₁, -⟩ := SineBigon.exists_domain
  have hoff : q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1) := by
    obtain ⟨z, hz, rfl⟩ := hq
    exact SineBigon.shape_mem_offCurves (mem_ball_zero_iff.1 hz)
  exact (hf q hoff n).trans (by rw [hf₁ q hoff hq])

/-- **The point is crossed.**  Between two generators a class of index one has multiplicity one at
the point and a holomorphic disc that meets its divisor at one interior point, transversally and
with sign `+1`, and with no other sign. -/
theorem exists_crossed (hK : K.chart.symm 0 ∈ shape '' ball 0 1) :
    ∃ (x y : diagram.Generator)
      (φ : WhitneyClass (torus (range ∘ diagram.lower)) (torus (range ∘ diagram.upper)) x.1 y.1),
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ diagram.lower)
        (range ∘ diagram.upper) φ μ ↔ μ = 1) ∧
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ diagram.lower)
        (range ∘ diagram.upper) (K.chart.symm 0) φ 1 ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin (diagram.genus + 1 - 1) → ℂ) path
          (torus (range ∘ diagram.lower)) (torus (range ∘ diagram.upper)) x.1 y.1 φ,
        HasMultiplicity SymmetricProductSpace.mk (K.chart.symm 0) u 1 ∧
        ∃ ζ : ℂ, ‖ζ‖ < 1 ∧
          (∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = K.chart.symm 0) ∧
          IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ 1 ∧
          ¬ IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ (-1) := by
  suffices key : ∀ (a b : Fin 1 → Set AngleTorus),
      a = range ∘ TorusSlopes.flat → b = range ∘ wave 1 →
      ∃ (x y : ↥(torus a ∩ torus b)) (φ : WhitneyClass (torus a) (torus b) x.1 y.1),
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 1) ∧
      HasClassMultiplicity SymmetricProductSpace.mk a b (K.chart.symm 0) φ 1 ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ)
          (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) (torus a) (torus b)
          x.1 y.1 φ,
        HasMultiplicity SymmetricProductSpace.mk (K.chart.symm 0) u 1 ∧
        ∃ ζ : ℂ, ‖ζ‖ < 1 ∧
          (∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = K.chart.symm 0) ∧
          IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ 1 ∧
          ¬ IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ (-1) from
    key _ _ range_comp_lowerCurve range_comp_upperCurve
  rintro _ _ rfl rfl
  obtain ⟨x₀, y₀, hx₀, hy₀, hσ⟩ := exists_coordinates hK
  obtain ⟨O, hO⟩ := Set.nonempty_of_ncard_ne_zero
    (SineBigon.ncard_unparametrizedModuli_bigonClass.trans_ne one_ne_zero)
  obtain ⟨v, hv, -⟩ := hO
  obtain ⟨hJ, hW, hclass, hhol⟩ := hv
  have hmult := (hasClassMultiplicity_bigon hK 1).2 rfl
  -- a disc that missed the point would have multiplicity zero there
  obtain ⟨ζ, hζ, hmeet⟩ : ∃ ζ ∈ closedBall (0 : ℂ) 1,
      ∃ p, SymmetricProductSpace.mk p = diskExtension v ζ ∧ ∃ k, p k = K.chart.symm 0 := by
    by_contra hne
    push Not at hne
    refine one_ne_zero ((hasClassMultiplicity_bigon hK 0).1 ⟨v, hW, hclass, ∅, fun _ => 0,
      fun z hz => iff_of_false ?_ (by simp), by simp, by simp⟩).symm
    rintro ⟨p, hp, k, hk⟩
    exact hne z hz p hp k hk
  have hsingle : ∀ {z : ℂ}, (∃ p, SymmetricProductSpace.mk p = diskExtension v z ∧
      ∃ k, p k = K.chart.symm 0) →
      diskExtension v z = single (AngleTorus.proj (x₀ + y₀ * Complex.I)) := by
    rintro z ⟨p, hp, k, hk⟩
    rw [← hp, ← hσ, ← hk]
    exact congrArg SymmetricProductSpace.mk (funext fun i => congrArg p (Subsingleton.elim i k))
  obtain ⟨htc, hζ1, huniq⟩ := BigonDiscs.isTransverseCrossing_bigon
    (fun _ _ _ => rfl) hW hhol hx₀ hy₀ hζ (hsingle hmeet)
  rw [← hσ] at htc
  refine ⟨⟨startGenerator.1, startGenerator.2⟩, ⟨finishGenerator.1, finishGenerator.2⟩,
    SineBigon.bigonClass, SineBigon.isMaslovIndex_bigonClass_iff, hmult, v,
    ⟨hJ, hW, hclass, hhol⟩, ⟨{ζ}, fun _ => 1, fun z hz => ?_, fun z hz => ?_, by simp⟩,
    ζ, hζ1, hmeet, htc, fun hneg => ?_⟩
  · rw [Finset.mem_singleton]
    exact ⟨fun h => huniq z hz (hsingle h), fun h => h ▸ hmeet⟩
  · rw [Finset.mem_singleton] at hz
    exact hz ▸ ⟨hζ1, htc⟩
  · obtain ⟨-, r, L, -, -, hev, hL, -, hdet⟩ := hneg
    obtain ⟨-, r', L', -, -, hev', hL', -, hdet'⟩ := htc
    have he : r =ᶠ[𝓝 ζ] r' := by
      filter_upwards [hev, hev'] with z ⟨p, hp, k, hk⟩ ⟨p', hp', k', hk'⟩
      rw [← hk, ← hk', TorusModel.mk_injective (hp.trans hp'.symm), Subsingleton.elim k k']
    have : L = L' := hL.unique (hL'.congr_of_eventuallyEq (he.fun_comp _))
    rw [this] at hdet
    push_cast at hdet hdet'
    linarith

end FloerTheory.CrossingExample
