/-
A point in general position on a diagram of the three-sphere, crossed by a disc of index one.
-/
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.Vertex
import Canon.Lemmas.FloerTheory.StabilisationExample.Witnesses.CrossingExample
import Canon.Models.FurtherTheory.TrefoilDiagram.Count

/-!
# General position on the two waves

On the diagram of genus one of the three-sphere given by two waves all three generators have the
one `Spin^c` structure.  A class of index one runs from the middle crossing to an outer one and is
the class of a lens.  A point inside the lens off the basepoint is missed by the discs of the other
lens and, for the complex structure, crossed by those of its own lens exactly once, transversally
and with the sign `+1`, as these are translates of one embedded disc.

## Main results

* `FloerTheory.LensCrossing.exists_datum`: a datum at a point inside the lens.
* `FloerTheory.LensCrossing.hasMultiplicity_of_mem_moduliSpace`: the discs of the lens cross it once.
* `FloerTheory.LensCrossing.exists_isGeneralPosition_crossed`: it is in general position and crossed.
-/

open scoped Manifold ContDiff Real Topology
open Complex Metric Set Filter HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
open FurtherTheory.TrefoilDiagram
open FloerTheory.GenusOneExample (analyticDiagram analyticData analyticData_marked basedSphere)

noncomputable section

namespace FloerTheory.LensCrossing

/-- The complex structure as a path. -/
abbrev path : analyticDiagram.StructurePath := fun _ => complexStructure analyticDiagram.SymProduct

/-- The complex structure is nearly symmetric for the data of the diagram. -/
theorem isNearlySymmetric_path :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk analyticDiagram.nearDiagonal
      analyticDiagram.metric path :=
  ComplexStructurePath.isNearlySymmetricPathFor_smul_I
    (by
      rintro _ ⟨p, hp, rfl⟩
      exact absurd (fun i j _ => Subsingleton.elim (α := Fin 1) i j) hp) _

/-- The open lens is open. -/
theorem isOpen_lens : IsOpen (lens (-1) '' ball 0 1) := by
  obtain ⟨C, -, h⟩ := exists_lensChart (s := -1) (by norm_num)
  exact h ▸ C.isOpen_image

/-- An interior point of the second lens is outside the first one. -/
theorem notMem_lens_one {q : AngleTorus} (hq : q ∈ lens (-1) '' ball 0 1) :
    q ∉ lens 1 '' closedBall 0 1 := by
  obtain ⟨z, hz, rfl⟩ := hq
  rintro ⟨w, hw, hwz⟩
  have hz' := mem_ball_zero_iff.1 hz
  obtain ⟨hP, hQ⟩ := abs_coord_lt (s := -1) (by norm_num) hz'.le
  obtain ⟨h1, -⟩ := eq_of_lens_eq (s := 1) (by norm_num) (mem_closedBall_zero_iff.1 hw)
    (x := -(-1 * lensP z)) (y := -1 * lensQ z) (by rw [abs_neg]; linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) hwz
  have hw0 := (lens_mem_Icc (mem_closedBall_zero_iff.1 hw)).1.1
  have him : -1 < z.im := (abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz')).1
  have hb : 0 < lensBase z := by
    unfold lensBase
    exact mul_pos sigma_pos (by linarith)
  have := (lens_bounds hz'.le).1.1
  linarith

/-- A marked point lies inside the lens off the basepoint. -/
theorem exists_marked : ∃ b ∈ analyticDiagram.marked, b ∈ lens (-1) '' ball 0 1 :=
  ⟨zPoint, (analyticData_marked.symm ▸ Or.inr (Or.inl rfl) :
    zPoint ∈ analyticData.marked), zPoint_mem_lens⟩

/-- **A datum at a point inside the lens.** -/
theorem exists_datum : ∃ K : StabilisationDatum (X := basedSphere) analyticDiagram path,
    K.chart.symm 0 ∈ lens (-1) '' ball 0 1 := by
  obtain ⟨b, hbm, hbs⟩ := exists_marked
  have hV := analyticDiagram.exists_isNearlySymmetric.choose_spec.1.2.2
  set U : Set AngleTorus := lens (-1) '' ball 0 1 ∩
    (fun q : AngleTorus => SymmetricProductSpace.mk fun _ : Fin 1 => q) ⁻¹'
      analyticDiagram.nearDiagonal
  have hU : IsOpen U := isOpen_lens.inter
    (hV.1.preimage ((map_continuous SymmetricProductSpace.mk).comp
      (continuous_pi fun _ => continuous_id)))
  obtain ⟨c, hcm, hct, hc0, hcU⟩ := CrossingExample.exists_chart hU
    ⟨hbs, hV.2.2.1 ⟨fun _ => b, ⟨(0 : Fin 1), hbm⟩, rfl⟩⟩
  have hdis : Disjoint (c.symm '' closedBall 0 1)
      ((⋃ i, range (analyticDiagram.lower i)) ∪ (⋃ i, range (analyticDiagram.upper i)) ∪
        {analyticDiagram.basepoint}) := by
    rw [disjoint_left]
    intro q hq h
    obtain ⟨z, hz, rfl⟩ := (hcU hq).1
    rcases h with h | h
    · exact lens_mem_offCurves (by norm_num) (mem_ball_zero_iff.1 hz) h
    · exact wPoint_notMem_lens ⟨z, ball_subset_closedBall hz, h⟩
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
      (X := analyticDiagram.SymProduct)).comp contMDiff_snd).contMDiffOn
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
      fun _ => complexStructure (SymmetricProductSpace (A ε) (analyticDiagram.genus + 1))
    isJoinedPath := fun ε => ?_ }, (hcU ⟨0, mem_closedBall_self zero_le_one, rfl⟩).1⟩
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

/-- The derivative of a translation of the strip is nonzero in the open disc. -/
theorem exists_hasDerivAt_translation {c : ℝ} (hc : |c| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ k, k ≠ 0 ∧ HasDerivAt (diskTranslationFun c) k z := by
  have hne := one_add_I_mul_ne_zero hc hz
  have h := ((hasDerivAt_id z).sub_const (Complex.I * c)).div
    (((hasDerivAt_id z).const_mul (Complex.I * c)).const_add 1) hne
  refine ⟨_, ?_, h⟩
  refine div_ne_zero ?_ (pow_ne_zero 2 hne)
  have : (1 : ℂ) * (1 + Complex.I * c * id z) - (id z - Complex.I * c) * (Complex.I * c * 1) =
      ((1 - c ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination ((c : ℂ) ^ 2) * Complex.I_mul_I
  rw [this]
  exact_mod_cast (show (1 - c ^ 2 : ℝ) ≠ 0 by nlinarith [abs_lt.1 hc])

/-- **The discs of the lens cross each of its interior points once.** -/
theorem hasMultiplicity_of_mem_moduliSpace {q : AngleTorus} (hq : q ∈ lens (-1) '' ball 0 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI (torus (range ∘ lowerCurve))
      (torus (range ∘ upperCurve)) (gen 1).1 (gen 2).1 freeClass) :
    HasMultiplicity SymmetricProductSpace.mk q u 1 ∧ ∃ z₀ : ℂ, ‖z₀‖ < 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        (∃ p, SymmetricProductSpace.mk p = diskExtension u z ∧ ∃ k, p k = q) ↔ z = z₀ := by
  obtain ⟨f₀, hf, hf₁, hf₀⟩ := exists_domain_lens (s := -1) (by norm_num) lens_neg_one_I
  obtain ⟨M, hball, hclosed⟩ := exists_bigonModel hf hf₁ hf₀
  obtain ⟨u₀, -, -, -, hO, g, hg, hpts⟩ := NICE.exists_singleton_bigon M
    (NICE.isClosed_circles (Cells.cellPair diagram) false)
    (NICE.isClosed_circles (Cells.cellPair diagram) true)
    (NICE.pairwise_disjoint_circles (Cells.cellPair diagram) false)
    (NICE.pairwise_disjoint_circles (Cells.cellPair diagram) true)
    (Cells.CurvePair.dense_off (P := Cells.cellPair diagram))
    (fun p hp h => hf₁ p hp (hball ▸ h)) (fun p hp h => hf₀ p hp (hclosed ▸ h))
  have hmem : u ∈ {v | IsTranslate u₀ v} := by
    have h : {v | IsTranslate u v} ∈ ({{v | IsTranslate u₀ v}} :
        Set (Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1))) :=
      hO ▸ mem_iUnion₂.2 ⟨freeClass, hf, ⟨u, hu, rfl⟩⟩
    exact (Set.mem_singleton_iff.1 h) ▸ IsTranslate.refl u
  obtain ⟨c, hc, rfl⟩ := IsTranslate.exists_eq_comp_diskTranslation hmem
  obtain ⟨ζ₀, hζ₀, rfl⟩ := hball.symm ▸ hq
  obtain ⟨w₀, hw₀, hgw, honly, k, hk, hgd⟩ :=
    hg.exists_preimage M.lt M.lt' (mem_ball_zero_iff.1 hζ₀)
  have hc' : |-c| < 1 := by rwa [abs_neg]
  set z₀ : closedBall (0 : ℂ) 1 := diskTranslation (-c) hc'
    ⟨w₀, mem_closedBall_zero_iff.2 hw₀.le⟩
  have hz₀ : ‖(z₀ : ℂ)‖ < 1 := norm_diskTranslationFun_lt hc' hw₀
  have hτ : diskTranslation c hc z₀ = ⟨w₀, mem_closedBall_zero_iff.2 hw₀.le⟩ :=
    diskTranslation_neg_comp hc _
  have hrest : M.rest = 0 := by
    have h := congrArg Multiset.card M.points_eq
    rw [SymmetricProductSpace.card_points, Multiset.card_cons] at h
    have hd : (1 : ℕ) = Multiset.card M.rest + 1 := h
    exact Multiset.card_eq_zero.1 (by omega)
  have hext : ∀ z : closedBall (0 : ℂ) 1, SymmetricProductSpace.points
      ((u₀.comp (diskTranslation c hc)) z) = {M.chart.param (g (diskTranslationFun c z))} :=
    fun z => by
      rw [ContinuousMap.comp_apply, hpts, hrest]
      rfl
  have hgle : ∀ {z : ℂ}, ‖z‖ ≤ 1 → g (diskTranslationFun c z) ∈ closedBall (0 : ℂ) 1 := fun hz =>
    mem_closedBall_zero_iff.2 (hg.norm_le M.lt M.lt' (norm_diskTranslationFun_le hc hz))
  have hdisk : ∀ {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1), SymmetricProductSpace.points
      (diskExtension (u₀.comp (diskTranslation c hc)) z) =
        {M.chart.param (g (diskTranslationFun c z))} := fun hz => by
    rw [diskExtension, dif_pos hz]
    exact hext ⟨_, hz⟩
  obtain ⟨kτ, hkτ, hτd⟩ := exists_hasDerivAt_translation hc hz₀.le
  have hτw : diskTranslationFun c z₀ = w₀ := congrArg Subtype.val hτ
  have huniq : ∀ z : closedBall (0 : ℂ) 1, M.chart.param ζ₀ ∈
      SymmetricProductSpace.points ((u₀.comp (diskTranslation c hc)) z) → (z : ℂ) = z₀ := by
    intro z hz
    rw [hext, Multiset.mem_singleton] at hz
    have hw := honly _ (diskTranslation c hc z).2
      (M.chart.injOn (hgle (mem_closedBall_zero_iff.1 z.2)) (ball_subset_closedBall hζ₀) hz.symm)
    have : diskTranslation c hc z = diskTranslation c hc z₀ := by
      rw [hτ]
      exact Subtype.ext hw
    have h2 := congrArg (diskTranslation (-c) hc') this
    have hinv : ∀ y, diskTranslation (-c) hc' (diskTranslation c hc y) = y := fun y => by
      simpa using diskTranslation_neg_comp hc' y
    rw [hinv, hinv] at h2
    exact congrArg Subtype.val h2
  have hat : M.chart.param ζ₀ ∈ SymmetricProductSpace.points
      (diskExtension (u₀.comp (diskTranslation c hc)) z₀) := by
    rw [hdisk z₀.2, hτw, hgw]
    exact Multiset.mem_singleton_self _
  refine ⟨?_, z₀, hz₀, fun z hz => ⟨fun ⟨p, hp, j, hj⟩ => huniq ⟨z, hz⟩ ?_, ?_⟩⟩
  rotate_left
  · rw [diskExtension, dif_pos hz] at hp
    exact hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨j, hj⟩
  · rintro rfl
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective
      (diskExtension (u₀.comp (diskTranslation c hc)) z₀)
    exact ⟨p, hp, SymmetricProductSpace.mem_points_mk.1 (hp.symm ▸ hat)⟩
  refine NICE.hasMultiplicity_one M.chart hζ₀ hz₀ huniq (M := 0)
    (by rw [hdisk z₀.2, hτw, hgw]; rfl) (Multiset.notMem_zero _)
    (g := fun z => g (diskTranslationFun c z)) ((hτw ▸ hgd).comp _ hτd) (mul_ne_zero hk hkτ)
    (by rw [hτw, hgw]) ?_
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀)] with z hz
    rw [hdisk (ball_subset_closedBall hz)]
    exact Multiset.mem_singleton_self _

/-- The discs of the lens cross each of its interior points with the sign one and no other. -/
theorem isTransverseCrossing_of_mem_moduliSpace {q : AngleTorus}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI (torus (range ∘ lowerCurve))
      (torus (range ∘ upperCurve)) (gen 1).1 (gen 2).1 freeClass)
    (hq : q ∈ lens (-1) '' ball 0 1) {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1)
    (hmeet : ∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = q) :
    ‖ζ‖ < 1 ∧ IsTransverseCrossing SymmetricProductSpace.mk q u ζ 1 ∧
      ¬ IsTransverseCrossing SymmetricProductSpace.mk q u ζ (-1) := by
  obtain ⟨⟨Z, ε, hZ, hcr, hsum⟩, z₀, hz₀, hmeets⟩ := hasMultiplicity_of_mem_moduliSpace hq hu
  obtain ⟨hζ1, htc⟩ := hcr ζ ((hZ ζ hζ).1 hmeet)
  have hpos : ∀ {ε' : ℤ}, IsTransverseCrossing SymmetricProductSpace.mk q u ζ ε' → ε' = ε ζ := by
    rintro ε' ⟨-, r, L, -, -, hev, hL, he, hdet⟩
    obtain ⟨-, r', L', -, -, hev', hL', he', hdet'⟩ := htc
    have h : r =ᶠ[𝓝 ζ] r' := by
      filter_upwards [hev, hev'] with z ⟨p, hp, k, hk⟩ ⟨p', hp', k', hk'⟩
      rw [← hk, ← hk', TorusModel.mk_injective (hp.trans hp'.symm), Subsingleton.elim k k']
    have : L = L' := hL.unique (hL'.congr_of_eventuallyEq (h.fun_comp _))
    rw [this] at hdet
    rcases he with rfl | rfl <;> rcases he' with e | e <;> rw [e] at hdet' ⊢ <;>
      push_cast at hdet hdet' <;> linarith
  have hζ₀ : ζ = z₀ := (hmeets ζ hζ).1 hmeet
  have hZ₁ : Z = {ζ} := Finset.eq_singleton_iff_unique_mem.2 ⟨(hZ ζ hζ).1 hmeet, fun z hz => by
    have hzc : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hcr z hz).1.le
    exact ((hmeets z hzc).1 ((hZ z hzc).2 hz)).trans hζ₀.symm⟩
  have hone : ε ζ = 1 := by
    rw [hZ₁, Finset.sum_singleton] at hsum
    exact hsum.symm
  exact ⟨hζ1, hone ▸ htc, fun h => absurd ((hpos h).trans hone) (by norm_num)⟩

variable (K : StabilisationDatum (X := basedSphere) analyticDiagram path)

/-- **The point is in general position** for every structure. -/
theorem isGeneralPosition (hK : K.chart.symm 0 ∈ lens (-1) '' ball 0 1)
    (s : Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier) : K.IsGeneralPosition s := by
  have hoff : K.chart.symm 0 ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve) := by
    obtain ⟨z, hz, h⟩ := hK
    exact h ▸ lens_mem_offCurves (by norm_num) (mem_ball_zero_iff.1 hz)
  suffices key : ∀ (x y : Gen)
      (φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) x.1 y.1),
      (∀ μ, IsMaslovIndex (range ∘ lowerCurve) (range ∘ upperCurve) φ μ ↔ μ = 1) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI (torus (range ∘ lowerCurve))
        (torus (range ∘ upperCurve)) x.1 y.1 φ,
      ∀ ζ ∈ closedBall (0 : ℂ) 1,
        (∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = K.chart.symm 0) →
        ∃ ε : ℤ, IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ ε from
    fun x y => key x.1 y.1
  intro x y φ hφ u hu ζ hζ hmeet
  obtain ⟨i, rfl⟩ := gen_bijective.2 x
  obtain ⟨j, rfl⟩ := gen_bijective.2 y
  have hone := (isMaslovIndex_iff φ 1).1 ((hφ 1).2 rfl)
  have := subsingleton_whitneyClass i j
  fin_cases i <;> fin_cases j <;> simp [height] at hone
  · exfalso
    obtain ⟨-, hW, rfl, hhol⟩ := hu
    have h0 : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve)
        (range ∘ upperCurve) (K.chart.symm 0)
        (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
          (gen 1).1 (gen 0).1) 0 := by
      have e := (subsingleton_whitneyClass 1 0).elim (Quot.mk _ ⟨u, hW⟩)
        (lensClass abs_one lens_one_I)
      rw [e]
      exact multiplicity_lensClass_zero abs_one lens_one_I (notMem_lens_one hK)
    obtain ⟨p, hp, k, hk⟩ := hmeet
    refine (NICE.hasClassMultiplicity_zero_iff hhol hW hoff).1 h0 ⟨ζ, hζ⟩ ?_
    rw [diskExtension, dif_pos hζ] at hp
    exact hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩
  · rw [Subsingleton.elim φ freeClass] at hu
    exact ⟨1, (isTransverseCrossing_of_mem_moduliSpace hu hK hζ hmeet).2.1⟩

/-- **The point is crossed.**  A class of index one between generators of the structure has
multiplicity one at the point and a disc that meets its divisor at one interior point,
transversally with the sign one and with no other. -/
theorem exists_crossed (hK : K.chart.symm 0 ∈ lens (-1) '' ball 0 1)
    (s : Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier) :
    ∃ (x y : analyticDiagram.spinGenerators s)
      (φ : WhitneyClass (torus (range ∘ analyticDiagram.lower))
        (torus (range ∘ analyticDiagram.upper)) x.1.1 y.1.1),
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ analyticDiagram.lower)
        (range ∘ analyticDiagram.upper) φ μ ↔ μ = 1) ∧
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ analyticDiagram.lower)
        (range ∘ analyticDiagram.upper) (K.chart.symm 0) φ 1 ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin (analyticDiagram.genus + 1 - 1) → ℂ) path
          (torus (range ∘ analyticDiagram.lower)) (torus (range ∘ analyticDiagram.upper))
          x.1.1 y.1.1 φ,
        HasMultiplicity SymmetricProductSpace.mk (K.chart.symm 0) u 1 ∧
        ∃ ζ : ℂ, ‖ζ‖ < 1 ∧
          (∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = K.chart.symm 0) ∧
          IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ 1 ∧
          ¬ IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ (-1) := by
  have hmem : ∀ i, GenusOneExample.generator i ∈ analyticDiagram.spinGenerators s := fun i => by
    rw [GenusOneExample.spinGenerators_eq_univ s]
    trivial
  refine ⟨⟨_, hmem 1⟩, ⟨_, hmem 2⟩, freeClass, fun μ => isMaslovIndex_iff freeClass μ, ?_⟩
  obtain ⟨f₀, hf, hf₁, hf₀⟩ := exists_domain_lens (s := -1) (by norm_num) lens_neg_one_I
  obtain ⟨M, hball, hclosed⟩ := exists_bigonModel hf hf₁ hf₀
  obtain ⟨u₀, hW, hhol, -, -, -⟩ := NICE.exists_singleton_bigon M
    (NICE.isClosed_circles (Cells.cellPair diagram) false)
    (NICE.isClosed_circles (Cells.cellPair diagram) true)
    (NICE.pairwise_disjoint_circles (Cells.cellPair diagram) false)
    (NICE.pairwise_disjoint_circles (Cells.cellPair diagram) true)
    (Cells.CurvePair.dense_off (P := Cells.cellPair diagram))
    (fun p hp h => hf₁ p hp (hball ▸ h)) (fun p hp h => hf₀ p hp (hclosed ▸ h))
  have hsub := (subsingleton_whitneyClass 1 2).elim
  have hu : u₀ ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI (torus (range ∘ lowerCurve))
      (torus (range ∘ upperCurve)) (gen 1).1 (gen 2).1 freeClass :=
    ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hW, hsub _ _, hhol⟩
  obtain ⟨hmult, z₀, hz₀, hmeets⟩ := hasMultiplicity_of_mem_moduliSpace hK hu
  have hmeet := (hmeets z₀ (mem_closedBall_zero_iff.2 hz₀.le)).2 rfl
  obtain ⟨-, htc, hneg⟩ := isTransverseCrossing_of_mem_moduliSpace hu hK
    (mem_closedBall_zero_iff.2 hz₀.le) hmeet
  exact ⟨⟨u₀, hW, hsub _ _, hmult⟩, u₀, hu, hmult, z₀, hz₀, hmeet, htc, hneg⟩

/-- **General position with a crossing.**  For some structure and datum the point is in general
position and crossed by a disc of index one between generators of the structure. -/
theorem exists_isGeneralPosition_crossed :
    ∃ (s : Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier)
      (K : StabilisationDatum (X := basedSphere) analyticDiagram path), K.IsGeneralPosition s ∧
      ∃ (x y : analyticDiagram.spinGenerators s)
        (φ : WhitneyClass (torus (range ∘ analyticDiagram.lower))
          (torus (range ∘ analyticDiagram.upper)) x.1.1 y.1.1),
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ analyticDiagram.lower)
          (range ∘ analyticDiagram.upper) φ μ ↔ μ = 1) ∧
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ analyticDiagram.lower)
          (range ∘ analyticDiagram.upper) (K.chart.symm 0) φ 1 ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin (analyticDiagram.genus + 1 - 1) → ℂ) path
            (torus (range ∘ analyticDiagram.lower)) (torus (range ∘ analyticDiagram.upper))
            x.1.1 y.1.1 φ,
          HasMultiplicity SymmetricProductSpace.mk (K.chart.symm 0) u 1 ∧
          ∃ ζ : ℂ, ‖ζ‖ < 1 ∧
            (∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = K.chart.symm 0) ∧
            IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ 1 ∧
            ¬ IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ (-1) := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨K, hK⟩ := exists_datum
  obtain ⟨s, -⟩ := SpinClass.exists_mem_spinGenerators (D := analyticDiagram)
    GenusOneExample.isCompatibleField (GenusOneExample.generator 0)
  exact ⟨s, K, isGeneralPosition K hK s, exists_crossed K hK s⟩

end FloerTheory.LensCrossing
