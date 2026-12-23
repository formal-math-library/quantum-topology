/-
A family over the strip that moves the complex structure of the torus diagram of the three-sphere.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FloerTheory.ContinuationTests.ConstantFamily
import Canon.Lemmas.FloerTheory.Naturality.ContinuationTransverse
import Canon.Lemmas.FloerAnalysis.BP.CliffordGrading
import Canon.Lemmas.FloerAnalysis.CONT.ContinuationPoints
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Regularity
import Canon.Lemmas.FloerAnalysis.Diagram.Basepoint
import Canon.Lemmas.FloerAnalysis.Diagram.TorusData
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Diagram
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation
import Canon.Lemmas.FloerAnalysis.Triangle.ShearFamily
import Canon.Lemmas.HeegaardFloer.VanishingDifferential

/-!
# A moving family on the torus diagram

Put the basepoint of the diagram of genus one of the three-sphere at a point where the cosine of
the first angle is negative.  There the shears vanish, so all sheared complex structures are
nearly symmetric, and `t ↦ shearField (smoothTransition t)` joins the complex structure to another
one.  All classes of strips at the one crossing have domain zero, so every strip of this family is
constant, the family is regular, and its map of complexes is the identity.

## Main results

* `FloerTheory.StripExamples.isRegularStripFamily_shear`: the moving family is regular.
* `FloerTheory.StripExamples.exists_bijective_isContinuationMap_shear`: its continuation map.
-/

open scoped Manifold ContDiff Real Topology Polynomial ENNReal
open Set Metric HeegaardFloer FloerAnalysis
open HeegaardFloer.TorusShear FloerAnalysis.ShearFamily
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FloerTheory.StripExamples

open StabilisationExample (baseSphere cliffordBase)

/-- The basepoint: both angles `2π / 3`. -/
abbrev shearPoint : AngleTorus :=
  AngleTorus.mk (Circle.exp (2 * π / 3)) (Circle.exp (2 * π / 3))

/-- Tuples with first cosine negative and both sines above one half. -/
abbrev shearSet : Set (Fin 1 → AngleTorus) :=
  {p | ((p 0).1 : ℂ).re < 0 ∧ 1 / 2 < ((p 0).1 : ℂ).im ∧ 1 / 2 < ((p 0).2 : ℂ).im}

/-- The set gives data around the basepoint. -/
theorem data_shearSet :
    (∃ J, IsNearlySymmetric (range ∘ TorusSphereMaps.lowerCircle)
      (range ∘ TorusSphereMaps.upperCircle) {shearPoint}
      (SymmetricProductSpace.mk '' shearSet) AngleTorus.flatMetric J) ∧
    MeetsEveryRegion (range ∘ TorusSphereMaps.lowerCircle) (range ∘ TorusSphereMaps.upperCircle)
      {shearPoint} ∧
    Disjoint (closure (SymmetricProductSpace.mk '' shearSet))
      (torus (range ∘ TorusSphereMaps.lowerCircle) ∪
        torus (range ∘ TorusSphereMaps.upperCircle)) := by
  have hc₁ : Continuous fun p : Fin 1 → AngleTorus => ((p 0).1 : ℂ) :=
    continuous_subtype_val.comp (AngleTorus.continuous_fst.comp (continuous_apply 0))
  have hc₂ : Continuous fun p : Fin 1 → AngleTorus => ((p 0).2 : ℂ) :=
    continuous_subtype_val.comp (AngleTorus.continuous_snd.comp (continuous_apply 0))
  have hr := Complex.continuous_re.comp hc₁
  have hi₁ := Complex.continuous_im.comp hc₁
  have hi₂ := Complex.continuous_im.comp hc₂
  refine TorusData.data_of_subset
    (P := {p | ((p 0).1 : ℂ).re ≤ 0 ∧ 1 / 2 ≤ ((p 0).1 : ℂ).im ∧ 1 / 2 ≤ ((p 0).2 : ℂ).im})
    ((isOpen_lt hr continuous_const).inter
      ((isOpen_lt continuous_const hi₁).inter (isOpen_lt continuous_const hi₂)))
    ((isClosed_le hr continuous_const).inter
      ((isClosed_le continuous_const hi₁).inter (isClosed_le continuous_const hi₂)))
    (fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩) ?_ (fun p hp h => ?_) fun p hp h => ?_
  · have h3 : (1 : ℝ) / 2 < √3 / 2 := by
      have : (1 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    have hc : Real.cos (2 * π / 3) = -(1 / 2) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hs : Real.sin (2 * π / 3) = √3 / 2 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    show (Circle.exp (2 * π / 3) : ℂ).re < 0 ∧ 1 / 2 < (Circle.exp (2 * π / 3) : ℂ).im ∧
      1 / 2 < (Circle.exp (2 * π / 3) : ℂ).im
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc, hs]
    exact ⟨by norm_num, h3, h3⟩
  · have := hp.2.1
    rw [h, TorusData.coe_exp_pi] at this
    norm_num at this
  · have := hp.2.2
    rw [h, TorusData.coe_exp_pi] at this
    norm_num at this

/-- The standard diagram of genus one with this basepoint. -/
def shearDiagram : AnalyticDiagram baseSphere.orientation :=
  { cliffordBase with
    basepoint := shearPoint
    isDiagram := isComplexHeegaardDiagram_basepoint cliffordBase.isDiagram fun _ => by
      have h := TorusData.coe_exp_pi
      have hz : (Circle.exp (2 * π / 3) : ℂ).im ≠ 0 := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
          show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
        positivity
      exact ⟨fun ⟨u, hu⟩ => hz (by
          rw [← show Circle.exp π = Circle.exp (2 * π / 3) from congrArg Prod.snd hu, h]; simp),
        fun ⟨u, hu⟩ => hz (by
          rw [← show Circle.exp π = Circle.exp (2 * π / 3) from congrArg Prod.fst hu, h]; simp)⟩
    marked := {shearPoint}
    nearDiagonal := SymmetricProductSpace.mk '' shearSet
    metric := AngleTorus.flatMetric
    exists_isNearlySymmetric := data_shearSet.1
    meetsEveryRegion := data_shearSet.2.1
    basepoint_mem_marked := rfl
    disjoint_closure := data_shearSet.2.2 }

/-- The path that stays at a sheared structure. -/
abbrev shearPath (t : ℝ) : shearDiagram.StructurePath := fun _ => shearField t

/-- The family from the complex structure to the sheared one. -/
abbrev shearMotion : StripFamily 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ)
    shearDiagram.SymProduct :=
  fun _ t => shearField (Real.smoothTransition t)

/-- Each sheared structure is nearly symmetric for the diagram. -/
theorem isNearlySymmetricPathFor_shearPath (t : ℝ) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk shearDiagram.nearDiagonal shearDiagram.metric
      (shearPath t) := by
  have hV : ∀ x ∈ SymmetricProductSpace.mk '' shearSet, ∀ v : Fin 1 → ℂ,
      shearGenerator x v = 0 := by
    rintro _ ⟨p, hp, rfl⟩ v
    have hν : torusNil (realMk.symm (SymmetricProductSpace.mk p)) = 0 := by
      rw [show realMk.symm (SymmetricProductSpace.mk p) = p from realMk.symm_apply_apply p,
        torusNil, weight, Real.smoothTransition.zero_of_nonpos hp.1.le]
      exact zero_smul ℝ nilMap
    show dMk _ (torusNil _ _) = _
    rw [hν]
    exact map_zero _
  exact isNearlySymmetricPathFor_shearedPath (τ := fun _ => t) contDiff_const hV
    AngleTorus.flatMetric_mul_I (ComplexStructurePath.isNearlySymmetricPathFor_smul_I
      (fun x ⟨p, hp, _⟩ => absurd (Function.injective_of_subsingleton p) hp) AngleTorus.flatMetric)

/-- The diagram has genus one. -/
theorem genus_pos : 0 < shearDiagram.genus + 1 - 1 := Nat.one_pos

/-- The paths of the moving family form a joining. -/
theorem isPathJoining_shear :
    Continuation.IsPathJoining (fun t : ℝ => shearPath (Real.smoothTransition t)) (shearPath 0)
      (shearPath 1) 1 where
  isPath t := (isNearlySymmetricPathFor_shearPath _).1
  eq_bot t ht :=
    congrArg shearPath (Real.smoothTransition.zero_of_nonpos (show t ≤ 0 by linarith))
  eq_top t ht := congrArg shearPath (Real.smoothTransition.one_of_one_le ht)
  contDiffOn x₀ := by
    obtain ⟨C, A, B, hC, hA, hB, h⟩ := exists_coefficients_shearField x₀
    have hσ : ContDiff ℝ ∞ fun a : ℝ × (ℝ × (Fin 1 → ℂ)) => Real.smoothTransition a.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    refine (((hC.comp (contDiff_snd.snd.contDiffOn) fun a ha => ha.2.2).add
      (hσ.contDiffOn.smul (hA.comp contDiff_snd.snd.contDiffOn fun a ha => ha.2.2))).add
        ((hσ.pow 2).contDiffOn.smul (hB.comp contDiff_snd.snd.contDiffOn fun a ha => ha.2.2))).congr
        fun a ha => ?_
    exact h _ _ ha.2.2

/-- The diagram has at most one generator. -/
theorem subsingleton_generator : Subsingleton shearDiagram.Generator := by
  have h : ∀ z : shearDiagram.Generator, (z.1 : SymmetricProductSpace AngleTorus 1) =
      SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.mk (Circle.exp π) (Circle.exp π) :=
    fun z => by
    have h : z.1 ∈ torus (range ∘ TorusSphereMaps.lowerCircle) ∩
        torus (range ∘ TorusSphereMaps.upperCircle) := z.2
    rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle,
      TorusModel.torus_inter_torus] at h
    exact h
  exact ⟨fun p q => Subtype.ext ((h p).trans (h q).symm)⟩

/-- The classes between two generators agree. -/
theorem subsingleton_class (x y : shearDiagram.Generator) :
    Subsingleton (WhitneyClass (torus (range ∘ shearDiagram.lower))
      (torus (range ∘ shearDiagram.upper)) x.1 y.1) :=
  CliffordDiagram.subsingleton_whitneyClass TorusSphereMaps.range_lowerCircle
    TorusSphereMaps.range_upperCircle _ _

/-- The strips of the moving family are the constant ones at the crossing. -/
theorem eq_const_shear {x y : shearDiagram.Generator}
    {φ : WhitneyClass (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper))
      x.1 y.1} {u : C(closedBall (0 : ℂ) 1, shearDiagram.SymProduct)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ) shearMotion
      (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper)) x.1 y.1 φ) :
    u = ContinuousMap.const _ x.1 ∧ y = x := by
  have : CompactSpace (pointed shearDiagram genus_pos).Surface :=
    (pointed shearDiagram genus_pos).isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace (pointed shearDiagram genus_pos).Surface
      (pointed shearDiagram genus_pos).d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace
    (pointed shearDiagram genus_pos).Surface (pointed shearDiagram genus_pos).d)
    (E := Fin (pointed shearDiagram genus_pos).d → ℂ)
  have hJ : ∀ t, (data shearDiagram genus_pos).IsPath fun s => shearMotion s t := fun t =>
    isNearlySymmetricPathFor_shearPath _
  have hreg := Continuation.isSmoothUpToBoundary_and_hasExponentialEnds
    (data shearDiagram genus_pos) (x := x) (y := y) isPathJoining_shear hJ hu
  have hends : ∀ (s t : ℝ), shearMotion s t = shearMotion s (max (-1) (min 1 t)) := fun s t => by
    rcases le_total t (-1) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h]
      exact congrArg shearField ((Real.smoothTransition.zero_of_nonpos (by linarith)).trans
        (Real.smoothTransition.zero_of_nonpos (by norm_num)).symm)
    rcases le_total t 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right (by norm_num)]
      exact congrArg shearField ((Real.smoothTransition.one_of_one_le h').trans
        (Real.smoothTransition.one_of_one_le le_rfl).symm)
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hzero : ∀ p ∈ offCurves (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper),
      f p = 0 := by
    have := subsingleton_class x y
    have hxy : y = x := subsingleton_generator.elim y x
    subst hxy
    intro p hp
    have hW : IsWhitneyDisk (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper))
        y.1 y.1 (ContinuousMap.const (closedBall (0 : ℂ) 1) y.1) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => y.2.1, fun _ _ _ => y.2.2⟩
    obtain rfl : φ = Quot.mk _ ⟨_, hW⟩ := Subsingleton.elim _ _
    exact ((hf p hp 0).1 (hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff
      (notMem_of_mem_offCurves hp).1 y.2
        (CPT.classEquiv_mk_of_forall_eq y.2 hW fun _ => rfl))).symm
  obtain ⟨h, hyx⟩ := eq_const_of_continuation (data shearDiagram genus_pos).toNearlySymmetricData G
    hJ hends hu (EN.energy_ball_ne_top hreg.1 hreg.2) hf hzero
  exact ⟨ContinuousMap.ext h, Subtype.ext hyx⟩

/-- **The moving family is regular.** -/
theorem isRegularStripFamily_shear :
    IsRegularStripFamily (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper) shearMotion := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hK : ∀ t, (data shearDiagram genus_pos).IsPath (shearPath (Real.smoothTransition t)) :=
    fun t => isNearlySymmetricPathFor_shearPath _
  have h := isPathJoining_shear
  refine ⟨ContinuationEdge.isTransverseStripFamily (p := 3) (data shearDiagram genus_pos)
    (by norm_num) ENNReal.ofNat_ne_top h hK
    { tamed := fun t => shearDiagram.isTamedPath (hK t)
      eq_bot := fun t ht => (h.eq_bot t ht).trans (h.eq_bot (-1) le_rfl).symm
      eq_top := fun t ht => (h.eq_top t ht).trans (h.eq_top 1 le_rfl).symm
      contDiffOn := h.contDiffOn
      straightα := fun t _ hz =>
        TorusChart.exists_straightening_lower (data shearDiagram genus_pos).toNearlySymmetricData
          (hK t) hz
      straightβ := fun t _ hz =>
        TorusChart.exists_straightening_upper (data shearDiagram genus_pos).toNearlySymmetricData
          (hK t) hz } fun a b φ u hu ⟨z, z', hne⟩ => ?_, fun x hx y hy φ _ => ?_⟩
  · exact absurd (by rw [(eq_const_shear (x := a) (y := b) hu).1]; rfl) hne
  · exact Set.Subsingleton.finite fun u hu v hv =>
      (eq_const_shear (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hu).1.trans
        (eq_const_shear (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hv).1.symm

/-- The moving family lies in the set of the sheared structures. -/
theorem isStripFamily_shear :
    IsStripFamily (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper) shearDiagram.marked
      shearDiagram.nearDiagonal shearDiagram.metric (range shearField) (shearPath 0) (shearPath 1)
      1 shearMotion :=
  ⟨isPathJoining_shear.isAlmostComplexFamily, fun s hs t =>
    ⟨⟨⟨shearDiagram.exists_isNearlySymmetric.choose_spec.1,
      isNearlySymmetricPathFor_const (isNearlySymmetricPathFor_shearPath _) hs⟩, _, rfl⟩,
      fun ht => congrFun (isPathJoining_shear.eq_bot t ht.le) s,
      fun ht => congrFun (isPathJoining_shear.eq_top t ht.le) s⟩⟩

/-- The moving family counts the constant strip, at multiplicity zero. -/
theorem continuationCount_shear (x y : shearDiagram.Generator) (n : ℤ) :
    continuationCount (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper)
      shearDiagram.basepoint shearMotion x.1 y.1 n = if n = 0 then 1 else 0 := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses shearDiagram.isDiagram
    (a := shearDiagram.lower) (b := shearDiagram.upper) fun _ _ => ⟨rfl, rfl⟩
  have hz := fun j => DiagramClasses.basepoint_notMem shearDiagram.isDiagram
    (a := shearDiagram.lower) (b := shearDiagram.upper) (fun _ _ => ⟨rfl, rfl⟩)
    (w' := fun _ => shearDiagram.basepoint) (fun _ => rfl) 0 j
  obtain rfl : y = x := subsingleton_generator.elim y x
  set c : C(closedBall (0 : ℂ) 1, shearDiagram.SymProduct) := ContinuousMap.const _ y.1
  have hW : IsWhitneyDisk (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper))
      y.1 y.1 c :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => y.2.1, fun _ _ _ => y.2.2⟩
  have hrefl := CPT.classEquiv_mk_of_forall_eq y.2 hW fun _ => rfl
  have hμ : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ shearDiagram.lower)
      (range ∘ shearDiagram.upper) (Quot.mk _ ⟨c, hW⟩ : WhitneyClass _ _ y.1 y.1) 0 := by
    have h := MaslovSplice.maslovIndex_refl ha hb hab y.2
    rwa [(Equiv.symm_apply_eq _).2 hrefl.symm] at h
  have hm : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ shearDiagram.lower)
      (range ∘ shearDiagram.upper) shearDiagram.basepoint
      (Quot.mk _ ⟨c, hW⟩ : WhitneyClass _ _ y.1 y.1) 0 :=
    hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff (fun k => (hz k).1) y.2 hrefl
  have hev : ∀ w ∈ ball (0 : ℂ) 1, diskExtension c w = y.1 := fun w hw => by
    simp [c, diskExtension, dif_pos (ball_subset_closedBall hw)]
  have hmem : c ∈ continuationModuli 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ) shearMotion
      (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper)) y.1 y.1
      (Quot.mk _ ⟨c, hW⟩) := by
    refine ⟨isPathJoining_shear.isAlmostComplexFamily, hW, rfl, contMDiffOn_const.congr hev,
      fun w hw => ?_⟩
    rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hev).mfderiv_eq, mfderiv_const]
    exact (map_zero _).symm
  have := subsingleton_class y y
  unfold continuationCount
  split_ifs with hn
  · subst hn
    suffices hset : {u | ∃ φ : WhitneyClass (torus (range ∘ shearDiagram.lower))
        (torus (range ∘ shearDiagram.upper)) y.1 y.1,
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ shearDiagram.lower)
          (range ∘ shearDiagram.upper) φ μ ↔ μ = 0) ∧
        (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ shearDiagram.lower)
          (range ∘ shearDiagram.upper) shearDiagram.basepoint φ m ↔ m = 0) ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ) shearMotion
          (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper)) y.1 y.1 φ} =
        {c} by
      rw [hset]
      simp
    refine eq_singleton_iff_unique_mem.2 ⟨⟨_, fun μ => ?_, fun m => ?_, hmem⟩, ?_⟩
    · exact ⟨fun h => (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab _).unique h hμ,
        fun e => e ▸ hμ⟩
    · exact ⟨fun h => DiagramClasses.hasClassMultiplicity_unique (fun k => (hz k).1)
        (fun k => (hz k).2) h hm, fun e => e ▸ hm⟩
    · rintro u ⟨φ, -, -, hu⟩
      exact (eq_const_shear (x := y) (y := y) hu).1
  · refine (congrArg (fun U : Set _ => (U.ncard : ZMod 2)) (eq_empty_of_forall_notMem ?_)).trans
      (by simp)
    rintro u ⟨φ, -, hφ, -⟩
    obtain rfl : φ = Quot.mk _ ⟨c, hW⟩ := Subsingleton.elim _ _
    exact hn ((hφ 0).1 hm).symm

/-- The diagram has a generator, at the crossing. -/
theorem nonempty_generator : Nonempty shearDiagram.Generator :=
  ⟨⟨SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.mk (Circle.exp π) (Circle.exp π), by
    show _ ∈ torus (range ∘ TorusSphereMaps.lowerCircle) ∩
      torus (range ∘ TorusSphereMaps.upperCircle)
    rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle,
      TorusModel.torus_inter_torus]
    rfl⟩⟩

/-- The moving family has a strip. -/
theorem exists_shear_strip :
    ∃ (x : shearDiagram.Generator) (φ : WhitneyClass (torus (range ∘ shearDiagram.lower))
        (torus (range ∘ shearDiagram.upper)) x.1 x.1),
      (continuationModuli 𝓘(ℝ, Fin (shearDiagram.genus + 1 - 1) → ℂ) shearMotion
        (torus (range ∘ shearDiagram.lower)) (torus (range ∘ shearDiagram.upper)) x.1 x.1
        φ).Nonempty := by
  obtain ⟨x⟩ := nonempty_generator
  refine ⟨x, ?_⟩
  by_contra! h
  have h1 := continuationCount_shear x x 0
  rw [if_pos rfl] at h1
  unfold continuationCount at h1
  refine zero_ne_one (α := ZMod 2) (Eq.trans ?_ h1)
  refine ((congrArg (fun U : Set _ => (U.ncard : ZMod 2))
    (eq_empty_of_forall_notMem ?_)).trans (by simp)).symm
  rintro u ⟨φ, -, -, hu⟩
  rw [h φ] at hu
  exact hu

/-- Coefficients that agree give one complex, on which the identity induces a bijection. -/
theorem exists_bijective_inducesOnHomology_id {R G : Type*} [CommRing R] {L : Set ℤ}
    {c c' : G → G → ℤ → R} (h : c = c') :
    ∃ m : levelHomology c L →ₗ[R[X]] levelHomology c' L,
      Function.Bijective m ∧ InducesOnHomology (LinearMap.id : (G × L →₀ R) →ₗ[R] _) m := by
  subst h
  exact ⟨LinearMap.id, Function.bijective_id, InducesOnHomology.id⟩

/-- **The moving family gives a bijective continuation map between different paths**, in the set
of the sheared structures. -/
theorem exists_bijective_isContinuationMap_shear (f : Flavour) (s : baseSphere.SpinClass) :
    ∃ m : shearDiagram.homology (shearPath 0) f (shearDiagram.spinGenerators s) →ₗ[(ZMod 2)[X]]
        shearDiagram.homology (shearPath 1) f (shearDiagram.spinGenerators s),
      Function.Bijective m ∧
        IsContinuationMap shearDiagram (range shearField) f s (shearPath 0) (shearPath 1) m := by
  have hlevel : ∀ (J : shearDiagram.StructurePath) (x y : shearDiagram.Generator) (k : ℤ),
      levelCount SymmetricProductSpace.mk (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper)
        shearDiagram.basepoint J x.1 y.1 k = 0 := fun J x y k => by
    unfold levelCount
    split_ifs
    · rfl
    · refine VanishingDifferential.diskCount_eq_zero _ (fun φ hφ => ?_) _
      have key : ∀ (a b : Fin 1 → Set AngleTorus) (u v : SymmetricProductSpace AngleTorus 1),
          a = TorusModel.meridian (Circle.exp π) → b = TorusModel.longitude (Circle.exp π) →
          u ∈ torus a ∩ torus b → v ∈ torus a ∩ torus b → ∀ ψ : WhitneyClass (torus a) (torus b) u v,
            ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b ψ 1 := by
        rintro _ _ u v rfl rfl hu hv ψ hψ
        exact one_ne_zero ((TorusModel.isMaslovIndex_iff hu hv ψ 1).1 hψ)
      exact key _ _ _ _ TorusSphereMaps.range_lowerCircle TorusSphereMaps.range_upperCircle
        x.2 y.2 φ hφ
  classical
  have hchain : continuationChainMap shearDiagram f s shearMotion = LinearMap.id := by
    rw [continuationChainMap_eq_levelMap]
    refine ContinuationTests.levelMap_eq_id (fun x y n => ?_) _
    rw [continuationCount_shear]
    have hxy : y = x := Subtype.ext (subsingleton_generator.elim y.1 x.1)
    simp [hxy]
  obtain ⟨m, hb, hm⟩ := exists_bijective_inducesOnHomology_id (L := f.levels)
    (c := fun x y : shearDiagram.spinGenerators s => levelCount SymmetricProductSpace.mk
      (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper) shearDiagram.basepoint
      (shearPath 0) x.1.1 y.1.1)
    (c' := fun x y : shearDiagram.spinGenerators s => levelCount SymmetricProductSpace.mk
      (range ∘ shearDiagram.lower) (range ∘ shearDiagram.upper) shearDiagram.basepoint
      (shearPath 1) x.1.1 y.1.1)
    (funext fun x => funext fun y => funext fun k =>
      (hlevel _ x.1 y.1 k).trans (hlevel _ x.1 y.1 k).symm)
  exact ⟨m, hb, 1, shearMotion, isStripFamily_shear, isRegularStripFamily_shear, hchain ▸ hm⟩

end FloerTheory.StripExamples

end
