/-
The weight polynomials of complex varieties are additive.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Hypercovering
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Morphism
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.OnePointMaps
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.OpenImmersion
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Reduced
import Canon.Lemmas.FurtherNotions.WeightFiltration.RegularSpace.Projective
import Canon.Lemmas.StatementNotions.CompactSupport.VarietyEuler

/-!
# Additivity of the weight polynomial of complex varieties

The weight polynomial of a complex variety `X` is the sum of those of a closed subvariety `Y` and of
its complement `U`.  This follows from the additivity for the collapse `X(ℂ)⁺ → U(ℂ)⁺` of `Y(ℂ)⁺`.

## Main results

* `FurtherNotions.WeightFiltration.weightPolynomial_compactSupportWeightFiltration_add`
-/

open AlgebraicGeometry AlgebraicTopology CategoryTheory FurtherTheory IncreasingFiltration Module
  Module.Grassmannian Set Topology

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- The variety of one point. -/
theorem isZariskiClosedPair_pointPair : IsZariskiClosedPair pointPair := ⟨∅, by simp⟩

section

variable {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [IsSeparated π] [LocallyOfFiniteType π]
  [QuasiCompact π]

/-- The one-point compactification has small contractible neighbourhoods of infinity. -/
theorem contractsAt_infty : StatementNotions.ContractsAt
    (OnePoint.infty : OnePoint (analyticPoints (Over.mk π))) := by
  obtain ⟨n, P, -, ⟨e⟩⟩ := exists_homeomorph_onePoint π
  exact .of_homeomorph e
    (StatementNotions.contractsAt_of_isNbhdRetract (RealAlgebraic.isNbhdRetract_zeroSet P) _)

variable [T2Space (analyticPoints (Over.mk π))]

/-- The steps of the weight filtration of the one-point compactification. -/
theorem finrank_weightFiltration_onePoint (i k : ℕ) :
    finrank ℚ ((onePointRegularSpace π).weightFiltration i k) =
      finrank ℚ (compactSupportWeightFiltration π i k) +
        finrank ℚ ((regularSpace isZariskiClosedPair_pointPair).weightFiltration i k) := by
  obtain ⟨N, hN⟩ := (onePointRegularSpace π).exists_isHomologyFinite
  have := hN.finite_singularCohomologyB_rat i
  let s : C(pointPair, OnePoint (analyticPoints (Over.mk π))) := .const _ OnePoint.infty
  let r : C(OnePoint (analyticPoints (Over.mk π)), pointPair) := .const _ point
  have hs c (hc : c ∈ (onePointRegularSpace π).weightFiltration i k) :
      singularCohomologyB.map ℚ ℚ i s c ∈
        (regularSpace isZariskiClosedPair_pointPair).weightFiltration i k :=
    RegularSpace.map_mem_weightFiltration (𝓡 := onePointRegularSpace π)
      (𝓡' := regularSpace isZariskiClosedPair_pointPair)
      (fun _ => ⟨isRegularToOnePoint_infty _, continuous_const⟩) hc
  have hr c (hc : c ∈ (regularSpace isZariskiClosedPair_pointPair).weightFiltration i k) :
      singularCohomologyB.map ℚ ℚ i r c ∈ (onePointRegularSpace π).weightFiltration i k :=
    RegularSpace.map_mem_weightFiltration (𝓡' := onePointRegularSpace π)
      (𝓡 := regularSpace isZariskiClosedPair_pointPair)
      (fun _ => ⟨isRegularPairMap_pointPair _, continuous_const⟩) hc
  have hsr c : singularCohomologyB.map ℚ ℚ i s (singularCohomologyB.map ℚ ℚ i r c) = c := by
    rw [singularCohomologyB.map_map, show r.comp s = .id _ from
      ContinuousMap.ext fun _ => Subsingleton.elim _ _, singularCohomologyB.map_id]
    rfl
  have hker c : singularCohomologyB.map ℚ ℚ i s c = 0 ↔
      ∃ b, compactSupportToOnePoint _ i b = c := by
    refine Iff.trans ?_ (SetLike.ext_iff.1
      (range_compactSupportToOnePoint (contractsAt_infty π) i) c).symm
    constructor
    · intro h
      have := congrArg (singularCohomologyB.map ℚ ℚ i (.const Unit point)) h
      rwa [singularCohomologyB.map_map, map_zero] at this
    · intro h
      have := congrArg (singularCohomologyB.map ℚ ℚ i (.const pointPair ())) h
      rwa [singularCohomologyB.map_map, map_zero] at this
  let f := (singularCohomologyB.map ℚ ℚ i s).restrict hs
  let g := (compactSupportToOnePoint (analyticPoints (Over.mk π)) i).restrict
    (p := compactSupportWeightFiltration π i k) (q := (onePointRegularSpace π).weightFiltration i k)
    fun c hc => (mem_compactSupportWeightFiltration_iff_onePoint π).1 hc
  have hf : Function.Surjective f := fun c => ⟨⟨_, hr c c.2⟩, Subtype.ext (hsr c)⟩
  have hg : Function.Injective g := fun b c h => Subtype.ext
    (compactSupportToOnePoint_injective (contractsAt_infty π) i (congrArg Subtype.val h))
  have hgf : LinearMap.range g = LinearMap.ker f := by
    ext c
    refine Iff.trans ⟨fun ⟨b, hb⟩ => ⟨b.1, congrArg Subtype.val hb⟩, fun ⟨b, hb⟩ => ?_⟩
      ((hker c.1).symm.trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
    exact ⟨⟨b, (mem_compactSupportWeightFiltration_iff_onePoint π).2 (hb ▸ c.2)⟩, Subtype.ext hb⟩
  have h := f.finrank_range_add_finrank_ker
  rw [← hgf, LinearMap.range_eq_top.2 hf, finrank_top, LinearMap.finrank_range_of_inj hg] at h
  omega

/-- The weight polynomial of the one-point compactification. -/
theorem weightPolynomial_onePoint : weightPolynomial (onePointRegularSpace π).weightFiltration =
    weightPolynomial (compactSupportWeightFiltration π) +
      weightPolynomial (regularSpace isZariskiClosedPair_pointPair).weightFiltration := by
  obtain ⟨N, hN⟩ := (onePointRegularSpace π).exists_isHomologyFinite
  obtain ⟨M, hM⟩ := isZariskiClosedPair_pointPair.exists_isHomologyFinite
  have := hN.finite_singularCohomologyB_rat
  have := hM.finite_singularCohomologyB_rat
  have hinj := compactSupportToOnePoint_injective (contractsAt_infty π)
  have (i : ℕ) : Module.Finite ℚ (compactSupportCohomology ℚ (analyticPoints (Over.mk π)) ℚ i) :=
    .of_injective _ (hinj i)
  refine weightPolynomial_eq_add (N := N + M) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
    (finrank_weightFiltration_onePoint π)
  · have := hN.subsingleton_singularCohomologyB_rat (n := i) (by omega)
    have := (hinj i).subsingleton
    exact finrank_zero_of_subsingleton
  · have := hM.subsingleton_singularCohomologyB_rat (n := i) (by omega)
    exact finrank_zero_of_subsingleton
  · have := hN.subsingleton_singularCohomologyB_rat (n := i) (by omega)
    exact finrank_zero_of_subsingleton

end

/-- **The weight polynomial of a complex variety** is the sum of those of a closed subvariety `Y`
and of its complement `U`. -/
theorem weightPolynomial_compactSupportWeightFiltration_add {X Y U : Scheme.{0}}
    (π : X ⟶ Spec (.of ℂ)) [IsSeparated π] [LocallyOfFiniteType π] [QuasiCompact π] (j : Y ⟶ X)
    [IsClosedImmersion j] (u : U ⟶ X) [IsOpenImmersion u] [QuasiCompact (u ≫ π)]
    (h : range u = (range j)ᶜ) :
    weightPolynomial (compactSupportWeightFiltration π) =
      weightPolynomial (compactSupportWeightFiltration (j ≫ π)) +
        weightPolynomial (compactSupportWeightFiltration (u ≫ π)) := by
  have (Z : Scheme.{0}) (ρ : Z ⟶ Spec (.of ℂ)) [IsSeparated ρ] :
      T2Space (analyticPoints (Over.mk ρ)) :=
    have : IsSeparated (Over.mk ρ).hom := ‹_›
    StatementNotions.SchemePoints.t2Space_analyticPoints
  -- the maps of the points
  let φ := AnalyticPoints.map (X := Over.mk (j ≫ π)) (Y := Over.mk π) (Over.homMk j)
  let ψ := AnalyticPoints.map (X := Over.mk (u ≫ π)) (Y := Over.mk π) (Over.homMk u)
  have hφ : IsClosedEmbedding φ := by
    have : IsClosedImmersion (Over.homMk (U := Over.mk (j ≫ π)) (V := Over.mk π) j).left := ‹_›
    exact AnalyticPoints.isClosedEmbedding_map _
  have hψ : IsOpenEmbedding ψ := by
    have : IsOpenImmersion (Over.homMk (U := Over.mk (u ≫ π)) (V := Over.mk π) u).left := ‹_›
    exact AnalyticPoints.isOpenEmbedding_map _
  have hφψ : range φ = (range ψ)ᶜ := by
    have : IsClosedImmersion (Over.homMk (U := Over.mk (j ≫ π)) (V := Over.mk π) j).left := ‹_›
    have : IsOpenImmersion (Over.homMk (U := Over.mk (u ≫ π)) (V := Over.mk π) u).left := ‹_›
    refine (AnalyticPoints.range_map_eq_compl _).trans (congrArg compl ?_)
    refine Eq.trans ?_ (AnalyticPoints.range_map_eq_pointsIn _).symm
    exact congrArg _ (SetLike.ext' h.symm)
  obtain ⟨i', hi', hi'0, hi'φ⟩ := exists_onePointMap hφ
  obtain ⟨f, hfψ, hf0⟩ := exists_onePointCollapse hψ
  have hrange z : z ∈ range i' ↔ z ∉ range fun y => OnePoint.some (ψ y) := by
    induction z using OnePoint.rec with
    | infty => exact ⟨fun _ ⟨y, hy⟩ => OnePoint.coe_ne_infty _ hy, fun _ => ⟨_, hi'0⟩⟩
    | coe x =>
      have h1 : OnePoint.some x ∈ (range fun y => OnePoint.some (ψ y)) ↔ x ∈ range ψ :=
        ⟨fun ⟨y, hy⟩ => ⟨y, OnePoint.coe_injective hy⟩, fun ⟨y, hy⟩ => ⟨y, congrArg _ hy⟩⟩
      refine Iff.trans ⟨?_, fun ⟨y, hy⟩ => ⟨y, hy ▸ hi'φ y⟩⟩
        ((Set.ext_iff.1 hφψ x).trans (not_congr h1.symm))
      rintro ⟨y, hy⟩
      induction y using OnePoint.rec with
      | infty => exact (OnePoint.infty_ne_coe x (hi'0.symm.trans hy)).elim
      | coe y => exact ⟨y, OnePoint.coe_injective ((hi'φ y).symm.trans hy)⟩
  have hf z : z ∈ range i' ↔ f z = OnePoint.infty := by
    refine (hrange z).trans ⟨hf0 z, ?_⟩
    rintro hz ⟨y, rfl⟩
    exact OnePoint.coe_ne_infty _ ((hfψ y).symm.trans hz)
  have hsquare : IsBlowUpSquare (onePointRegularSpace (u ≫ π)) (onePointRegularSpace π)
      (regularSpace isZariskiClosedPair_pointPair) (onePointRegularSpace (j ≫ π)) f
        (.const _ point) (.const _ OnePoint.infty) i' :=
    { isRegular_f := fun hε => ⟨isRegularToOnePoint_of_isOpenImmersion π u hfψ hf0 hε.1 hε.2,
        f.continuous.comp hε.2⟩
      isRegular_g := fun _ => ⟨isRegularPairMap_pointPair _, continuous_const⟩
      isRegular_i := fun _ => ⟨isRegularToOnePoint_infty _, continuous_const⟩
      isRegular_i' := fun hε => ⟨isRegularToOnePoint_map π j hi'0 hi'φ hε.1,
        i'.continuous.comp hε.2⟩
      injective_i := Function.injective_of_subsingleton _
      injective_i' := hi'
      comm := fun x => (hf _).1 ⟨x, rfl⟩
      preimage := by
        ext z
        refine Iff.trans ?_ (hf z).symm
        exact ⟨fun ⟨_, hz⟩ => hz.symm, fun hz => ⟨point, hz.symm⟩⟩
      bijOn := by
        refine ⟨fun z hz ⟨_, hz'⟩ => hz ((hf z).2 hz'.symm), fun z hz z' hz' hzz' => ?_,
          fun w hw => ?_⟩
        · obtain ⟨y, rfl⟩ := not_not.1 (mt (hrange z).2 hz)
          obtain ⟨y', rfl⟩ := not_not.1 (mt (hrange z').2 hz')
          exact congrArg (fun y => OnePoint.some (ψ y))
            (OnePoint.coe_injective ((hfψ y).symm.trans (hzz'.trans (hfψ y'))))
        · obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h0 => hw ⟨point, h0.symm⟩
          exact ⟨OnePoint.some (ψ y), fun h0 => (hrange _).1 h0 ⟨y, rfl⟩, hfψ y⟩ }
  have := hsquare.weightPolynomial_add
  rw [weightPolynomial_onePoint, weightPolynomial_onePoint, weightPolynomial_onePoint] at this
  linear_combination -this

end FurtherNotions.WeightFiltration
