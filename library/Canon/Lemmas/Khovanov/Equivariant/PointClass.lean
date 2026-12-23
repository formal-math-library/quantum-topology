/-
The class of a point of the projective line and the quotient bundle.
-/
import Canon.Khovanov.UniversalFrobenius.Equivariant
import Canon.Lemmas.OpenCochains.ComplexOrientation
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Lemmas.SingularCohomology.SphereFactor
import Canon.Lemmas.SingularCohomology.Zero

/-!
# The class of a point of the projective line

The chart `z ↦ [1 : z]` gives `H^2(ℂP^1, ℂP^1 ∖ [1 : 0]; ℤ) ≅ H^2(ℂ, ℂ ∖ 0; ℤ)` by excision, so
there is exactly one point class, and as the complement of a point is contractible it has
infinite order.  The image of the constant vector `(-1, 0)` is a section of the quotient bundle
with a single zero, at `[1 : 0]`, so the first Chern class of the quotient bundle restricts to the
point class on every fibre.

## Main results

* `KhovanovB.existsUnique_isPointClass`.
* `KhovanovB.eq_zero_of_smul_isPointClass`.
* `KhovanovB.isPointClass_map_fibreInclusion`.
-/

open AlgebraicTopology MulAction Topology Set
open scoped LinearAlgebra.Projectivization

namespace KhovanovB

attribute [local instance] GVectorBundle.lineQuotientTopology GVectorBundle.lineQuotientAction

/-- The complement of `[1 : 0]` consists of the lines with second coordinate not zero. -/
theorem compl_basePoint :
    ({basePoint}ᶜ : Set (ℙ ℂ (Fin 2 → ℂ))) = GVectorBundle.affineSet 1 := by
  ext x
  induction x using Projectivization.ind with
  | h v hv =>
    rw [(GVectorBundle.normalVec_mk 1 ⟨v, hv⟩).1, Set.mem_compl_singleton_iff, ne_eq, basePoint,
      Projectivization.mk_eq_mk_iff']
    refine not_congr ⟨fun ⟨a, ha⟩ => by simpa using (congrFun ha 1).symm,
      fun (h : v 1 = 0) => ⟨v 0, ?_⟩⟩
    funext i
    fin_cases i <;> simp [h]

/-- The lines with first coordinate not zero are those of the chart. -/
noncomputable def baseChartHomeo :
    (Fin 1 → ℂ) ≃ₜ ↥(GVectorBundle.affineSet (0 : Fin 2)) where
  toFun z := ⟨baseChart z, (GVectorBundle.normalVec_mk 0 ⟨![1, z 0], fun h =>
    one_ne_zero (congrFun h 0)⟩).1.2 one_ne_zero⟩
  invFun x _ := GVectorBundle.normalVec 0 x.1 1
  left_inv z := by
    funext i
    rw [Subsingleton.elim i 0]
    change GVectorBundle.normalVec 0 (baseChart z) 1 = z 0
    rw [baseChart, ContinuousMap.coe_mk,
      (GVectorBundle.normalVec_mk 0 ⟨![1, z 0], fun h => one_ne_zero (congrFun h 0)⟩).2]
    simp
  right_inv := by
    rintro ⟨x, hx⟩
    induction x using Projectivization.ind with
    | h v hv =>
      have hv0 : v 0 ≠ 0 := (GVectorBundle.normalVec_mk 0 ⟨v, hv⟩).1.1 hx
      refine Subtype.ext ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(v 0)⁻¹, ?_⟩)
      have e : GVectorBundle.normalVec 0 (Projectivization.mk ℂ v hv) = (v 0)⁻¹ • v :=
        (GVectorBundle.normalVec_mk 0 ⟨v, hv⟩).2
      change (v 0)⁻¹ • v = ![1, GVectorBundle.normalVec 0 (Projectivization.mk ℂ v hv) 1]
      rw [e]
      funext i
      fin_cases i <;> simp [hv0]
  continuous_toFun := baseChart.continuous.subtype_mk _
  continuous_invFun := continuous_pi fun _ => (continuous_apply 1).comp
    ((GVectorBundle.continuousOn_normalVec 0).comp_continuous continuous_subtype_val fun x => x.2)

/-- The chart is an embedding. -/
theorem isEmbedding_baseChart : IsEmbedding baseChart :=
  IsEmbedding.subtypeVal.comp baseChartHomeo.isEmbedding

/-- Excision along an embedding, for a subset given up to equality. -/
theorem bijective_map_excision_of_eq {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
    (ι : C(W, X)) (hι : IsEmbedding ι) (V : Set X)
    (hUV : interior (Set.range ι) ∪ interior V = Set.univ) {S : Set W} (hS : S = ι ⁻¹' V)
    (hm : MapsTo ι S V) :
    Function.Bijective (relativeCohomology.map ℤ ℤ 2 ι hm) := by
  subst hS
  exact relativeCohomology.bijective_map_excision ℤ ℤ ι hι V hUV 2 hm

/-- **Excision.**  The chart identifies `H^2(ℂP^1, ℂP^1 ∖ [1 : 0])` with `H^2(ℂ, ℂ ∖ 0)`. -/
theorem bijective_map_baseChart :
    Function.Bijective (relativeCohomology.map ℤ ℤ 2 baseChart mapsTo_baseChart) := by
  refine bijective_map_excision_of_eq baseChart isEmbedding_baseChart _ ?_ ?_ _
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := GVectorBundle.exists_mem_affineSet x
    fin_cases i
    · refine Or.inl (interior_maximal ?_ (GVectorBundle.isOpen_affineSet 0) hi)
      intro y hy
      exact ⟨baseChartHomeo.symm ⟨y, hy⟩,
        congrArg Subtype.val (baseChartHomeo.apply_symm_apply ⟨y, hy⟩)⟩
    · rw [compl_basePoint, (GVectorBundle.isOpen_affineSet 1).interior_eq]
      exact Or.inr hi
  · refine Set.ext fun z => ⟨fun hz => mapsTo_baseChart hz, fun hz h => hz ?_⟩
    rw [Set.mem_singleton_iff] at h ⊢
    subst h
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, by
      funext i
      fin_cases i <;> simp⟩

/-- **There is exactly one class of a point.** -/
theorem existsUnique_isPointClass : ∃! w, IsPointClass w := by
  obtain ⟨v, hv⟩ := bijective_map_baseChart.2 (relativeCohomology.complexGenerator 1)
  refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
  rintro _ ⟨v', hv', rfl⟩
  rw [bijective_map_baseChart.1 (hv'.trans hv.symm)]

/-- The complement of `[1 : 0]` is contractible. -/
theorem contractibleSpace_compl_basePoint :
    ContractibleSpace ↥({basePoint}ᶜ : Set (ℙ ℂ (Fin 2 → ℂ))) := by
  let f : ↥({basePoint}ᶜ : Set (ℙ ℂ (Fin 2 → ℂ))) ≃ₜ ℂ :=
    { toFun := fun x => GVectorBundle.normalVec 1 x.1 0
      invFun := fun c => ⟨Projectivization.mk ℂ ![c, 1] fun h => one_ne_zero (congrFun h 1), by
        rw [compl_basePoint]
        exact (GVectorBundle.normalVec_mk 1 ⟨![c, 1], fun h =>
          one_ne_zero (congrFun h 1)⟩).1.2 one_ne_zero⟩
      left_inv := by
        rintro ⟨x, hx⟩
        induction x using Projectivization.ind with
        | h v hv =>
          rw [compl_basePoint] at hx
          have hv1 : v 1 ≠ 0 := (GVectorBundle.normalVec_mk 1 ⟨v, hv⟩).1.1 hx
          refine Subtype.ext ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(v 1)⁻¹, ?_⟩)
          have e : GVectorBundle.normalVec 1 (Projectivization.mk ℂ v hv) = (v 1)⁻¹ • v :=
            (GVectorBundle.normalVec_mk 1 ⟨v, hv⟩).2
          change (v 1)⁻¹ • v = ![GVectorBundle.normalVec 1 (Projectivization.mk ℂ v hv) 0, 1]
          rw [e]
          funext i
          fin_cases i <;> simp [hv1]
      right_inv := fun c => by
        change GVectorBundle.normalVec 1 (Projectivization.mk ℂ ![c, 1] _) 0 = c
        rw [(GVectorBundle.normalVec_mk 1 ⟨![c, 1], fun h => one_ne_zero (congrFun h 1)⟩).2]
        simp
      continuous_toFun := (continuous_apply 0).comp
        ((GVectorBundle.continuousOn_normalVec 1).comp_continuous continuous_subtype_val
          fun x => compl_basePoint.subset x.2)
      continuous_invFun := (GVectorBundle.isOpenQuotientMap_projectivization_mk.continuous.comp
        ((by fun_prop : Continuous fun c : ℂ => ![c, (1 : ℂ)]).subtype_mk
          fun c h => one_ne_zero (congrFun h 1))).subtype_mk fun c => by
            rw [compl_basePoint]
            exact (GVectorBundle.normalVec_mk 1 ⟨![c, 1], fun h =>
              one_ne_zero (congrFun h 1)⟩).1.2 one_ne_zero }
  exact f.contractibleSpace

/-- The first cohomology of the complement of `[1 : 0]` is zero. -/
theorem subsingleton_cohomology_one_compl_basePoint :
    Subsingleton (singularCohomologyB ℤ ↥({basePoint}ᶜ : Set (ℙ ℂ (Fin 2 → ℂ))) ℤ 1) := by
  have := contractibleSpace_compl_basePoint
  obtain ⟨x₀, hx₀⟩ := (contractible_iff_id_nullhomotopic _).1 this
  refine subsingleton_of_forall_eq 0 fun β => ?_
  have hβ := (singularCohomologyB.map_apply_eq_of_homotopic (R := ℤ) 1 hx₀ β).symm
  have := subsingleton_singularCohomology_of_subsingleton ℤ PUnit.{1} ℤ one_ne_zero
  have e : (ContinuousMap.const ↥({basePoint}ᶜ : Set (ℙ ℂ (Fin 2 → ℂ))) x₀) =
      (ContinuousMap.const PUnit.{1} x₀).comp (ContinuousMap.const _ PUnit.unit) := rfl
  rw [e, singularCohomologyB.map_id, ← singularCohomologyB.map_map,
    Subsingleton.elim (singularCohomologyB.map ℤ ℤ 1 (ContinuousMap.const PUnit.{1} x₀) β) 0,
    map_zero] at hβ
  exact hβ.symm

/-- Forgetting the subspace is injective in degree `2` when the first cohomology of the
subspace is zero. -/
theorem injective_forget_two {X : Type} [TopologicalSpace X] {S : Set X}
    (hS : Subsingleton (singularCohomologyB ℤ ↥S ℤ 1)) :
    Function.Injective (relativeCohomology.forget ℤ X ℤ S 2) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hc' : φ.1 ∈ singularCoboundariesB ℤ X ℤ 2 :=
    singularCohomologyB.mk_eq_zero_iff.1
      (show (Submodule.Quotient.mk ⟨φ.1, φ.2.2⟩ : singularCohomologyB ℤ X ℤ 2) = 0 from hc)
  obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 hc'
  have hd : singularCoboundary ℤ ↥S ℤ 1
      (singularCochainMap ℤ ℤ 1 ((ContinuousMap.id X).restrict S) ψ) = 0 := by
    rw [← singularCochainMap_singularCoboundary, hψ]
    exact mem_relativeCochains_iff_restrict_eq_zero.1 φ.2.1
  obtain ⟨ζ, hζ⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    (hS.elim (Submodule.Quotient.mk
      (⟨_, LinearMap.mem_ker.2 hd⟩ : singularCocyclesB ℤ ↥S ℤ 1) :
        singularCohomologyB ℤ ↥S ℤ 1) 0))
  rw [relativeCohomology.mk_eq_zero_iff]
  refine mem_relativeCoboundaries_succ_iff.2 ⟨ψ - singularCoboundary ℤ X ℤ 0
    (singularCochainExtend ℤ ℤ 0 ((ContinuousMap.id X).restrict S) ζ), ?_, ?_⟩
  · rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub, singularCochainMap_singularCoboundary,
      singularCochainMap_singularCochainExtend 0 _ (restrict_id_injective S), hζ, sub_self]
  · rw [map_sub, singularCoboundary_sq_apply, sub_zero, hψ]

/-- **The point class has infinite order.** -/
theorem eq_zero_of_smul_isPointClass {w : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2}
    (hw : IsPointClass w) {k : ℤ} (hk : k • w = 0) : k = 0 := by
  obtain ⟨v, hv, rfl⟩ := hw
  have hkv : k • v = 0 := injective_forget_two subsingleton_cohomology_one_compl_basePoint
    (by rw [map_smul, hk, map_zero])
  have hg : k • relativeCohomology.complexGenerator 1 = 0 := by
    rw [← hv, ← map_smul, hkv, map_zero]
  let j : C(ℂ, Fin 1 → ℂ) := ⟨fun z _ => z, continuous_pi fun _ => continuous_id⟩
  have hj : MapsTo j ({0}ᶜ : Set ℂ) ({0}ᶜ : Set (Fin 1 → ℂ)) := fun _ hz h => hz (congrFun h 0)
  have h := congrArg (relativeCohomology.map ℤ ℤ 2 j hj) hg
  rw [OpenCochains.complexGenerator_one, map_smul, map_zero,
    relativeCohomology.map_map_of_comp_eq_id ℤ ℤ 2 OpenCochains.oneCoord j
      OpenCochains.mapsTo_oneCoord hj rfl] at h
  exact OpenCochains.eq_zero_of_smul_complexClass h

/-- A pull-back of an absolute class of a pair is that of its relative class. -/
theorem map_forget {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}
    (n : ℕ) (f : C(X, Y)) (hf : MapsTo f S T) (c : relativeCohomology ℤ Y ℤ T n) :
    singularCohomologyB.map ℤ ℤ n f (relativeCohomology.forget ℤ Y ℤ T n c) =
      relativeCohomology.forget ℤ X ℤ S n (relativeCohomology.map ℤ ℤ n f hf c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- The image of the constant vector `(-1, 0)`, a section of the quotient bundle. -/
noncomputable def quotientSection :
    C(ℙ ℂ (Fin 2 → ℂ), Bundle.TotalSpace ℂ (GVectorBundle.tautologicalQuotient 1).Fiber) :=
  ⟨fun x => GVectorBundle.quotientPoint (x, ![-1, 0]),
    GVectorBundle.isOpenQuotientMap_quotientPoint.continuous.comp
      (continuous_id.prodMk continuous_const)⟩

/-- The class of `w` in the quotient by the line of `v` is zero exactly when `w` is a multiple
of `v`. -/
theorem quotient_eq_zero_iff {v w : Fin 2 → ℂ} (hv : v ≠ 0) :
    (Submodule.Quotient.mk w : GVectorBundle.LineQuotient 1 (Projectivization.mk ℂ v hv)) = 0 ↔
      ∃ a : ℂ, a • v = w := by
  rw [Submodule.Quotient.mk_eq_zero, Projectivization.submodule_mk, Submodule.mem_span_singleton]

/-- The section lifted to the fibre over a point of `EU(2)`. -/
noncomputable def fibreSection (e : MilnorJoin.Point (Matrix.unitaryGroup (Fin 2) ℂ)) :
    C(ℙ ℂ (Fin 2 → ℂ), borelSpace (Matrix.unitaryGroup (Fin 2) ℂ)
      (Bundle.TotalSpace ℂ (GVectorBundle.tautologicalQuotient 1).Fiber)) :=
  ⟨fun x => BorelConstruction.mk e (quotientSection x),
    BorelChart.continuous_mk.comp (continuous_const.prodMk quotientSection.continuous)⟩

/-- The section vanishes at `[1 : 0]` only. -/
theorem mapsTo_fibreSection (e : MilnorJoin.Point (Matrix.unitaryGroup (Fin 2) ℂ)) :
    MapsTo (fibreSection e) ({basePoint}ᶜ : Set (ℙ ℂ (Fin 2 → ℂ)))
      (GVectorBundle.tautologicalQuotient 1).borelNonzero := by
  intro x hx
  refine ⟨(e, quotientSection x), ⟨trivial, ?_⟩, rfl⟩
  induction x using Projectivization.ind with
  | h v hv =>
    intro h
    obtain ⟨a, ha⟩ := (quotient_eq_zero_iff hv).1 h
    rw [compl_basePoint] at hx
    have hv1 := (GVectorBundle.normalVec_mk 1 ⟨v, hv⟩).1.1 hx
    have ha0 : a = 0 := by simpa [hv1] using congrFun ha 1
    simpa [ha0] using congrFun ha 0

/-- The map `a ↦ [(0, a)]` into the quotient at `[1 : 0]`. -/
noncomputable def baseFrameMap :
    (Fin 1 → ℂ) →ₗ[ℂ] GVectorBundle.LineQuotient 1 basePoint :=
  (Submodule.mkQ _).comp (LinearMap.pi ![0, LinearMap.proj 0])

/-- The identification of `ℂ` with the fibre of the quotient bundle at `[1 : 0]`. -/
noncomputable def baseFrame :
    (Fin 1 → ℂ) ≃ₗ[ℂ] (GVectorBundle.tautologicalQuotient 1).Fiber basePoint :=
  LinearEquiv.ofBijective baseFrameMap (by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      obtain ⟨a, ha⟩ := (quotient_eq_zero_iff _).1 hz
      funext i
      rw [Subsingleton.elim i 0]
      simpa using (congrFun ha 1).symm
    · intro x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine ⟨fun _ => v 1, (Submodule.Quotient.eq _).2 ?_⟩
      rw [basePoint, Projectivization.submodule_mk, Submodule.mem_span_singleton]
      refine ⟨-v 0, funext fun i => ?_⟩
      fin_cases i <;> simp)

/-- **The quotient bundle restricts to the point class.**  On the fibre over every point of
`BU(2)` the first Chern class of the quotient bundle is the class of a point. -/
theorem isPointClass_map_fibreInclusion
    {q : singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
    (hq : IsQuotientChernClass q) (e : MilnorJoin.Point (Matrix.unitaryGroup (Fin 2) ℂ)) :
    IsPointClass (singularCohomologyB.map ℤ ℤ 2 (fibreInclusion e) q) := by
  obtain ⟨-, u, hu, -, hpull⟩ := hq
  refine ⟨relativeCohomology.map ℤ ℤ 2 (fibreSection e) (mapsTo_fibreSection e) u, ?_, ?_⟩
  · have hm : MapsTo ((fibreSection e).comp baseChart) ({0}ᶜ : Set (Fin 1 → ℂ))
        (GVectorBundle.tautologicalQuotient 1).borelNonzero :=
      (mapsTo_fibreSection e).comp mapsTo_baseChart
    refine (relativeCohomology.map_map ℤ ℤ 2 _ _ _ _ u hm).trans ?_
    have hc : Continuous fun p : unitInterval × (Fin 1 → ℂ) =>
        GVectorBundle.quotientPoint (baseChart (((p.1 : ℝ) : ℂ) • p.2), ![0, p.2 0]) :=
      GVectorBundle.isOpenQuotientMap_quotientPoint.continuous.comp
        ((baseChart.continuous.comp (by fun_prop)).prodMk (by fun_prop))
    let H : C(unitInterval × (Fin 1 → ℂ), borelSpace (Matrix.unitaryGroup (Fin 2) ℂ)
        (Bundle.TotalSpace ℂ (GVectorBundle.tautologicalQuotient 1).Fiber)) :=
      ⟨_, BorelChart.continuous_mk.comp ((continuous_const (y := e)).prodMk hc)⟩
    have h0 : ∀ z, H (0, z) =
        (GVectorBundle.tautologicalQuotient 1).fibreFrame e basePoint baseFrame z := fun z => by
      refine congrArg (BorelConstruction.mk e) ?_
      change GVectorBundle.quotientPoint (baseChart (((0 : unitInterval) : ℂ) • z), ![0, z 0]) =
        GVectorBundle.quotientPoint (basePoint, _)
      have hb : baseChart (((0 : unitInterval) : ℂ) • z) = basePoint :=
        (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, by
          funext i
          fin_cases i <;> simp⟩
      rw [hb]
      refine congrArg (Bundle.TotalSpace.mk basePoint) (congrArg Submodule.Quotient.mk ?_)
      funext i
      fin_cases i <;> rfl
    have h1 : ∀ z, H (1, z) = (fibreSection e).comp baseChart z := fun z => by
      refine congrArg (BorelConstruction.mk e) ?_
      change GVectorBundle.quotientPoint (baseChart (((1 : unitInterval) : ℂ) • z), ![0, z 0]) =
        GVectorBundle.quotientPoint (baseChart z, ![-1, 0])
      rw [show (((1 : unitInterval) : ℝ) : ℂ) • z = z by simp]
      refine congrArg (Bundle.TotalSpace.mk (baseChart z)) ((Submodule.Quotient.eq _).2 ?_)
      rw [baseChart, ContinuousMap.coe_mk, Projectivization.submodule_mk,
        Submodule.mem_span_singleton]
      refine ⟨1, funext fun i => ?_⟩
      fin_cases i <;> simp
    have hH : ∀ t, ∀ z ∈ ({0}ᶜ : Set (Fin 1 → ℂ)),
        H (t, z) ∈ (GVectorBundle.tautologicalQuotient 1).borelNonzero := fun t z hz => by
      refine ⟨(e, _), ⟨trivial, fun h => hz ?_⟩, rfl⟩
      obtain ⟨a, ha⟩ := (quotient_eq_zero_iff _).1 h
      have ha0 : a = 0 := by simpa using congrFun ha 0
      funext i
      rw [Subsingleton.elim i 0]
      simpa [ha0] using (congrFun ha 1).symm
    rw [← relativeCohomology.map_eq_of_homotopy ℤ ℤ 2
      ((GVectorBundle.tautologicalQuotient 1).mapsTo_fibreFrame e basePoint baseFrame) hm H h0 h1
      hH]
    exact hu e basePoint baseFrame
  · rw [← map_forget, ← hpull]
    refine (singularCohomologyB.map_map _ _ _ q).trans ?_
    rfl

end KhovanovB
