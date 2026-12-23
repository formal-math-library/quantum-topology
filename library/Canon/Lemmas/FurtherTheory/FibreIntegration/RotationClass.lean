/-
The rotation group has no equivariant class that restricts to the class of a point.
-/
import Canon.Lemmas.FurtherTheory.FibreIntegration.Examples

/-!
# The obstruction of the rotation group

The scalar `det g` gives a homomorphism of `U(2)` into its centre, which acts trivially on the
projective line.  Along it the first Chern class of the quotient bundle pulls back to `c₁` and
that of the line bundle too, while every class of a quotient group of `U(2)` by the centre pulls
back to zero.  So no class of such a group restricts to the class of a point on every fibre: it
would have to pull back to an odd multiple of `c₁`.

## Main results

* `FurtherTheory.not_exists_pointClass_of_quotient`: no such class.
-/

open AlgebraicTopology KhovanovB MulAction Topology Bundle
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace FurtherTheory

/-- The scalar matrix of the determinant. -/
def detScalar : Matrix.unitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun g := ⟨g.1.det • 1, by
    have h : star g.1.det * g.1.det = 1 := by
      have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.1 g.2)
      rwa [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
        Matrix.det_one] at h
    rw [Matrix.mem_unitaryGroup_iff', star_smul, star_one, smul_mul_smul_comm, mul_one, h,
      one_smul]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp [Matrix.det_mul, smul_smul, mul_comm g.1.det])

/-- The scalar depends continuously on the matrix. -/
theorem continuous_detScalar : Continuous detScalar :=
  (continuous_subtype_val.matrix_det.smul continuous_const).subtype_mk _

/-- A scalar acts on vectors by multiplication. -/
theorem detScalar_smul_vec (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    detScalar g • v = g.1.det • v :=
  (Matrix.smul_mulVec _ _ _).trans (congrArg _ (Matrix.one_mulVec v))

/-- A scalar fixes every line. -/
theorem detScalar_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (x : ℙ ℂ (Fin 2 → ℂ)) :
    detScalar g • x = x := by
  induction x using Projectivization.ind with | _ v hv =>
  rw [Projectivization.smul_mk]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨g.1.det, (detScalar_smul_vec g v).symm⟩

/-- The class of `e` goes to the class of its scalar over `[1 : 0]`. -/
def centralSection : C(MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ),
    borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) where
  toFun := Quotient.lift
    (fun e => BorelConstruction.mk (MilnorJoin.mapFun detScalar e) basePoint) fun e e' h => by
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
      rw [MilnorJoin.mapFun_smul]
      exact (congrArg (BorelConstruction.mk _) (detScalar_smul g basePoint).symm).trans
        (BorelChart.mk_smul_smul _ _ _)
  continuous_toFun := (BorelChart.continuous_mk.comp
    ((MilnorJoin.continuous_mapFun continuous_detScalar).prodMk continuous_const)).quotient_lift _

attribute [local instance] pointAction GVectorBundle.lineQuotientTopology
  GVectorBundle.lineQuotientAction

/-- The map of the determinant line over a point onto the quotient at `[1 : 0]`. -/
def frameMap : C(TotalSpace ℂ (detBundle PUnit.{1}).Fiber,
    TotalSpace ℂ (GVectorBundle.tautologicalQuotient 1).Fiber) where
  toFun z := GVectorBundle.quotientPoint (basePoint, ![0, z.snd 0])
  continuous_toFun := by
    have hz : Continuous fun z : TotalSpace ℂ (detBundle PUnit.{1}).Fiber => (z.proj, z.snd) :=
      continuous_induced_dom (f := GVectorBundle.totalSpaceProd PUnit.{1} (Fin 1 → ℂ))
    exact GVectorBundle.isOpenQuotientMap_quotientPoint.continuous.comp
      (continuous_const.prodMk ((by fun_prop : Continuous fun v : Fin 1 → ℂ => ![(0 : ℂ), v 0]).comp
        (continuous_snd.comp hz)))

/-- The map of the determinant line is the frame of the quotient at `[1 : 0]`. -/
theorem frameMap_mk (x : PUnit.{1}) (v : Fin 1 → ℂ) :
    frameMap ⟨x, v⟩ = ⟨basePoint, baseFrame v⟩ := by
  refine congrArg (TotalSpace.mk basePoint) (congrArg Submodule.Quotient.mk ?_)
  funext i
  fin_cases i <;> rfl

/-- The map of total spaces along the scalar. -/
def scalarBundleMap : C(borelSpace (Matrix.unitaryGroup (Fin 2) ℂ)
      (TotalSpace ℂ (detBundle PUnit.{1}).Fiber),
    borelSpace (Matrix.unitaryGroup (Fin 2) ℂ)
      (TotalSpace ℂ (GVectorBundle.tautologicalQuotient 1).Fiber)) where
  toFun := Quot.lift
    (fun p => BorelConstruction.mk (MilnorJoin.mapFun detScalar p.1) (frameMap p.2))
    fun p q ⟨g, h⟩ => by
      subst h
      change BorelConstruction.mk (MilnorJoin.mapFun detScalar p.1) (frameMap p.2) =
        BorelConstruction.mk (MilnorJoin.mapFun detScalar (g • p.1)) (frameMap (g • p.2))
      rw [MilnorJoin.mapFun_smul, ← BorelChart.mk_smul_smul (detScalar g)
        (MilnorJoin.mapFun detScalar p.1) (frameMap p.2)]
      refine congrArg (BorelConstruction.mk _) ?_
      change GVectorBundle.quotientPoint (detScalar g • basePoint, detScalar g • ![0, p.2.snd 0]) =
        GVectorBundle.quotientPoint (basePoint, ![0, g.1.det * p.2.snd 0])
      rw [detScalar_smul, detScalar_smul_vec]
      simp
  continuous_toFun := continuous_quot_lift _ (BorelChart.continuous_mk.comp
    (((MilnorJoin.continuous_mapFun continuous_detScalar).comp continuous_fst).prodMk
      (frameMap.continuous.comp continuous_snd)))

/-- **Along the scalar the quotient bundle pulls back to the determinant.** -/
theorem map_centralSection_quotientEuler :
    singularCohomologyB.map ℤ ℤ 2 centralSection quotientEuler = chernOne := by
  obtain ⟨-, u, hu, -, hpull⟩ := (isQuotientChernClass_iff quotientEuler).2 rfl
  obtain ⟨hr, u₀, hu₀, huniq, -⟩ := (isEulerClass_unitaryDetRep_iff PUnit.{1} _).2 rfl
  have hm : Set.MapsTo scalarBundleMap (detBundle PUnit.{1}).borelNonzero
      (GVectorBundle.tautologicalQuotient 1).borelNonzero := by
    rintro _ ⟨⟨e, z⟩, hz, rfl⟩
    obtain ⟨x, v⟩ := z
    refine ⟨(MilnorJoin.mapFun detScalar e, ⟨basePoint, baseFrame v⟩), ⟨trivial,
      fun h => hz.2 (baseFrame.map_eq_zero_iff.1 h)⟩, ?_⟩
    exact congrArg (BorelConstruction.mk _) (frameMap_mk x v).symm
  have hT : (detBundle PUnit.{1}).IsThomClass 1
      (relativeCohomology.map ℤ ℤ 2 scalarBundleMap hm u) := fun p x φ => by
    refine (relativeCohomology.map_map ℤ ℤ 2 _ _ _ _ u ?_).trans ?_
    · exact hm.comp ((detBundle PUnit.{1}).mapsTo_fibreFrame p x φ)
    · have e : scalarBundleMap.comp ((detBundle PUnit.{1}).fibreFrame p x φ) =
          (GVectorBundle.tautologicalQuotient 1).fibreFrame (MilnorJoin.mapFun detScalar p)
            basePoint (φ.trans baseFrame) :=
        ContinuousMap.ext fun v => congrArg (BorelConstruction.mk _) (frameMap_mk x (φ v))
      simp only [e]
      exact hu (MilnorJoin.mapFun detScalar p) basePoint (φ.trans baseFrame)
  have h : (detBundle PUnit.{1}).IsEulerClass 1 (singularCohomologyB.map ℤ ℤ 2
      (centralSection.comp (borelProjection PUnit.{1})) quotientEuler) := by
    refine ⟨hr, u₀, hu₀, huniq, ?_⟩
    rw [← huniq _ hT, ← map_forget, ← hpull, singularCohomologyB.map_map,
      singularCohomologyB.map_map]
    refine congrArg (fun F => singularCohomologyB.map ℤ ℤ (2 * 1) F quotientEuler) ?_
    ext y
    obtain ⟨e, z, rfl⟩ := BorelChart.exists_mk y
    rfl
  rw [isEulerClass_unitaryDetRep_iff] at h
  rw [chernOne, ← h, ← singularCohomologyB.map_map, map_pointBorel_map]

/-- The projective line is path connected. -/
theorem pathConnectedSpace_projectiveLine : PathConnectedSpace (ℙ ℂ (Fin 2 → ℂ)) := by
  have : PathConnectedSpace {v : Fin 2 → ℂ // v ≠ 0} :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_singleton_of_one_lt_rank (by
        rw [← Module.finrank_eq_rank, ← Module.finrank_mul_finrank ℝ ℂ,
          Complex.finrank_real_complex, Module.finrank_fin_fun]
        norm_num) 0)
  exact GVectorBundle.isOpenQuotientMap_projectivization_mk.surjective.pathConnectedSpace
    GVectorBundle.isOpenQuotientMap_projectivization_mk.continuous

/-- Exchanging orthogonal lines does not change the pull-back along the scalar. -/
theorem borelFlip_comp_centralSection_homotopic :
    (borelFlip.comp centralSection).Homotopic centralSection := by
  have := pathConnectedSpace_projectiveLine
  obtain ⟨γ⟩ := PathConnectedSpace.joined (KhovanovB.flip basePoint) basePoint
  let F : unitInterval × MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ) →
      borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ)) := fun p =>
    Quotient.liftOn p.2 (fun e => BorelConstruction.mk (MilnorJoin.mapFun detScalar e) (γ p.1))
      fun e e' h => by
        obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
        rw [MilnorJoin.mapFun_smul]
        exact (congrArg (BorelConstruction.mk _) (detScalar_smul g (γ p.1)).symm).trans
          (BorelChart.mk_smul_smul _ _ _)
  have hF : Continuous F :=
    (IsOpenQuotientMap.id.prodMap (⟨MilnorJoin.surjective_proj, MilnorJoin.continuous_proj,
      MilnorJoin.isOpenMap_proj⟩ : IsOpenQuotientMap (MilnorJoin.proj
        (Matrix.unitaryGroup (Fin 2) ℂ)))).continuous_comp_iff.1
      (BorelChart.continuous_mk.comp (((MilnorJoin.continuous_mapFun continuous_detScalar).comp
        continuous_snd).prodMk (γ.continuous.comp continuous_fst)))
  refine ⟨⟨⟨F, hF⟩, fun b => ?_, fun b => ?_⟩⟩
  · obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
    exact congrArg (BorelConstruction.mk _) γ.source
  · obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
    exact congrArg (BorelConstruction.mk _) γ.target

/-- Along the scalar `c₁` pulls back to its double. -/
theorem map_centralSection_chernOne :
    singularCohomologyB.map ℤ ℤ 2 centralSection
        (singularCohomologyB.map ℤ ℤ 2 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) chernOne) =
      chernOne + chernOne := by
  have h := congrArg (singularCohomologyB.map ℤ ℤ 2 centralSection) map_borelFlip_quotientEuler
  rw [map_sub, map_centralSection_quotientEuler, singularCohomologyB.map_map,
    singularCohomologyB.map_apply_eq_of_homotopic 2 borelFlip_comp_centralSection_homotopic,
    map_centralSection_quotientEuler] at h
  exact eq_add_of_sub_eq h.symm

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MulAction H (ℙ ℂ (Fin 2 → ℂ))] [ContinuousSMul H (ℙ ℂ (Fin 2 → ℂ))]

omit [IsTopologicalGroup H] [ContinuousSMul H (ℙ ℂ (Fin 2 → ℂ))] in
/-- **A group through which `U(2)` acts and that kills the scalars has no class that restricts to
the class of a point on every fibre.** -/
theorem not_exists_pointClass_of_quotient (φ : Matrix.unitaryGroup (Fin 2) ℂ →* H)
    (hφ : Continuous φ) (hact : ∀ g (x : ℙ ℂ (Fin 2 → ℂ)), φ g • x = g • x)
    (hker : ∀ g, φ (detScalar g) = 1) :
    ¬ ∃ q : singularCohomologyB ℤ (borelSpace H (ℙ ℂ (Fin 2 → ℂ))) ℤ 2, ∀ e : MilnorJoin.Point H,
      IsPointClass (singularCohomologyB.map ℤ ℤ 2 (KhovanovB.fibreInclusion e) q) := by
  rintro ⟨q₀, hq₀⟩
  let Φ : C(borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ)),
      borelSpace H (ℙ ℂ (Fin 2 → ℂ))) :=
    ⟨Quot.lift (fun p => BorelConstruction.mk (MilnorJoin.mapFun φ p.1) p.2) fun p r ⟨g, h⟩ => by
      subst h
      change BorelConstruction.mk (MilnorJoin.mapFun φ p.1) p.2 =
        BorelConstruction.mk (MilnorJoin.mapFun φ (g • p.1)) (g • p.2)
      rw [MilnorJoin.mapFun_smul, ← hact, BorelChart.mk_smul_smul],
      continuous_quot_lift _ (BorelChart.continuous_mk.comp
        (((MilnorJoin.continuous_mapFun hφ).comp continuous_fst).prodMk continuous_snd))⟩
  let L : C(MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ), MilnorJoin.Point H) :=
    ⟨Quotient.lift (fun e => MilnorJoin.mapFun φ (MilnorJoin.mapFun detScalar e)) fun e e' h => by
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
      rw [MilnorJoin.mapFun_smul, MilnorJoin.mapFun_smul, hker, one_smul],
      ((MilnorJoin.continuous_mapFun hφ).comp
        (MilnorJoin.continuous_mapFun continuous_detScalar)).quotient_lift _⟩
  let J : C(MilnorJoin.Point H, borelSpace H (ℙ ℂ (Fin 2 → ℂ))) :=
    ⟨fun e => BorelConstruction.mk e basePoint,
      BorelChart.continuous_mk.comp (continuous_id.prodMk continuous_const)⟩
  have hzero : singularCohomologyB.map ℤ ℤ 2 centralSection
      (singularCohomologyB.map ℤ ℤ 2 Φ q₀) = 0 := by
    obtain ⟨x₀, hx₀⟩ := (contractible_iff_id_nullhomotopic (MilnorJoin.Point H)).1 inferInstance
    obtain ⟨ζ, hζ⟩ := singularCohomologyB.exists_mk_eq (singularCohomologyB.map ℤ ℤ 2 J q₀)
    obtain ⟨hc, hc0⟩ := exists_classOf_const_eq_zero (X := MilnorJoin.Point H) x₀ ζ.1
    have hJ : singularCohomologyB.map ℤ ℤ 2 J q₀ = 0 := by
      have h := singularCohomologyB.map_apply_eq_of_homotopic (R := ℤ) 2 hx₀
        (singularCohomologyB.map ℤ ℤ 2 J q₀)
      rw [singularCohomologyB.map_id, ← hζ, map_classOf _ ζ.2 rfl hc, hc0] at h
      exact hζ.symm.trans h
    rw [singularCohomologyB.map_map, show Φ.comp centralSection = J.comp L from
      ContinuousMap.ext fun b => by
        obtain ⟨e, rfl⟩ := MilnorJoin.surjective_proj b
        rfl, ← singularCohomologyB.map_map, hJ, map_zero]
  set e : MilnorJoin.Point (Matrix.unitaryGroup (Fin 2) ℂ) := MilnorJoin.vertex 1
  obtain ⟨a, b, hab⟩ := exists_eq_zsmul_add bijective_evenEval_projectiveLine
    (singularCohomologyB.map ℤ ℤ 2 Φ q₀ - quotientEuler)
  have hw := isPointClass_map_fibreInclusion ((isQuotientChernClass_iff _).2 rfl) e
  have hw' : singularCohomologyB.map ℤ ℤ 2 (KhovanovB.fibreInclusion e)
      (singularCohomologyB.map ℤ ℤ 2 Φ q₀) =
        singularCohomologyB.map ℤ ℤ 2 (KhovanovB.fibreInclusion e) quotientEuler := by
    rw [singularCohomologyB.map_map]
    exact existsUnique_isPointClass.unique (hq₀ (MilnorJoin.mapFun φ e)) hw
  have hc : singularCohomologyB.map ℤ ℤ 2 (KhovanovB.fibreInclusion e)
      (singularCohomologyB.map ℤ ℤ 2 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) chernOne) = 0 := by
    obtain ⟨ζ, hζ⟩ := singularCohomologyB.exists_mk_eq chernOne
    obtain ⟨hc, hc0⟩ := exists_classOf_const_eq_zero (X := ℙ ℂ (Fin 2 → ℂ))
      (MilnorJoin.proj (Matrix.unitaryGroup (Fin 2) ℂ) e) ζ.1
    rw [singularCohomologyB.map_map, show (borelProjection (ℙ ℂ (Fin 2 → ℂ))).comp
      (KhovanovB.fibreInclusion e) = ContinuousMap.const _
        (MilnorJoin.proj (Matrix.unitaryGroup (Fin 2) ℂ) e) from rfl, ← hζ,
      map_classOf _ ζ.2 rfl hc]
    exact hc0
  have hb : b = 0 := by
    have h := congrArg (singularCohomologyB.map ℤ ℤ 2 (KhovanovB.fibreInclusion e)) hab
    rw [map_sub, hw', sub_self, map_add, map_zsmul, map_zsmul, hc, zsmul_zero, zero_add] at h
    exact eq_zero_of_smul_isPointClass hw h.symm
  subst hb
  rw [zero_zsmul, add_zero, sub_eq_iff_eq_add] at hab
  rw [hab, map_add, map_zsmul, map_centralSection_chernOne, map_centralSection_quotientEuler,
    zsmul_add] at hzero
  have h := congrArg (singularCohomologyB.map ℤ ℤ 2 (borelProjection (ℙ ℂ (Fin 2 → ℂ)))) hzero
  rw [map_add, map_add, map_zsmul, map_zero] at h
  have := (eq_zero_of_zsmul_add bijective_evenEval_projectiveLine (a := a + a + 1) (b := 0)
    (by rw [zero_zsmul, add_zero, add_zsmul, add_zsmul, one_zsmul]; exact h)).1
  omega

end FurtherTheory

end
