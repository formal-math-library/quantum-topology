/-
The equivariant cohomology of the projective line.
-/
import Canon.Lemmas.Khovanov.Equivariant.Chern
import Canon.Lemmas.Khovanov.Equivariant.Involution
import Canon.Lemmas.Khovanov.Equivariant.PuncturedPlane
import Canon.Lemmas.Khovanov.Equivariant.QuotientComplement
import Canon.Lemmas.Khovanov.Equivariant.QuotientDeterminant
import Canon.Lemmas.OpenCochains.ProductClass

/-!
# The equivariant cohomology of the projective line

The complement of the zero section of the quotient `Q = ℂ²/L` on the projective line is the
punctured plane, so the Gysin sequence of `Q` makes `H^*_{U(2)}(ℂP^1)` the polynomial ring on
`c₁` and the Euler class `q` of `Q`.  The involution that exchanges orthogonal lines carries `q`
to `c₁ - q`, and the plane is the sum of the quotients by a line and by its orthogonal line, so
`c₂ = (c₁ - q) q`.

## Main results

* `KhovanovB.bijective_evenEval_projectiveLine`.
* `KhovanovB.map_borelProjection_chernTwo_eq_cup`.
-/

open AlgebraicTopology MulAction Topology Bundle BorelChart OpenCochains Set
open scoped LinearAlgebra.Projectivization

namespace KhovanovB

attribute [local instance] GVectorBundle.lineQuotientTopology GVectorBundle.lineQuotientAction

/-- The line orthogonal to a vector. -/
noncomputable def perpLine : C(puncturedPlane, ℙ ℂ (Fin 2 → ℂ)) :=
  lineOf.comp perp

/-- The orthogonal line is equivariant. -/
theorem perpLine_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (v : puncturedPlane) :
    perpLine (g • v) = g • perpLine v :=
  lineOf_perp_smul g v

/-- The Gysin sequence of the quotient bundle is short exact. -/
theorem isShortGysin_quotientEuler :
    IsShortGysin (mapSpace perpLine perpLine_smul) quotientEuler := by
  obtain ⟨η, hη, he⟩ := quotientCover.borelAtlas.exists_gysinData ℤ
  refine (hasThomIso_of_thomHom hη).isShortGysin quotientCover.borelAtlas.comp_zeroSection
    quotientCover.borelAtlas.zeroSection_comp_homotopic
    (imageHomeomorph isOpenEmbedding_complementSection complementSection_smul
      range_complementSection) (fun y => ?_) ?_ he
  · obtain ⟨e, v, rfl⟩ := exists_mk y
    rfl
  · refine surjective_map_of_surjective_evenEval ℤ (fun _ : Unit => 2) (fun _ => even_two) _
      (v := fun _ => detEuler (ℙ ℂ (Fin 2 → ℂ))) ?_
    rw [map_detEuler perpLine perpLine_smul]
    exact ((bijective_evenEval_unit ℤ even_two _).2 bijective_aeval_detEuler).2

/-- The quotient bundle has a section without zeros over the punctured plane. -/
theorem map_perpLine_quotientEuler :
    singularCohomologyB.map ℤ ℤ 2 (mapSpace perpLine perpLine_smul) quotientEuler = 0 :=
  (isShortGysin_quotientEuler.ker 0 quotientEuler).2 ⟨GradedMonoid.GOne.one,
    DirectSum.of_injective 2 ((DirectSum.of_mul_of (A := fun k => singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k)
      GradedMonoid.GOne.one quotientEuler).symm.trans (one_mul _))⟩

/-- **`H^*_{U(2)}(ℂP^1)` is the polynomial ring on `c₁` and `q`.** -/
theorem bijective_evenEval_projectiveLine :
    Function.Bijective (evenEval ℤ ![2, 2] (even_pair even_two even_two)
      (classPair ℤ (singularCohomologyB.map ℤ ℤ 2 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) chernOne)
        quotientEuler)) := by
  rw [map_borelProjection_chernOne]
  obtain ⟨hlow, hker, hinj⟩ := isShortGysin_quotientEuler
  exact bijective_evenEval_pair ℤ (a := 2) (m := 2) even_two even_two two_pos
    (c := detEuler (ℙ ℂ (Fin 2 → ℂ))) hlow hker hinj (by
      rw [map_detEuler perpLine perpLine_smul]
      exact bijective_aeval_detEuler)

/-- The involution of the Borel construction of the projective line. -/
noncomputable abbrev borelFlip :
    C(borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ)),
      borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) :=
  mapSpace flip flip_smul

/-- It is an involution. -/
theorem borelFlip_comp_borelFlip : borelFlip.comp borelFlip = ContinuousMap.id _ := by
  ext y
  obtain ⟨e, x, rfl⟩ := exists_mk y
  exact congrArg (BorelConstruction.mk e) (flip_flip x)

/-- **The involution carries `q` to `c₁ - q`.** -/
theorem map_borelFlip_quotientEuler :
    singularCohomologyB.map ℤ ℤ 2 borelFlip quotientEuler =
      singularCohomologyB.map ℤ ℤ 2 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) chernOne -
        quotientEuler := by
  rw [map_borelProjection_chernOne]
  have hB := bijective_evenEval_projectiveLine
  rw [map_borelProjection_chernOne] at hB
  have hf : borelFlip.comp (mapSpace perpLine perpLine_smul) = mapSpace lineOf lineOf_smul := by
    ext y
    obtain ⟨e, v, rfl⟩ := exists_mk y
    exact congrArg (BorelConstruction.mk e)
      ((congrArg flip (flip_lineOf v).symm).trans (flip_flip _))
  refine map_involution_eq_sub hB borelFlip borelFlip_comp_borelFlip
    (map_detEuler flip flip_smul) _ map_perpLine_quotientEuler
    (map_detEuler perpLine perpLine_smul) (hf ▸ map_lineOf_quotientEuler) fun k hk => ?_
  have h := bijective_aeval_detEuler.1 (a₁ := k • Polynomial.X) (a₂ := 0) (by
    rw [map_zsmul, Polynomial.aeval_X, ← map_zsmul, hk, map_zero, map_zero])
  simpa using congrArg (fun P => P.coeff 1) h

/-- The class of a vector modulo the line orthogonal to the given one. -/
noncomputable def orthQuotient :
    C(ℙ ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ),
      TotalSpace ℂ (GVectorBundle.tautologicalQuotient 1).Fiber) :=
  ⟨fun p => GVectorBundle.quotientPoint (flip p.1, p.2),
    GVectorBundle.isOpenQuotientMap_quotientPoint.continuous.comp
      ((flip.continuous.comp continuous_fst).prodMk continuous_snd)⟩

/-- The class of a vector modulo the line. -/
noncomputable def lineQuotient :
    C(ℙ ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ),
      TotalSpace ℂ (GVectorBundle.tautologicalQuotient 1).Fiber) :=
  ⟨GVectorBundle.quotientPoint, GVectorBundle.isOpenQuotientMap_quotientPoint.continuous⟩

/-- The first class is equivariant. -/
theorem orthQuotient_smul (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (p : ℙ ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ)) : orthQuotient (g • p) = g • orthQuotient p := by
  show GVectorBundle.quotientPoint (flip (g • p.1), g • p.2) =
    GVectorBundle.quotientPoint (g • flip p.1, g • p.2)
  rw [flip_smul]

/-- The second class is equivariant. -/
theorem lineQuotient_smul (g : Matrix.unitaryGroup (Fin 2) ℂ)
    (p : ℙ ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ)) : lineQuotient (g • p) = g • lineQuotient p := rfl

/-- **The plane is the sum of the quotients by a line and by its orthogonal line.** -/
theorem isSplit_orthQuotient_lineQuotient :
    IsSplit (planeAtlas (ℙ ℂ (Fin 2 → ℂ)) isLinearPlane_planeCoord) quotientCover.borelAtlas
      quotientCover.borelAtlas (mapSpace orthQuotient orthQuotient_smul)
      (mapSpace lineQuotient lineQuotient_smul) := by
  intro i y
  set p := BorelChart.normalRep i ⟨_, y.2⟩
  set x := fibreCoord i y
  set a := x.rep
  set b := (flip x).rep
  have hax : a ∈ x.submodule := by
    rw [x.submodule_eq]
    exact Submodule.mem_span_singleton_self _
  have hbx : b ∈ (flip x).submodule := by
    rw [(flip x).submodule_eq]
    exact Submodule.mem_span_singleton_self _
  have hdis := Submodule.disjoint_def.1 (isCompl_submodule_flip x).disjoint
  let L := LinearMap.toContinuousLinearMap (planeCoordLinear.symm.toLinearMap.comp
    ((LinearMap.fst ℂ ℂ ℂ).smulRight a + (LinearMap.snd ℂ ℂ ℂ).smulRight b))
  have hL : ∀ z, planeCoord (L z) = z.1 • a + z.2 • b := fun z =>
    planeCoordLinear.apply_symm_apply _
  have ha : (Submodule.Quotient.mk a :
      (GVectorBundle.tautologicalQuotient 1).Fiber (flip x)) ≠ 0 := fun h =>
    x.rep_nonzero (hdis a hax ((Submodule.Quotient.mk_eq_zero _).1 h))
  have hb : (Submodule.Quotient.mk b :
      (GVectorBundle.tautologicalQuotient 1).Fiber x) ≠ 0 := fun h =>
    (flip x).rep_nonzero (hdis b ((Submodule.Quotient.mk_eq_zero _).1 h) hbx)
  refine ⟨L, (injective_iff_map_eq_zero L).2 fun z hz => ?_, ?_, ?_⟩
  · have h : z.1 • a + z.2 • b = 0 := by
      rw [← hL, hz, ← planeCoordLinear_apply, map_zero]
    have h₁ : z.1 • a = 0 := hdis _ (Submodule.smul_mem _ _ hax)
      (eq_neg_of_add_eq_zero_left h ▸ neg_mem (Submodule.smul_mem _ _ hbx))
    have h₂ : z.2 • b = 0 := by rwa [h₁, zero_add] at h
    exact Prod.ext ((smul_eq_zero.1 h₁).resolve_right x.rep_nonzero)
      ((smul_eq_zero.1 h₂).resolve_right (flip x).rep_nonzero)
  · obtain ⟨n, w, g, hg, h⟩ := quotientCover.exists_borelFibre_smul p ha
    refine ⟨n, w, g, hg, fun z => ?_⟩
    rw [← h]
    refine congrArg (BorelConstruction.mk p) (congrArg (TotalSpace.mk (flip x)) ?_)
    refine (Submodule.Quotient.eq _).2 ?_
    rw [hL, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hbx
  · obtain ⟨n, w, g, hg, h⟩ := quotientCover.exists_borelFibre_smul p hb
    refine ⟨n, w, g, hg, fun z => ?_⟩
    rw [← h]
    refine congrArg (BorelConstruction.mk p) (congrArg (TotalSpace.mk x) ?_)
    refine (Submodule.Quotient.eq _).2 ?_
    rw [hL, add_sub_cancel_right]
    exact Submodule.smul_mem _ _ hax

/-- The classes off the zero section of the quotient bundle form an open set. -/
theorem isOpen_borelNonzero_tautologicalQuotient :
    IsOpen (GVectorBundle.tautologicalQuotient 1).borelNonzero := by
  rw [GVectorBundle.borelNonzero,
    ← range_mapSpace complementSection_smul range_complementSection]
  exact (isOpenEmbedding_mapSpace isOpenEmbedding_complementSection
    complementSection_smul).isOpen_range

/-- **`c₂ = (c₁ - q) q`.** -/
theorem map_borelProjection_chernTwo_eq_cup :
    singularCohomologyB.map ℤ ℤ 4 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) chernTwo =
      cupProductB (LinearMap.mul ℤ ℤ)
        (singularCohomologyB.map ℤ ℤ 2 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) chernOne -
          quotientEuler) quotientEuler := by
  have hopen := isOpen_borelNonzero_tautologicalQuotient
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (planeThom (ℙ ℂ (Fin 2 → ℂ)))
  have h0 : planeCoord 0 = (0 : Fin 2 → ℂ) := by rw [← planeCoordLinear_apply, map_zero]
  have hD : MapsTo (ContinuousMap.id (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ)
      (ℙ ℂ (Fin 2 → ℂ) × (Fin 2 → ℂ)))) (offPlaneZero (X := ℙ ℂ (Fin 2 → ℂ)) planeCoord)
      (mapSpace orthQuotient orthQuotient_smul ⁻¹'
          (GVectorBundle.tautologicalQuotient 1).borelNonzero ∪
        mapSpace lineQuotient lineQuotient_smul ⁻¹'
          (GVectorBundle.tautologicalQuotient 1).borelNonzero) := by
    rintro _ ⟨⟨e, x, v⟩, hp, rfl⟩
    by_cases hv : v ∈ x.submodule
    · refine Or.inl ⟨(e, orthQuotient (x, v)), ⟨trivial, fun h => hp.2 ?_⟩, rfl⟩
      rw [h0]
      exact Submodule.disjoint_def.1 (isCompl_submodule_flip x).disjoint v hv
        ((Submodule.Quotient.mk_eq_zero _).1 h)
    · exact Or.inr ⟨(e, lineQuotient (x, v)),
        ⟨trivial, fun h => hv ((Submodule.Quotient.mk_eq_zero _).1 h)⟩, rfl⟩
  have key := eulerClass_eq_cup (R := ℤ) isSplit_orthQuotient_lineQuotient
    ((hopen.preimage (mapSpace orthQuotient orthQuotient_smul).continuous).preimage
      continuous_subtype_val)
    ((hopen.preimage (mapSpace lineQuotient lineQuotient_smul).continuous).preimage
      continuous_subtype_val) hD η hη
    (planeZero (ℙ ℂ (Fin 2 → ℂ)) isLinearPlane_planeCoord) (f₀ := borelFlip)
    (f₁ := ContinuousMap.id _) ?_ ?_
  · rw [eulerClass_planeZero η hη, singularCohomologyB.map_id] at key
    rw [map_borelProjection_chernTwo, key]
    exact congrArg (fun c => cupProductB (LinearMap.mul ℤ ℤ) c quotientEuler)
      map_borelFlip_quotientEuler
  · ext y
    obtain ⟨e, x, rfl⟩ := exists_mk y
    refine Eq.trans ?_ (quotientCover.zeroSection_mk e (flip x)).symm
    refine congrArg (BorelConstruction.mk e) (congrArg (TotalSpace.mk (flip x)) ?_)
    exact (congrArg (fun v => (Submodule.Quotient.mk v :
      GVectorBundle.LineQuotient 1 (flip x))) h0).trans rfl
  · ext y
    obtain ⟨e, x, rfl⟩ := exists_mk y
    refine Eq.trans ?_ (quotientCover.zeroSection_mk e x).symm
    refine congrArg (BorelConstruction.mk e) (congrArg (TotalSpace.mk x) ?_)
    exact (congrArg (fun v => (Submodule.Quotient.mk v :
      GVectorBundle.LineQuotient 1 x)) h0).trans rfl

end KhovanovB
