import Canon.FoamCategories.Webster.Decategorification
import Canon.Lemmas.FloerLinks.Webster.DerivedShift
import Canon.Lemmas.FloerLinks.Webster.FiniteResolution
import Canon.Lemmas.FloerLinks.Webster.MinusculeRings
import Canon.Lemmas.FloerLinks.Webster.MinusculeTruncation
import Canon.Lemmas.FoamCategories.Webster.ZeroObjects

/-!
# Objects bounded below in the derived categories of blocks

An object of the derived category of a block is bounded below when a complex of `C↑` that
represents it vanishes below some cohomological degree. As the complexes of `C↑` are bounded
above and have finite-dimensional terms, such an object lives in finitely many bidegrees. A left
derived functor out of a block of finite global dimension keeps these objects, and an object is
bounded below when the shifts of the regular module in low cohomological degrees have no
nonzero map to it.

## Main definitions

* `FloerLinks.Webster.IsBelowBounded`: the objects bounded below.
* `FloerLinks.Webster.regularAt`: the shifts of the regular module.

## Main results

* `FloerLinks.Webster.IsBelowBounded.obj_of_isLeftDerived`
* `FloerLinks.Webster.map_eq_of_isZero`: no maps between complexes in separate degrees.
* `FloerLinks.Webster.isBelowBounded_of_forall_map_eq`
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

/-- An object of the derived category of a block is bounded below: it is represented by a
complex of `C↑` that vanishes below some cohomological degree. -/
def IsBelowBounded (X : ScaledDerivedCategory C Q D ls ν) : Prop :=
  ∃ (K : Cplx C Q D ls ν) (a : ℤ), (∀ i < a, IsZero (K.obj.X i)) ∧
    Nonempty ((scaledQuasiIso C Q D ls ν).Q.obj K ≅ X)

/-- Boundedness below passes to isomorphic objects. -/
theorem IsBelowBounded.of_iso {X Y : ScaledDerivedCategory C Q D ls ν} (h : IsBelowBounded X)
    (e : X ≅ Y) : IsBelowBounded Y := by
  obtain ⟨K, a, hK, ⟨e'⟩⟩ := h
  exact ⟨K, a, hK, ⟨e' ≪≫ e⟩⟩

/-- Zero objects are bounded below. -/
theorem isBelowBounded_of_isZero {X : ScaledDerivedCategory C Q D ls ν} (h : IsZero X) :
    IsBelowBounded X :=
  ⟨zeroCplx C Q D ls ν, 0, fun _ _ => isZero_of_deg_eq_bot C Q D ls ν _ fun _ => rfl,
    ⟨(isZero_zeroCplx C Q D ls ν).iso h⟩⟩

/-- The shifts keep boundedness below. -/
theorem IsBelowBounded.shift {X : ScaledDerivedCategory C Q D ls ν} (h : IsBelowBounded X)
    (b t : ℤ) : IsBelowBounded ((FoamCat.Webster.shift C Q D ls ν b t).obj X) := by
  obtain ⟨K, a, hK, ⟨e⟩⟩ := h
  exact ⟨(shiftComplex C Q D ls ν b t).obj K, a - t,
    fun i hi => (gradingShift C Q D ls ν (-b)).map_isZero (hK (i + t) (by omega)),
    ⟨(FoamCat.Webster.shift C Q D ls ν b t).mapIso e⟩⟩

/-- A complex of finite-dimensional modules with finitely many nonzero terms is in `C↑`. -/
theorem scaledComplexes_of_isZero (K : CochainComplex (Mod C Q D ls ν) ℤ) (a N : ℤ)
    (h : ∀ i, i < a ∨ N ≤ i → IsZero (K.X i)) : scaledComplexes C Q D ls ν K := by
  have hb : ∀ i, ∃ B : ℤ, ∀ j < B, (K.X i).obj.deg j = ⊥ := fun i => by
    obtain ⟨S, hS⟩ := @GradedModuleCatB.exists_degree_bound k _ _ _ _ _ _ (K.X i).obj
      (K.X i).property
    obtain ⟨B, hB⟩ := S.bddBelow
    refine ⟨B, fun j hj => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_⟩
    rw [← hS x]
    refine Finset.sum_eq_zero fun n hn =>
      GradedModule.component_of_mem_ne (K.X i).obj.isInternal hx ?_
    have := hB hn
    omega
  choose B hB using hb
  obtain ⟨M, hM⟩ := ((Finset.Ico a N).image fun i => (D : ℤ) * i + B i - 1).bddBelow
  refine ⟨M, N, fun i j hij => ?_⟩
  by_cases hi : i < a ∨ N ≤ i
  · exact deg_eq_bot_of_isZero C Q D ls ν (h i hi) j
  · have := hM (Finset.mem_image_of_mem (fun i => (D : ℤ) * i + B i - 1)
      (Finset.mem_Ico.2 (by omega) : i ∈ Finset.Ico a N))
    exact hB i j (by omega)

/-- The terms of a complex of `C↑` vanish in all high cohomological degrees. -/
theorem exists_forall_isZero_of_le (K : Cplx C Q D ls ν) :
    ∃ N, ∀ i, N ≤ i → IsZero (K.obj.X i) := by
  obtain ⟨_, N, h⟩ := K.property
  exact ⟨N, fun i hi => isZero_of_deg_eq_bot C Q D ls ν _ fun j => h i j (Or.inl hi)⟩

/-- A complex of `C↑` without cohomology below some degree is bounded below. -/
theorem isBelowBounded_Q_obj_of_exactAt (K : Cplx C Q D ls ν) (a : ℤ)
    (h : ∀ i < a, K.obj.ExactAt i) :
    IsBelowBounded ((scaledQuasiIso C Q D ls ν).Q.obj K) := by
  obtain ⟨N, hN⟩ := exists_forall_isZero_of_le K
  let T : Cplx C Q D ls ν := ⟨K.obj.truncGE a, scaledComplexes_of_isZero _ a (max N (a + 1))
    fun i hi => hi.elim (fun hi => CochainComplex.isZero_of_isStrictlyGE _ a i hi)
      fun hi => (hN i (by omega)).of_iso (K.obj.truncGEXIso a i (by omega))⟩
  let π : K ⟶ T := ObjectProperty.homMk (K.obj.πTruncGE a)
  have : IsIso ((scaledQuasiIso C Q D ls ν).Q.map π) :=
    Localization.inverts (scaledQuasiIso C Q D ls ν).Q (scaledQuasiIso C Q D ls ν) _
      ((scaledQuasiIso_iff C Q D ls ν π).2 (quasiIso_πTruncGE_of_exactAt K.obj h))
  exact ⟨T, a, fun i hi => CochainComplex.isZero_of_isStrictlyGE _ a i hi,
    ⟨(asIso ((scaledQuasiIso C Q D ls ν).Q.map π)).symm⟩⟩

/-- A block is a Noetherian ring, so the finite-dimensional graded modules over one of finite
global dimension have bounded projective dimension. -/
theorem exists_hasProjectiveDimensionLT_mod
    (h : HasFiniteGlobalDimension (TensorProductAlgebra Q ls ν)) :
    ∃ d, ∀ M : Mod C Q D ls ν, HasProjectiveDimensionLT
      ((TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν).obj M) (d + 1) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun M => ?_⟩
  have := finite_block C Q ls ν
  have : IsNoetherianRing (TensorProductAlgebra Q ls ν) := IsNoetherianRing.of_finite k _
  have : Module.Finite (TensorProductAlgebra Q ls ν) M.obj :=
    (finiteModules_iff_finite C Q D ls ν _).1 M.2
  have : IsNoetherian (TensorProductAlgebra Q ls ν) M.obj :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  exact hd M.obj

/-- A block of finite global dimension has resolutions in `C↑`. -/
theorem hasUpperResolutions_of_hasFiniteGlobalDimension
    (h : HasFiniteGlobalDimension (TensorProductAlgebra Q ls ν)) :
    HasUpperResolutions C Q D ls ν := by
  obtain ⟨d, hd⟩ := exists_hasProjectiveDimensionLT_mod (D := D) (C := C) h
  exact hasUpperResolutions_of_hasProjectiveDimensionLT C Q D ls ν d hd

/-- **A left derived functor out of a block of finite global dimension keeps the objects bounded
below.** -/
theorem IsBelowBounded.obj_of_isLeftDerived
    (hgd : HasFiniteGlobalDimension (TensorProductAlgebra Q ls ν))
    {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] {hF : IsDegreeBounded C Q D F}
    {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hΦ : IsLeftDerived F hF Φ) {X : ScaledDerivedCategory C Q D ls ν} (hX : IsBelowBounded X) :
    IsBelowBounded (Φ.obj X) := by
  obtain ⟨K, a, hK, ⟨e⟩⟩ := hX
  obtain ⟨d, hd⟩ := exists_hasProjectiveDimensionLT_mod (D := D) (C := C) hgd
  have hres := hasUpperResolutions_of_hasFiniteGlobalDimension (D := D) (C := C) hgd
  obtain ⟨R, ε, hR, hε⟩ := exists_resolution_cplx C Q D ls ν hres K
  have hex : ∀ i < a, R.obj.ExactAt i := fun i hi =>
    (quasiIsoAt_iff_exactAt' ε.hom i
      (ShortComplex.exact_of_isZero_X₂ _ (hK i hi))).1 inferInstance
  let G := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν
  obtain ⟨_, _⟩ := ((Functor.exact_tfae G).out 2 3).1 (preservesHomology_forget C Q D ls ν)
  have hproj : ∀ M : Mod C Q D ls ν, Projective (G.obj M) ↔ Projective M := fun M =>
    ⟨fun h => (projective_mod_iff C Q D ls ν M).2
        ((IsProjective.iff_projective _).2 h : Module.Projective _ M.obj),
      fun h => (IsProjective.iff_projective _).1
        ((projective_mod_iff C Q D ls ν M).1 h)⟩
  have hm : Projective (R.obj.opcycles (a - d)) :=
    projective_opcycles R.obj G hex (fun i => (hproj _).2 (hR i)) hd fun M => (hproj M).1
  obtain ⟨N, hN⟩ := exists_forall_isZero_of_le R
  let T : Cplx C Q D ls ν := ⟨R.obj.truncGE (a - d), scaledComplexes_of_isZero _ (a - d)
    (max N (a - d + 1))
    fun i hi => hi.elim (fun hi => CochainComplex.isZero_of_isStrictlyGE _ (a - d) i hi)
      fun hi => (hN i (by omega)).of_iso (R.obj.truncGEXIso (a - d) i (by omega))⟩
  let π : R ⟶ T := ObjectProperty.homMk (R.obj.πTruncGE (a - d))
  have : IsIso ((scaledQuasiIso C Q D ls ν).Q.map π) :=
    Localization.inverts (scaledQuasiIso C Q D ls ν).Q (scaledQuasiIso C Q D ls ν) _
      ((scaledQuasiIso_iff C Q D ls ν π).2
        (quasiIso_πTruncGE_of_exactAt R.obj fun i hi => hex i (by omega)))
  have : IsIso ((scaledQuasiIso C Q D ls ν).Q.map ε) :=
    Localization.inverts (scaledQuasiIso C Q D ls ν).Q (scaledQuasiIso C Q D ls ν) _
      ((scaledQuasiIso_iff C Q D ls ν ε).2 hε)
  obtain ⟨α, hα⟩ := hΦ
  have := isIso_counit_app hres α T fun i => projective_truncGE_X R.obj hR hm i
  refine ⟨(termwise F hF).obj T, a - d,
    fun i hi => F.map_isZero (CochainComplex.isZero_of_isStrictlyGE (R.obj.truncGE (a - d)) (a - d) i hi), ⟨?_⟩⟩
  exact (asIso (α.app T)).symm ≪≫
    Φ.mapIso ((asIso ((scaledQuasiIso C Q D ls ν).Q.map π)).symm ≪≫
      asIso ((scaledQuasiIso C Q D ls ν).Q.map ε) ≪≫ e)

/-- A derived tensor product out of a block of finite global dimension keeps the objects bounded
below. -/
theorem IsBelowBounded.obj_of_isDerivedTensor
    (hgd : HasFiniteGlobalDimension (TensorProductAlgebra Q ls ν))
    {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hΦ : IsDerivedTensor P Φ) {X : ScaledDerivedCategory C Q D ls ν} (hX : IsBelowBounded X) :
    IsBelowBounded (Φ.obj X) :=
  hX.obj_of_isLeftDerived hgd hΦ.choose_spec

/-- A complex that vanishes above a degree has no nonzero map in the derived category to one
that vanishes up to that degree. -/
theorem map_eq_of_isZero (h : HasUpperResolutions C Q D ls ν) {L K : Cplx C Q D ls ν} (n : ℤ)
    (hL : ∀ i, n < i → IsZero (L.obj.X i)) (hK : ∀ i ≤ n, IsZero (K.obj.X i))
    (f g : (scaledQuasiIso C Q D ls ν).Q.obj L ⟶ (scaledQuasiIso C Q D ls ν).Q.obj K) :
    f = g := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨M, N, hM⟩ := L.property
  obtain ⟨R, ε, hε, -, hP, hzero, hlow⟩ :=
    FloerLinks.exists_projective_resolution_bounded (D := (D : ℤ)) (isLow_biprod C Q D ls ν)
      (isLow_of_isZero C Q D ls ν) L.obj (M - c) (n + 1) (fun i hi => hL i (by omega))
      (fun i => by
        rw [show M - c - D * i = M - D * i - c by ring]
        exact hc _ _ fun j hj => hM i j (Or.inr (by omega)))
  let R' : Cplx C Q D ls ν := ⟨R, M - c, n + 1, fun i j hij => hij.elim
    (fun hi => deg_eq_bot_of_isZero C Q D ls ν (hzero i hi) j)
    (fun hj => hlow i j (by omega))⟩
  let ε' : R' ⟶ L := ObjectProperty.homMk ε
  have : IsIso ((scaledQuasiIso C Q D ls ν).Q.map ε') :=
    Localization.inverts (scaledQuasiIso C Q D ls ν).Q (scaledQuasiIso C Q D ls ν) _
      ((scaledQuasiIso_iff C Q D ls ν ε').2 hε)
  have hzero' : ∀ a : R' ⟶ K, a = 0 := fun a =>
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i => by
      rcases le_or_gt i n with hi | hi
      · exact (hK i hi).eq_of_tgt _ _
      · exact (hzero i (by omega)).eq_of_src _ _)
  have key : ∀ φ, (scaledQuasiIso C Q D ls ν).Q.map ε' ≫ φ =
      (scaledQuasiIso C Q D ls ν).Q.map (0 : R' ⟶ K) := fun φ => by
    obtain ⟨a, ha⟩ := exists_map_eq_of_isProjectiveCplx (R := R') hP
      ((scaledQuasiIso C Q D ls ν).Q.map ε' ≫ φ)
    rw [← ha, hzero' a]
  rw [← cancel_epi ((scaledQuasiIso C Q D ls ν).Q.map ε'), key, key]

variable (C Q D ls ν) in
/-- The regular module with its degrees raised by `j`, in cohomological degree `i`. -/
def regularAt (i j : ℤ) : Cplx C Q D ls ν :=
  ⟨(HomologicalComplex.single (Mod C Q D ls ν) (ComplexShape.up ℤ) i).obj
      ((gradingShift C Q D ls ν j).obj
        ⟨GradedModuleCatB.regular (grading C Q D ls ν), isFiniteDimensional_regular C Q D ls ν⟩),
    scaledComplexes_of_isZero _ i (i + 1) fun i' hi' =>
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) i _ i' (by omega)⟩

/-- The shifts of the regular module are complexes of projectives. -/
theorem isProjectiveCplx_regularAt (i j : ℤ) : IsProjectiveCplx (regularAt C Q D ls ν i j) :=
  fun i' => by
    by_cases h : i' = i
    · subst h
      refine Projective.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i' _).symm
        (projective_gradingShift_obj C Q D ls ν j _ ((projective_mod_iff C Q D ls ν _).2 ?_))
      exact inferInstanceAs (Module.Projective (TensorProductAlgebra Q ls ν)
        (TensorProductAlgebra Q ls ν))
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) i _ i' h).projective

/-- A homogeneous cycle is a boundary when the maps from the shift of the regular module in its
bidegree are all equal in the derived category. -/
theorem exists_d_eq_of_map_eq (K : Cplx C Q D ls ν) (i n : ℤ)
    (h : ∀ f g : (scaledQuasiIso C Q D ls ν).Q.obj (regularAt C Q D ls ν i n) ⟶
      (scaledQuasiIso C Q D ls ν).Q.obj K, f = g)
    (z : (K.obj.X i).obj) (hn : z ∈ (K.obj.X i).obj.deg n)
    (hz : ∀ i', (K.obj.d i i').hom.1 z = 0) :
    ∃ y, (K.obj.d (i - 1) i).hom.1 y = z := by
  let G := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν
  have := preservesHomology_forget C Q D ls ν
  let N : Mod C Q D ls ν := (gradingShift C Q D ls ν n).obj
    ⟨GradedModuleCatB.regular (grading C Q D ls ν), isFiniteDimensional_regular C Q D ls ν⟩
  let g : N ⟶ K.obj.X i := ObjectProperty.homMk
    ⟨LinearMap.toSpanSingleton (TensorProductAlgebra Q ls ν) (K.obj.X i).obj z, fun m b hb => by
      have := (K.obj.X i).obj.smul_mem hb hn
      rw [sub_add_cancel] at this
      exact this⟩
  have hg : ∀ i', g ≫ K.obj.d i i' = 0 := fun i' =>
    ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun b => by
      show (K.obj.d i i').hom.1 ((show TensorProductAlgebra Q ls ν from b) • z) = 0
      rw [map_smul, hz, smul_zero])
  let φ : regularAt C Q D ls ν i n ⟶ K :=
    ObjectProperty.homMk (HomologicalComplex.mkHomFromSingle g fun i' _ => hg i')
  -- a map that is zero in the derived category is zero on homology
  let H := (scaledComplexes C Q D ls ν).ι ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) i
  have hH : (scaledQuasiIso C Q D ls ν).IsInvertedBy H := fun K₁ K₂ f hf => by
    have : QuasiIso f.hom := (scaledQuasiIso_iff C Q D ls ν f).1 hf
    have : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) := inferInstance
    exact (inferInstance : IsIso (HomologicalComplex.homologyMap
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) i))
  have h0 : H.map φ = H.map 0 := by
    exact congrArg (Localization.Construction.lift H hH).map
      (h ((scaledQuasiIso C Q D ls ν).Q.map φ) ((scaledQuasiIso C Q D ls ν).Q.map 0))
  rw [Functor.map_zero] at h0
  let A := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (regularAt C Q D ls ν i n).obj
  let B := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj
  let Φ : A ⟶ B := (G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom
  let one : N.obj := (1 : TensorProductAlgebra Q ls ν)
  let e : A.X i := G.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i N).inv one
  have he : Φ.f i e = z := by
    have h1 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i N).inv ≫ φ.hom.f i = g := by
      show _ ≫ (HomologicalComplex.mkHomFromSingle g fun i' _ => hg i').f i = g
      rw [HomologicalComplex.mkHomFromSingle_f]
      exact Iso.inv_hom_id_assoc _ _
    exact (congrArg (fun q : N ⟶ K.obj.X i => G.map q one) h1).trans
      (one_smul (TensorProductAlgebra Q ls ν) z)
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (A.iCycles i) (A.d i (i + 1))
      (A.iCycles_d i (i + 1))) (A.cyclesIsKernel i (i + 1) (by simp))) e
    (by
      show G.map ((regularAt C Q D ls ν i n).obj.d i (i + 1)) e = 0
      rw [show (regularAt C Q D ls ν i n).obj.d i (i + 1) = 0 from
        HomologicalComplex.single_obj_d _ _ _ _ _, G.map_zero]
      rfl)
  have hπ : B.homologyπ i (HomologicalComplex.cyclesMap Φ i w) = 0 := by
    have h2 := congrArg (fun q => q w) (HomologicalComplex.homologyπ_naturality Φ i)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    rw [← h2, show HomologicalComplex.homologyMap Φ i = 0 from h0]
    rfl
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk (B.toCycles (i - 1) i) (B.homologyπ i)
      (B.toCycles_comp_homologyπ (i - 1) i))
      (B.homologyIsCokernel (i - 1) i (by simp))) _ hπ
  have h3 := congrArg (fun q => q w) (HomologicalComplex.cyclesMap_i Φ i)
  have h4 := congrArg (fun q => q y) (B.toCycles_i (i - 1) i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3 h4
  refine ⟨y, h4.symm.trans ?_⟩
  exact (congrArg (B.iCycles i) hy).trans (h3.trans ((congrArg (Φ.f i) hw).trans he))

/-- If the maps from the shifts of the regular module in low cohomological degrees are all equal,
the object is bounded below. -/
theorem isBelowBounded_of_forall_map_eq (X : ScaledDerivedCategory C Q D ls ν) (a : ℤ)
    (h : ∀ i < a, ∀ (j : ℤ)
      (f g : (scaledQuasiIso C Q D ls ν).Q.obj (regularAt C Q D ls ν i j) ⟶ X), f = g) :
    IsBelowBounded X := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  refine isBelowBounded_Q_obj_of_exactAt K a fun i hi => ?_
  have := preservesHomology_forget C Q D ls ν
  rw [HomologicalComplex.exactAt_iff' K.obj (i - 1) i (i + 1) (by simp) (by simp),
    ← ShortComplex.exact_map_iff_of_faithful _
      (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν),
    ShortComplex.moduleCat_exact_iff]
  intro (x : (K.obj.X i).obj) (hx : (K.obj.d i (i + 1)).hom.1 x = 0)
  -- the homogeneous components of a cycle are boundaries
  obtain ⟨S, hS⟩ := GradedModule.exists_sum_component (K.obj.X i).obj.isInternal x
  have hcomp : ∀ n, ∃ y, (K.obj.d (i - 1) i).hom.1 y =
      GradedModule.component (K.obj.X i).obj.isInternal n x := fun n => by
    refine exists_d_eq_of_map_eq K i n (h i hi n) _ (GradedModule.component_mem _ n x) fun i' => ?_
    by_cases hi' : i + 1 = i'
    · subst hi'
      rw [GradedModuleCatB.map_component, hx, map_zero]
    · rw [K.obj.shape i i' hi']
      rfl
  choose y hy using hcomp
  refine ⟨∑ n ∈ S, y n, (map_sum (K.obj.d (i - 1) i).hom.1 y S).trans ?_⟩
  exact (Finset.sum_congr rfl fun n _ => hy n).trans hS

end FloerLinks.Webster

end
