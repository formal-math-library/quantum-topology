/-
Vanishing cycles in degree zero.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.MappingConeHomology
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OddFunctionSheaf
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SectionClass
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SheafResolution

/-!
# Vanishing cycles in degree zero

Every vanishing cycle at `x` in degree zero is given by a function on the logarithms near `x`.  It
vanishes exactly if this function comes from a function on the double cover near `x`.

## Main results

* `FurtherTheory.LagrangianFloer.exists_sectionClass_eq`
* `FurtherTheory.LagrangianFloer.sectionClass_eq_zero_iff`
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

section Cone

variable {k : Type} [CommRing k] {P : TopCat.{0}} {A B : SheafComplex k P} (a : A ⟶ B) (x : P)
  (n : ℤ)

/-- The homology of the stalk of a cone. -/
def stalkConeEquiv : ((stalkFunctor k x).obj (CochainComplex.mappingCone a)).homology n ≃ₗ[k]
    (CochainComplex.mappingCone ((stalkFunctor k x).map a)).homology n :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    (CochainComplex.mappingCone.mapHomologicalComplexIso a (moduleStalk k x))).toLinearEquiv

theorem stalkConeEquiv_inr (c : ((stalkFunctor k x).obj B).homology n) :
    stalkConeEquiv a x n (HomologicalComplex.homologyMap
        ((stalkFunctor k x).map (CochainComplex.mappingCone.inr a)) n c) =
      HomologicalComplex.homologyMap
        (CochainComplex.mappingCone.inr ((stalkFunctor k x).map a)) n c :=
  ConcreteCategory.congr_hom ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (HomologicalComplex.homologyMap · n)
      (CochainComplex.mappingCone.map_inr a (moduleStalk k x)))) c

theorem stalk_coneInr_eq_zero_iff (c : ((stalkFunctor k x).obj B).homology n) :
    HomologicalComplex.homologyMap ((stalkFunctor k x).map (CochainComplex.mappingCone.inr a)) n c =
      0 ↔ ∃ b, HomologicalComplex.homologyMap ((stalkFunctor k x).map a) n b = c := by
  rw [← FarTopology.SkeinFloer.homologyMap_coneInr_eq_zero_iff, ← stalkConeEquiv_inr,
    LinearEquiv.map_eq_zero_iff]

theorem surjective_stalk_coneInr (h : IsZero (((stalkFunctor k x).obj A).homology (n + 1))) :
    Function.Surjective (HomologicalComplex.homologyMap
      ((stalkFunctor k x).map (CochainComplex.mappingCone.inr a)) n) := by
  have := ModuleCat.subsingleton_of_isZero h
  intro c
  obtain ⟨b, hb⟩ := FarTopology.SkeinFloer.surjective_homologyMap_coneInr
    ((stalkFunctor k x).map a) n (Function.injective_of_subsingleton _) (stalkConeEquiv a x n c)
  exact ⟨b, (stalkConeEquiv a x n).injective ((stalkConeEquiv_inr a x n b).trans hb)⟩

end Cone

theorem isIso_zeroClass {k : Type} [CommRing k] {K : CochainComplex (ModuleCat.{0} k) ℤ}
    (hK : K.d 0 1 = 0) (hK' : K.d (-1) 0 = 0) : IsIso (zeroClass hK) := by
  have : IsIso (K.liftCycles (𝟙 (K.X 0)) 1 (by simp) (by rw [hK, comp_zero])) := by
    refine ⟨K.iCycles 0, by simp, ?_⟩
    rw [← cancel_mono (K.iCycles 0), Category.assoc, HomologicalComplex.liftCycles_i]
    simp
  have := K.isIso_homologyπ (-1) 0 (by simp) hK'
  exact IsIso.comp_isIso

section Cycles

variable (k : Type) [CommRing k] {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p) (f : U → ℂ) {P : TopCat.{0}} (i : P ⟶ TopCat.of U) (x : P)

theorem quasiIsoAt_sectionMap : QuasiIsoAt (sectionMap k hp f) 0 := by
  let π := directImageFunctor k (expProjection (U := TopCat.of U) f)
  let e := (resolution k _).map (logSystemIso k hp f).inv
  have h₁ : QuasiIsoAt (π.map ((toResolution k _).app (logSystem k hp f))) 0 :=
    quasiIsoAt_directImage_toResolution _ _
  have h₂ : sectionMap k hp f = π.map ((toResolution k _).app (logSystem k hp f)) ≫ π.map e :=
    (congrArg π.map ((toResolution k _).naturality (logSystemIso k hp f).inv)).trans
      (π.map_comp _ _)
  have h₃ : QuasiIsoAt (π.map e) 0 := (quasiIsoAt_iff_isIso_homologyMap _ 0).2
    (Functor.map_isIso (π ⋙ HomologicalComplex.homologyFunctor _ _ 0) _)
  exact h₂ ▸ quasiIsoAt_comp (hφ := h₁) (hφ' := h₃) _ _ 0

theorem isIso_homologyMap_sectionMap : IsIso (HomologicalComplex.homologyMap
    ((stalkFunctor k x).map ((inverseImageFunctor k i).map (sectionMap k hp f))) 0) := by
  have := quasiIsoAt_sectionMap k hp f
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance

variable {k hp f i x}

/-- The nearby cycles in degree zero are the germs of functions on the logarithms. -/
def nearbyEquiv : ((stalkFunctor k x).obj ((inverseImageFunctor k i).obj
    (logSections k hp f))).X 0 ≃ₗ[k] ((stalkFunctor k x).obj ((nearbyCycles k (U := TopCat.of U) f
      i).obj (localSystem k hp))).homology 0 :=
  have h₁ := isIso_zeroClass (d_stalk_logSections k hp f i x 0 1)
    (d_stalk_logSections k hp f i x (-1) 0)
  have h₂ := isIso_homologyMap_sectionMap k hp f i x
  (@asIso _ _ _ _ _ (IsIso.comp_isIso' h₁ h₂)).toLinearEquiv

theorem nearbyEquiv_apply (a : ((stalkFunctor k x).obj ((inverseImageFunctor k i).obj
      (logSections k hp f))).X 0) :
    nearbyEquiv a = (zeroClass (d_stalk_logSections k hp f i x 0 1) ≫ HomologicalComplex.homologyMap
      ((stalkFunctor k x).map ((inverseImageFunctor k i).map (sectionMap k hp f))) 0) a :=
  rfl

variable (W : Opens (TopCat.of U)) (hx : i x ∈ W) (s : logFunctions k hp f W)

theorem sectionClass_apply : sectionClass k hp f i W hx s = HomologicalComplex.homologyMap
    ((stalkFunctor k x).map (nearbyToCycles k (U := TopCat.of U) f i _)) 0 (nearbyEquiv
      (inverseGerm i ((logSections k hp f).X 0) hx (localSection k (isDoubleCovering_logSheets hp f)
        (logPart f W) s))) := by
  have h := (congrArg (HomologicalComplex.homologyMap · 0) ((stalkFunctor k x).map_comp
    ((inverseImageFunctor k i).map (sectionMap k hp f))
      (nearbyToCycles k (U := TopCat.of U) f i _))).trans
        (HomologicalComplex.homologyMap_comp _ _ 0)
  exact ConcreteCategory.congr_hom h (zeroClass (d_stalk_logSections k hp f i x 0 1)
    (inverseGerm i ((logSections k hp f).X 0) hx (localSection k (isDoubleCovering_logSheets hp f)
      (logPart f W) s)))

theorem isZero_homology_localSystem {n : ℤ} (hn : n ≠ 0) : IsZero
    (((stalkFunctor k x).obj ((inverseImageFunctor k i).obj (localSystem k hp))).homology n) := by
  refine HomologicalComplex.ExactAt.isZero_homology (ShortComplex.exact_of_isZero_X₂ _ ?_)
  exact (moduleStalk k x).map_isZero ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).map_isZero
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ n hn))

/-- **Every vanishing cycle in degree zero is given by a function on the logarithms.** -/
theorem exists_sectionClass_eq (b : ((stalkFunctor k x).obj ((vanishingCycleFunctor k
      (U := TopCat.of U) f i).obj (localSystem k hp))).homology 0) :
    ∃ (W : Opens (TopCat.of U)) (hx : i x ∈ W) (s : logFunctions k hp f W),
      sectionClass k hp f i W hx s = b := by
  obtain ⟨c, rfl⟩ := surjective_stalk_coneInr ((toNearbyCycles k (U := TopCat.of U) f i).app
    (localSystem k hp)) x 0 (isZero_homology_localSystem one_ne_zero) b
  obtain ⟨a, rfl⟩ := nearbyEquiv.surjective c
  obtain ⟨W, hx, σ, rfl⟩ := exists_inverseGerm_eq a
  obtain ⟨s, rfl⟩ := (bijective_localSection k (isDoubleCovering_logSheets hp f) _).2 σ
  exact ⟨W, hx, s, sectionClass_apply W hx s⟩

/-- A function on the double cover as a function on the logarithms. -/
def toLogFunction (V : Opens (TopCat.of U)) : oddFunctions k hp V →ₗ[k] logFunctions k hp f V :=
  ((oddFunctionPresheafMap k hp (isDoubleCovering_logSheets hp f)
    (expProjection (U := TopCat.of U) f).hom ⟨fun y => y.1.1, by fun_prop⟩ (fun _ => rfl)
      fun _ _ h h' => Subtype.ext (Prod.ext h' (congrArg (fun b => b.1.2) h))).app (op V)).hom

theorem d_stalk_localSystem (a b : ℤ) :
    ((stalkFunctor k x).obj ((inverseImageFunctor k i).obj (localSystem k hp))).d a b = 0 :=
  (TopCat.Sheaf.pullback (ModuleCat.{0} k) i ⋙ moduleStalk k x).map_zero _ _

theorem nearbyToCycles_eq_zero_iff (c : ((stalkFunctor k x).obj ((nearbyCycles k
      (U := TopCat.of U) f i).obj (localSystem k hp))).homology 0) :
    HomologicalComplex.homologyMap ((stalkFunctor k x).map
      (nearbyToCycles k (U := TopCat.of U) f i _)) 0 c = 0 ↔ ∃ a, HomologicalComplex.homologyMap
        ((stalkFunctor k x).map ((toNearbyCycles k (U := TopCat.of U) f i).app _)) 0 a = c :=
  stalk_coneInr_eq_zero_iff _ x 0 c

theorem homologyMap_toNearbyCycles (t : oddFunctions k hp W) :
    HomologicalComplex.homologyMap ((stalkFunctor k x).map
      ((toNearbyCycles k (U := TopCat.of U) f i).app (localSystem k hp))) 0
        (zeroClass (d_stalk_localSystem 0 1) (inverseGerm i ((localSystem k hp).X 0) hx
          (localSection k hp W t))) =
      nearbyEquiv (inverseGerm i ((logSections k hp f).X 0) hx (localSection k
        (isDoubleCovering_logSheets hp f) (logPart f W) (toLogFunction W t))) := by
  let I := inverseImageFunctor k i
  have h₀ : (toNearbyCycles k (U := TopCat.of U) f i).app (localSystem k hp) =
      I.map (toLogSystem k hp f) ≫ I.map (sectionMap k hp f) :=
    (congrArg I.map (toLogSystem_comp_sectionMap k hp f).symm).trans (I.map_comp _ _)
  have h₁ := (congrArg (fun a => zeroClass (d_stalk_localSystem 0 1) ≫
    HomologicalComplex.homologyMap a 0) ((congrArg (stalkFunctor k x).map h₀).trans
      ((stalkFunctor k x).map_comp _ _))).trans (zeroClass_comp_homologyMap _ _
        (d_stalk_localSystem 0 1) (d_stalk_logSections k hp f i x 0 1))
  have h₂ := map_inverseGerm (x := x) (i := i) ((toLogSystem k hp f).f 0) hx (localSection k hp W t)
  have h₃ := localSystemMap_localSection hp (isDoubleCovering_logSheets hp f)
    (expProjection (U := TopCat.of U) f).hom ⟨fun y => y.1.1, by fun_prop⟩ (fun _ => rfl)
      (fun _ _ h h' => Subtype.ext (Prod.ext h' (congrArg (fun b => b.1.2) h))) W t
  have h₄ := h₂.trans (congrArg (inverseGerm i ((logSections k hp f).X 0) hx) h₃)
  refine (ConcreteCategory.congr_hom h₁ (inverseGerm i ((localSystem k hp).X 0) hx
    (localSection k hp W t))).trans (Eq.trans ?_ (nearbyEquiv_apply _).symm)
  exact congrArg (zeroClass (d_stalk_logSections k hp f i x 0 1) ≫ HomologicalComplex.homologyMap
    ((stalkFunctor k x).map (I.map (sectionMap k hp f))) 0) h₄

variable (k hp f) in
/-- The restriction of functions on the logarithms. -/
def resLogFunction {V W : Opens (TopCat.of U)} (e : V ⟶ W) :
    logFunctions k hp f W →ₗ[k] logFunctions k hp f V :=
  ((oddFunctionPresheaf k (isDoubleCovering_logSheets hp f)).map
    ((Opens.map (expProjection (U := TopCat.of U) f)).map e).op).hom

/-- The sections of restricted functions. -/
theorem map_localSection_log {V W : Opens (TopCat.of U)} (e : V ⟶ W) (s : logFunctions k hp f W) :
    ((logSections k hp f).X 0).obj.map e.op (localSection k (isDoubleCovering_logSheets hp f)
        (logPart f W) s) =
      localSection k (isDoubleCovering_logSheets hp f) (logPart f V) (resLogFunction k hp f e s) :=
  map_localSection k (isDoubleCovering_logSheets hp f)
    ((Opens.map (expProjection (U := TopCat.of U) f)).map e) s

theorem sectionClass_res {V : Opens (TopCat.of U)} (e : V ⟶ W) (hV : i x ∈ V) :
    sectionClass k hp f i V hV (resLogFunction k hp f e s) =
      sectionClass k hp f i W (e.le hV) s := by
  rw [sectionClass_apply, sectionClass_apply, ← map_localSection_log]
  exact congrArg (fun a => HomologicalComplex.homologyMap ((stalkFunctor k x).map
    (nearbyToCycles k (U := TopCat.of U) f i _)) 0 (nearbyEquiv a)) (inverseGerm_res e hV _)

/-- **A function on the logarithms gives zero exactly if it comes from the double cover.** -/
theorem sectionClass_eq_zero_iff : sectionClass k hp f i W hx s = 0 ↔
    ∃ (V : Opens (TopCat.of U)) (_ : i x ∈ V) (e : V ⟶ W) (t : oddFunctions k hp V),
      resLogFunction k hp f e s = toLogFunction V t := by
  constructor
  · rw [sectionClass_apply, nearbyToCycles_eq_zero_iff]
    rintro ⟨a, ha⟩
    have h₁ := isIso_zeroClass (d_stalk_localSystem (k := k) (hp := hp) (i := i) (x := x) 0 1)
      (d_stalk_localSystem (-1) 0)
    obtain ⟨a, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 h₁).2 a
    obtain ⟨V, hV, σ, rfl⟩ := exists_inverseGerm_eq a
    obtain ⟨t, rfl⟩ := (bijective_localSection k hp _).2 σ
    rw [homologyMap_toNearbyCycles] at ha
    obtain ⟨V', hV', e, e', h⟩ := exists_map_eq_of_inverseGerm_eq (nearbyEquiv.injective ha)
    exact ⟨V', hV', e', (oddFunctionPresheaf k hp).map e.op t,
      ((bijective_localSection k (isDoubleCovering_logSheets hp f) _).1
        ((map_localSection_log e _).symm.trans (h.trans (map_localSection_log e' s)))).symm⟩
  · rintro ⟨V, hV, e, t, ht⟩
    rw [← sectionClass_res W s e hV, ht, sectionClass_apply, nearbyToCycles_eq_zero_iff]
    exact ⟨_, homologyMap_toNearbyCycles V hV t⟩

end Cycles

end FurtherTheory.LagrangianFloer

end
