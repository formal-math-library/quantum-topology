import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.Tower

/-!
# Cohomology modules of complexes of sections

Let `K` be a complex of sheaves of modules over the functions with values in a ring of integers. The
cohomology of the complex of sections `K(U)` is a module over the functions on `U`. If `K` is the
direct image of an injective resolution of a complete sheaf, then this module is complete.

## Main definitions

* `SectionModule M U`: the sections of a sheaf of modules over `U`, as a module.
* `SectionCohomology K q U`: the cohomology of the complex of sections over `U`.
* `modulePushforward O c`: the direct image of sheaves of modules.

## Main results

* `hasAdicSums_sectionCohomology`: the cohomology of complete objects is complete.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Subring (PadicAlgCl ℓ)} {S : Scheme.{u}}

section Sections

variable (O) in
/-- The restriction of functions with values in `O`. -/
def subringRestrict {U V : S.ProEt} (g : V ⟶ U) :
    subringSections O S (op U) →+* subringSections O S (op V) :=
  ((subringPresheaf O S).map g.op).hom

variable (M : SheafOfModules.{u + 1} (subringSheaf O S)) (U : S.ProEt)

/-- The sections of a sheaf of modules as a module over the functions with values in `O`. -/
def SectionModule : Type (u + 1) := M.val.obj (op U)

instance : AddCommGroup (SectionModule M U) := inferInstanceAs (AddCommGroup (M.val.obj (op U)))

instance : Module (subringSections O S (op U)) (SectionModule M U) :=
  inferInstanceAs (Module ((subringSheaf O S).obj.obj (op U)) (M.val.obj (op U)))

variable {M}

/-- The linear map on sections of a morphism of sheaves of modules. -/
def sectionMap {N : SheafOfModules.{u + 1} (subringSheaf O S)} (f : M ⟶ N) :
    SectionModule M U →ₗ[subringSections O S (op U)] SectionModule N U :=
  (f.val.app (op U)).hom

variable (M) {U} in
/-- The restriction of sections. -/
def sectionRestrict {V : S.ProEt} (g : V ⟶ U) :
    SectionModule M U →ₛₗ[subringRestrict O g] SectionModule M V where
  toFun s := M.val.map g.op s
  map_add' := map_add (M.val.map g.op).hom
  map_smul' := M.val.map_smul g.op

/-- Restriction commutes with morphisms. -/
theorem sectionRestrict_sectionMap {N : SheafOfModules.{u + 1} (subringSheaf O S)} (f : M ⟶ N)
    {V : S.ProEt} (g : V ⟶ U) (s : SectionModule M U) :
    sectionRestrict N g (sectionMap U f s) = sectionMap V f (sectionRestrict M g s) :=
  (PresheafOfModules.naturality_apply f.val g.op s).symm

end Sections

variable (K : CochainComplex (SheafOfModules.{u + 1} (subringSheaf O S)) ℤ) (q : ℤ) (U : S.ProEt)

/-- The cohomology of the complex of sections over an object. -/
def SectionCohomology : Type (u + 1) :=
  LinearMap.ker (sectionMap U (K.d q (q + 1))) ⧸
    (LinearMap.range (sectionMap U (K.d (q - 1) q))).submoduleOf _

instance : AddCommGroup (SectionCohomology K q U) := by
  unfold SectionCohomology
  infer_instance

instance : Module (subringSections O S (op U)) (SectionCohomology K q U) := by
  unfold SectionCohomology
  infer_instance

instance : Module O (SectionCohomology K q U) := .compHom _ (constantSubring O (op U))

/-- The cohomology class of a cocycle. -/
def cohomologyClass : LinearMap.ker (sectionMap U (K.d q (q + 1))) →ₗ[subringSections O S (op U)]
    SectionCohomology K q U :=
  Submodule.mkQ _

/-- Every cohomology class is the class of a cocycle. -/
theorem surjective_cohomologyClass : Function.Surjective (cohomologyClass K q U) :=
  Submodule.mkQ_surjective _

variable {K q U}

/-- The class of a cocycle is zero if and only if it is a coboundary. -/
theorem cohomologyClass_eq_zero_iff (z : LinearMap.ker (sectionMap U (K.d q (q + 1)))) :
    cohomologyClass K q U z = 0 ↔ ∃ w, sectionMap U (K.d (q - 1) q) w = z.1 :=
  (Submodule.Quotient.mk_eq_zero _).trans Submodule.mem_comap

/-- Two cocycles have the same class if and only if they differ by a coboundary. -/
theorem cohomologyClass_eq_iff {z z' : LinearMap.ker (sectionMap U (K.d q (q + 1)))} :
    cohomologyClass K q U z = cohomologyClass K q U z' ↔
      ∃ w, z.1 = z'.1 + sectionMap U (K.d (q - 1) q) w := by
  rw [← sub_eq_zero, ← map_sub, cohomologyClass_eq_zero_iff]
  exact exists_congr fun w ↦ eq_comm.trans sub_eq_iff_eq_add'

section Restrict

variable {V : S.ProEt} (g : V ⟶ U)

variable (K q) in
/-- The restriction of cocycles. -/
def cocycleRestrict : LinearMap.ker (sectionMap U (K.d q (q + 1))) →ₛₗ[subringRestrict O g]
    LinearMap.ker (sectionMap V (K.d q (q + 1))) :=
  ((sectionRestrict (K.X q) g).comp (Submodule.subtype _)).codRestrict _ fun z ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← sectionRestrict_sectionMap]
    exact (congrArg (sectionRestrict _ g) z.2).trans (map_zero _)

variable (K q) in
/-- The restriction of cohomology classes. -/
def cohomologyRestrict : SectionCohomology K q U →ₛₗ[subringRestrict O g]
    SectionCohomology K q V :=
  Submodule.mapQ _ _ (cocycleRestrict K q g) fun _ ⟨w, hw⟩ ↦ ⟨sectionRestrict _ g w, by
    rw [← sectionRestrict_sectionMap, hw]
    rfl⟩

/-- The restriction of the class of a cocycle. -/
theorem cohomologyRestrict_cohomologyClass (z : LinearMap.ker (sectionMap U (K.d q (q + 1)))) :
    cohomologyRestrict K q g (cohomologyClass K q U z) =
      cohomologyClass K q V (cocycleRestrict K q g z) :=
  rfl

/-- Restriction is functorial. -/
theorem cohomologyRestrict_comp {W : S.ProEt} (h : W ⟶ V) (t : SectionCohomology K q U) :
    cohomologyRestrict K q (h ≫ g) t = cohomologyRestrict K q h (cohomologyRestrict K q g t) := by
  obtain ⟨z, rfl⟩ := surjective_cohomologyClass K q U t
  refine congrArg (cohomologyClass K q W) (Subtype.ext ?_)
  exact PresheafOfModules.map_comp_apply (K.X q).val g.op h.op z.1

end Restrict

section Top

variable (S) in
/-- The scheme itself, as an object of its pro-étale site. -/
abbrev proEtTop : S.ProEt := .mk (𝟙 S)

/-- The morphism of an object of the pro-étale site to the scheme itself. -/
def toProEtTop (U : S.ProEt) : U ⟶ proEtTop S := MorphismProperty.Over.homMk U.hom rfl

end Top

section Pushforward

variable {X : Scheme.{u}} (c : X ⟶ S)

variable (O) in
/-- The morphism from the sheaf of functions on `S` to the direct image of the one on `X`. -/
def subringSheafMap : subringSheaf O S ⟶ ((proEtBaseChange c).sheafPushforwardContinuous
    RingCat.{u + 1} (Scheme.ProEt.topology S) (Scheme.ProEt.topology X)).obj
      (subringSheaf O X) where
  hom :=
    { app U := RingCat.ofHom ((adicFunctionsComp ℓ (proEtBaseChangeFst c U.unop).base.hom).restrict
        (subringSections O S U) (subringSections O X (op ((proEtBaseChange c).obj U.unop)))
          fun s hs x ↦ hs (proEtBaseChangeFst c U.unop x))
      naturality U V i := by
        ext (s : subringSections O S U)
        refine Subtype.ext (ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ ?_)))
        exact congrArg s.1.down.1 (congrArg (fun h ↦ h.base.hom x)
          (isPullback_proEtBaseChangeFst c i.unop).w.symm) }

variable (O) in
/-- The direct image of sheaves of modules over the functions with values in `O`. -/
def modulePushforward : SheafOfModules.{u + 1} (subringSheaf O X) ⥤
    SheafOfModules.{u + 1} (subringSheaf O S) :=
  SheafOfModules.pushforward (subringSheafMap O c)

instance : (modulePushforward O c).Additive where
  map_add := rfl

/-- The direct image of an injective resolution. -/
abbrev resolutionPushforward {M : SheafOfModules.{u + 1} (subringSheaf O X)}
    (R : InjectiveResolution M) : CochainComplex (SheafOfModules.{u + 1} (subringSheaf O S)) ℤ :=
  ((modulePushforward O c).mapHomologicalComplex (.up ℤ)).obj R.cochainComplex

/-- The cohomology of complete objects is complete. -/
theorem hasAdicSums_sectionCohomology {ϖ : O}
    {K : CochainComplex (SheafOfModules.{u + 1} (subringSheaf O X)) ℤ}
    (hK : HomologicalComplex.homotopyEquivalences _ (.up ℤ)
      ((NatTrans.mapHomologicalComplex (towerMap (constantCenter X ϖ)) (.up ℤ)).app K))
    (q : ℤ) (U : S.ProEt) : HasAdicSums (constantSubring O (op U) ϖ)
      (SectionCohomology (((modulePushforward O c).mapHomologicalComplex (.up ℤ)).obj K) q U) := by
  let F := moduleSections (subringSheaf O X) ((proEtBaseChange c).obj U)
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ funext fun n ↦ ?_, fun y ↦ ?_⟩
  · choose z hz using fun n ↦ surjective_cohomologyClass _ _ _ (x n)
    have h (n : ℕ) : ∃ w, (z n).1 = F.map ((constantCenter X ϖ).app _) (z (n + 1)).1 +
        F.map (K.d (q - 1) q) w := by
      refine (cohomologyClass_eq_iff (z' := constantSubring O (op U) ϖ • z (n + 1))).1 ?_
      rw [map_smul, hz, hz]
      exact sub_eq_zero.1 (congrFun hx n)
    choose w hw using h
    obtain ⟨v, hv⟩ := exists_eq_d F (sub_add_cancel q 1) rfl hK (x := fun n ↦ (z n).1)
      (fun n ↦ (z n).2) hw n
    rw [← hz]
    exact (cohomologyClass_eq_zero_iff _).2 ⟨v, hv.symm⟩
  · choose z hz using fun n ↦ surjective_cohomologyClass _ _ _ (y n)
    obtain ⟨x, w, hx, hx'⟩ := exists_eq_add_add F (sub_add_cancel q 1) rfl hK
      (y := fun n ↦ (z n).1) fun n ↦ (z n).2
    refine ⟨fun n ↦ cohomologyClass _ _ _ ⟨x n, hx n⟩, funext fun n ↦ ?_⟩
    rw [Module.rlimTowerMap_apply, ← hz, ← map_smul, ← map_sub, cohomologyClass_eq_iff]
    exact ⟨w n, sub_eq_iff_eq_add.2 ((hx' n).trans (add_right_comm _ _ _))⟩

end Pushforward

end ComparisonTheorems.GeometricCanonicalBasis
