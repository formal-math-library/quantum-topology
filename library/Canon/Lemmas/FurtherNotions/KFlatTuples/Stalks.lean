import Canon.Lemmas.ClassicalLanglands.Coherent.FlatSections
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedBaseChange
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.ModuleOnKFlat
import Canon.Lemmas.FurtherNotions.KFlatTuples.LocalRings
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.BaseChangeFunctor

/-!
# K-flat complexes of quasi-coherent sheaves on stalks

The stalks of a quasi-coherent sheaf are localisations of its sections over affine opens.  So a
complex of quasi-coherent sheaves has K-flat sections over all affine opens exactly if its stalks
are K-flat over the local rings.

## Main definitions and results

* `FurtherNotions.KFlatTuples.stalkModule`: stalks as modules over the local ring.
* `FurtherNotions.KFlatTuples.isKFlatQuasicoherent_iff_stalks`
-/

universe u

open CategoryTheory Limits Opposite HomologicalComplex TopologicalSpace

noncomputable section

namespace FurtherNotions.KFlatTuples

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The stalk at a point of a sheaf of modules, as a module over the local ring. -/
def stalkObj (M : X.Modules) (x : X) : ModuleCat.{u} (X.presheaf.stalk x) :=
  letI : Module ↑(X.presheaf.stalk x) ↑(M.presheaf.stalk x) :=
    presheafStalkModule (R := X.presheaf) M.val x
  ModuleCat.of (X.presheaf.stalk x) (M.presheaf.stalk x)

/-- The germ at a point of a section. -/
def germ (M : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U) : Γ(M, U) →+ stalkObj M x :=
  (M.presheaf.germ U x hx).hom

/-- The germ of a product of a function and a section. -/
theorem germ_smul (M : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U) (r : Γ(X, U)) (s : Γ(M, U)) :
    germ M hx (r • s) = X.presheaf.germ U x hx r • germ M hx s :=
  PresheafOfModules.germ_smul (R := X.presheaf) M.val x U hx r s

/-- A function and a section near a point are given over one open. -/
theorem exists_germ_pair (M : X.Modules) {x : X} (r : X.presheaf.stalk x) (t : stalkObj M x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U)) (s : Γ(M, U)),
      X.presheaf.germ U x hx a = r ∧ germ M hx s = t := by
  obtain ⟨V, hV, a, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨W, hW, s, rfl⟩ := M.presheaf.exists_germ_eq t
  exact ⟨V ⊓ W, ⟨hV, hW⟩, _, _,
    X.presheaf.germ_res_apply (homOfLE inf_le_left) x ⟨hV, hW⟩ a,
    M.presheaf.germ_res_apply (homOfLE inf_le_right) x ⟨hV, hW⟩ s⟩

/-- Every element of a stalk is a germ. -/
theorem exists_germ_eq (M : X.Modules) {x : X} (t : stalkObj M x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (s : Γ(M, U)), germ M hx s = t :=
  M.presheaf.exists_germ_eq t

/-- The germ of the restriction of a section. -/
theorem germ_res {M : X.Modules} {x : X} {U V : X.Opens} (h : V ≤ U) (hx : x ∈ V) (s : Γ(M, U)) :
    germ M hx (M.res h s) = germ M (h hx) s :=
  M.presheaf.germ_res_apply (homOfLE h) x hx s

/-- Sections with the same germ agree near the point. -/
theorem exists_res_eq {M : X.Modules} {x : X} {U V : X.Opens} {hU : x ∈ U} {hV : x ∈ V}
    {s : Γ(M, U)} {t : Γ(M, V)} (h : germ M hU s = germ M hV t) :
    ∃ (W : X.Opens) (_ : x ∈ W) (i : W ≤ U) (j : W ≤ V), M.res i s = M.res j t := by
  obtain ⟨W, hW, i, j, e⟩ := TopCat.Presheaf.germ_eq M.presheaf x hU hV s t h
  exact ⟨W, hW, i.le, j.le, e⟩

/-- The map of stalks of a map of sheaves of modules. -/
def stalkMap {M N : X.Modules} (φ : M ⟶ N) (x : X) : stalkObj M x →+ stalkObj N x :=
  ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map ((toPresheaf X).map φ)).hom

/-- The map of stalks on germs. -/
theorem stalkMap_germ {M N : X.Modules} (φ : M ⟶ N) {U : X.Opens} {x : X} (hx : x ∈ U)
    (s : Γ(M, U)) : stalkMap φ x (germ M hx s) = germ N hx (φ.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply (F := M.presheaf) U x hx ((toPresheaf X).map φ) s

/-- The stalks at a point, as a functor to modules over the local ring. -/
def stalkModule (x : X) : X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk x) where
  obj M := stalkObj M x
  map {M N} φ := ModuleCat.ofHom (X := stalkObj M x) (Y := stalkObj N x)
    { stalkMap φ x with
      map_smul' := fun r t => by
        obtain ⟨U, hx, a, s, rfl, rfl⟩ := exists_germ_pair M r t
        show stalkMap φ x (X.presheaf.germ U x hx a • germ M hx s) =
          X.presheaf.germ U x hx a • stalkMap φ x (germ M hx s)
        rw [← germ_smul M hx a s, stalkMap_germ, stalkMap_germ]
        exact (congrArg _ (φ.app_smul a s)).trans (germ_smul N hx a _) }
  map_id M := ModuleCat.hom_ext <| LinearMap.ext fun t : stalkObj M x =>
    congr($((toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x).map_id M) t)
  map_comp {M _ _} φ ψ := ModuleCat.hom_ext <| LinearMap.ext fun t : stalkObj M x =>
    congr($((toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x).map_comp φ ψ) t)

instance (x : X) : (stalkModule x).Additive where
  map_add {M N φ ψ} := ModuleCat.hom_ext <| LinearMap.ext fun t : stalkObj M x => by
    obtain ⟨U, hx, s, rfl⟩ := exists_germ_eq M t
    exact (stalkMap_germ (φ + ψ) hx s).trans ((map_add (germ N hx) _ _).trans
      (congrArg₂ (· + ·) (stalkMap_germ φ hx s).symm (stalkMap_germ ψ hx s).symm))

/-- The germs of sections, as a natural map. -/
def germTrans {U : X.Opens} {x : X} (hx : x ∈ U) :
    openModuleSections U ⟶
      stalkModule x ⋙ ModuleCat.restrictScalars (X.presheaf.germ U x hx).hom where
  app M := ModuleCat.ofHom (R := Γ(X, U)) (X := (openModuleSections U).obj M)
    (Y := (ModuleCat.restrictScalars (X.presheaf.germ U x hx).hom).obj (stalkObj M x))
    { germ M hx with map_smul' := germ_smul M hx }
  naturality _ _ φ := ModuleCat.hom_ext <| LinearMap.ext fun s => (stalkMap_germ φ hx s).symm

/-- **The stalks of quasi-coherent sheaves are localisations of the sections over affine opens.** -/
theorem isBaseChangeMap_germTrans {U : X.Opens} {x : X} (hx : x ∈ U) (hU : IsAffineOpen U)
    (M : X.Modules) [M.IsQuasicoherent] :
    (X.presheaf.germ U x hx).hom.IsBaseChangeMap (SatakeTheory.semilinearApp (germTrans hx) M) := by
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x, hx⟩
  let := stalkModuleSections M hx
  let : Module (X.presheaf.stalk x) (M.presheaf.stalk x) :=
    presheafStalkModule (R := X.presheaf) M.val x
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk x) (M.presheaf.stalk x) :=
    .of_algebraMap_smul fun _ _ => rfl
  exact .of_isBaseChange ((isLocalizedModule_iff_isBaseChange
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) (germLinearMap M hx)).1
      (isLocalizedModule_germLinearMap hU hx)) rfl fun _ => rfl

variable {K : CochainComplex X.Modules ℤ}

/-- The stalks of a complex of quasi-coherent sheaves are localisations of its sections. -/
def stalkComplexIso (hK : ∀ n, (K.X n).IsQuasicoherent) {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) :
    CochainComplex.extend (X.presheaf.germ U x hx).hom (sectionsComplex K U) ≅
      ((stalkModule x).mapHomologicalComplex (ComplexShape.up ℤ)).obj K :=
  SatakeTheory.extendedComplexIso (germTrans hx) fun n =>
    have := hK n
    isBaseChangeMap_germTrans hx hU (K.X n)

/-- **K-flatness on stalks.**  A complex with quasi-coherent terms is K-flat exactly if all its
stalks are K-flat over the local rings. -/
theorem isKFlatQuasicoherent_iff_stalks (hK : ∀ n, (K.X n).IsQuasicoherent) :
    isKFlatQuasicoherent X K ↔
      ∀ x, CochainComplex.IsKFlat (((stalkModule x).mapHomologicalComplex _).obj K) := by
  refine ⟨fun h x => ?_, fun h => ⟨hK, fun U hU => ?_⟩⟩
  · obtain ⟨U, hU, hx, -⟩ :=
      exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
    exact ((h.2 U hU).extendScalars _).of_iso (stalkComplexIso hK hU hx)
  · refine isKFlat_of_forall_maximal (fun x : U => X.presheaf.stalk x.1)
      (fun x => (X.presheaf.germ U x.1 x.2).hom) (fun x => (hU.primeIdealOf x).asIdeal)
      (fun x => hU.isLocalization_stalk x) (fun M hM => ?_)
      fun x => (h x.1).of_iso (stalkComplexIso hK hU x.2).symm
    let p : PrimeSpectrum Γ(X, U) := ⟨M, hM.isPrime⟩
    have hx : hU.fromSpec p ∈ U := by
      have h : hU.fromSpec p ∈ hU.fromSpec.opensRange := ⟨p, rfl⟩
      rwa [hU.opensRange_fromSpec] at h
    exact ⟨⟨_, hx⟩, congrArg PrimeSpectrum.asIdeal
      (hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨_, hx⟩))⟩

end FurtherNotions.KFlatTuples

end
