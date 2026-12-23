import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.NonemptyIso
import Canon.Lemmas.ClassicalLanglands.Coherent.EulerCharacteristic
import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.DirectSums
import Canon.Lemmas.FurtherNotions.HilbertAction.EulerCharacteristic.Localization
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.Coherence
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.FrameCover
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.Separated
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.SiteSections
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# The cohomology of equivariant sheaves on the Hilbert scheme

The torus acts on the cohomology of an equivariant quasi-coherent sheaf on the Hilbert scheme of `n`
points of the plane.  The spaces of cohomology classes of each weight are the parts of the graded
module `cohomology i (siteSections E)`, so that the Euler characteristics of these modules are those
of the sheaves.

## Main definitions and results

* `Supplements.HilbertKTheory.cohomologyRep E i`: the action on the `i`-th cohomology of `E`.
* `Supplements.HilbertKTheory.isInternal_cohomologyRep`: it is the sum of its weight spaces.
* `Supplements.HilbertKTheory.eulerDimension_siteSections`: the alternating sum of the characters.
* `Supplements.HilbertKTheory.exteriorEulerSeries_eq_sum`: the values of
  `HilbertScheme.exteriorEulerSeries` in terms of the cohomology of sheaves.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.GluedSpectra
open ComplementaryLemmas MatrixFactorization

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) {κ : Type} (U : κ → X.Opens)
  (M : X.Modules) {s t : Finset κ} {V W : X.Opens}

/-- The terms of the Čech system are the sections over the intersections. -/
def cechSectionEquiv (h : s.inf U = V) : ↑((cechModuleSystem f U M).obj s) ≃+ Γ(M, V) :=
  (cechTermEquiv f U M s).trans
    { toFun := M.res h.ge
      invFun := M.res h.le
      left_inv _ := (res_res _ _ _).trans (res_self _)
      right_inv _ := (res_res _ _ _).trans (res_self _)
      map_add' := res_add _ }

theorem cechSectionEquiv_smul (h : s.inf U = V) (a : A) (x : (cechModuleSystem f U M).obj s) :
    cechSectionEquiv f U M h (a • x) = baseToSections f V a • cechSectionEquiv f U M h x := by
  refine (congrArg (M.res h.ge) (cechTermEquiv_smul f U M s a x)).trans ?_
  refine (res_smul _ _ _).trans ?_
  rw [baseToSections_res]
  rfl

/-- The maps of the Čech system are the restrictions. -/
theorem cechSectionEquiv_map (h : s.inf U = V) (h' : t.inf U = W) (hst : s ⊆ t)
    (x : (cechModuleSystem f U M).obj s) :
    cechSectionEquiv f U M h' ((cechModuleSystem f U M).map (homOfLE hst) x) =
      M.res (h ▸ h' ▸ Finset.inf_mono hst) (cechSectionEquiv f U M h x) := by
  refine (congrArg (M.res h'.ge) (cechTermEquiv_trans f U M hst x)).trans ?_
  exact (res_res _ _ _).trans (res_res _ _ _).symm

end AlgebraicGeometry.Scheme.Modules

namespace Supplements.HilbertKTheory

open Functions Site GradedModule Degree

attribute [local instance] frameOrder

variable {n : ℕ} (E : EquivariantQcSheaf torus (flagOver {n})) {S T : Finset (Frame n)}

/-! ### The cohomology of the sections over the charts -/

section System

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem siteSections_map_of_fn_eq_one {A B : Site {n}} (f : A ⟶ B) (h : Hom.fn f = 1)
    (x : (siteSections E).obj A) :
    ((siteSections E).map f x).1 = ChartSections.restrict E.sheaf (Hom.le f) x.1 :=
  (congrArg (· • ChartSections.restrict E.sheaf (Hom.le f) x.1) h).trans (one_smul _ _)

variable {E} {G : Finset (Frame n) ⥤ ModuleCat.{0} ℂ}

theorem complex_ext {K : CochainComplex (ModuleCat.{0} ℂ) ℕ} {f g : K ⟶ FinsetComplex.complex G}
    (h : ∀ i S (_ : S.card = i + 1) (_ : S.Nonempty) x,
      FinsetComplex.proj G i S (f.f i x) = FinsetComplex.proj G i S (g.f i x)) : f = g :=
  HomologicalComplex.hom_ext _ _ fun i => FinsetComplex.hom_ext _ fun S hS =>
    ModuleCat.hom_ext <| LinearMap.ext fun x =>
      h i S hS (Finset.card_pos.1 (hS ▸ i.succ_pos)) x

variable (e : ∀ ⦃S : Finset (Frame n)⦄ (hS : S.Nonempty),
  G.obj S ≃ₗ[ℂ] ChartSections E.sheaf (frameChart S hS))

/-- The sections of one degree over an intersection. -/
def partTerm (w : ℤ × ℤ) (hS : S.Nonempty) :
    ((frameSystem (siteSections E)).obj S).obj ⟨w⟩ →ₗ[ℂ] G.obj S :=
  (e hS).symm.toLinearMap ∘ₗ
    (degreePart E.equivariance (frameChart S hS) w).subtype ∘ₗ LinearMap.proj ⟨hS⟩

/-- The action of the torus on the sections over an intersection. -/
def termRep (hS : S.Nonempty) : Representation ℂ (ℂˣ × ℂˣ) (G.obj S) :=
  ((e hS).symm.conjRingEquiv : _ →* _).comp (chartRep (frameChart S hS) E.equivariance)

/-- The action of a point of the torus on the sections over the intersections. -/
def termIso (τ : ℂˣ × ℂˣ) (S : Finset (Frame n)) (hS : S.Nonempty) : G.obj S ≅ G.obj S :=
  (LinearEquiv.ofLinearMap (termRep e hS τ) (termRep e hS τ⁻¹)
    (LinearMap.ext ((termRep e hS).self_inv_apply τ))
    (LinearMap.ext ((termRep e hS).inv_self_apply τ))).toModuleIso

variable {e} (he : ∀ ⦃S T : Finset (Frame n)⦄ (hS : S.Nonempty) (hT : T.Nonempty) (h : S ⊆ T)
  (x : G.obj S), e hT (G.map (homOfLE h) x) =
    ChartSections.restrict E.sheaf (Finset.image_subset_image h) (e hS x))
include he

theorem map_partTerm (w : ℤ × ℤ) (hS : S.Nonempty) (hT : T.Nonempty) (h : S ⊆ T)
    (x : ((frameSystem (siteSections E)).obj S).obj ⟨w⟩) :
    G.map (homOfLE h) (partTerm e w hS x) =
      partTerm e w hT (((frameSystem (siteSections E)).map (homOfLE h)).app ⟨w⟩ x) := by
  have h1 := siteSections_map_of_fn_eq_one E (frameHom hS hT h (𝟙 (⟨w⟩ : Degree (basePiece n))))
    (map_one _) (x ⟨hS⟩)
  have h2 := congrArg Subtype.val (frameSystem_trans_apply h hS x ⟨hT⟩)
  have h3 : e hS (partTerm e w hS x) = (x ⟨hS⟩).1 := (e hS).apply_symm_apply _
  have h4 : e hT (partTerm e w hT (((frameSystem (siteSections E)).map (homOfLE h)).app
    ⟨w⟩ x)) = (((frameSystem (siteSections E)).map (homOfLE h)).app ⟨w⟩ x ⟨hT⟩).1 :=
    (e hT).apply_symm_apply _
  refine (e hT).injective ((he hS hT h _).trans ?_)
  rw [h3]
  exact h1.symm.trans (h2.symm.trans h4.symm)

open scoped Classical in
/-- The sections of one degree in the system. -/
def partMap (w : ℤ × ℤ) : frameSystem (siteSections E) ⋙ (evaluation _ _).obj ⟨w⟩ ⟶ G where
  app S := if hS : S.Nonempty then ModuleCat.ofHom (Y := G.obj S) (partTerm e w hS) else 0
  naturality S T h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    by_cases hS : S.Nonempty
    · have hT := hS.mono (leOfHom h)
      rw [dif_pos hS, dif_pos hT]
      exact (map_partTerm he w hS hT (leOfHom h) x).symm
    · have hx : x = 0 := funext fun hS' => (hS hS'.down).elim
      rw [hx, map_zero, map_zero]

theorem partMap_app (w : ℤ × ℤ) (hS : S.Nonempty) :
    (partMap he w).app S = ModuleCat.ofHom (Y := G.obj S) (partTerm e w hS) :=
  dif_pos hS

/-- The sections over an intersection are the sums of those of the different degrees. -/
theorem bijective_partMap (hS : S.Nonempty) : Function.Bijective (DirectSum.toModule ℂ (ℤ × ℤ)
    (G.obj S) fun w => ((partMap he w).app S).hom) := by
  have h1 : DirectSum.toModule ℂ (ℤ × ℤ) (G.obj S) (fun w => ((partMap he w).app S).hom) =
      (e hS).symm.toLinearMap ∘ₗ
        DirectSum.coeLinearMap (degreePart E.equivariance (frameChart S hS)) ∘ₗ
          DirectSum.lmap fun w => LinearMap.proj (⟨hS⟩ : PLift S.Nonempty) :=
    DirectSum.linearMap_ext _ fun w => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof, DirectSum.lmap_lof,
        DirectSum.coeLinearMap_lof]
      exact congr($(partMap_app he w hS) x)
  rw [h1]
  exact (e hS).symm.bijective.comp ((isInternal_degreePart E (frameChart S hS)).comp
    ⟨(DirectSum.lmap_injective _).2 fun w x y h => funext fun _ => h,
      (DirectSum.lmap_surjective _).2 fun w y => ⟨fun _ => y, rfl⟩⟩)

theorem map_termRep (hS : S.Nonempty) (hT : T.Nonempty) (h : S ⊆ T) (τ : ℂˣ × ℂˣ) (x : G.obj S) :
    G.map (homOfLE h) (termRep e hS τ x) = termRep e hT τ (G.map (homOfLE h) x) := by
  have h1 : e hS (termRep e hS τ x) = chartRep (frameChart S hS) E.equivariance τ (e hS x) :=
    (e hS).apply_symm_apply _
  have h2 : e hT (termRep e hT τ (G.map (homOfLE h) x)) =
    chartRep (frameChart T hT) E.equivariance τ (e hT (G.map (homOfLE h) x)) :=
    (e hT).apply_symm_apply _
  refine (e hT).injective ((he hS hT h _).trans (Eq.trans ?_ h2.symm))
  rw [h1, he hS hT h]
  exact restrict_chartRep E.equivariance _ τ _

/-- The action of a point of the torus on the Čech complex. -/
def torusIso (τ : ℂˣ × ℂˣ) : FinsetComplex.complex G ≅ FinsetComplex.complex G :=
  FinsetComplex.isoOfNonempty (termIso e τ) fun _ _ hS hT h =>
    ModuleCat.hom_ext (LinearMap.ext fun x => (map_termRep he hS hT h τ x).symm)

theorem proj_torusIso (τ : ℂˣ × ℂˣ) {i : ℕ} (hi : S.card = i + 1) (hS : S.Nonempty)
    (x : (FinsetComplex.complex G).X i) : FinsetComplex.proj G i S ((torusIso he τ).hom.f i x) =
      termRep e hS τ (FinsetComplex.proj G i S x) :=
  congr($(FinsetComplex.isoOfNonemptyX_hom_proj (termIso e τ) hi hS) x)

theorem torusIso_one : (torusIso he 1).hom = 𝟙 _ :=
  complex_ext fun i S hi hS x => by
    rw [proj_torusIso he 1 hi hS, map_one]
    rfl

theorem torusIso_mul (σ τ : ℂˣ × ℂˣ) :
    (torusIso he (σ * τ)).hom = (torusIso he τ).hom ≫ (torusIso he σ).hom :=
  complex_ext fun i S hi hS x => by
    rw [proj_torusIso he _ hi hS, map_mul]
    refine Eq.trans ?_ (proj_torusIso he σ hi hS _).symm
    exact congrArg (termRep e hS σ) (proj_torusIso he τ hi hS x).symm

/-- The action of the torus on the cohomology of the Čech complex. -/
def cechRep (i : ℕ) : Representation ℂ (ℂˣ × ℂˣ) ((FinsetComplex.complex G).homology i) where
  toFun τ := (HomologicalComplex.homologyMap (torusIso he τ).hom i).hom
  map_one' := by
    rw [torusIso_one he, HomologicalComplex.homologyMap_id]
    rfl
  map_mul' σ τ := by
    rw [torusIso_mul he, HomologicalComplex.homologyMap_comp]
    rfl

/-- The cohomology of the sections of one degree. -/
def partHomology (w : ℤ × ℤ) (i : ℕ) :
    (FinsetComplex.complex (frameSystem (siteSections E) ⋙
      (evaluation _ _).obj ⟨w⟩)).homology i →ₗ[ℂ] (FinsetComplex.complex G).homology i :=
  (HomologicalComplex.homologyMap (FinsetComplex.map (partMap he w)) i).hom

theorem cechRep_partHomology (τ : ℂˣ × ℂˣ) (w : ℤ × ℤ) (i : ℕ) (c) :
    cechRep he i τ (partHomology he w i c) = (character τ w : ℂ) • partHomology he w i c := by
  have h1 (S : Finset (Frame n)) (hS : S.Nonempty) (x) :
      termRep e hS τ (partTerm e w hS x) = (character τ w : ℂ) • partTerm e w hS x := by
    have h : e hS (partTerm e w hS x) = (x ⟨hS⟩).1 := (e hS).apply_symm_apply _
    refine (e hS).injective (((e hS).apply_symm_apply _).trans ?_)
    refine Eq.trans ?_ (map_smul (e hS) _ _).symm
    rw [h]
    refine (congrArg (chartRep (frameChart S hS) E.equivariance τ) h).trans ?_
    exact mem_degreePart.1 (x ⟨hS⟩).2 τ
  have h2 : ∀ k x, (FinsetComplex.map (partMap he w) ≫ (torusIso he τ).hom).f k x =
      (character τ w : ℂ) • (FinsetComplex.map (partMap he w)).f k x := fun k x =>
    GradedCech.ext_obj (G := G) fun S => by
      have hS : S.1.Nonempty := Finset.card_pos.1 (by rw [S.2]; exact k.succ_pos)
      have h := proj_torusIso he τ S.2 hS ((FinsetComplex.map (partMap he w)).f k x)
      rw [FinsetComplex.proj, dif_pos S.2] at h
      have h' := (GradedCech.π_mapObj (partMap he w) x S).trans congr($(partMap_app he w hS) _)
      refine h.trans ((congrArg (termRep e hS τ) h').trans ((h1 S.1 hS _).trans ?_))
      exact (congrArg ((character τ w : ℂ) • ·) h'.symm).trans (_root_.map_smul
        (Limits.Pi.π (fun s : FinsetComplex.Simplex (Frame n) k => G.obj s.1) S).hom _ _).symm
  have h3 : (HomologicalComplex.shortComplexFunctor _ _ i).map
      (FinsetComplex.map (partMap he w) ≫ (torusIso he τ).hom) = (character τ w : ℂ) •
        (HomologicalComplex.shortComplexFunctor _ _ i).map (FinsetComplex.map (partMap he w)) :=
    ShortComplex.hom_ext _ _ (ModuleCat.hom_ext (LinearMap.ext (h2 _)))
      (ModuleCat.hom_ext (LinearMap.ext (h2 _))) (ModuleCat.hom_ext (LinearMap.ext (h2 _)))
  refine Eq.trans ?_ congr($((congrArg (fun φ => ShortComplex.homologyMap φ) h3).trans
    (ShortComplex.homologyMap_smul _ _)) c)
  exact congr($((HomologicalComplex.homologyMap_comp (FinsetComplex.map (partMap he w))
    (torusIso he τ).hom i).symm) c)

/-- **The cohomology is the direct sum of that of the sections of each degree.** -/
theorem bijective_partHomology (i : ℕ) : Function.Bijective
    (DirectSum.toModule ℂ (ℤ × ℤ) _ fun w => partHomology he w i) :=
  GradedCech.bijective_toModule_homologyMap (α := partMap he) (fun _ => bijective_partMap he) i

end System

/-! ### The cohomology of the sheaves -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The sections of the sheaf over the intersections of the open sets `frameOpen`. -/
def sheafSystem : Finset (Frame n) ⥤ ModuleCat.{0} ℂ :=
  cechModuleSystem (A := .of ℂ) (flagOver {n}).hom frameOpen E.sheaf

/-- The terms of the system are the sections over the charts. -/
def chartTerm ⦃S : Finset (Frame n)⦄ (hS : S.Nonempty) :
    (sheafSystem E).obj S ≃ₗ[ℂ] ChartSections E.sheaf (frameChart S hS) :=
  let e : (sheafSystem E).obj S ≃+ ChartSections E.sheaf (frameChart S hS) :=
    cechSectionEquiv (A := .of ℂ) (flagOver {n}).hom frameOpen E.sheaf (inf_frameOpen hS)
  { e with
    map_smul' c x := by
      have h1 := cechSectionEquiv_smul (A := .of ℂ) (flagOver {n}).hom frameOpen E.sheaf
        (inf_frameOpen hS) c x
      have h2 := ChartSections.complex_smul_eq (E := E.sheaf) (M := frameChart S hS) c (e x)
      rw [constants, Scheme.Hom.appLE] at h2
      exact h1.trans h2.symm }

theorem chartTerm_map ⦃S T : Finset (Frame n)⦄ (hS : S.Nonempty) (hT : T.Nonempty) (h : S ⊆ T)
    (x : (sheafSystem E).obj S) : chartTerm E hT ((sheafSystem E).map (homOfLE h) x) =
      ChartSections.restrict E.sheaf (Finset.image_subset_image h) (chartTerm E hS x) :=
  cechSectionEquiv_map (A := .of ℂ) (flagOver {n}).hom frameOpen E.sheaf (inf_frameOpen hS)
    (inf_frameOpen hT) h x

section

universe w w'

variable [HasDerivedCategory.{w} (flagOver {n}).left.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{0} (CommRingCat.of ℂ))]

/-- The cohomology of the sheaf as a space over the complex numbers. -/
abbrev sheafCohomology (i : ℕ) : ModuleCat.{0} ℂ :=
  cohomologyModule (A := .of ℂ) (flagOver {n}).hom E.sheaf i

/-- The Čech complex computes the cohomology. -/
def sheafCohomologyIso (i : ℕ) :
    (FinsetComplex.complex (sheafSystem E)).homology i ≅ sheafCohomology E i :=
  have : (flagOver {n}).left.IsSeparated := inferInstanceAs (flagScheme {n}).IsSeparated
  cechCohomologyIso (A := .of ℂ) (flagOver {n}).hom iSup_frameOpen isAffineOpen_frameOpen E.sheaf i

/-- The action of the torus on the cohomology of an equivariant sheaf. -/
def cohomologyRep (i : ℕ) : Representation ℂ (ℂˣ × ℂˣ) (sheafCohomology E i) :=
  ((sheafCohomologyIso E i).toLinearEquiv.conjRingEquiv : _ →* _).comp (cechRep (chartTerm_map E) i)

/-- The parts of the cohomology. -/
def cohomologyPart (w : ℤ × ℤ) (i : ℕ) :
    (cohomology i (siteSections E)).obj ⟨w⟩ →ₗ[ℂ] sheafCohomology E i :=
  (sheafCohomologyIso E i).hom.hom ∘ₗ partHomology (chartTerm_map E) w i ∘ₗ
    ((HomologicalComplex.homologyFunctor _ _ i).mapIso (FinsetComplex.mapIso
      (frameSystem (siteSections E)) ((evaluation _ _).obj ⟨w⟩)).symm ≪≫
        cohomologyPartIso (siteSections E) i w).inv.hom

variable {E} {w : ℤ × ℤ} {i : ℕ}

theorem bijective_cohomologyPart : Function.Bijective
    (DirectSum.toModule ℂ (ℤ × ℤ) _ fun w => cohomologyPart E w i) := by
  let e (w : ℤ × ℤ) := ((HomologicalComplex.homologyFunctor _ _ i).mapIso (FinsetComplex.mapIso
    (frameSystem (siteSections E)) ((evaluation _ _).obj ⟨w⟩)).symm ≪≫
      cohomologyPartIso (siteSections E) i w).toLinearEquiv
  have h1 : DirectSum.toModule ℂ (ℤ × ℤ) _ (fun w => cohomologyPart E w i) =
      (sheafCohomologyIso E i).toLinearEquiv.toLinearMap ∘ₗ
        DirectSum.toModule ℂ (ℤ × ℤ) _ (fun w => partHomology (chartTerm_map E) w i) ∘ₗ
          DirectSum.lmap fun w => (e w).symm.toLinearMap :=
    DirectSum.linearMap_ext _ fun w => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof, DirectSum.lmap_lof]
      rfl
  rw [h1]
  exact (sheafCohomologyIso E i).toLinearEquiv.bijective.comp
    ((bijective_partHomology (chartTerm_map E) i).comp
      ⟨(DirectSum.lmap_injective _).2 fun w => (e w).symm.injective,
        (DirectSum.lmap_surjective _).2 fun w => (e w).symm.surjective⟩)

theorem cohomologyPart_mem (x) :
    cohomologyPart E w i x ∈ weightVectors (cohomologyRep E i) (weightHom w) := fun τ => by
  refine (congrArg (sheafCohomologyIso E i).toLinearEquiv ((congrArg (cechRep (chartTerm_map E) i τ)
    ((sheafCohomologyIso E i).toLinearEquiv.symm_apply_apply _)).trans
      (cechRep_partHomology (chartTerm_map E) τ w i _))).trans ?_
  exact _root_.map_smul (sheafCohomologyIso E i).toLinearEquiv _ _

theorem toModule_cohomologyPart (w : ℤ × ℤ) (x : (cohomology i (siteSections E)).obj ⟨w⟩) :
    DirectSum.toModule ℂ (ℤ × ℤ) _ (fun w => cohomologyPart E w i) (DirectSum.of _ w x) =
      cohomologyPart E w i x :=
  DirectSum.toModule_lof (φ := fun w => cohomologyPart E w i) ℂ w x

theorem iSup_range_cohomologyPart : ⨆ w, LinearMap.range (cohomologyPart E w i) = ⊤ := by
  refine top_le_iff.1 fun v _ => ?_
  obtain ⟨d, rfl⟩ := bijective_cohomologyPart.2 v
  clear * -
  induction d using DirectSum.induction_on with
  | zero => rw [_root_.map_zero]; exact zero_mem _
  | of w x => exact Submodule.mem_iSup_of_mem w ⟨x, (toModule_cohomologyPart w x).symm⟩
  | add d d' h h' => rw [_root_.map_add]; exact add_mem h h'

/-- The parts are the weight spaces. -/
theorem range_cohomologyPart (w : ℤ × ℤ) : LinearMap.range (cohomologyPart E w i) =
    weightVectors (cohomologyRep E i) (weightHom w) :=
  congrFun (((iSupIndep_weightVectors (cohomologyRep E i)).comp
    weightHom_injective).le_iff_eq_of_iSup_eq_top iSup_range_cohomologyPart |>.1 fun _ => by
      rintro _ ⟨x, rfl⟩
      exact cohomologyPart_mem x) w

/-- **The cohomology of an equivariant sheaf is the direct sum of its weight spaces.** -/
theorem isInternal_cohomologyRep :
    DirectSum.IsInternal fun w => weightVectors (cohomologyRep E i) (weightHom w) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((iSupIndep_weightVectors _).comp weightHom_injective) ?_
  rw [← iSup_range_cohomologyPart]
  exact iSup_congr fun w => (range_cohomologyPart w).symm

theorem finrank_weightVectors_cohomologyRep (w : ℤ × ℤ) :
    Module.finrank ℂ (weightVectors (cohomologyRep E i) (weightHom w)) =
      dimension (cohomology i (siteSections E)) w := by
  rw [← range_cohomologyPart]
  refine congrArg Nat.cast (LinearEquiv.ofInjective (cohomologyPart E w i)
    fun x y h => ?_).finrank_eq.symm
  refine DirectSum.of_injective w (bijective_cohomologyPart.1 ?_)
  rw [toModule_cohomologyPart, toModule_cohomologyPart, h]

/-- **The Euler characteristic of an equivariant sheaf** is the alternating sum of the characters
of its cohomology. -/
theorem eulerDimension_siteSections (w : ℤ × ℤ) : eulerDimension (siteSections E) w =
    ∑ᶠ i : ℕ, (-1) ^ i *
      (Module.finrank ℂ (weightVectors (cohomologyRep E i) (weightHom w)) : ℤ) :=
  finsum_congr fun i => by rw [finrank_weightVectors_cohomologyRep]

open Polynomial in
/-- **The values of `HilbertScheme.exteriorEulerSeries`**: if `c` are the coefficients of the class
of a coherent equivariant sheaf `E` at the fixed points, the sheaves `F i` are its products with
`Λ^i V^∨` and `x i` is the alternating sum of the characters of the cohomology of `F i`, then the
value at `c` is `∑ (-a)^i x i`. -/
theorem exteriorEulerSeries_eq_sum {K : Type*} [Field K] [CharZero K] {q t : K}
    (hqt : AlgebraicIndependent ℚ ![q, t]) (hE : Scheme.Modules.coherent E.sheaf)
    {c : YoungDiagram →₀ K} (hc : Finsupp.linearCombination K (fixedPointClass q t) c =
      .of (fun d => KTheory q t {d}) n (sheafClass q t (siteSections E)))
    {F : ℕ → EquivariantQcSheaf torus (flagOver {n})}
    (e : ∀ i, siteSections (F i) ≅ exteriorForms n i (siteSections E)) {x : ℕ → K}
    (hx : ∀ i, HasCharacter q t (fun w => ∑ᶠ j : ℕ, (-1) ^ j *
      (Module.finrank ℂ (weightVectors (cohomologyRep (F i) j) (weightHom w)) : ℤ)) (x i)) :
    HilbertScheme.exteriorEulerSeries q t c =
      ∑ i ∈ Finset.range (n + 1), C (x i) * (-X) ^ i := by
  have hE := isCoherent_siteSections_iff.2 hE
  obtain ⟨φ, hφ, -⟩ := existsUnique_eulerPolynomial hqt
  rw [exteriorEulerSeries_eq hqt hφ, hc, hφ n _ hE, eulerPolynomial]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hasCharacter_eulerCharacteristic hqt (hE.exteriorForms (Finset.mem_singleton_self n) i)
  have h' : eulerDimension (exteriorForms n i (siteSections E)) = fun w => ∑ᶠ j : ℕ, (-1) ^ j *
      (Module.finrank ℂ (weightVectors (cohomologyRep (F i) j) (weightHom w)) : ℤ) :=
    funext fun w => (finsum_congr fun j => congrArg _ (congrArg Nat.cast
      (((cohomologyIso (e i) j).app ⟨w⟩).toLinearEquiv.finrank_eq.symm))).trans
        (eulerDimension_siteSections w)
  rw [h'] at h
  rw [h.unique (hqt.ne_zero 0) (hqt.ne_zero 1) (hx i)]

end

end Supplements.HilbertKTheory

end
