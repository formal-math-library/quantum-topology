import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.Coherence
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.Equivariance
import Canon.Lemmas.FurtherNotions.HilbertAction.SectionModules

/-!
# Equivariant sheaves from their sections of each degree

Every quasi-coherent functor on the charts with a degree comes from an equivariant quasi-coherent
sheaf on the space of flags: the sheaf is glued from the sections of all degrees over the charts,
and the torus acts in degree `w` by the character `w`.

## Main results

* `Supplements.HilbertKTheory.exists_iso_siteSections`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GluedSpectra
open AlgebraicGeometry.Scheme.Modules ComplementaryLemmas MatrixFactorization

namespace Supplements.HilbertKTheory

open Functions Site

attribute [local instance] semilatticeSupChartSet

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {s : Finset ℕ} {F : Site s ⥤ ModuleCat.{0} ℂ} (hF : IsQuasiCoherent F)

/-! ### The sections of all degrees -/

/-- The sections of all degrees over a chart. -/
abbrev AllSections (M : ChartSet s) : Type :=
  Sections hF ((M, 0) : Site s)

namespace AllSections

instance (M : ChartSet s) : Module (Functions M.1) (AllSections hF M) :=
  Sections.instModuleFunctions (A := (M, 0)) hF

instance (M : ChartSet s) : IsScalarTower ℂ (Functions M.1) (AllSections hF M) :=
  (inferInstance : ∀ A : Site s, IsScalarTower ℂ (Functions A.chart) (Sections hF A)) (M, 0)

/-- The restriction to a smaller chart. -/
def restrict {M N : ChartSet s} (h : M ≤ N) : AllSections hF M →ₗ[ℂ] AllSections hF N :=
  Sections.map hF (HilbertKTheory.restrict (A := (M, 0)) (B := (N, 0)) h rfl)

theorem restrict_restrict {M N P : ChartSet s} (h : M ≤ N) (h' : N ≤ P) (m : AllSections hF M) :
    restrict hF h' (restrict hF h m) = restrict hF (h.trans h') m :=
  (Sections.map_comp _ _ m).trans (congrArg (Sections.map hF · m)
    (hom_ext ((congrArg (· * 1) (map_one _)).trans (one_mul _))))

/-- A function that is invertible on a smaller chart divides a power of the one that cuts it out. -/
theorem exists_dvd_overlap_pow {M N : ChartSet s} (h : M ≤ N) (u : Functions M.1)
    (hu : IsUnit (res h u)) : ∃ r : ℕ, u ∣ overlap M.1 N.1 ^ r := by
  let _ := (res h).toRingHom.toAlgebra
  have := isLocalization_overlap h (N.2.trans M.2.symm)
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := (IsLocalization.algebraMap_isUnit_iff (S := Functions N.1)
    (Submonoid.powers (overlap M.1 N.1))).1 hu
  exact ⟨r, hr⟩

/-- The action of the torus. -/
def rep (M : ChartSet s) : Representation ℂ (ℂˣ × ℂˣ) (AllSections hF M) where
  toFun τ := Sections.desc hF fun w => weightHom w τ • Sections.of hF _ w
  map_one' := Sections.linearMap_ext fun w x => by
    rw [Sections.desc_of, map_one, one_smul]
    rfl
  map_mul' σ τ := Sections.linearMap_ext fun w x => by
    rw [Module.End.mul_apply, Sections.desc_of, Sections.desc_of, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.map_smul, Sections.desc_of, map_mul, mul_comm, mul_smul]
    rfl

variable {hF}

theorem rep_of (M : ChartSet s) (τ : ℂˣ × ℂˣ) (w : ℤ × ℤ) (x) :
    rep hF M τ (Sections.of hF _ w x) = weightHom w τ • Sections.of hF _ w x :=
  Sections.desc_of _ w x

/-- The action on the product of a function and a section. -/
theorem rep_smul {M : ChartSet s} (τ : ℂˣ × ℂˣ) (f : Functions M.1) (m : AllSections hF M) :
    rep hF M τ (f • m) = scale (subset_refl M.1) τ f • rep hF M τ m := by
  induction f using DirectSum.Decomposition.inductionOn (piece M.1) with
  | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
  | @homogeneous v f =>
    refine LinearMap.congr_fun (Sections.linearMap_ext
      (φ := rep hF M τ ∘ₗ DistribSMul.toLinearMap ℂ _ f.1)
      (ψ := DistribSMul.toLinearMap ℂ _ (scale (subset_refl M.1) τ f.1) ∘ₗ rep hF M τ)
      fun w x => ?_) m
    show rep hF M τ (f.1 • Sections.of hF _ w x) =
      scale (subset_refl M.1) τ f.1 • rep hF M τ (Sections.of hF _ w x)
    rw [f.2 τ, rep_of, smul_assoc, smul_comm f.1, smul_smul]
    have h : f.1 • Sections.of hF (M, 0) w x = _ := Sections.smul_of (A := (M, 0)) f.2 w x
    rw [h, rep_of, weightHom_apply, weightHom_apply, ← Units.val_mul, ← character_add, add_comm v w]
  | add f g hf hg => rw [add_smul, map_add, map_add, add_smul, hf, hg]

theorem restrict_rep {M N : ChartSet s} (h : M ≤ N) (τ : ℂˣ × ℂˣ) (m : AllSections hF M) :
    restrict hF h (rep hF M τ m) = rep hF N τ (restrict hF h m) := by
  refine LinearMap.congr_fun (Sections.linearMap_ext (φ := restrict hF h ∘ₗ rep hF M τ)
    (ψ := rep hF N τ ∘ₗ restrict hF h) fun w x => ?_) m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, rep_of, LinearMap.map_smul, restrict,
    Sections.map_of, rep_of]

theorem rep_mem_regularMaps {M : ChartSet s} (m : AllSections hF M) :
    (fun τ => rep hF M τ m) ∈ regularMaps pointFunctions.range (AllSections hF M) := by
  induction m using Sections.induction_on with
  | zero =>
    simp only [map_zero]
    exact zero_mem _
  | of w x =>
    simp only [rep_of]
    exact smul_vec_mem_regularMaps (weightHom_mem w) _
  | add x y hx hy =>
    simp only [map_add]
    exact add_mem hx hy

theorem weightVectors_rep (M : ChartSet s) (w : ℤ × ℤ) :
    weightVectors (rep hF M) (weightHom w) = LinearMap.range (Sections.of hF (M, 0) w) := by
  have htop : ⨆ w, LinearMap.range (Sections.of hF (M, 0) w) = ⊤ := eq_top_iff.2 fun x _ => by
    induction x using Sections.induction_on with
    | zero => exact zero_mem _
    | of w x => exact Submodule.mem_iSup_of_mem w ⟨x, rfl⟩
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  refine (congrFun (((iSupIndep_weightVectors (rep hF M)).comp
    weightHom_injective).le_iff_eq_of_iSup_eq_top htop |>.1 ?_) w).symm
  rintro w _ ⟨x, rfl⟩ τ
  exact rep_of M τ w x

end AllSections

/-! ### The sheaf -/

/-- The sections of all degrees come from a quasi-coherent sheaf. -/
theorem exists_sheaf : ∃ (E : (flagScheme s).Modules) (_ : E.IsQuasicoherent)
    (e : ∀ M : ChartSet s, AllSections hF M ≃ₗ[Functions M.1] ChartSections E M),
    ∀ {M N : ChartSet s} (h : M ≤ N) (m : AllSections hF M),
      ChartSections.restrict E h (e M m) = e N (AllSections.restrict hF h m) := by
  let _ (M : ChartSet s) : Module Γ(flagScheme s, openChart M) (AllSections hF M) :=
    Module.compHom _ (chartFunctions M).symm.toRingHom
  have smul_def (M : ChartSet s) (a : Functions M.1) (m : AllSections hF M) :
      chartFunctions M a • m = a • m :=
    congrArg (· • m) ((chartFunctions M).symm_apply_apply a)
  have hr {M N : ChartSet s} (h : M ≤ N) :
      Hom.fn (restrict (A := (M, 0)) (B := (N, 0)) h rfl) = 1 := rfl
  obtain ⟨E, hE, e, he⟩ := QuasicoherentCharts.exists_isQuasicoherent (isAffineOpen_chart _)
    (V := openChart) (D := AllSections hF) (fun h => chart_mono _ h)
    (fun {M N} h => { AllSections.restrict hF h with
      map_smul' a m := by
        obtain ⟨b, rfl⟩ := (chartFunctions M).surjective a
        rw [smul_def, fres_chartFunctions, smul_def]
        exact Sections.map_smul _ b m })
    (fun h h' => AllSections.restrict_restrict hF h h')
    (fun {M N} h => chartFunctions M (overlap M.1 N.1))
    (fun {M N} h => (chart_eq_basicOpen (chartRings s) h).symm)
    (fun {M N} h m => by
      obtain ⟨n, l, hl⟩ :=
        Sections.exists_map_eq (hr h) (AllSections.exists_dvd_overlap_pow h) m
      refine ⟨n, l, ?_⟩
      rw [fres_chartFunctions, ← map_pow, smul_def]
      exact hl)
    (fun {M N} h m hm => by
      obtain ⟨n, hn⟩ :=
        Sections.exists_smul_eq_zero (hr h) (AllSections.exists_dvd_overlap_pow h) hm
      refine ⟨n, ?_⟩
      rw [← map_pow, smul_def]
      exact hn)
    (fun M N => ⟨M ⊔ N, le_sup_left, le_sup_right, (chart_sup _ M N).ge⟩) exists_mem_openChart
  have hsmul (M : ChartSet s) (a : Functions M.1) (m : AllSections hF M) :
      e M (a • m) = chartFunctions M a • e M m := by
    rw [← smul_def]
    exact (e M).map_smul _ _
  exact ⟨E, hE, fun M => { (e M).toAddEquiv with map_smul' := hsmul M }, fun h m => he h m⟩

/-! ### The action -/

section Action

variable {E : (flagScheme s).Modules} {hF}
  (e : ∀ M : ChartSet s, AllSections hF M ≃ₗ[Functions M.1] ChartSections E M)

/-- The action carried over to the sections of the sheaf. -/
def carriedRep (M : ChartSet s) : Representation ℂ (ℂˣ × ℂˣ) (ChartSections E M) :=
  (((e M).restrictScalars ℂ).conjAlgEquiv ℂ).toMonoidHom.comp (AllSections.rep hF M)

theorem carriedRep_apply (M : ChartSet s) (τ : ℂˣ × ℂˣ) (m : AllSections hF M) :
    carriedRep e M τ (e M m) = e M (AllSections.rep hF M τ m) :=
  congrArg (fun m => e M (AllSections.rep hF M τ m)) ((e M).symm_apply_apply m)

/-- **The equivariant structure** on the sheaf. -/
theorem exists_chartRep_eq [E.IsQuasicoherent]
    (he : ∀ {M N : ChartSet s} (h : M ≤ N) (m : AllSections hF M),
      ChartSections.restrict E h (e M m) = e N (AllSections.restrict hF h m)) :
    ∃ φ : SheafEquivariance torus (flagOver s) E, ∀ M τ (m : AllSections hF M),
      chartRep M φ τ (e M m) = e M (AllSections.rep hF M τ m) := by
  have hρ (M : ChartSet s) (m : ChartSections E M) : (fun τ => carriedRep e M τ m) ∈
      regularMaps pointFunctions.range (ChartSections E M) :=
    linearMap_comp_mem_regularMaps ((e M).restrictScalars ℂ).toLinearMap
      (AllSections.rep_mem_regularMaps ((e M).symm m))
  obtain ⟨φ, hφ⟩ := exists_equivariance hρ
    (fun M τ f m => by
      obtain ⟨m, rfl⟩ := (e M).surjective m
      rw [← (e M).map_smul, carriedRep_apply, carriedRep_apply, AllSections.rep_smul,
        (e M).map_smul])
    (fun {M N} h τ m => by
      obtain ⟨m, rfl⟩ := (e M).surjective m
      rw [carriedRep_apply, he, he, carriedRep_apply, AllSections.restrict_rep])
  exact ⟨φ, fun M τ m => by rw [hφ, carriedRep_apply]⟩

end Action

/-! ### The sections of one degree -/

/-- The sections of one degree, where zero is added to the degree. -/
theorem bijective_map_zero_add (F : Site s ⥤ ModuleCat.{0} ℂ) (A : Site s) : Function.Bijective
    (F.map (restrict (A := A) (B := (A.1, 0 + A.2)) subset_rfl (zero_add A.2).symm)).hom := by
  have : IsIso (restrict (A := A) (B := (A.1, 0 + A.2)) subset_rfl (zero_add A.2).symm) :=
    ⟨restrict (A := (A.1, 0 + A.2)) (B := A) subset_rfl (zero_add A.2),
      hom_ext ((mul_one _).trans (map_one _)), hom_ext ((mul_one _).trans (map_one _))⟩
  exact (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

/-- The sections of one degree among those of all degrees. -/
def ofDegree (A : Site s) : F.obj A →ₗ[ℂ] AllSections hF A.1 :=
  Sections.of hF (A.1, 0) A.2 ∘ₗ
    (F.map (restrict (A := A) (B := (A.1, 0 + A.2)) subset_rfl (zero_add A.2).symm)).hom

variable {hF}

theorem ofDegree_map {A B : Site s} (f : A ⟶ B) (x : F.obj A) :
    ofDegree hF B (F.map f x) =
      Hom.fn f • AllSections.restrict hF (Hom.le f) (ofDegree hF A x) := by
  show Sections.of hF (B.1, 0) B.2 (F.map _ (F.map f x)) =
    Hom.fn f • Sections.map hF _ (Sections.of hF (A.1, 0) A.2 (F.map _ x))
  rw [Sections.map_of]
  refine Eq.trans ?_ (Sections.smul_of (A := (B.1, 0)) (Hom.mem f) A.2 _).symm
  rw [map_map, map_map, map_map]
  refine Sections.of_map_congr hF (add_sub_cancel A.2 B.2).symm ?_ x
  simp only [comp_fn, restrict_fn, up_fn, map_one]
  exact ((mul_one _).trans (res_self _ _)).trans ((one_mul _).trans (one_mul _)).symm

theorem ofDegree_injective (A : Site s) : Function.Injective (ofDegree hF A) := fun _ _ h =>
  (bijective_map_zero_add F A).1 ((Sections.proj_of A.2 _).symm.trans
    ((congrArg (Sections.proj A.2) h).trans (Sections.proj_of A.2 _)))

theorem range_ofDegree (A : Site s) : LinearMap.range (ofDegree hF A) =
    weightVectors (AllSections.rep hF A.1) (weightHom A.2) :=
  (LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (bijective_map_zero_add F A).2)).trans
      (AllSections.weightVectors_rep A.1 A.2).symm

/-- **Every quasi-coherent functor comes from an equivariant sheaf.** -/
theorem exists_iso_siteSections (hF : IsQuasiCoherent F) :
    ∃ E : EquivariantQcSheaf torus (flagOver s), Nonempty (siteSections E ≅ F) := by
  obtain ⟨E, hE, e, he⟩ := exists_sheaf hF
  obtain ⟨φ, hφ⟩ := exists_chartRep_eq e he
  have hmem (A : Site s) (m : AllSections hF A.1) :
      e A.1 m ∈ degreePart φ A.1 A.2 ↔ m ∈ LinearMap.range (ofDegree hF A) := by
    rw [range_ofDegree]
    refine forall_congr' fun τ => ?_
    have hs : e A.1 (weightHom A.2 τ • m) = weightHom A.2 τ • e A.1 m :=
      ((e A.1).restrictScalars ℂ).map_smul _ m
    rw [hφ, ← hs]
    exact (e A.1).injective.eq_iff
  let ψ : F ⟶ siteSections ⟨E, hE, φ⟩ :=
    { app A := ModuleCat.ofHom <|
        (((e A.1).restrictScalars ℂ).toLinearMap ∘ₗ ofDegree hF A).codRestrict
          (degreePart φ A.1 A.2) fun x => (hmem A _).2 ⟨x, rfl⟩
      naturality A B f := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
        refine (congrArg (e B.1) (ofDegree_map f x)).trans (((e B.1).map_smul _ _).trans ?_)
        exact congrArg (Hom.fn f • ·) (he (Hom.le f) _).symm)) }
  have (A : Site s) : IsIso (ψ.app A) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun m => ?_⟩
    · exact ofDegree_injective A ((e A.1).injective (congrArg Subtype.val h))
    · obtain ⟨m', hm'⟩ := (e A.1).surjective m.1
      obtain ⟨x, hx⟩ := (hmem A m').1 (hm' ▸ m.2)
      exact ⟨x, Subtype.ext ((congrArg (e A.1) hx).trans hm')⟩
  have := NatIso.isIso_of_isIso_app ψ
  exact ⟨_, ⟨(asIso ψ).symm⟩⟩

end Supplements.HilbertKTheory

end
