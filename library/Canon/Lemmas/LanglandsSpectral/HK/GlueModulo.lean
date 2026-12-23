import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.CompletionSections
import Canon.ClassicalLanglands.TorsorMap

/-!
# Gluing sections of associated bundles modulo an ideal

On an affine open a section of an associated bundle vanishes on a closed subscheme exactly when
it is a multiple by the ideal, and every section on the closed subscheme lifts.  So sections over
an affine cover of an affine open that agree modulo an ideal sheaf come, modulo it, from a section
on the open, which is unique modulo it.

## Main results

* `LanglandsSpectral.closedRestriction_eq_zero_iff`,
  `LanglandsSpectral.surjective_closedRestriction`
* `LanglandsSpectral.exists_glue_modulo`, `LanglandsSpectral.mem_smul_of_forall_res_mem`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)
  (V : FDComod.{u, u} k H) (I : Y.left.IdealSheafData)

/-- The closed subscheme of an ideal, over the base. -/
abbrev closedι : Over.mk (I.subschemeι ≫ Y.hom) ⟶ Y :=
  Over.homMk I.subschemeι

/-- Restriction of sections to a closed subscheme. -/
abbrev closedRestriction (U : Y.left.Opens) :
    Γ(P.associatedBundle V, U) →+
      Γ((P.pullback (closedι I)).associatedBundle V, (closedι I).left ⁻¹ᵁ U) :=
  comparisonHom (MapOver.ofPullback P (closedι I)) V (le_refl ((closedι I).left ⁻¹ᵁ U))

variable {U : Y.left.Opens} (hU : IsAffineOpen U)
include hU

/-- Restriction to a closed subscheme is a quotient on affine opens. -/
theorem surjective_and_ker_closedRestriction :
    Function.Surjective (closedRestriction P V I U) ∧ ∀ s, closedRestriction P V I U s = 0 ↔
      s ∈ I.ideal ⟨U, hU⟩ • (⊤ : Submodule Γ(Y.left, U) Γ(P.associatedBundle V, U)) := by
  have : IsClosedImmersion (closedι I).left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have h := surjective_and_ker_of_isBaseChangeMap
    (isBaseChangeMap_comparisonHom (MapOver.ofPullback P (closedι I)) V hU
      (hU.preimage (closedι I).left) le_rfl)
    (by rw [← Scheme.Hom.app_eq_appLE]; exact (closedι I).left.app_surjective _ hU)
  have e : RingHom.ker ((closedι I).left.appLE U ((closedι I).left ⁻¹ᵁ U) le_rfl).hom =
      I.ideal ⟨U, hU⟩ := by
    rw [← Scheme.Hom.app_eq_appLE]
    refine ((closedι I).left.ker_apply ⟨U, hU⟩).symm.trans ?_
    rw [show (closedι I).left.ker = I from Scheme.IdealSheafData.ker_subschemeι I]
  rw [← e]
  exact h

/-- Sections on a closed subscheme lift over affine opens. -/
theorem surjective_closedRestriction : Function.Surjective (closedRestriction P V I U) :=
  (surjective_and_ker_closedRestriction P V I hU).1

/-- A section vanishes on a closed subscheme exactly when it is a multiple by the ideal. -/
theorem closedRestriction_eq_zero_iff (s : Γ(P.associatedBundle V, U)) :
    closedRestriction P V I U s = 0 ↔
      s ∈ I.ideal ⟨U, hU⟩ • (⊤ : Submodule Γ(Y.left, U) Γ(P.associatedBundle V, U)) :=
  (surjective_and_ker_closedRestriction P V I hU).2 s

omit hU in
/-- Restriction to a closed subscheme commutes with restriction to a smaller open. -/
theorem res_closedRestriction {U' : Y.left.Opens} (h : U' ≤ U) (s : Γ(P.associatedBundle V, U)) :
    ((P.pullback (closedι I)).associatedBundle V).res ((closedι I).left.preimage_mono h)
        (closedRestriction P V I U s) =
      closedRestriction P V I U' ((P.associatedBundle V).res h s) := by
  have e := ConcreteCategory.congr_hom
    ((bundleComparison (MapOver.ofPullback P (closedι I)) V).mapPresheaf.naturality
      (homOfLE h).op) s
  refine Eq.trans ?_ (congrArg
    (((P.pullback (closedι I)).associatedBundle V).presheaf.map
      (homOfLE (le_refl ((closedι I).left ⁻¹ᵁ U'))).op) e).symm
  exact (Scheme.Modules.res_res (M := (P.pullback (closedι I)).associatedBundle V) le_rfl
    ((closedι I).left.preimage_mono h) _).trans
      (Scheme.Modules.res_res (M := (P.pullback (closedι I)).associatedBundle V)
        ((closedι I).left.preimage_mono h) le_rfl _).symm

variable {ι : Type u} (W : ι → Y.left.Opens) (hW : ∀ i, IsAffineOpen (W i))
  (hle : ∀ i, W i ≤ U) (hcov : U ≤ ⨆ i, W i)
include hcov

/-- **Sections that agree modulo an ideal on overlaps come, modulo it, from a section on the
union.** -/
theorem exists_glue_modulo (hinf : ∀ i j, IsAffineOpen (W i ⊓ W j))
    (s : ∀ i, Γ(P.associatedBundle V, W i))
    (hs : ∀ i j, (P.associatedBundle V).res (inf_le_left : W i ⊓ W j ≤ W i) (s i) -
        (P.associatedBundle V).res inf_le_right (s j) ∈
      I.ideal ⟨_, hinf i j⟩ •
        (⊤ : Submodule Γ(Y.left, W i ⊓ W j) Γ(P.associatedBundle V, W i ⊓ W j))) :
    ∃ n : Γ(P.associatedBundle V, U), ∀ i, (P.associatedBundle V).res (hle i) n - s i ∈
      I.ideal ⟨W i, hW i⟩ • (⊤ : Submodule Γ(Y.left, W i) Γ(P.associatedBundle V, W i)) := by
  let M := (P.pullback (closedι I)).associatedBundle V
  let F : TopCat.Sheaf Ab.{u} (Over.mk (I.subschemeι ≫ Y.hom)).left := ⟨M.presheaf, M.isSheaf⟩
  let sf : ∀ i, F.obj.obj (op ((closedι I).left ⁻¹ᵁ W i)) :=
    fun i => closedRestriction P V I (W i) (s i)
  have hcov' : (closedι I).left ⁻¹ᵁ U ≤ ⨆ i, (closedι I).left ⁻¹ᵁ W i := fun x hx => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov hx)
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  obtain ⟨σ, hσ, -⟩ := F.existsUnique_gluing' (fun i => (closedι I).left ⁻¹ᵁ W i)
    ((closedι I).left ⁻¹ᵁ U) (fun i => homOfLE ((closedι I).left.preimage_mono (hle i))) hcov' sf
    fun i j => by
      show M.res (inf_le_left : (closedι I).left ⁻¹ᵁ W i ⊓ (closedι I).left ⁻¹ᵁ W j ≤ _)
          (closedRestriction P V I (W i) (s i)) =
        M.res inf_le_right (closedRestriction P V I (W j) (s j))
      refine (res_closedRestriction P V I (inf_le_left : W i ⊓ W j ≤ W i) (s i)).trans ?_
      refine Eq.trans ?_ (res_closedRestriction P V I (inf_le_right : W i ⊓ W j ≤ W j) (s j)).symm
      exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans
        ((closedRestriction_eq_zero_iff P V I (hinf i j) _).2 (hs i j)))
  obtain ⟨n, hn⟩ := surjective_closedRestriction P V I hU σ
  refine ⟨n, fun i => (closedRestriction_eq_zero_iff P V I (hW i) _).1 ?_⟩
  rw [map_sub, sub_eq_zero, ← res_closedRestriction P V I (hle i), hn]
  exact hσ i

/-- A section that is a multiple by an ideal locally is one. -/
theorem mem_smul_of_forall_res_mem {n : Γ(P.associatedBundle V, U)}
    (h : ∀ i, (P.associatedBundle V).res (hle i) n ∈
      I.ideal ⟨W i, hW i⟩ • (⊤ : Submodule Γ(Y.left, W i) Γ(P.associatedBundle V, W i))) :
    n ∈ I.ideal ⟨U, hU⟩ • (⊤ : Submodule Γ(Y.left, U) Γ(P.associatedBundle V, U)) := by
  refine (closedRestriction_eq_zero_iff P V I hU n).1 ?_
  let M := (P.pullback (closedι I)).associatedBundle V
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩
    (fun i => (closedι I).left ⁻¹ᵁ W i) _
    (fun i => homOfLE ((closedι I).left.preimage_mono (hle i))) (fun x hx => ?_) _ 0 fun i => ?_
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov hx)
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  · exact ((res_closedRestriction P V I (hle i) n).trans
      ((closedRestriction_eq_zero_iff P V I (hW i) _).2 (h i))).trans (map_zero _).symm

omit hcov in
/-- A section is a multiple by an ideal as soon as it is one near every point. -/
theorem mem_smul_of_locally_mem {n : Γ(P.associatedBundle V, U)}
    (h : ∀ y ∈ U, ∃ (W' : Y.left.Opens) (hW' : IsAffineOpen W') (hle' : W' ≤ U), y ∈ W' ∧
      (P.associatedBundle V).res hle' n ∈
        I.ideal ⟨W', hW'⟩ • (⊤ : Submodule Γ(Y.left, W') Γ(P.associatedBundle V, W'))) :
    n ∈ I.ideal ⟨U, hU⟩ • (⊤ : Submodule Γ(Y.left, U) Γ(P.associatedBundle V, U)) := by
  choose W' hW' hle' hy hn using h
  exact mem_smul_of_forall_res_mem P V I hU (fun y : U => W' y.1 y.2) (fun y => hW' y.1 y.2)
    (fun y => hle' y.1 y.2) (fun y hy' => Opens.mem_iSup.2 ⟨⟨y, hy'⟩, hy y hy'⟩) fun y => hn y.1 y.2

end LanglandsSpectral

end
