import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Extension
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPullback
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.TwoChartDuality
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterClass
import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionMultiple

/-!
# The cocycle of an extension of the structure sheaf

On two affine charts an extension of the structure sheaf by the line of a character has lifts of
`1`, whose difference is a cocycle. It is no difference of sections on the charts if the extension
does not split, and the points that give a multiple of the extension have a multiple of the cocycle
as their class.

## Main results

* `FurtherNotions.BunUnipotent.exists_cocycle`: the cocycle of an extension.
* `FurtherNotions.BunUnipotent.hasClass_of_isExtensionMultiple`: the class of a point.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra LanglandsStatement Opposite
open AlgebraicGeometry.Scheme.Modules (sectionRes structureModule app_sectionRes)

namespace FurtherNotions.BunUnipotent

section Extension

variable {X : Scheme.{u}} {L W : X.Modules} {i : L ⟶ W} {π : W ⟶ structureModule X}

/-- The section `1` of the structure sheaf. -/
abbrev unitSection (X : Scheme.{u}) (U : X.Opens) : Γ(structureModule X, U) :=
  show Γ(structureModule X, U) from (1 : Γ(X, U))

/-- The section `1` restricts. -/
theorem sectionRes_unitSection {U V : X.Opens} (h : V ≤ U) :
    sectionRes (structureModule X) h (unitSection X U) = unitSection X V :=
  map_one (X.presheaf.map (homOfLE h).op).hom

/-- A global lift of `1` splits an extension of the structure sheaf. -/
theorem exists_splitting {w : Γ(W, ⊤)} (hw : π.app ⊤ w = unitSection X ⊤) :
    ∃ s, s ≫ π = 𝟙 (structureModule X) := by
  let t : SheafOfModules.sections W :=
    ⟨fun U => sectionRes W le_top w, fun {U V} h =>
      Scheme.Modules.sectionRes_sectionRes W le_top h.unop.le w⟩
  let s : structureModule X ⟶ W := (SheafOfModules.unitHomEquiv _).symm t
  have h1 : ∀ U, s.app U (unitSection X U) = sectionRes W le_top w := fun U =>
    congrArg (fun t : SheafOfModules.sections W => t.val (op U))
      ((SheafOfModules.unitHomEquiv W).apply_symm_apply t)
  refine ⟨s, (SheafOfModules.unitHomEquiv _).injective (Subtype.ext (funext fun U => ?_))⟩
  refine (congrArg (π.app U.unop) (h1 U.unop)).trans ((app_sectionRes π le_top w).trans ?_)
  rw [hw]
  exact sectionRes_unitSection le_top

/-- **The cocycle of an extension** of the structure sheaf on two affine charts. -/
theorem exists_cocycle {h : i ≫ π = 0} (hS : (ShortComplex.mk i π h).ShortExact)
    [L.IsQuasicoherent] {U₀ U₁ : X.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) :
    ∃ (w₀ : Γ(W, U₀)) (w₁ : Γ(W, U₁)) (c : Γ(L, U₀ ⊓ U₁)),
      π.app U₀ w₀ = unitSection X U₀ ∧ π.app U₁ w₁ = unitSection X U₁ ∧
        sectionRes W inf_le_left w₀ = sectionRes W inf_le_right w₁ + i.app _ c := by
  have : (ShortComplex.mk i π h).X₁.IsQuasicoherent := ‹L.IsQuasicoherent›
  have : (ShortComplex.mk i π h).X₃.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_unit X
  have : (structureModule X).IsQuasicoherent := Scheme.Modules.isQuasicoherent_unit X
  have : W.IsQuasicoherent := Scheme.Modules.isQuasicoherent_X₂_of_shortExact hS
  have : Epi π := hS.epi_g
  have : Mono (ShortComplex.mk i π h).f := hS.mono_f
  obtain ⟨w₀, hw₀⟩ := Scheme.Modules.app_surjective_of_epi h₀ π (unitSection X U₀)
  obtain ⟨w₁, hw₁⟩ := Scheme.Modules.app_surjective_of_epi h₁ π (unitSection X U₁)
  obtain ⟨c, hc⟩ := Scheme.Modules.exists_app_eq_of_exact hS.exact (U₀ ⊓ U₁)
    (sectionRes W inf_le_left w₀ - sectionRes W inf_le_right w₁) (by
      change π.app _ _ = 0
      rw [map_sub, app_sectionRes, app_sectionRes, hw₀, hw₁, sectionRes_unitSection,
        sectionRes_unitSection, sub_self])
  exact ⟨w₀, w₁, c, hw₀, hw₁, (sub_eq_iff_eq_add'.1 hc.symm)⟩

/-- The cocycle of an extension that does not split is no difference. -/
theorem ne_of_isEmpty_splitting (h : i ≫ π = 0)
    (hs : IsEmpty {s : structureModule X ⟶ W // s ≫ π = 𝟙 (structureModule X)}) {U₀ U₁ : X.Opens}
    (hcov : U₀ ⊔ U₁ = ⊤) {w₀ : Γ(W, U₀)} {w₁ : Γ(W, U₁)} {c : Γ(L, U₀ ⊓ U₁)}
    (hw₀ : π.app U₀ w₀ = unitSection X U₀) (hw₁ : π.app U₁ w₁ = unitSection X U₁)
    (hc : sectionRes W inf_le_left w₀ = sectionRes W inf_le_right w₁ + i.app _ c)
    (p : Γ(L, U₀)) (q : Γ(L, U₁)) :
    sectionRes L inf_le_left p - sectionRes L inf_le_right q ≠ c := by
  rintro rfl
  have hi : ∀ (U : X.Opens) (z : Γ(L, U)), π.app U (i.app U z) = 0 := fun U z => by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, h]
    rfl
  obtain ⟨w, hp, hq⟩ := W.exists_glue_of_cover (U₀ := U₀) (U₁ := U₁)
    (fun y => show y ∈ U₀ ⊔ U₁ from hcov ▸ trivial) (w₀ - i.app _ p) (w₁ - i.app _ q) (by
      change sectionRes W _ _ = sectionRes W _ _
      rw [map_sub, map_sub, hc, ← app_sectionRes, ← app_sectionRes, map_sub]
      abel)
  obtain ⟨s, hs'⟩ := exists_splitting (π := π) (w := w) (by
    refine TopCat.Sheaf.eq_of_locally_eq₂
      ⟨(structureModule X).presheaf, (structureModule X).isSheaf⟩ (homOfLE (le_top : U₀ ≤ ⊤))
      (homOfLE (le_top : U₁ ≤ ⊤)) hcov.ge _ _ ?_ ?_
    · refine (app_sectionRes π le_top w).symm.trans ((congrArg _ hp).trans ?_)
      rw [map_sub, hi, sub_zero, hw₀]
      exact (sectionRes_unitSection le_top).symm
    · refine (app_sectionRes π le_top w).symm.trans ((congrArg _ hq).trans ?_)
      rw [map_sub, hi, sub_zero, hw₁]
      exact (sectionRes_unitSection le_top).symm)
  exact hs.false ⟨s, hs'⟩

end Extension

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}

/-- The class of a point that gives a multiple of an extension. -/
theorem hasClass_of_isExtensionMultiple {A : BunUnipotentPoint P C F} {ξ a : H ⧸ P.borel} {α : X}
    {W : C.left.Modules} {i : F.associatedBundle (FDComod.character k α) ⟶ W}
    {π : W ⟶ structureModule C.left} {s : A.borel.algebra}
    (hs : IsExtensionMultiple A ξ a i π s) {U₀ U₁ : C.left.Opens} {w₀ : Γ(W, U₀)} {w₁ : Γ(W, U₁)}
    {c : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁)}
    (hw₀ : π.app U₀ w₀ = unitSection C.left U₀) (hw₁ : π.app U₁ w₁ = unitSection C.left U₁)
    (hc : sectionRes W inf_le_left w₀ = sectionRes W inf_le_right w₁ + i.app _ c) :
    HasClass ξ a U₀ U₁ c A s := by
  obtain ⟨f, hf, hadd, hres⟩ := hs
  have h₀ : π.app (U₀ ⊓ U₁) (sectionRes W inf_le_left w₀) = unitSection C.left _ := by
    rw [app_sectionRes, hw₀, sectionRes_unitSection]
  have h₁ : π.app (U₀ ⊓ U₁) (sectionRes W inf_le_right w₁) = unitSection C.left _ := by
    rw [app_sectionRes, hw₁, sectionRes_unitSection]
  refine ⟨f U₀ ⟨w₀, hw₀⟩, f U₁ ⟨w₁, hw₁⟩, hf U₀ ⟨w₀, hw₀⟩, hf U₁ ⟨w₁, hw₁⟩, ?_⟩
  rw [← hres U₀ (U₀ ⊓ U₁) inf_le_left ⟨w₀, hw₀⟩ ⟨_, h₀⟩ rfl,
    ← hres U₁ (U₀ ⊓ U₁) inf_le_right ⟨w₁, hw₁⟩ ⟨_, h₁⟩ rfl]
  exact sub_eq_iff_eq_add'.2 (hadd (U₀ ⊓ U₁) ⟨_, h₁⟩ ⟨_, h₀⟩ c hc)

end FurtherNotions.BunUnipotent

end
