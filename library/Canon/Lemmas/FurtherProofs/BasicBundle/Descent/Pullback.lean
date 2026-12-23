/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.ClassicalLanglands.Connection.PullbackTransport
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Generators
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Invertible

/-!
# Inverse images of the line bundle of a cocycle

The line bundle of the inverse image of a unit cocycle is the inverse image of its line bundle.

## Main definitions

* `AlgebraicGeometry.Scheme.UnitCocycle.IsPullback c c' h q`: the cocycle `c'` comes from `c`.
* `AlgebraicGeometry.Scheme.UnitCocycle.IsPullback.hom`: the map of line bundles.

## Main results

* `AlgebraicGeometry.Scheme.UnitCocycle.IsPullback.isIso_hom`: **it is an isomorphism.**
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

open Modules

/-- A map that takes generators on a cover to generators is an isomorphism. -/
theorem Modules.isIso_of_isGenerator {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N)
    (h : ∀ x : Y, ∃ (U : Y.Opens) (_ : x ∈ U) (e : Γ(M, U)), IsGenerator M e ∧
      IsGenerator N (φ.app U e)) : IsIso φ := by
  choose U hU e he he' using h
  have hcov : ⨆ x, U x = ⊤ := top_unique fun x _ => Opens.mem_iSup.2 ⟨x, hU x⟩
  obtain ⟨χ, hχ, -⟩ := existsUnique_iso_of_generators hcov he he' fun i j x hx => by
    obtain ⟨r, hr⟩ := (he j (U i ⊓ U j) inf_le_right).2 (M.res inf_le_left (e i))
    refine ⟨_, le_rfl, r, hx, hr.symm, ?_⟩
    rw [res_app, res_app, ← Modules.Hom.app_smul]
    exact congrArg _ hr.symm
  rw [← hom_ext_of_generators hcov he hχ]
  infer_instance

variable {S S' T X Z Z' : Scheme.{u}} {m : Z ⟶ S} {m' : Z' ⟶ S'}

namespace UnitCocycle

variable (c : UnitCocycle m) (c' : UnitCocycle m')

/-- The cocycle `c'` is the inverse image of `c` along the maps `h` and `q`. -/
structure IsPullback (h : Z' ⟶ Z) (q : S' ⟶ S) : Prop where
  /-- The maps commute with the projections. -/
  comm : h ≫ m = m' ≫ q
  /-- The units agree. -/
  unit_eq {T : Scheme.{u}} (x y : T ⟶ Z') (hxy : x ≫ m' = y ≫ m') :
    c'.unit x y hxy = c.unit (x ≫ h) (y ≫ h) (by
      rw [Category.assoc, comm, ← Category.assoc, hxy, Category.assoc, Category.assoc, comm])

variable {c c'} {h : Z' ⟶ Z} {q : S' ⟶ S} (H : c.IsPullback c' h q)

namespace IsPullback

include H

/-- The preimages of an open set. -/
theorem preimage_le (U : S.Opens) : m' ⁻¹ᵁ q ⁻¹ᵁ U ≤ h ⁻¹ᵁ m ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, H.comm]

/-- The inverse image of a function that changes by the cocycle. -/
def sections (U : S.Opens) : c.sections U →+ c'.sections (q ⁻¹ᵁ U) where
  toFun f := ⟨h.appLE _ _ (H.preimage_le U) f.1, fun x y hxy hx hy => by
    rw [value_appLE, value_appLE, H.unit_eq x y hxy]
    exact value_eq f _ _ _ _ _⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' f g := Subtype.ext (map_add _ _ _)

/-- The inverse image is linear. -/
theorem smul_sections {U : S.Opens} (r : Γ(S, U)) (f : c.sections U) :
    H.sections U (r • f) = q.app U r • H.sections U f := by
  have h1 : m.app U ≫ h.appLE _ _ (H.preimage_le U) = q.app U ≫ m'.app (q ⁻¹ᵁ U) := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.app_eq_appLE q,
      Scheme.Hom.app_eq_appLE m', Scheme.Hom.appLE_comp_appLE]
    congr 1
    exact H.comm
  exact Subtype.ext ((map_mul (h.appLE _ _ (H.preimage_le U)).hom _ _).trans
    (congrArg (· * _) (ConcreteCategory.congr_hom h1 r)))

/-- The inverse image commutes with restriction. -/
theorem restrict_sections {U V : S.Opens} (i : V ≤ U) (f : c.sections U) :
    H.sections V (c.restrict i f) = c'.restrict (q.preimage_mono i) (H.sections U f) :=
  Subtype.ext <| by
    have h1 : Z.presheaf.map (homOfLE (m.preimage_mono i)).op ≫ h.appLE _ _ (H.preimage_le V) =
        h.appLE _ _ (H.preimage_le U) ≫
          Z'.presheaf.map (homOfLE (m'.preimage_mono (q.preimage_mono i))).op := by
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    exact ConcreteCategory.congr_hom h1 f.1

/-- The inverse image of functions is a map of modules. -/
theorem exists_hom : ∃ φ : (Modules.pullback q).obj c.line ⟶ c'.line,
    ∀ (U : S.Opens) (f : c.sections U),
      φ.app (q ⁻¹ᵁ U) (pullbackSectionHom q c.line le_rfl (c.toSection f)) =
        c'.toSection (H.sections U f) := by
  let ψ : c.line ⟶ (pushforward q).obj c'.line :=
    ⟨PresheafOfModules.homMk
      { app := fun U => AddCommGrpCat.ofHom (H.sections U.unop)
        naturality := fun U V i => by
          ext f
          exact H.restrict_sections i.unop.le f }
      fun U r f => H.smul_sections r f⟩
  refine ⟨((pullbackPushforwardAdjunction q).homEquiv _ _).symm ψ, fun U f => ?_⟩
  have h := congr(($(((pullbackPushforwardAdjunction q).homEquiv _ _).apply_symm_apply ψ)).app U
    (c.toSection f))
  rw [Adjunction.homEquiv_unit] at h
  refine Eq.trans ?_ h
  exact congrArg _ (res_self _)

/-- The map from the inverse image of the line bundle. -/
def hom : (Modules.pullback q).obj c.line ⟶ c'.line :=
  H.exists_hom.choose

/-- The map takes the inverse image of a section to the inverse image of the function. -/
theorem hom_app {U : S.Opens} (f : c.sections U) :
    H.hom.app (q ⁻¹ᵁ U) (pullbackSectionHom q c.line le_rfl (c.toSection f)) =
      c'.toSection (H.sections U f) :=
  H.exists_hom.choose_spec U f

/-- The values of the map on a smaller open set. -/
theorem hom_app_of_le {U : S.Opens} {V : S'.Opens} (hV : V ≤ q ⁻¹ᵁ U) (f : c.sections U) :
    H.hom.app V (pullbackSectionHom q c.line hV (c.toSection f)) =
      c'.toSection (c'.restrict hV (H.sections U f)) := by
  have h1 := congrArg (c'.line.res hV) (H.hom_app f)
  rw [res_app, res_pullbackSection] at h1
  exact h1

/-- **The line bundle of the inverse image of a cocycle is the inverse image.** -/
theorem isIso_hom [Flat m] [Surjective m] [LocallyOfFinitePresentation m] [Flat m'] [Surjective m']
    [LocallyOfFinitePresentation m'] : IsIso H.hom := by
  refine isIso_of_isGenerator _ fun x => ?_
  obtain ⟨U, hx, f, hf⟩ := c.exists_isUnit_section (q x)
  refine ⟨q ⁻¹ᵁ U, hx, _, (c.isGenerator_toSection hf).pullbackSection q
    c.isInvertible_line.isQuasicoherent, ?_⟩
  rw [H.hom_app]
  exact c'.isGenerator_toSection (hf.map (h.appLE _ _ (H.preimage_le U)).hom)

end IsPullback

end UnitCocycle

end AlgebraicGeometry.Scheme
