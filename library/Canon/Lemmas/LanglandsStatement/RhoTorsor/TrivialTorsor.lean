import Canon.ClassicalLanglands.Representation.Character
import Canon.ClassicalLanglands.Torsor
import Canon.ClassicalLanglands.TorsorBundle
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CharacterFrame
import Canon.Lemmas.ClassicalLanglands.Mukai.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.TensorSections
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.DivisorSurjective

/-!
# The lines of the trivial torus torsor, and tensor products with zero

The line of every character of the trivial torsor of a split torus is the structure sheaf, and
tensor products and duals of zero modules are zero.

## Main results

* `AlgebraicGeometry.SplitTorus.nonempty_trivial_line_iso`: the line is trivial.
* `AlgebraicGeometry.Scheme.Modules.isZero_tensorObj_right`, `isZero_dual`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open scoped MonObj

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {X : Scheme.{u}}

/-- A module is zero if all its sections vanish. -/
theorem isZero_of_forall_section_eq_zero {M : X.Modules}
    (h : ∀ (U : X.Opens) (s : Γ(M, U)), s = 0) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U => AddCommGrpCat.ext fun s => ?_
  exact (h U _).trans (h U _).symm

/-- The sections of a zero module vanish. -/
theorem section_eq_zero_of_isZero {M : X.Modules} (hM : IsZero M) {U : X.Opens} (s : Γ(M, U)) :
    s = 0 := by
  have h : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
  exact congrArg (fun φ : M ⟶ M => φ.app U s) h

/-- A tensor product with zero is zero. -/
theorem isZero_tensorObj_right (M : X.Modules) {N : X.Modules} (hN : IsZero N) :
    IsZero (tensorObj M N) := by
  rw [IsZero.iff_id_eq_zero]
  refine tensorObj_hom_ext fun U m n => ?_
  rw [section_eq_zero_of_isZero hN n]
  have h : tmul m (0 : Γ(N, U)) = 0 := (tmulLinear M N U).map_zero ▸
    congrArg (tmulLinear M N U) (TensorProduct.tmul_zero _ m)
  rw [h]
  exact (map_zero _).trans (map_zero _).symm

/-- The dual of zero is zero. -/
theorem isZero_dual {M : X.Modules} (hM : IsZero M) : IsZero (dual M) :=
  isZero_of_forall_section_eq_zero fun U (φ : functionals M U) =>
    Subtype.ext (funext fun V => LinearMap.ext fun m => by
      rw [section_eq_zero_of_isZero hM m, map_zero, map_zero])

/-- The structure sheaf of a non-empty scheme is not zero. -/
theorem not_isZero_structureModule [Nonempty X] : ¬ IsZero (structureModule X) := fun h => by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : (1 : Γ(X, ⊤)) = 0 :=
    section_eq_zero_of_isZero h (U := ⊤) (show Γ(structureModule X, ⊤) from (1 : Γ(X, ⊤)))
  have h2 := congrArg (X.presheaf.germ ⊤ x trivial).hom h1
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

end Scheme.Modules

namespace SplitTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Finite ℤ M]

/-- **The line of a character of the trivial torsor is trivial.** -/
theorem nonempty_trivial_line_iso (Y : Over (Spec (CommRingCat.of k))) (χ : M) :
    Nonempty ((SchemeTorsor.trivial (scheme k M) Y).associatedBundle (FDComod.character k χ) ≅
      Scheme.Modules.structureModule Y.left) := by
  let σ : openOver (⊤ : Y.left.Opens) ⟶ (SchemeTorsor.trivial (scheme k M) Y).tot :=
    lift (openι ⊤) (toUnit _ ≫ η[scheme k M])
  have hσ : σ ≫ (SchemeTorsor.trivial (scheme k M) Y).proj = openι ⊤ := lift_fst _ _
  obtain ⟨g, hg, -⟩ := existsUnique_translation_section _ σ hσ
  have he := isTrivializingSection_frame _ hσ hg χ
  exact Scheme.Modules.nonempty_iso_unit_of_forall_isGenerator
    (⟨_, frameFun_tmul_mem _ hσ hg χ⟩ : Γ((SchemeTorsor.trivial (scheme k M) Y).associatedBundle
      (FDComod.character k χ), ⊤)) fun x =>
    ⟨⊤, trivial, Scheme.Modules.IsGenerator.res he le_rfl⟩

end SplitTorus

end AlgebraicGeometry
