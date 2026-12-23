/-
The pull-back of sheaves on the spaces of flags of ideals.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.SectionModules
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.IsTensorProduct

/-!
# The pull-back of sheaves

A flag with the colengths in `s'` has a part with the colengths in a subset `s`.  Over affine open
sets the sections of the pull-back along this map are extensions of scalars.

## Main definitions

* `Supplements.HilbertKTheory.IsVectorBundle hE`: the sheaf is a vector bundle.
* `Supplements.HilbertKTheory.PullMap.IsPullBack`: one sheaf is the pull-back of another.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site

variable {s s' : Finset ℕ} (h : s ⊆ s')

/-- The open set of the flags of those ideals that have the colengths in `s`. -/
def forgetSite (A : Site s') : Site s :=
  .mk (A.chart.filter fun B => B.card ∈ s) (by
    ext n
    rw [Finset.mem_image]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact (Finset.mem_filter.1 hB).2
    · intro hn
      have h' := h hn
      rw [← A.image_card, Finset.mem_image] at h'
      obtain ⟨B, hB, rfl⟩ := h'
      exact ⟨B, Finset.mem_filter.2 ⟨hB, hn⟩, rfl⟩) A.weight

theorem forgetSite_subset (A : Site s') : (forgetSite h A).chart ⊆ A.chart :=
  Finset.filter_subset _ _

/-- The pull-back of a function. -/
def pullHom {A B : Site s'} (hAB : A.chart ⊆ B.chart) (f : forgetSite h A ⟶ forgetSite h B) :
    A ⟶ B :=
  Hom.mk hAB (res (forgetSite_subset h B) (Hom.fn f)) (res_mem_piece _ (Hom.mem f))

instance (A : Site s') : Algebra (Functions (forgetSite h A).chart) (Functions A.chart) :=
  (res (forgetSite_subset h A)).toRingHom.toAlgebra

variable {E : Site s ⥤ ModuleCat.{0} ℂ} {G : Site s' ⥤ ModuleCat.{0} ℂ}

instance (hG : IsQuasiCoherent G) (A : Site s') :
    Module (Functions (forgetSite h A).chart) (Sections hG A) :=
  Module.compHom _ (res (forgetSite_subset h A)).toRingHom

instance (hG : IsQuasiCoherent G) (A : Site s') :
    IsScalarTower (Functions (forgetSite h A).chart) (Functions A.chart) (Sections hG A) where
  smul_assoc r a x := mul_smul (res (forgetSite_subset h A) r) a x

/-- A coherent sheaf is a **vector bundle** if its sections over affine open sets are projective
modules. -/
def IsVectorBundle (hE : IsQuasiCoherent E) : Prop :=
  ∀ A : Site s, Module.Projective (Functions A.chart) (Sections hE A)

/-- The maps of the sections of `E` to those of `G` over the inverse images, linear over the
functions and compatible with restrictions. -/
structure PullMap (E : Site s ⥤ ModuleCat.{0} ℂ) (G : Site s' ⥤ ModuleCat.{0} ℂ) where
  /-- the maps -/
  app (A : Site s') : E.obj (forgetSite h A) →ₗ[ℂ] G.obj A
  naturality {A B : Site s'} (hAB : A.chart ⊆ B.chart) (f : forgetSite h A ⟶ forgetSite h B)
    (x : E.obj (forgetSite h A)) : app B (E.map f x) = G.map (pullHom h hAB f) (app A x)

namespace PullMap

variable {h} (φ : PullMap h E G) (hE : IsQuasiCoherent E) (hG : IsQuasiCoherent G) (A : Site s')

/-- The map for a raised degree. -/
def appUp (w : ℤ × ℤ) : E.obj ((forgetSite h A).up w) →ₗ[ℂ] G.obj (A.up w) := φ.app (A.up w)

/-- The map of the sections of all degrees. -/
def sectionsHom : Sections hE (forgetSite h A) →ₗ[ℂ] Sections hG A :=
  Sections.desc hE fun w => Sections.of hG A w ∘ₗ φ.appUp A w

theorem sectionsHom_of (w : ℤ × ℤ) (x : E.obj ((forgetSite h A).up w)) :
    φ.sectionsHom hE hG A (Sections.of hE (forgetSite h A) w x) =
      Sections.of hG A w (φ.appUp A w x) :=
  Sections.desc_of _ w x

theorem sectionsHom_smul (a : Functions (forgetSite h A).chart) (x : Sections hE (forgetSite h A)) :
    φ.sectionsHom hE hG A (a • x) =
      res (forgetSite_subset h A) a • φ.sectionsHom hE hG A x := by
  induction a using DirectSum.Decomposition.inductionOn (piece (forgetSite h A).chart) with
  | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
  | @homogeneous v a =>
    induction x using Sections.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | of w x =>
      rw [Sections.smul_of a.2, sectionsHom_of, sectionsHom_of, Sections.smul_of
        (res_mem_piece (forgetSite_subset h A) a.2)]
      exact congrArg (Sections.of hG A (w + v)) (φ.naturality (A := A.up w) (B := A.up (w + v))
        (subset_refl _) (raise (forgetSite h A) a w) x)
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | add a b ha hb => rw [add_smul, map_add, map_add, add_smul, ha, hb]

/-- The map of the sections of all degrees, linear over the functions. -/
def sections : Sections hE (forgetSite h A) →ₗ[Functions (forgetSite h A).chart] Sections hG A where
  __ := φ.sectionsHom hE hG A
  map_smul' := φ.sectionsHom_smul hE hG A

/-- The sheaf `G` is the **pull-back** of `E`: its sections over affine open sets are the extension
of scalars of those of `E`. -/
def IsPullBack : Prop := ∀ A : Site s', IsBaseChange (Functions A.chart) (φ.sections hE hG A)

end PullMap

end Supplements.HilbertKTheory

end
