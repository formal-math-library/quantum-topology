/-
Long manifolds with cuts in one Euclidean space.
-/
import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.Bounded
import Canon.Lemmas.CobordismProgram.StructuredFamily.Support
import Canon.Lemmas.Links2.Proofs.LongManifold.Cuts
import Canon.Published2.LongManifold.BoundedCuts
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Long manifolds with cuts in one Euclidean space

Official families of long manifolds with cuts lie in `ℝ^N × ℝ` for a fixed `N`.  In the proofs each
family lies in such a space, with a number `N` of its own.  So the simplicial sets and the
simplicial space of the proofs are the colimits over `N` of the official ones.

## Main results

* `Published2.Links.LongManifold.isBoundedFamily_iff`: the families of the proofs are the official
  ones for some `N`.
* `Published2.Links.LongManifold.isColimitBoundedLevelsCocone`: the simplicial set of families with
  a given number of cuts is the colimit of the official ones.
* `Published2.Links.LongManifold.isColimitBoundedSpacesCocone`: so is the simplicial space.
-/

open Bundle CategoryTheory CategoryTheory.Limits CobordismProgram HigherBord

noncomputable section

namespace Published2.Links.LongManifold

open Published2.LongManifold (BoundedCuts)

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d p l N : ℕ}

/-- An official family in `ℝ^N × ℝ` lies in one Euclidean space in the sense of the proofs. -/
private theorem isBoundedFamily_graph (W : BoundedCuts F E d N p l) :
    Smoothing.IsBoundedFamily F E d W.graph :=
  ⟨N, W.isFamily.exists_isFamily_of_support isOpen_univ W.coordinate_eq_zero⟩

/-- A family of long manifolds with cuts lies in one Euclidean space in the sense of the proofs
exactly when it is an official family in `ℝ^N × ℝ` for some `N`. -/
theorem isBoundedFamily_iff (A : CobordismProgram.LongManifold.LongCuts F E d p l) :
    Smoothing.IsBoundedFamily F E d A.graph ↔
      ∃ (N : ℕ) (W : BoundedCuts F E d N p l), W.toLongCuts = longCutsEquiv A := by
  constructor
  · rintro ⟨r, M, f, -, -, h⟩
    exact ⟨r, ⟨longCutsEquiv A, show IsSupportedBelow r A.graph from
      h ▸ isSupportedBelow_bundleGraph f⟩, rfl⟩
  · rintro ⟨N, W, h⟩
    have h1 : W.graph = A.graph := congrArg Published2.LongManifold.LongCuts.graph h
    exact h1 ▸ isBoundedFamily_graph W

variable (F E) (d p)

/-- The official simplicial sets of long manifolds with `p + 1` cuts in `ℝ^N × ℝ`, for all `N`, with
their inclusions. -/
def boundedLevels : ℕ ⥤ SSet.{0} where
  obj N := Published2.LongManifold.boundedCutsLevel F E d N p
  map h :=
    { app := fun _ => TypeCat.ofHom fun W =>
        ⟨W.toLongCuts, fun z hz i hi => W.coordinate_eq_zero z hz i ((leOfHom h).trans hi)⟩
      naturality := fun _ _ _ => rfl }

/-- The simplicial set of long manifolds with `p + 1` cuts in the proofs, with the maps from the
official simplicial sets that keep each family. -/
def boundedLevelsCocone : Cocone (boundedLevels F E d p) where
  pt := CobordismProgram.LongManifold.boundedCutsLevel F E d p
  ι :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun W =>
            ⟨longCutsEquiv.symm W.toLongCuts, isBoundedFamily_graph W⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }

/-- **The simplicial set of long manifolds with cuts in one Euclidean space in the proofs is the
colimit over `N` of the official ones** of long manifolds with cuts in `ℝ^N × ℝ`. -/
def isColimitBoundedLevelsCocone : IsColimit (boundedLevelsCocone F E d p) :=
  evaluationJointlyReflectsColimits _ fun L => Types.FilteredColimit.isColimitOf' _ _
    (fun A => by
      obtain ⟨N, W, h⟩ := (isBoundedFamily_iff A.1).1 A.2
      exact ⟨N, W, Subtype.ext (longCutsEquiv.symm_apply_eq.2 h).symm⟩)
    fun N _ _ h => ⟨N, 𝟙 N, congrArg _ (BoundedCuts.ext (congrArg (fun A => A.1.graph) h)
      (congrArg (fun A => A.1.cuts) h))⟩

/-- The official simplicial spaces of long manifolds with cuts in `ℝ^N × ℝ`, for all `N`, with their
inclusions. -/
def boundedSpaces : ℕ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N := (Functor.pi' fun _ : Fin 1 ↦ 𝟭 SimplexCategory).op ⋙
    Published2.LongManifold.boundedCuts F E d N
  map h :=
    { app := fun P => (boundedLevels F E d P.unop.len).map h
      naturality := fun _ _ _ => rfl }

/-- The simplicial space of long manifolds with cuts in the proofs, with the maps from the official
simplicial spaces that keep each family. -/
def boundedSpacesCocone : Cocone (boundedSpaces F E d) where
  pt := CobordismProgram.LongManifold.boundedCuts F E d
  ι :=
    { app := fun N =>
        { app := fun P => (boundedLevelsCocone F E d P.unop.len).ι.app N
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }

/-- **The simplicial space of long manifolds with cuts in one Euclidean space in the proofs is the
colimit over `N` of the official ones** of long manifolds with cuts in `ℝ^N × ℝ`. -/
def isColimitBoundedSpacesCocone : IsColimit (boundedSpacesCocone F E d) :=
  evaluationJointlyReflectsColimits _ fun P => isColimitBoundedLevelsCocone F E d P.unop.len

end Published2.Links.LongManifold
