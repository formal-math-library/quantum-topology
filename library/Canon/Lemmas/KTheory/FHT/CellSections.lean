/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CellValues
import Canon.Lemmas.KTheory.Spinors.ThomSymbol

/-!
# Classes of untwisted functions on `Y × ℝ^j` as classes of a cell

The untwisted sections on `Y × ℝ^j` with a unit adjoined are the suspended sections of a cell
with a unit adjoined, by the functions of both on the one-point compactification.  So the
untwisted classes of rank zero give classes of the cell with the same functions, and a map of
sections along a field of projections takes them to the images of those classes under the map
of the field.

## Main definitions

* `KTheory.CompactOperatorBundle.sectionsToCell`: the map of the algebras.
* `KTheory.CompactOperatorBundle.toCell`: the map of the classes.

## Main results

* `KTheory.CompactOperatorBundle.cellK_toCell`: the functions of the image.
* `KTheory.CompactOperatorBundle.lineK_toCell`: the image under a field of projections.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap (mapValues)

noncomputable section

namespace KTheory.CompactOperatorBundle

variable (G : Type*) {Y Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G (WithTrivialAction G Y) ℂ Q)
  (S : SubMulAction G (WithTrivialAction G Y)) (hS : ∀ y, y ∈ S) (j : ℕ)

/-- The untwisted sections on `Y × ℝ^j` as suspended sections of the cell, with units
adjoined. -/
def sectionsToCell :
    Unitization ℂ
        (trivialTwisting G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) ℂ).sectionAlgebra
      →ₐ[ℂ]
      Unitization ℂ C₀(EuclideanSpace ℝ (Fin j), (σ.restrict S).Sections) :=
  ((AlgEquiv.ofBijective (cellValues G σ S hS j)
    (bijective_cellValues G σ S hS j)).symm.toAlgHom).comp
    (scalarValues G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))))

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The functions are kept. -/
theorem cellValues_sectionsToCell
    (a : Unitization ℂ
      (trivialTwisting G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) ℂ).sectionAlgebra) :
    cellValues G σ S hS j (sectionsToCell G σ S hS j a) =
      scalarValues G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) a :=
  (AlgEquiv.ofBijective (cellValues G σ S hS j)
    (bijective_cellValues G σ S hS j)).apply_symm_apply _

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The scalar part is kept. -/
theorem fst_sectionsToCell
    (a : Unitization ℂ
      (trivialTwisting G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) ℂ).sectionAlgebra) :
    (sectionsToCell G σ S hS j a).fst = a.fst := by
  rw [← cellValues_infty G σ S hS j, cellValues_sectionsToCell, scalarValues_infty]

/-- The map commutes with the actions. -/
theorem sectionsToCell_action (g : G)
    (a : Unitization ℂ
      (trivialTwisting G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) ℂ).sectionAlgebra) :
    sectionsToCell G σ S hS j
        ((trivialTwisting G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) ℂ).action g a) =
      ((σ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).unitAction g
        (sectionsToCell G σ S hS j a) :=
  (bijective_cellValues G σ S hS j).1 <| by
    rw [cellValues_sectionsToCell, scalarValues_action, cellValues_action,
      cellValues_sectionsToCell]

/-- **The classes of the cell of the untwisted classes of rank zero.** -/
def toCell :
    (trivialTwisting G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) ℂ).twistedK →+
      σ.PartK S j :=
  ((equivariantK0.map (sectionsToCell G σ S hS j) (sectionsToCell_action G σ S hS j)).comp
    (AddSubgroup.subtype _)).codRestrict
      ((σ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0 fun w => by
    show ((σ.restrict S).sectionsAction.zeroAtInfty _).augmentation _ = 0
    exact (k0_map_map_eq _ _ _ _ (Unitization.fstHom ℂ _)
      (trivialTwisting G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) ℂ).fstHom_action
      (fst_sectionsToCell G σ S hS j) _).trans w.2

/-- **The functions of the class of the cell are those of the untwisted class.** -/
theorem cellK_toCell
    (w : (trivialTwisting G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) ℂ).twistedK) :
    cellK G σ S hS j (toCell G σ S hS j w) =
      equivariantK0.map (scalarValues G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))))
        scalarValues_action w.1 :=
  k0_map_map_eq _ _ _ _ _ _ (cellValues_sectionsToCell G σ S hS j) _

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (WithTrivialAction G Y) H P} {E : P → H →L[ℂ] H}
  {R : Type*} [Semiring R] [Algebra ℂ R] {ρ : G →* (R →ₐ[ℂ] R)}

/-- **Maps of sections along a field of projections.**  When a map `p` from the untwisted
sections and a map `q` to the suspended sections of the part have as composite the field times
the functions, the image under `q` of the image of a class under `p` is the image of the class of
the cell under the map of the field. -/
theorem lineK_toCell (hE : τ.IsInvariantProjection E)
    (p : Unitization ℂ
      (trivialTwisting G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) ℂ).sectionAlgebra
        →ₐ[ℂ] R)
    (hp : ∀ g a,
      p ((trivialTwisting G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) ℂ).action g a) =
        ρ g (p a))
    (q : R →ₐ[ℂ] Unitization ℂ C₀(EuclideanSpace ℝ (Fin j), (τ.restrict S).Sections))
    (hq : ∀ g r, q (ρ g r) =
      ((τ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).unitAction g (q r))
    (hpq : ∀ a, q (p a) = AlgAction.unitMap (mapValues _ ((hE.restrict S).lineHom (σ.restrict S))
      (hE.restrict S).continuous_lineHom) (sectionsToCell G σ S hS j a))
    (w : (trivialTwisting G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) ℂ).twistedK) :
    equivariantK0.map q hq (equivariantK0.map p hp w.1) =
      ((hE.lineK σ S j (toCell G σ S hS j w) : τ.PartK S j) :
        ((τ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0).1 := by
  have hk : ∀ g a, q.comp p
      ((trivialTwisting G (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))) ℂ).action g a) =
      ((τ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).unitAction g
        (q.comp p a) := fun g a => by simp only [AlgHom.comp_apply, hp, hq]
  refine (k0_map_map_eq p hp q hq (q.comp p) hk (fun _ => rfl) _).trans ?_
  delta IsInvariantProjection.lineK
  exact (k0_map_map_eq _ _ _ _ _ hk (fun a => (hpq a).symm) _).symm

end KTheory.CompactOperatorBundle
