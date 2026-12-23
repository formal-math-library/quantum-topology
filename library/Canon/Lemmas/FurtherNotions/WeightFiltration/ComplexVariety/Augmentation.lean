/-
The augmentation of a hypercovering of a compact variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.BaseMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Duality
import Canon.Lemmas.FurtherNotions.WeightFiltration.RegularSpace.Agreement

/-!
# The augmentation of a hypercovering of a compact variety

The levels of a compactified hypercovering of a compact variety are a semi-simplicial space with an
augmentation.  A class of the variety vanishes on the realisation of the first levels if and only if
its cocycles are coboundaries in these levels.

## Main definitions

* `FurtherNotions.CompactifiedHypercovering.augmentation`

## Main results

* `FurtherNotions.CompactifiedHypercovering.map_realisationMap_mk_eq_zero_iff`
-/

open AlgebraicTopology Module

noncomputable section

namespace FurtherNotions.CompactifiedHypercovering

open WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] [CompactSpace M] {X : ComplexVariety M} {i m r : ℕ}

/-- The map of the lowest level to the compact variety, as an augmentation of the levels. -/
def augmentation (H : CompactifiedHypercovering X m) : (levelSpace H.levels).Augmentation M where
  toFun h := H.baseMap ⟨0, h⟩
  toFun_face h x := (H.baseMap_face 0 h 0 x).trans (H.baseMap_face 0 h 1 x).symm

/-- The map of the realisation of the first levels is that of the augmentation. -/
theorem realisationMap_augmentation (H : CompactifiedHypercovering X m) (h : r ≤ m + 1) :
    (H.augmentation.comp (firstLevelsHom H.levels h).levelSpaceHom).realisationMap =
      H.realisationMap h := by
  have key : ∀ p (hp : p < r) x,
      (H.augmentation.comp (firstLevelsHom H.levels h).levelSpaceHom).toBase p hp x =
        H.baseMap ⟨p, hp.trans_le h⟩ x := by
    intro p
    induction p with
    | zero => exact fun _ _ => rfl
    | succ p ih => exact fun hp x => (ih _ _).trans (H.baseMap_face p (hp.trans_le h) 0 x)
  ext u : 1
  exact Quot.inductionOn u fun u => key u.1.1 u.1.2 u.2.1

/-- The class of a cocycle vanishes on the realisation of the first `r` levels if and only if the
cocycle is a coboundary in these levels. -/
theorem map_realisationMap_mk_eq_zero_iff (H : CompactifiedHypercovering X (i + 1))
    (h : r ≤ i + 2) (a : singularCocyclesB ℚ M ℚ i) :
    singularCohomologyB.map ℚ ℚ i (H.realisationMap h) (Submodule.Quotient.mk a) = 0 ↔
      (augmentedCochains H.augmentation.face_face ℚ ℚ).tail.VanishesBelow r
        ((augmentedCochains H.augmentation.face_face ℚ ℚ).tailShift.augment (Pi.single i a.1)) := by
  have h₁ := (congrArg (fun g => singularCohomologyB.map ℚ ℚ i g (Submodule.Quotient.mk a))
    (H.realisationMap_augmentation h)).symm.trans
      (map_realisationMap_comp (firstLevelsHom H.levels h) H.augmentation _)
  refine (iff_of_eq (congrArg (· = 0) h₁)).trans
    ((levelCohomology_mem_vanishing_iff h).symm.trans ?_)
  refine (iff_of_eq (congrArg (· ∈ DoubleComplex.vanishing _ i r)
    (H.augmentation.comparisonMap_realisationMap (Nat.lt_succ_self _) _))).trans ?_
  exact (DoubleComplex.mk_mem_vanishing _).trans
    ((H.augmentation.shift ℚ ℚ).vanishesBelow_augment_iff _)

end FurtherNotions.CompactifiedHypercovering
