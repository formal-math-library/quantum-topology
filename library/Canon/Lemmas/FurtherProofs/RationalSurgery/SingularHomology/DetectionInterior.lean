/-
Local homology of a manifold with boundary off the boundary.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.SingularHomology.DetectionConvex
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Local homology of a manifold with boundary off the boundary

Let `Y` be a Hausdorff space with charts in the closed half space of `ℝⁿ`: open embeddings of open
subsets of `Y` into `EuclideanHalfSpace n`.  This file computes the homology of `Y` along the
subsets which correspond to compact convex subsets of a chart that miss the boundary hyperplane
(Hatcher, Lemma 3.27, the convex case, with coefficients): it is the local homology at any of
their points, and vanishes above degree `n`.

## Main results

* `AlgebraicTopology.relativeHomology.isIso_map_compl_of_convex`: for a bounded convex subset `C`
  of a real normed space `E` and `a ∈ C`, the restriction `H_i(E | C; R) → H_i(E | a; R)` is an
  isomorphism.
-/

open CategoryTheory Limits Set Topology

universe u v

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable (R : Type v) [CommRing R]

section Convex

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Local homology of a bounded convex set in a normed space.**  For a bounded convex subset `C`
of a real normed space `E` and a point `a` of `C`, the restriction
`H_i(E, E ∖ C; R) → H_i(E, E ∖ a; R)` is an isomorphism. -/
theorem relativeHomology.isIso_map_compl_of_convex {C : Set E} (hC : Convex ℝ C)
    (hCb : Bornology.IsBounded C) {a : E} (haC : a ∈ C)
    (hm : MapsTo (ContinuousMap.id E) Cᶜ {a}ᶜ) (i : ℕ) :
    IsIso (relativeHomology.map R (ContinuousMap.id E) (subset_univ Cᶜ) (subset_univ {a}ᶜ)
      (mapsTo_univ _ _) hm i) := by
  have key : ∀ (B B' : Set E) (_ : B = univ \ C) (_ : B' = univ \ {a})
      (hm : MapsTo (ContinuousMap.id E) B B'),
      IsIso (relativeHomology.map R (ContinuousMap.id E) (subset_univ B) (subset_univ B')
        (mapsTo_univ _ _) hm i) := by
    rintro _ _ rfl rfl hm
    exact relativeHomology.isIso_map_sdiff_of_starLike R (S := univ) haC hCb
      (fun _ _ _ _ _ => mem_univ _)
      (fun p _ hpC t ht hq => hpC (by
        have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
        have h := hC haC hq (a := 1 - t⁻¹) (b := t⁻¹) (sub_nonneg.2 (inv_le_one_of_one_le₀ ht))
          (inv_nonneg.2 ht0.le) (by ring)
        have h2 : (1 - t⁻¹) • a + t⁻¹ • (a + t • (p - a)) = p := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul, sub_smul, one_smul]
          abel
        rwa [h2] at h)) hm i
  exact key _ _ (compl_eq_univ_sdiff C) (compl_eq_univ_sdiff {a}) hm

end Convex

end FurtherProofs.RationalSurgery.AlgebraicTopology
