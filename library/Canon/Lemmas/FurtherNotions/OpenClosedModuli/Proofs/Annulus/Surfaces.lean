/-
Connected surfaces with open boundaries whose determinant lines have a given degree.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SurfaceDegrees
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.CohomologyRank
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.ConnectedSurfaces
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.AnnulusCohomology
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Reached
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Joined

/-!
# Annuli with open boundaries

The degree of the determinant line of a connected surface is its Euler characteristic minus the
number of its outgoing boundaries.  So connected surfaces with one outgoing boundary, whose open
boundaries lie on different boundary circles, are smoothly isomorphic if they have genus zero and no
free boundary circles.

## Main results

* `FurtherNotions.OpenClosedModuli.eulerCharacteristic_eq_degree_add`
* `FurtherNotions.OpenClosedModuli.exists_isSmoothIso_of_isReached`
-/

open AlgebraicTopology ChainFactorization Function Manifold Module Set StatementNotions.OpenModuli
open scoped ContDiff

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open SurfaceFamily

variable {L : Type u} {α β : OpenBoundary L} {X Y : SurfaceFamily α.1 β.1 0}

/-- **The Euler characteristic of a connected surface** is the degree of its determinant line plus
the number of its outgoing boundaries. -/
theorem eulerCharacteristic_eq_degree_add (hX : X.IsThick) [PathConnectedSpace X.carrier] :
    eulerCharacteristic X.carrier = X.degree + β.1.numOpen := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  obtain ⟨R, e, hR, he, -⟩ := hX.exists_isEnds ho
  obtain ⟨M, j, hj, hji, -, hr, -⟩ := he.exists_cappedSurface (c := 2) (by norm_num) (by linarith)
  obtain ⟨E⟩ := CappedSurface.nonempty_homotopyEquiv hj hji hr
  have : PathConnectedSpace M.carrier := E.pathConnectedSpace
  have hM : ((𝓡∂ 2).boundary M.carrier).Nonempty := by
    obtain ⟨x, -, hx⟩ := X.nonempty_freeBoundary (Classical.arbitrary _)
    exact ⟨j x, (hj.preimage_boundary (by simp)).ge hx⟩
  have h1 := eulerCharacteristic_eq_one_sub_finrank M.orientation hM
  obtain ⟨F⟩ := nonempty_cohomologyEquiv E 1
  rw [eulerCharacteristic_eq_of_homotopyEquiv E, ← F.finrank_eq] at h1
  have h2 : X.degree = _ := OpenClosedFamily.degree_toOpen X.toOpenClosed
  rw [degree_eq_finrank] at h2
  have h3 : finrank ℤ (relativeCohomology ℤ X.toOpenClosed.carrier ℤ ∅ 0) = 1 :=
    finrank_relativeCohomology_zero (S := X.carrier)
  rw [h1, h2, h3]
  show _ = 1 - (finrank ℤ (relativeCohomology ℤ X.carrier ℤ ∅ 1) : ℤ) - _ + _
  ring

/-- **Annuli**: connected surfaces of genus zero with one outgoing boundary are smoothly isomorphic
if their boundary circles have one open boundary each. -/
theorem exists_isSmoothIso_of_isReached (hβ : β.1.numOpen = 1) (hX : X.IsThick) (hY : Y.IsThick)
    (hXr : X.IsReached) (hYr : Y.IsReached) (hXn : X.next = 1) (hYn : Y.next = 1)
    (hXd : X.degree = -α.1.numOpen) (hYd : Y.degree = -α.1.numOpen) :
    ∃ φ, IsSmoothIso X Y φ := by
  have h1 (Z : SurfaceFamily α.1 β.1 0) (hZ : Z.IsReached) : PathConnectedSpace Z.carrier := by
    have := hZ.connectedSpace hβ
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) Z.carrier
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := h1 X hXr
  have := h1 Y hYr
  have hc : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
      (1 : Equiv.Perm (Fin α.1.numOpen ⊕ Fin β.1.numOpen)))) = α.1.numOpen + β.1.numOpen := by
    rw [← Nat.card_congr (.ofBijective _ ⟨fun _ _ h => Equiv.Perm.sameCycle_one.1
      (Quotient.exact h), Quotient.mk_surjective⟩), Nat.card_sum, Nat.card_fin, Nat.card_fin]
  have hXe := eulerCharacteristic_eq_degree_add hX
  have hYe := eulerCharacteristic_eq_degree_add hY
  refine hX.exists_isSmoothIso_of_eulerCharacteristic hY (hXn.trans hYn.symm)
    (hX.exists_mk_eq_side ?_) (hY.exists_mk_eq_side ?_) (by rw [hXe, hYe, hXd, hYd])
  · rw [hXn, hc, hXe, hXd, hβ]
    push_cast
    linarith
  · rw [hYn, hc, hYe, hYd, hβ]
    push_cast
    linarith

end FurtherNotions.OpenClosedModuli
