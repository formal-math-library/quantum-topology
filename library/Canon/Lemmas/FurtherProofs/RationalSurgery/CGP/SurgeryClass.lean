/-
First cohomology classes of the manifold obtained by surgery on a framed link of the 3-sphere.
-/
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Manifold3.SurgerySplitHomology

/-!
# First cohomology classes of a surgery

Let `M` be obtained from the 3-sphere by surgery on a link framed by the parallels of a tube
`T`, through a surgery map `φ`, and let `B` be the linking matrix.  A class of `H¹(M; G)` is given
by its values `β i` on the meridians, and these satisfy exactly the relations
`∑ i, B j i • β i = 0`:
-/

universe v

open scoped Manifold ContDiff
open Metric AlgebraicTopology FundamentalGroup

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.Tube

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The group of a link through windings.**  For a tube that preserves orientation, base
paths `P` and values `β` in a commutative group, there is a homomorphism of the group of the link
which sends the meridian of `i` to `β i` and the parallel of `j` to `∑ i, B j i • β i`, for the
linking matrix `B` of the link framed by the tube. -/
theorem exists_monoidHom_linkingMatrix (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {G : Type v} [AddCommGroup G]
    {y₀ : L.complement} (P : ∀ i, Path (T.basePoint i) y₀) (β : Fin n → G) :
    ∃ ξ : FundamentalGroup L.complement y₀ →* Multiplicative G,
      (∀ i, ξ (fundamentalGroupMulEquivOfPath (P i)
        (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i 1 0)))) =
          Multiplicative.ofAdd (β i)) ∧
      ∀ j, ξ (fundamentalGroupMulEquivOfPath (P j)
        (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop j 0 1)))) =
          Multiplicative.ofAdd (∑ i, L.linkingMatrix
            (fun i => (T.corePair i).sphereLinkingNumber 0 1) j i • β i) := by
  classical
  choose χ hχb hχne hχk hχnull hχl using fun b => T.exists_monoidHom_torusLoop_sphere P b
  let ξ : FundamentalGroup L.complement y₀ →* Multiplicative G :=
    ∏ b, (AddMonoidHom.toMultiplicative (zmultiplesHom G (β b))).comp (χ b)
  have happ : ∀ g, ξ g = Multiplicative.ofAdd (∑ b, Multiplicative.toAdd (χ b g) • β b) := by
    intro g
    rw [MonoidHom.finsetProd_apply, ofAdd_sum]
    rfl
  refine ⟨ξ, fun i => ?_, fun j => ?_⟩
  · rw [happ, Finset.sum_eq_single i]
    · rw [hχb]
      simp
    · intro b _ hb
      rw [hχne b i hb.symm]
      simp
    · simp
  · rw [happ]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    by_cases hbj : b = j
    · subst hbj
      rw [hχk b _ ((T.hasFraming_iff_corePair hT b _).2 rfl)]
      simp [Knot.Link.linkingMatrix]
    · rw [hχl b hT j hbj]
      exact ((L.linkingMatrix_isSymm fun i => (T.corePair i).sphereLinkingNumber 0 1).apply j b
        |>.symm.trans (by simp [Knot.Link.linkingMatrix, hbj])).symm

end FurtherProofs.RationalSurgery.Knot.Tube
