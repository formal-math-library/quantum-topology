import Canon.Bordism.Empty
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.BoundaryFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.OrientedBoundary

/-!
# The boundary of a bordism from the empty manifold

## Main statement

* `FurtherProofs.DInvariant.BordismB.isBoundary_outEnd`: in positive dimension the outgoing end of
  a bordism from the empty manifold is its oriented boundary, outward normal first.
* `FurtherProofs.DInvariant.BordismB.isBoundary_outEnd_of_empty`: the same for the empty manifold
  as the incoming end. -/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

open FurtherProofs.DInvariant

variable {n : ℕ} {M N : ClosedOrientedManifold n}

/-- The outgoing end of a bordism from the empty manifold is its oriented boundary. -/
theorem isBoundary_outEnd [NeZero n] [IsEmpty M.carrier] (W : BordismB M N) :
    N.orientation.IsBoundary W.outEnd W.orientation := by
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  refine Manifold.Orientation.IsBoundary.of_forall_exists_basis (W.contMDiff_outEnd.of_le (by simp))
    W.isClosedEmbedding_outCollar_zero.isEmbedding ?_ h (fun x b hb => ?_)
    (fun h0 => absurd h0 (by simp [NeZero.ne n]))
  · have hin : W.inCollar '' {p | p.1.1 0 = 0} = ∅ := by
      rw [Set.image_eq_empty]
      exact Set.eq_empty_of_forall_notMem fun p _ => IsEmpty.false p.2
    rw [W.boundary_eq, W.image_outCollar_zero, hin, Set.empty_union]
    rfl
  · obtain ⟨C, hC, hC0, hCi⟩ := W.exists_basis_outCollarDeriv x h b hb
    refine ⟨C, hC, ?_, fun i => (hCi i).trans (W.mfderiv_outEnd_apply x (b i)).symm⟩
    rw [hC0, Manifold.isOutwardPointing_iff_apply_zero_neg]
    refine ⟨W.isBoundaryPoint_outEnd x, ?_⟩
    have h1 := W.outCollarDeriv_apply_zero_pos x
    have h2 : ((-(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), 0) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)) =
          -(EuclideanSpace.single 0 1, 0) := by simp
    rw [h2, map_neg, PiLp.neg_apply]
    exact neg_lt_zero.2 h1

/-- The outgoing end of a bordism out of the empty manifold of positive dimension is its oriented
boundary. -/
theorem isBoundary_outEnd_of_empty [NeZero n] {S : ClosedOrientedManifold n}
    (W : BordismB (ClosedOrientedManifold.empty n) S) :
    S.orientation.IsBoundary W.outEnd W.orientation :=
  W.isBoundary_outEnd

end FurtherProofs.DInvariant.BordismB
