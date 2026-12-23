import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BallDiscs
import Canon.Topology.CWComplex.Classical.Skeleton

/-!
# The open unit disc as a framed manifold

The framed manifold `Canon.unitBallManifold n` of the proofs is the official open unit disc
`EuclideanSpace.openUnitDisk n` with the standard basis of `ℝⁿ` as its framing at every point.
-/

namespace Published3.Links

/-- The points of the framed disc are those of the official open unit disc. -/
theorem unitBallManifold_carrier (n : ℕ) :
    (Canon.unitBallManifold n).carrier = EuclideanSpace.openUnitDisk n := rfl

/-- **The open unit disc.**  A framed submanifold of `ℝⁿ` is the framed disc of the proofs exactly
when its points are those of the official open unit disc and its framing is the standard basis at
every point. -/
theorem eq_unitBallManifold_iff {n : ℕ}
    (M : Canon.FramedSubmanifold n (EuclideanSpace ℝ (Fin n))) :
    M = Canon.unitBallManifold n ↔
      M.carrier = EuclideanSpace.openUnitDisk n ∧
        ∀ p a, M.vec p a = EuclideanSpace.single a (1 : ℝ) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ => rfl⟩
  · obtain ⟨C, _, v, _, _, _⟩ := M
    rintro ⟨rfl, hv⟩
    obtain rfl : v = fun _ a => EuclideanSpace.single a (1 : ℝ) := funext fun p => funext (hv p)
    rfl

end Published3.Links
