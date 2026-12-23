import Canon.Lemmas.ConfigurationSpace.StrandSplitting

/-!
# The loops of the last point: two versions that agree

Proofs in the library read the loops of the last of `m + 1` points of the plane as a homomorphism
of fundamental groups (`ConfigurationSpace.fibreLoops`), for the fibre of forgetting this point.
It is the official homomorphism `Braid.ConfigPureBraidGroup.fibreHom` for the plane without
`1, …, m`, with the opposite order of multiplication on both sides.
-/

open MulOpposite

noncomputable section

namespace Published3.Links.FibreLoops

open Braid.ConfigPureBraidGroup in
/-- The fundamental groups of the two versions of the plane without `1, …, m`, at `m + 1`. -/
def fundamentalGroupEquiv (m : ℕ) :
    FundamentalGroup (PuncturedPlane m) (fibreBase m) ≃*
      FundamentalGroup (ConfigurationSpace.Fibre (ConfigurationSpace.natTuple m))
        (ConfigurationSpace.lastPoint m) :=
  MulEquiv.ofBijective _ ((puncturedPlaneHomeomorph m).bijective_mapOfEq
    (rfl : puncturedPlaneHomeomorph m (fibreBase m) = ConfigurationSpace.lastPoint m))

/-- The proof's loops of the last point are the official ones, for every number `m` of points that
stay: both send a loop `γ` of the plane without `1, …, m` to the loop of `(1, …, m, γ t)`. -/
theorem fibreLoops_eq_fibreHom (m : ℕ)
    (x : FundamentalGroup (Braid.ConfigPureBraidGroup.PuncturedPlane m)
      (Braid.ConfigPureBraidGroup.fibreBase m)) :
    ConfigurationSpace.fibreLoops m (fundamentalGroupEquiv m x) =
      (Braid.ConfigPureBraidGroup.fibreHom m (op x)).unop :=
  (Braid.ConfigPureBraidGroup.unop_fibreHom m (op x)).symm

end Published3.Links.FibreLoops
