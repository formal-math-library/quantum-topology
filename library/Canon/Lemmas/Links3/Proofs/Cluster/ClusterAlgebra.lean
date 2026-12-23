import Canon.Lemmas.Links3.Proofs.Cluster.QuantumSeed
import Canon.Other.Proofs.QuantumGroup.Cluster.UpperAlgebra

/-!
# The quantum cluster algebra of a quantum seed: two versions that agree

Quantum seeds are presented as `Canon.QuantumSeed` and, officially, as `Cluster.QuantumSeed`; the
bijection `Published3.Links.QuantumSeed.seedEquiv` matches them. The quantum cluster algebras of
matching seeds are equal as subalgebras of the skew field, and so are the quantum upper cluster
algebras.
-/

namespace Published3.Links.QuantumSeed

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- **The quantum cluster algebra.** The subalgebra `Canon.QuantumSeed.quantumClusterAlgebra` of a
quantum seed is the official quantum cluster algebra of the matching seed. -/
theorem quantumClusterAlgebra_agreement (S : Canon.QuantumSeed v F ex) :
    S.quantumClusterAlgebra = (seedEquiv S).clusterAlgebra :=
  (Cluster.QuantumSeed.clusterAlgebra_ofOther _ _ S).symm

/-- **The quantum upper cluster algebra.** The subalgebra
`Canon.QuantumSeed.quantumUpperClusterAlgebra` of a quantum seed is the official quantum upper
cluster algebra of the matching seed. -/
theorem quantumUpperClusterAlgebra_agreement (S : Canon.QuantumSeed v F ex) :
    S.quantumUpperClusterAlgebra = (seedEquiv S).upperClusterAlgebra :=
  (Cluster.QuantumSeed.upperClusterAlgebra_ofOther _ _ S).symm

end Published3.Links.QuantumSeed
