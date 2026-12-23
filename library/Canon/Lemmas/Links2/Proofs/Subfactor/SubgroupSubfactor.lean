/-
The subfactor of a subgroup, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Subfactor.GroupAlgebra
import Canon.Other.Proofs.Subfactor.SubgroupSubfactor
import Canon.Published2.GroupVonNeumann.Subfactor

/-!
# The subfactor of an ICC subgroup

An ICC subgroup `H` of an ICC group `G` gives the subfactor `L(H) ⊆ L(G)`.  The proofs take it as a
subalgebra of `L(G)`, and the official definition as a pair of von Neumann algebras on `ℓ²(G)`: this
pair consists of the operators in the subalgebra and of all of `L(G)`.

## Main result

* `Published2.Links.GroupAlgebra.mem_subgroupSubfactor_iff`: the subfactors agree.
-/

namespace Published2.Links.GroupAlgebra

open _root_.GroupVonNeumann (GroupL2)

universe u

variable {G : Type u} [Group G] [hG : Canon.IsICC G] {H : Subgroup G} [hH : Canon.IsICC H]

variable (H) in
/-- The larger factor of the official subfactor is the group von Neumann algebra. -/
theorem subgroupSubfactor_snd :
    (GroupVonNeumann.subgroupSubfactor H ((isICC_iff H).1 hH) ((isICC_iff G).1 hG)).1.2 =
      Canon.groupVonNeumannAlgebra G :=
  rfl

/-- **The subfactors of a subgroup agree**: an operator of `L(G)` lies in the subfactor of the
proofs exactly when it lies in the smaller factor of the official one. -/
theorem mem_subgroupSubfactor_iff [Nontrivial G] [Nontrivial H]
    {a : (Canon.groupVonNeumannAlgebra G).toStarSubalgebra} :
    a ∈ Canon.GroupAlgebra.subgroupSubfactor H ↔ (a : GroupL2 G →L[ℂ] GroupL2 G) ∈
      (GroupVonNeumann.subgroupSubfactor H ((isICC_iff H).1 hH) ((isICC_iff G).1 hG)).1.1 :=
  Iff.rfl

end Published2.Links.GroupAlgebra
