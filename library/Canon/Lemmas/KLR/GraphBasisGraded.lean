import Canon.Lemmas.KLR.BasisTheorem
import Canon.Lemmas.KLR.BasisGraded

/-!
# The graded pieces of the ring `R(ν)` of a graph

For a simple graph `G` the ring `R(ν) = KLRAlgebra (graphDatum G) ν`, graded by the form
`graphForm G`, has the basis `τ_v x^e 1_i` of `KLRAlgebra.graphBasis`. This file records the
consequences of `Canon.Lemmas.KLR.BasisGraded` for it, without a polynomial representation in
the hypotheses.

## Main results

* `KLRAlgebra.finrank_idemGraded_graph`: the dimension of the component `1_j R(ν)_N 1_i`, the
  number of pairs of a permutation `v` with `i ∘ v⁻¹ = j` and an exponent `e` for which
  `τ_v x^e 1_i` has degree `N`.
* `KLRAlgebra.graphBasisOfReducedWords`: over a field, the products `τ_{W v} x^e 1_i` form a
  basis for every choice of reduced words `W v` of the permutations.
-/

universe u v

open Garside.Perm (invCount)

namespace KLRAlgebra

variable {I : Type u} {k : Type v}

section Domain

variable [CommRing k] [IsDomain k] (G : SimpleGraph I) {ν : Multiset I}

/-- The dimension of the component `1_j R(ν)_N 1_i` of the ring of a graph is the number of
pairs of a permutation `v` with `i ∘ v⁻¹ = j` and an exponent `e` for which `τ_v x^e 1_i` has
degree `N`. -/
theorem finrank_idemGraded_graph (j i : Seq ν) (N : ℤ) :
    Module.finrank k (idemGraded (graphDatum (k := k) G) (graphForm G) j i N) =
      Nat.card {q : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) //
        i.comp q.1⁻¹ = j ∧ basisDegree (graphForm G) i q.1 q.2 = N} :=
  finrank_idemGraded (graphDatum G) (graphForm G) wordPerm_permWord length_permWord (graphBasis G)
    (graphBasis_apply G) j i N

end Domain

section Field

variable [Field k] (G : SimpleGraph I) {ν : Multiset I}
  {W : Equiv.Perm (Fin (Multiset.card ν)) → List ℕ}

/-- Every dot of the ring of a graph has positive degree. -/
theorem graphForm_self_pos (i : I) : 0 < graphForm G i i := by
  unfold graphForm
  rw [if_pos rfl]
  exact two_pos

/-- **The basis theorem for any reduced words**, for a graph: over a field, for every choice
of a reduced word `W v` of each permutation `v` of the strands the products `τ_{W v} x^e 1_i`
form a basis of the ring `R(ν)` of the graph. -/
noncomputable def graphBasisOfReducedWords
    (hW : ∀ v, wordPerm (Multiset.card ν) (W v) = v)
    (hWred : ∀ v, (W v).length = invCount v) :
    Module.Basis (Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν) k
      (KLRAlgebra (graphDatum (k := k) G) ν) :=
  basisOfReducedWords (graphDatum G) (graphForm G)
    (polyRep G (Classical.choose (exists_orientation G))
      (Classical.choose_spec (exists_orientation G)))
    (fun i _ => graphForm_self_pos G i)
    (polyRep_idem_apply_same _) (polyRep_idem_apply_of_ne _) (polyRep_dotSum_apply _)
    (exists_polyRep_cross_apply _) hW hWred

@[simp]
theorem graphBasisOfReducedWords_apply
    (hW : ∀ v, wordPerm (Multiset.card ν) (W v) = v)
    (hWred : ∀ v, (W v).length = invCount v)
    (p : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν) :
    graphBasisOfReducedWords (k := k) G hW hWred p =
      tauWord (graphDatum G) (W p.1) * dotMonomial (graphDatum G) p.2.1 *
        idem (graphDatum G) p.2.2 :=
  basisOfReducedWords_apply _ _ _ _ _ _ _ _ hW hWred p

end Field

end KLRAlgebra
