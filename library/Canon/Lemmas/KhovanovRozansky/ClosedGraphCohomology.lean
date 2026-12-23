import Canon.Lemmas.KhovanovRozansky.ClosedGraphSequence
import Canon.Lemmas.MatrixFactorization.CyclicClosed
import Canon.Lemmas.MatrixFactorization.CyclicCohomology
import Canon.Lemmas.KhovanovRozansky.CohomologyRingGrading
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# The cohomology of a closed graph for `n = 2`

For `n = 2` the factorization of a closed marked graph without unmarked loops has cohomology in
one parity only, the parity of the number of wide edges plus the number `k` of circles left when
the wide edges are deleted, and the sum of its graded pieces there is a rational vector space of
dimension `2 ^ k`, so isomorphic to the `k`-th tensor power of `ℚ[X]/(X²)`.

## Main statements

* `KhovanovRozansky.ClosedGraph.nonempty_directSum_cohomology_linearEquiv`: the cohomology of the
  factorization in the parity of the number of wide edges plus the number of circles.
* `KhovanovRozansky.ClosedGraph.subsingleton_cohomology_of_ne`: it vanishes in the other parity.
* `KhovanovRozansky.ClosedGraph.nonempty_cohomology_linearEquiv`: the cohomology `H(Γ)` when the
  parity `p(Γ)` is the parity of the number of wide edges plus the number of circles.
-/

open MvPolynomial MatrixFactorization MatrixFactorization.GradedFactorization

open scoped TensorProduct DirectSum

namespace KhovanovRozansky

variable {M : Type}

/-- The chosen element of each Koszul pair of a list of wide edges and a list of arcs is
homogeneous. -/
theorem exists_hasDegree_chosen_of_mem_koszulPairs (n : ℕ) (wide : List (Fin 4 → M))
    (arcs : List (M × M)) (fA fB : (Fin 4 → M) → Bool) (fa : M × M → Bool)
    {p : MvPolynomial M ℚ × MvPolynomial M ℚ × Bool} (hp : p ∈ koszulPairs n wide arcs fA fB fa) :
    ∃ k, HasDegree (Kos.chosen p) k := by
  unfold koszulPairs at hp
  rcases List.mem_append.1 hp with h | h
  · obtain ⟨t, -, ht⟩ := List.mem_flatMap.1 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · cases fA t
      · refine ⟨2, ?_⟩
        simp only [Kos.chosen, cond_false]
        exact (((HasDegree.X (t 0)).add (HasDegree.X (t 1))).sub (HasDegree.X (t 2))).sub
          (HasDegree.X (t 3))
      · refine ⟨2 * n, ?_⟩
        simp only [Kos.chosen, cond_true]
        exact hasDegree_wideEdgeU₁ n (t 0) (t 1) (t 2) (t 3)
    · cases fB t
      · refine ⟨2 + 2, ?_⟩
        simp only [Kos.chosen, cond_false]
        exact ((HasDegree.X (t 0)).mul (HasDegree.X (t 1))).sub
          ((HasDegree.X (t 2)).mul (HasDegree.X (t 3)))
      · refine ⟨2 * n - 2, ?_⟩
        simp only [Kos.chosen, cond_true]
        exact hasDegree_wideEdgeU₂ n (t 0) (t 1) (t 2) (t 3)
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h
    cases fa a
    · refine ⟨2, ?_⟩
      simp only [Kos.chosen, cond_false]
      exact (HasDegree.X a.1).sub (HasDegree.X a.2)
    · refine ⟨2 * n, ?_⟩
      simp only [Kos.chosen, cond_true]
      exact hasDegree_arcPoly n (HasDegree.X a.1) (HasDegree.X a.2)

/-- The tensor powers of `ℚ[X]/(X²)` are finite dimensional, the `k`-th one of dimension
`2 ^ k`. -/
theorem finite_and_finrank_tensorPower_cohomologyRing (k : ℕ) :
    Module.Finite ℚ (⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))) ∧
      Module.finrank ℚ (⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))) = 2 ^ k := by
  have b : Module.Basis (Fin k → Fin 2) ℚ
      (⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))) :=
    Basis.piTensorProduct fun _ => CohomologyRing.powBasis 2
  refine ⟨Module.Finite.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

namespace ClosedGraph

variable (Γ : ClosedGraph M)

/-- The pieces of a closed graph without unmarked loops are its wide edges and its arcs. -/
theorem pieces_eq_graphPieces (n : ℕ) (hl : Γ.loops = 0) :
    Γ.pieces n = graphPieces n Γ.wide Γ.arcs := by
  unfold pieces graphPieces
  rw [hl, List.replicate_zero, List.append_nil]

/-- For `n = 2` the tensor product of the pieces of a closed graph without unmarked loops has
cyclic cohomology, for the ideal of the chosen elements of its Koszul pairs, at a generator
whose parity is that of the number of wide edges plus the number `k` of circles left when the
wide edges are deleted, and whose degree is `-k`. -/
theorem exists_isCyclicCohomology (hl : Γ.loops = 0) :
    ∃ g : (tensorList 2 (Γ.pieces 2)).Gen,
      IsCyclicCohomology ((tensorList 2 (Γ.pieces 2)).ofEq
          ((Γ.sum_pieces 2).trans (map_zero (MvPolynomial.rename Empty.elim)).symm))
        (Ideal.ofList (Γ.closingPairs.map Kos.chosen)) g ∧
      (tensorList 2 (Γ.pieces 2)).parity g
        = ((Γ.wide.length + Nat.card (Quot Γ.Joined) : ℕ) : ZMod 2) ∧
      (tensorList 2 (Γ.pieces 2)).deg g = -(Nat.card (Quot Γ.Joined) : ℤ) := by
  have key : ∀ (l : List (Σ w : MvPolynomial M ℚ, GradedFactorization M 2 w))
      (h0 : (l.map Sigma.fst).sum = MvPolynomial.rename Empty.elim 0),
      l = graphPieces 2 Γ.wide Γ.arcs →
      ∃ g : (tensorList 2 l).Gen,
        IsCyclicCohomology ((tensorList 2 l).ofEq h0)
          (Ideal.ofList (Γ.closingPairs.map Kos.chosen)) g ∧
        (tensorList 2 l).parity g
          = ((Γ.wide.length + Nat.card (Quot Γ.Joined) : ℕ) : ZMod 2) ∧
        (tensorList 2 l).deg g = -(Nat.card (Quot Γ.Joined) : ℤ) := by
    rintro l h0 rfl
    obtain ⟨emb, hK, hpar, hdeg⟩ := exists_isKoszulOver_tensorList 2 Γ.wide Γ.arcs
      (fun t => Γ.isClosing (Sum.inl t)) (fun _ => true) fun a => Γ.isClosing (Sum.inr a)
    refine ⟨emb (), ?_, hpar.trans Γ.flagParity_closingPairs,
      hdeg.trans Γ.flagDegree_closingPairs⟩
    exact IsKoszulOver.isCyclicCohomology
      (F := (tensorList 2 (graphPieces 2 Γ.wide Γ.arcs)).ofEq h0) hK (map_zero _) ()
      (fun _ => rfl) Γ.exists_perm_isWeaklyRegular_closingPairs
  exact key _ _ (Γ.pieces_eq_graphPieces 2 hl)

/-- For `n = 2` the cohomology of the factorization of a closed graph without unmarked loops, in
the parity of the number of wide edges plus the number `k` of circles left when the wide edges
are deleted, is isomorphic to the `k`-th tensor power of `ℚ[X]/(X²)`. -/
theorem nonempty_directSum_cohomology_linearEquiv (hl : Γ.loops = 0) :
    Nonempty ((⨁ j : ℤ, (Γ.factorization 2).cohomology
        ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) j) ≃ₗ[ℚ]
      ⨂[ℚ]^(Γ.numCirclesDeletingWideEdges) (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))) := by
  obtain ⟨g, hg, hpar, -⟩ := Γ.exists_isCyclicCohomology hl
  have hk : Γ.numCirclesDeletingWideEdges = Nat.card (Quot Γ.Joined) := by
    unfold numCirclesDeletingWideEdges
    rw [hl, add_zero]
  obtain ⟨e₁⟩ := hg.nonempty_directSum_linearEquiv (f := Empty.elim)
    (hf := Function.injective_of_subsingleton _)
    (T := {x | x ∈ Γ.closingPairs.map Kos.chosen})
    (fun t ht => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact exists_hasDegree_chosen_of_mem_koszulPairs 2 _ _ _ _ _ hp) rfl
  have hfin := Γ.finite_quotient_closingPairs
  obtain ⟨hfin', hrank⟩ :=
    finite_and_finrank_tensorPower_cohomologyRing Γ.numCirclesDeletingWideEdges
  have hfree : Module.Free ℚ (⨂[ℚ]^(Γ.numCirclesDeletingWideEdges)
      (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))) :=
    Module.Free.of_basis (Basis.piTensorProduct fun _ => CohomologyRing.powBasis 2)
  obtain ⟨e₂⟩ : Nonempty ((MvPolynomial M ℚ ⧸ Ideal.ofList (Γ.closingPairs.map Kos.chosen))
      ≃ₗ[ℚ] ⨂[ℚ]^(Γ.numCirclesDeletingWideEdges) (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      (by rw [Γ.finrank_quotient_closingPairs, hrank, hk])
  have hpar' : ((tensorList 2 (Γ.pieces 2)).ofEq
      ((Γ.sum_pieces 2).trans (map_zero (MvPolynomial.rename Empty.elim)).symm)).parity g
      = ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) := by
    rw [hk]
    exact hpar
  rw [hpar'] at e₁
  exact ⟨e₁.trans e₂⟩

/-- For `n = 2` the factorization of a closed graph without unmarked loops has no cohomology in
the parity other than that of the number of wide edges plus the number of circles left when the
wide edges are deleted. -/
theorem subsingleton_cohomology_of_ne (hl : Γ.loops = 0) {ε : ZMod 2}
    (hε : ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) ≠ ε) (j : ℤ) :
    Subsingleton ((Γ.factorization 2).cohomology ε j) := by
  obtain ⟨g, hg, hpar, -⟩ := Γ.exists_isCyclicCohomology hl
  have hk : Γ.numCirclesDeletingWideEdges = Nat.card (Quot Γ.Joined) := by
    unfold numCirclesDeletingWideEdges
    rw [hl, add_zero]
  refine hg.subsingleton_cohomology (f := Empty.elim)
    (hf := Function.injective_of_subsingleton _) (fun h => hε ?_) j
  rw [hk, ← h]
  exact hpar.symm

/-- For `n = 2` the cohomology `H(Γ)` of a closed graph without unmarked loops whose parity
`p(Γ)` is the parity of the number of wide edges plus the number `k` of circles left when the
wide edges are deleted is isomorphic to the `k`-th tensor power of `ℚ[X]/(X²)`. -/
theorem nonempty_cohomology_linearEquiv (hl : Γ.loops = 0)
    (hp : ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) = (Γ.parity : ZMod 2)) :
    Nonempty ((⨁ j : ℤ, Γ.cohomology 2 j) ≃ₗ[ℚ]
      ⨂[ℚ]^(Γ.numCirclesDeletingWideEdges) (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))) := by
  obtain ⟨e⟩ := Γ.nonempty_directSum_cohomology_linearEquiv hl
  rw [hp] at e
  exact ⟨e⟩

/-- For `n = 2` the cohomology `H(Γ)` of a closed graph without unmarked loops whose parity
`p(Γ)` is not the parity of the number of wide edges plus the number of circles left when the
wide edges are deleted is zero. -/
theorem subsingleton_cohomology (hl : Γ.loops = 0)
    (hp : ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) ≠ (Γ.parity : ZMod 2))
    (j : ℤ) : Subsingleton (Γ.cohomology 2 j) :=
  Γ.subsingleton_cohomology_of_ne hl hp j

end ClosedGraph

end KhovanovRozansky
