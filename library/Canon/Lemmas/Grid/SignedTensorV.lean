/-
The tilde version of grid homology from the hat version, with signs.
-/
import Canon.Grid.TensorV
import Canon.Lemmas.Grid.SignedCountOp

/-!
# The tilde version of grid homology is determined by the hat version, with signs

Proposition 2.15 of Manolescu, Ozsváth, Szabó and Thurston, for signs that can serve over the
ring of coefficients (those of a sign assignment over any ring, or any signs when `2 = 0`): the
homology of the associated graded grid complex with all variables set to zero is the homology
with one variable of every component set to zero, tensored with `n_c - 1` copies of the
two-dimensional module `V_c` for every component `c`.

* `Grid.Diagram.nonempty_gridHomology_univ_equiv_pi_subsets_of_isSignFunction`: the statement as
  a product over the sets of columns that are not chosen.
* `Grid.Diagram.nonempty_gridHomology_univ_equiv_tensorV_of_isSignFunction`: the statement with
  the tensor product `Grid.Diagram.tensorV`.
-/

namespace Grid

namespace Diagram

open MonomialGenerators SubquotientHomology

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] {S : EmptyRectB n → ℤˣ}

/-- **The tilde version is determined by the hat version**, for signs that can serve over `k`,
as a product over sets of columns.  If `u` chooses one column on every component, the homology
with all variables set to zero is, in bidegree `(d, s)`, the product over the sets `T` of columns
that are not chosen of the homology with the chosen variables set to zero in bidegree
`(d + |T|, s + ∑ i ∈ T, e_(comp i))`, where `e_c` is the basis vector of the component `c`. -/
theorem nonempty_gridHomology_univ_equiv_pi_subsets_of_isSignFunction (hS : IsSignFunction k S)
    (u : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology k S Finset.univ d s ≃ₗ[k]
      ∀ T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u)ᶜ},
        G.gridHomology k S (Finset.univ.image u) (d + T.1.card)
          (s + ∑ i ∈ T.1, Pi.single (G.comp i) 1)) := by
  have key := nonempty_linearEquiv_pi_subsets (k := k) (deg := G.generatorDegree)
    (G.blockedBoundary k S) (fun j => (-2, -Pi.single (G.comp j) 1)) (-1, 0)
    (fun j p => G.generatorDegree_add_single j p) (Finset.univ.image u)
    (fun Z hZ j hj => by
      refine ⟨G.blockedBoundary_comp_blockedBoundary_of_isSignFunction k hS Z, ?_, ?_,
        G.blockedBoundary_mem_piece k S Z, ?_⟩
      · rw [blockedBoundary_eq_signedCountOp]
        exact G.mulVar_comp_signedCountOp S Z 0 j
      · rw [blockedBoundary_eq_signedCountOp, blockedBoundary_eq_signedCountOp]
        exact G.killVar_comp_signedCountOp S Z 0 j
      · obtain ⟨H, hH, hHdeg⟩ := G.exists_nullHomotopy_blockedBoundary (k := k) hS Z j
          (u (G.comp j)) hj (hZ (Finset.mem_image_of_mem u (Finset.mem_univ _))) (hu (G.comp j))
        refine ⟨H, hH, fun g c hc => ?_⟩
        have h1 := hHdeg g c hc
        have h2 : ((-2, -Pi.single (G.comp j) 1) : ℤ × (G.Component → ℚ)) - (-1, 0) =
            (-1, -Pi.single (G.comp j) 1) := by
          refine Prod.ext ?_ ?_
          · simp
          · simp
        rwa [h2])
    (Finset.univ.image u)ᶜ disjoint_compl_right (d, s)
  rw [Finset.union_compl] at key
  obtain ⟨e⟩ := key
  obtain ⟨e₀⟩ := G.nonempty_gridHomology_equiv_pieceHomology k S Finset.univ hS d s
  have hfib : ∀ T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u)ᶜ},
      Nonempty (pieceHomology (G.blockedBoundary k S (Finset.univ.image u))
          G.generatorDegree (-1, 0) (Finset.univ.image u)
          ((d, s) -
            ∑ j ∈ T.1,
              (((-2, -Pi.single (G.comp j) 1) : ℤ × (G.Component → ℚ)) - (-1, 0)))
        ≃ₗ[k]
        G.gridHomology k S (Finset.univ.image u) (d + T.1.card)
          (s + ∑ i ∈ T.1, Pi.single (G.comp i) 1)) := by
    intro T
    have h : ((d, s) : ℤ × (G.Component → ℚ)) -
          ∑ j ∈ T.1,
            (((-2, -Pi.single (G.comp j) 1) : ℤ × (G.Component → ℚ)) - (-1, 0)) =
        (d + T.1.card, s + ∑ i ∈ T.1, Pi.single (G.comp i) 1) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    obtain ⟨e₁⟩ := nonempty_pieceHomology_congr (deg := G.generatorDegree)
      (G.blockedBoundary k S (Finset.univ.image u)) (-1, 0) (Finset.univ.image u) h
    obtain ⟨e₂⟩ := G.nonempty_gridHomology_equiv_pieceHomology k S (Finset.univ.image u) hS
      (d + T.1.card) (s + ∑ i ∈ T.1, Pi.single (G.comp i) 1)
    exact ⟨e₁.trans e₂.symm⟩
  exact ⟨e₀.trans (e.trans (LinearEquiv.piCongrRight fun T => (hfib T).some))⟩

/-- **The tilde version is determined by the hat version** (Proposition 2.15 of Manolescu,
Ozsváth, Szabó and Thurston), for signs that can serve over `k`.  If `u` chooses one column on
every component, the homology with all variables set to zero is, in every bidegree, the summand
of that bidegree of the tensor product of the homology with the chosen variables set to zero
with `n_c - 1` copies of the module `V_c` for every component `c`, where `n_c` is the number of
`O`s on `c`. -/
theorem nonempty_gridHomology_univ_equiv_tensorV_of_isSignFunction (hS : IsSignFunction k S)
    (u : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology k S Finset.univ d s ≃ₗ[k]
      G.tensorV k (G.gridHomology k S (Finset.univ.image u)) (fun c => G.numO c - 1) d s) := by
  obtain ⟨e⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets_of_isSignFunction k hS u hu d s
  obtain ⟨φ, hφ⟩ := G.exists_equiv_sigma_fin_of_comp u hu
  obtain ⟨e₃⟩ := nonempty_pi_subsets_equiv_pi_finset k (Finset.univ.image u)ᶜ φ
    (fun T => G.gridHomology k S (Finset.univ.image u) (d + T.card)
      (s + ∑ i ∈ T, Pi.single (G.comp i) 1))
    (fun T => G.gridHomology k S (Finset.univ.image u) (d + T.card)
      (s + ∑ x ∈ T, Pi.single x.1 1))
    (fun T => by
      have hd : d + ((T.map (Function.Embedding.subtype _)).card : ℤ) =
          d + ((T.map φ.toEmbedding).card : ℤ) := by
        rw [Finset.card_map, Finset.card_map]
      have hs : s + ∑ i ∈ T.map (Function.Embedding.subtype _), Pi.single (G.comp i) (1 : ℚ) =
          s + ∑ x ∈ T.map φ.toEmbedding, Pi.single x.1 1 := by
        rw [Finset.sum_map, Finset.sum_map]
        simp only [Equiv.coe_toEmbedding, hφ, Function.Embedding.coe_subtype]
      rw [hd, hs]
      exact ⟨LinearEquiv.refl _ _⟩)
  exact ⟨e.trans e₃⟩

end Diagram

end Grid
