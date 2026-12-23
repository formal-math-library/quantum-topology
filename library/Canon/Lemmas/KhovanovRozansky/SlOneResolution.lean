import Canon.Lemmas.KhovanovRozansky.SlOneVertex
import Canon.Lemmas.KhovanovRozansky.ClosedGraphCohomology

/-!
# The cohomology of a closed graph without wide edges for `n = 1`

A closed graph whose pieces are arcs alone is a disjoint union of marked circles.  For `n = 1`
each circle contributes `ℚ` in degree `0` and shifts the parity by one, so the cohomology of the
factorization is `ℚ` in the parity `p(Γ)` and the degree `0`, and zero otherwise
(`KhovanovRozansky.ClosedGraph.finrank_cohomology_factorization_one`).
-/

open MatrixFactorization RingTheory.Sequence

namespace KhovanovRozansky

namespace ClosedGraph

variable {M : Type} (Γ : ClosedGraph M)

/-- Without wide edges the circles of the two modifications of a closed graph are the same: those
of the graph itself. -/
theorem follows_eq_joined_of_wide_eq_nil (hw : Γ.wide = []) : Γ.Follows = Γ.Joined := by
  funext m m'
  simp [Follows, Joined, hw]

/-- For `n = 1` the factorization of a closed graph without wide edges and without unmarked
loops has cohomology of dimension one in the parity `p(Γ)` and the degree `0`, and no other. -/
theorem finrank_cohomology_factorization_one (hl : Γ.loops = 0) (hw : Γ.wide = [])
    (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((Γ.factorization 1).cohomology ε j)
      = if ε = (Γ.parity : ZMod 2) ∧ j = 0 then 1 else 0 := by
  have hpar : Γ.parity = Nat.card (Quot Γ.Joined) := by
    rw [parity, hl, add_zero, Γ.follows_eq_joined_of_wide_eq_nil hw]
  obtain ⟨hreg, hXmem, hfin, hrank⟩ :=
    Γ.isWeaklyRegular_koszulPairs_one hw (fun _ => false) (fun _ => true)
  have key : ∀ (l : List (Σ w : MvPolynomial M ℚ, GradedFactorization M 1 w))
      (h0 : (l.map Sigma.fst).sum = MvPolynomial.rename Empty.elim 0),
      l = graphPieces 1 Γ.wide Γ.arcs →
      Module.finrank ℚ ((((tensorList 1 l).ofEq h0).restrict Empty.elim
        (Function.injective_of_subsingleton _)).cohomology ε j)
        = if ε = (Γ.parity : ZMod 2) ∧ j = 0 then 1 else 0 := by
    rintro l h0 rfl
    obtain ⟨emb, hK, hp, hd⟩ := exists_isKoszulOver_tensorList 1 Γ.wide Γ.arcs
      (fun _ => false) (fun _ => true) fun a => Γ.isClosing (Sum.inr a)
    have hC := GradedFactorization.IsKoszulOver.isCyclicCohomology
      (F := (tensorList 1 (graphPieces 1 Γ.wide Γ.arcs)).ofEq h0) hK (map_zero _) ()
      (fun _ => rfl) ⟨_, List.Perm.refl _, hreg⟩
    have hd0 : ((tensorList 1 (graphPieces 1 Γ.wide Γ.arcs)).ofEq h0).deg (emb ()) = 0 := by
      refine hd.trans ?_
      simp [flagDegree, hw]
    have hp0 : ((tensorList 1 (graphPieces 1 Γ.wide Γ.arcs)).ofEq h0).parity (emb ())
        = (Γ.parity : ZMod 2) := by
      refine hp.trans ?_
      have hfp : flagParity Γ.wide Γ.arcs (fun _ => false) (fun _ => true)
          (fun a => Γ.isClosing (Sum.inr a))
          = flagParity Γ.wide Γ.arcs (fun t => Γ.isClosing (Sum.inl t)) (fun _ => true)
              (fun a => Γ.isClosing (Sum.inr a)) := by
        simp [flagParity, hw]
      rw [hfp, Γ.flagParity_closingPairs, hw, List.length_nil, zero_add, hpar]
    by_cases hε : ε = (Γ.parity : ZMod 2)
    · subst hε
      rw [← hp0]
      have hinj := hC.cyclicCoefficient_injective (f := Empty.elim)
        (hf := Function.injective_of_subsingleton _) j
      by_cases hj : j = 0
      · subst hj
        rw [if_pos ⟨rfl, rfl⟩]
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        rw [hrank] at hle
        have hfin' := Module.Finite.of_injective _ hinj
        obtain ⟨c, hc⟩ := hC.exists_cyclicCoefficient_eq (f := Empty.elim)
          (hf := Function.injective_of_subsingleton _)
          (T := {r | r ∈ (koszulPairs 1 Γ.wide Γ.arcs (fun _ => false) (fun _ => true)
            fun a => Γ.isClosing (Sum.inr a)).map Kos.chosen})
          (fun r hr => by
            obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hr
            exact exists_hasDegree_chosen_of_mem_koszulPairs 1 _ _ _ _ _ hp') rfl 0
          (p := 1) (HasDegree.one.congr (by rw [hd0, sub_zero]))
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [map_zero] at hc
          have h1 := Ideal.Quotient.eq_zero_iff_mem.1 hc.symm
          have := Ideal.Quotient.subsingleton_iff.2 ((Ideal.eq_top_iff_one _).2 h1)
          rw [Module.finrank_zero_of_subsingleton] at hrank
          exact zero_ne_one hrank
        exact le_antisymm hle
          (Nat.succ_le_of_lt ((Module.finrank_pos_iff_exists_ne_zero (R := ℚ)).2 ⟨c, hc0⟩))
      · rw [if_neg fun h => hj h.2]
        have hz : ∀ c, hC.cyclicCoefficient (f := Empty.elim)
            (hf := Function.injective_of_subsingleton _) j c = 0 := by
          intro c
          obtain ⟨p, hp', hpc⟩ := hC.exists_hasDegree_cyclicCoefficient j c
          rw [hpc, Ideal.Quotient.eq_zero_iff_mem]
          refine HasDegree.mem_of_forall_X_mem hXmem hp' ?_
          rw [hd0, sub_zero]
          exact hj
        have := (⟨fun x y => hinj ((hz x).trans (hz y).symm)⟩ : Subsingleton _)
        exact Module.finrank_zero_of_subsingleton
    · rw [if_neg fun h => hε h.1]
      have := hC.subsingleton_cohomology (f := Empty.elim)
        (hf := Function.injective_of_subsingleton _) (ε := ε) (by rw [hp0]; exact Ne.symm hε) j
      exact Module.finrank_zero_of_subsingleton
  exact key _ _ (Γ.pieces_eq_graphPieces 1 hl)

end ClosedGraph

end KhovanovRozansky
