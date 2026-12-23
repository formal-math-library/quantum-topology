import Canon.Lemmas.KhovanovRozansky.SlTwoComparison
import Canon.Khovanov.Homology

/-!
# The link homology for `n = 2` of a planar diagram and the Khovanov homology of its mirror image

The link homology of Khovanov and Rozansky for `n = 2` of a planar oriented diagram, in the
bidegree `(i, j)`, is the rational Khovanov homology of the mirror image, with the same
directions of the strands, in the bidegree `(i, -j)`
(`KhovanovRozansky.nonempty_linkHomology_linearEquiv_homology_mirror`).
-/

namespace KhovanovRozansky

open complex

variable (D : Diagram.PD) (o : D.Orientation)

/-- The crossings that are negative in the convention of Khovanov and Rozansky are the negative
crossings of the mirror image, with the same directions of the strands. -/
theorem isPositive_eq_false_iff_sign_mirror (c : D.Crossing) :
    isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false ↔
      D.mirror.sign ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ c = -1 := by
  rw [← Bool.not_eq_true, isPositive_iff_sign_mirror]
  unfold Diagram.PD.sign
  split_ifs <;> simp

/-- For a planar oriented link diagram `D`, the link homology `H₂^{i,j}(D)` is isomorphic to the
rational Khovanov homology `H^{i,-j}` of the mirror image of `D`, with the same directions of
the strands. -/
theorem nonempty_linkHomology_linearEquiv_homology_mirror (hD : D.IsPlanar) (i j : ℤ) :
    Nonempty (linkHomology 2 D o i j ≃ₗ[ℚ]
      KhovanovB.homology ℚ D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ i (-j)) := by
  obtain ⟨ε₀, hiso, hsub⟩ := exists_parity_homology_linkComplex D o hD
  have hP : (Finset.univ.filter fun c : Fin D.numCrossings =>
        isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true).card
      = (Finset.univ.filter fun c : Fin D.mirror.numCrossings =>
        D.mirror.sign ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ c = 1).card := by
    refine Finset.card_bij (fun c _ => c) (fun c hc => ?_) (fun _ _ _ _ h => h)
      fun c hc => ⟨c, ?_, rfl⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (isPositive_iff_sign_mirror D o c).1 (Finset.mem_filter.1 hc).2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (isPositive_iff_sign_mirror D o c).2 (Finset.mem_filter.1 hc).2⟩
  have hN : (Finset.univ.filter fun c : Fin D.numCrossings =>
        isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card
      = (Finset.univ.filter fun c : Fin D.mirror.numCrossings =>
        D.mirror.sign ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ c = -1).card := by
    refine Finset.card_bij (fun c _ => c) (fun c hc => ?_) (fun _ _ _ _ h => h)
      fun c hc => ⟨c, ?_, rfl⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (isPositive_eq_false_iff_sign_mirror D o c).1 (Finset.mem_filter.1 hc).2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (isPositive_eq_false_iff_sign_mirror D o c).2 (Finset.mem_filter.1 hc).2⟩
  obtain ⟨φ⟩ := hiso i (-j
    - ((Finset.univ.filter fun c : Fin D.numCrossings =>
        isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true).card : ℤ)
    + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings =>
        isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ))
  have hj : -(-j
      - ((Finset.univ.filter fun c : Fin D.numCrossings =>
          isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true).card : ℤ)
      + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings =>
          isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ))
      - ((Finset.univ.filter fun c : Fin D.numCrossings =>
          isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true).card : ℤ)
      + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings =>
          isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ) = j := by
    ring
  rw [hj, hP, hN] at φ
  have hε : ε₀ = 0 ∨ ε₀ = 1 := by
    fin_cases ε₀
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hε with rfl | rfl
  · have h1 : Subsingleton ((linkComplex 2 D o 1 j).homology i) := by
      have := hsub i j
      rwa [zero_add] at this
    have : Unique ((linkComplex 2 D o 1 j).homology i) := uniqueOfSubsingleton 0
    exact ⟨(LinearEquiv.prodUnique :
      ((linkComplex 2 D o 0 j).homology i × (linkComplex 2 D o 1 j).homology i) ≃ₗ[ℚ] _).trans φ⟩
  · have h0 : Subsingleton ((linkComplex 2 D o 0 j).homology i) := by
      have := hsub i j
      rwa [show (1 : ZMod 2) + 1 = 0 from by decide] at this
    have : Unique ((linkComplex 2 D o 0 j).homology i) := uniqueOfSubsingleton 0
    exact ⟨(LinearEquiv.uniqueProd :
      ((linkComplex 2 D o 0 j).homology i × (linkComplex 2 D o 1 j).homology i) ≃ₗ[ℚ] _).trans φ⟩

end KhovanovRozansky
