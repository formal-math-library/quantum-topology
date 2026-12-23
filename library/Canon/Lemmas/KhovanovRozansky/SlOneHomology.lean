import Canon.Lemmas.KhovanovRozansky.SlOneVertex
import Canon.Lemmas.MatrixFactorization.SplittingSingle

/-!
# The complex of a link diagram for `n = 1`

For `n = 1` the complex of graded rational vector spaces of an oriented link diagram is split
over the cube of its resolutions.  The summand at every vertex with a wide edge vanishes, and
the summand at the vertex of the oriented resolutions sits in cohomological degree `0` and is
the field `ℚ`, in degree `0` and in one parity.  Hence the homology of the complex is `ℚ` in
that parity, in cohomological degree `0` and in degree `0`, and zero otherwise
(`KhovanovRozansky.exists_finrank_homology_linkComplex_one`).
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

open complex

variable (D : Diagram.PD) (o : D.Orientation)

/-- For `n = 1` the complex of graded rational vector spaces of an oriented link diagram has
homology of dimension `1` in one parity, in cohomological degree `0` and in degree `0`, and no
homology otherwise. -/
theorem exists_finrank_homology_linkComplex_one :
    ∃ ε₀ : ZMod 2, ∀ (ε : ZMod 2) (i j : ℤ),
      Module.finrank ℚ ((linkComplex 1 D o ε j).homology i)
        = if ε = ε₀ ∧ i = 0 ∧ j = 0 then 1 else 0 := by
  obtain ⟨S, hdeg, hobj, -, -⟩ := complex.exists_splitting_pieces 1 (TangleB.PD.ofLinkCode D)
    (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D))
  set t₀ : Fin (TangleB.PD.ofLinkCode D).numCrossings → Bool := fun c =>
    !isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c with ht₀
  have hne : ∀ c, (isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == t₀ c)
      = false := by
    intro c
    show (isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c
      == !isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c) = false
    generalize isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = p
    cases p <;> rfl
  obtain ⟨ε₀, hε₀⟩ := exists_finrank_cohomology_vertex_one D o S hobj t₀ hne
  refine ⟨ε₀, fun ε i j => ?_⟩
  obtain ⟨e, -⟩ := exists_linkSplitting_linearEquiv 1 D o ε j S
  have hsub : ∀ t, t ≠ t₀ → Subsingleton ((linkSplitting 1 D o ε j S).obj t) := by
    intro t ht
    obtain ⟨c₀, hc₀⟩ : ∃ c,
        (isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == t c) = true := by
      by_contra h
      refine ht (funext fun c => ?_)
      have hc : ¬(isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == t c) = true :=
        fun hc => h ⟨c, hc⟩
      show t c = !isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c
      generalize isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = p at hc ⊢
      generalize t c = q at hc ⊢
      cases p <;> cases q <;> simp at hc ⊢
    have := subsingleton_cohomology_vertex_one D o S hobj t c₀ hc₀ ε j
    exact (e t).toEquiv.subsingleton
  have hdeg₀ : (linkSplitting 1 D o ε j S).deg t₀ = 0 := by
    show S.deg t₀ = 0
    rw [hdeg]
    refine Finset.sum_eq_zero fun c _ => ?_
    show (crossingSplitting 1 _ _ _ _ (isPositive (TangleB.PD.ofLinkCode D)
      (linkOrientation D o) c)).deg (t₀ c) = 0
    rw [crossingSplitting_deg]
    have hc : t₀ c = !isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c := rfl
    rw [hc]
    generalize isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = p
    cases p <;> simp
  by_cases hi : i = 0
  · subst hi
    have key : ∀ k, k = (linkSplitting 1 D o ε j S).deg t₀ →
        Nonempty ((linkComplex 1 D o ε j).homology k ≃ₗ[ℚ]
          (linkSplitting 1 D o ε j S).obj t₀) := by
      rintro k rfl
      exact (linkSplitting 1 D o ε j S).nonempty_homology_linearEquiv_of_subsingleton t₀ hsub
    obtain ⟨e'⟩ := key 0 hdeg₀.symm
    rw [(e'.trans (e t₀)).finrank_eq, hε₀ ε j]
    simp
  · have := (linkSplitting 1 D o ε j S).subsingleton_homology_of_subsingleton t₀ hsub
      (i := i) (by rw [hdeg₀]; exact hi)
    rw [Module.finrank_zero_of_subsingleton, if_neg fun h => hi h.2.1]

end KhovanovRozansky
