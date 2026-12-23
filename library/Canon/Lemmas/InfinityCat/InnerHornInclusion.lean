import Canon.InfinityCat.CoCartesian

/-!
# The inclusion of the inner horn `Λ[2, 1]` into `Δ[2]`

This inclusion is not an inner fibration, although the degenerate edge of the horn at the
vertex `2` has the horn-filling property of coCartesian edges for it.  It separates the
horn-filling condition from the requirement that the map be an inner fibration.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The inclusion of the inner horn `Λ[2, 1]` into `Δ[2]` is not an inner fibration: the horn
itself, lying over the identity of `Δ[2]`, has no filler. -/
theorem not_innerFibration_horn_two_one_ι :
    ¬ InnerFibration (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι := by
  intro h
  have hl : HasLiftingProperty (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι Λ[2, 1].ι :=
    h.mem _ (innerHornInclusions.intro (n := 0) 1 (by decide) (by decide))
  have sq : CommSq (𝟙 (Λ[2, 1] : SSet.{u})) Λ[2, 1].ι Λ[2, 1].ι (𝟙 Δ[2]) := ⟨by simp⟩
  have hmem : yonedaEquiv (𝟙 (Δ[2] : SSet.{u})) ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj _ := by
    rw [← sq.fac_right, yonedaEquiv_comp]
    exact (sq.lift.app _ _).2
  exact objEquiv_symm_notMem_horn_of_isIso (1 : Fin 3) (𝟙 ⦋2⦌) hmem

/-- The degenerate edge at the vertex `2` of the horn `Λ[2, 1]` has the horn-filling property
of coCartesian edges for the inclusion into `Δ[2]`: a simplex of `Δ[2]` whose first vertex is
`2` is constant, hence lies in the horn. -/
theorem isCoCartesianEdge_horn_two_one_ι_const :
    IsCoCartesianEdge (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι
      (horn.const 0 1 2 (op ⦋1⦌)) := by
  intro n σ₀ τ h he
  have h0 : (yonedaEquiv τ) 0 = 2 := by
    have h1 : τ.app _ (hornInitialEdge n).1 = (horn.const.{u} 0 1 2 (op ⦋1⦌)).1 := by
      rw [← he]
      exact (congr_arg (fun φ => φ.app (op ⦋1⦌) (hornInitialEdge n)) h).symm
    have h2 : τ.app _ (hornInitialEdge n).1 =
        (Δ[2] : SSet.{u}).map (stdSimplex.objEquiv (hornInitialEdge.{u} n).1).op (yonedaEquiv τ) := by
      conv_lhs => rw [← yonedaEquiv.symm_apply_apply τ]
      rfl
    have h3 := congr_arg (fun x : (Δ[2] : SSet.{u}) _⦋1⦌ => x 0) (h2.symm.trans h1)
    exact h3
  have hmem : yonedaEquiv τ ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj _ := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨0, by decide, ?_⟩
    rintro ⟨i, hi⟩
    have hle := stdSimplex.monotone_apply (yonedaEquiv τ) (Fin.zero_le i)
    simp only [h0, hi] at hle
    exact absurd hle (by decide)
  have hrange : Subcomplex.range τ ≤ Λ[2, 1] := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact hmem
  refine ⟨Subcomplex.lift τ hrange, ?_, Subcomplex.lift_ι _ _⟩
  rw [← cancel_mono (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι, Category.assoc,
    Subcomplex.lift_ι, h]

end InfinityCat
