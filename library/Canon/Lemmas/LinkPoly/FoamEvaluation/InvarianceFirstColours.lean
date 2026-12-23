/-
The colour matrices at a curl.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution

/-!
# The colour matrices at a curl

Over one choice at the other crossings putting in a circle with dots, taking it out and the
membranes at the curl are monomial in a colouring of the diagram pulled straight and a pigment for
the circle: these are the entries of a circle next to a crossing.

* `GlFoam.DrawnDiagram.CurlStraightening.hasWeightDegree_loop`: the degrees.
* `GlFoam.DrawnDiagram.CurlStraightening.exists_curlEntries`: the entries.
-/

namespace GlFoam

open LinkPoly.FoamEvaluation MvPolynomial Triangulation

namespace DrawnDiagram

namespace CurlStraightening

variable {N : ℕ} {E D' : DrawnDiagram} {c : Fin D'.numCrossings} {l left : Bool}
  (S : CurlStraightening E D' c l) {r : E.State} {R₀ R₁ : D'.State}

/-- The circle of a smoothed curl has the flow one. -/
theorem netFlow_loop_top (hR : S.Agrees r R₀ 0) (hD : ∀ e, D'.colour e = 1)
    (hc : D'.arcEnd (c, !l) = (c, l))
    (h0 : IsCycleStep (E.resolution r) (D'.resolution R₀) 1 (D'.loopCycle c l) left)
    (k : Fin (D'.bigonSide l false c c).length) :
    (D'.resolution R₀).netFlow (D'.loopCycle c l k) (D'.loopCycle c l (k + 1)) = 1 := by
  rw [h0.netFlow_side k, S.netFlow_loopCycle hD hR hc, Nat.cast_one, zero_add]

/-- **Putting in a circle with `j` dots and taking it out have degree `2 j - (N - 1)`.** -/
theorem hasWeightDegree_loop (hR : S.Agrees r R₀ 0) (hD : ∀ e, D'.colour e = 1)
    (hc : D'.arcEnd (c, !l) = (c, l))
    (h0 : IsCycleStep (E.resolution r) (D'.resolution R₀) 1 (D'.loopCycle c l) left) (j : ℕ) :
    SlabFoam.HasWeightDegree N (h0.slab (dotPower j)) (2 * (j : ℤ) - ((N : ℤ) - 1)) ∧
      SlabFoam.HasWeightDegree N (h0.symm.slab (dotPower j)) (2 * (j : ℤ) - ((N : ℤ) - 1)) :=
  h0.hasWeightDegree_plain (S.netFlow_loop_top hR hD hc h0)
    (by simpa [dotPower] using (isHomogeneous_X ℤ (0 : Fin 1)).pow j)

open Classical in
/-- **The entries of the maps at a curl.** -/
theorem exists_curlEntries (hc : D'.arcEnd (c, !l) = (c, l)) (hD : ∀ e, D'.colour e = 1)
    (hR₀ : S.Agrees r R₀ 0) (hne : ∀ d, d ≠ c → R₁ d = R₀ d) (h01 : (R₁ c : ℕ) = R₀ c + 1)
    (h0 : IsCycleStep (E.resolution r) (D'.resolution R₀) 1 (D'.loopCycle c l) left) :
    ∃ T : CurlEntries N {γ // γ ∈ (E.resolution r).colourings N}
        {γ // γ ∈ (D'.resolution R₀).colourings N} {γ // γ ∈ (D'.resolution R₁).colourings N},
      (∀ j, T.cup j = colourBlock (SlabFoam.colourMatrix N (h0.slab (dotPower j)))) ∧
      (∀ j, T.cap j = colourBlock (SlabFoam.colourMatrix N (h0.symm.slab (dotPower j)))) ∧
      T.up = colourBlock (SlabFoam.colourMatrix N
        (FoamBetween.membrane (D'.isSquareStep_resolution hne h01)).toSlab) ∧
      T.down = colourBlock (SlabFoam.colourMatrix N
        (FoamBetween.membrane (D'.isSquareStep_resolution_symm hne h01)).toSlab) := by
  have hc₁ : (R₁ c : ℕ) = 1 := by rw [h01, hR₀.2]
  obtain ⟨ej, hej⟩ := S.exists_join (N := N) hR₀ hD hc
  set join := (((colouringsEquiv E N r).prodCongr (Equiv.refl (Fin N))).trans ej).trans
    (colouringsEquiv D' N R₀).symm with hjoin
  have join_eq : ∀ p, D'.pieceColour R₀ (join p).1 =
      S.curlColour (E.pieceColour r p.1.1) p.2 := fun p => by
    have e := congrArg Subtype.val ((colouringsEquiv D' N R₀).apply_symm_apply
      (ej ((colouringsEquiv E N r p.1), p.2)))
    exact e.trans (hej _)
  obtain ⟨x₀, hx₀⟩ := S.exists_piece R₀ hR₀.2 (.inr (c, bigonEntry !l))
    (by rw [(pieceThickness_exit_entry hD R₀ c !l).2]; exact one_ne_zero) (through_notMem c l)
  have hstr : ∀ γ : {γ // γ ∈ (E.resolution r).colourings N},
      ∃ s, E.pieceColour r γ.1 x₀ = {s} := fun γ => Finset.card_eq_one.1 (by
    have h := (colouringsEquiv E N r γ).2.card x₀
    change (E.pieceColour r γ.1 x₀).card = _ at h
    rw [h, ← S.thickness_piece hD r R₀ hR₀.1 hR₀.2 x₀, hx₀,
      (pieceThickness_exit_entry hD R₀ c !l).2])
  choose strand hstrand using hstr
  obtain ⟨T, -, -, hT⟩ := exists_curlEntries_of_circle hD hne hR₀.2 h01
    (E.hasIntegralSplitting_resolution N r) h0 (S.netFlow_loop_top hR₀ hD hc h0) join
    (fun g p b => by
      rw [S.isPigmentStep_loop_iff hR₀ hD hc, ← join_eq (g, b)]
      exact ⟨fun e => join.injective (Subtype.ext (D'.pieceColour_injective e)),
        fun e => e ▸ rfl⟩)
    strand (l := l) (fun p => by
      rw [join_eq]
      refine ⟨S.curlColour_mem _ _ (by simp [bigonSide]), ?_⟩
      rw [← hx₀, S.curlColour_piece, hstrand])
    fun _ h => h.isStraightAt_curl hD hc hc₁
  exact ⟨T, hT⟩

end CurlStraightening

end DrawnDiagram

end GlFoam
