/-
Triples of a turned two-handle from triples placed at a side.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PlacedTriple

/-!
# Placed triples are triples of the turned two-handle

A triple of families of circles that is placed at a side of a surgered manifold holds diagrams of
both manifolds on one surface.  When the second and the third family are in subordinate position and
the knot is a core dual to a circle of the third one, the triple is one of the two-handle turned
around, for all paths of structures.

## Main result

* `FurtherProofs.ContactClass.IsTurnedTriple.exists_turnedTwoHandleTriple`
-/

open Set HeegaardFloer FloerAnalysis RefinedNotions.OpenBookClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D : MultiDiagram 3} {U : Set X₀.carrier} {e : D.Surface → X₀.carrier}
  {W : BasedCobordism X X₀} {c : X.carrier × unitInterval → W.bordism.carrier}

/-- **Placed triples are triples of the turned two-handle**, when the third family is in subordinate
position to the second one and the knot is a core dual to one of its circles.  The side and the
basepoint are the same. -/
theorem IsTurnedTriple.exists_turnedTwoHandleTriple (h : W.IsTwoHandle T c)
    (hE : ∀ y, E.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (E.toBase y, 1))
    (hD : IsTurnedTriple E D U e) (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
    (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U))
    (hs : ∀ m, HasSubordinatePosition (D.curve 2) (D.curve 1) (D.w m) 1)
    (hK : TurnedTwoHandleTriple.IsDualCore (E.toBase '' U)ᶜ
      (fun i => E.toBase ∘ e ∘ D.curve 2 i) (range (K 0))) :
    ∃ (D₀ : AnalyticDiagram (-X₀.orientation)) (D₁ : AnalyticDiagram (-X.orientation)),
      interior D₀.lowerBody = U ∧ (∀ m, D₀.inclusion D₀.basepoint = e (D.w m)) ∧
        D₀.HoldsForGenericPath fun J₀ => D₁.HoldsForGenericPath fun J =>
          Nonempty (TurnedTwoHandleTriple h D₀ J₀ D₁ J) := by
  obtain ⟨Y, hY⟩ := exists_isGeneric hD.one
  obtain ⟨Δ⟩ := (FurtherProofs.FloerNaturality.markedMulti D Y).nonempty_multiAnalyticData
  refine ⟨surgeredDiagram hD hU hY Δ, baseDiagram hD hX hY Δ, ?_, fun k => ?_, univ, isOpen_univ,
    trivial, univ, IsGδ.univ, dense_univ, fun J₀ _ => ⟨univ, isOpen_univ, trivial, univ, IsGδ.univ,
      dense_univ, fun J _ => ⟨turnedTwoHandleTriple hD hU hX hY Δ h hE hs hK J₀.2.1 J.2.1⟩⟩⟩
  · have h := (surgeredDiagram hD hU hY Δ).isDiagram.complexStructure.isHeegaardSplitting
    exact (MOV.interior_fst_eq h).trans (compl_compl U)
  · have : Subsingleton (Fin D.k) := by rw [hD.one]; infer_instance
    obtain rfl : k = Fin.cast hD.one.symm 0 := Subsingleton.elim k _
    exact congrArg e (Y.map.symm_apply_apply _)

end FurtherProofs.ContactClass
