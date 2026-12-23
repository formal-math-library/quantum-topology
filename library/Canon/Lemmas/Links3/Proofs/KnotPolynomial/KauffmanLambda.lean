import Canon.LinkPoly.Kauffman
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.LinkPoly.KauffmanPlanarForm
import Canon.Lemmas.Links3.Proofs.Diagram.CrossingChange
import Canon.Lemmas.Links3.Proofs.Diagram.Smoothing
import Canon.Lemmas.Links3.Proofs.Diagram.UnorientedMoves
import Canon.Other.Proofs.KnotPolynomial.Kauffman
import Canon.Other.Proofs.Lemmas.Knot.ReidemeisterInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketRecursion

/-!
# Kauffman's invariant of regular isotopy in the two codes of link diagrams

The official condition `LinkPoly.IsKauffmanLambda` is about functions of the codes `Diagram.PD`; a
proof in the library uses `Canon.IsKauffmanLambda`, about functions of `Canon.UnorientedDiagram`. A
function of the first kind is read on the planar codes of the second kind by `toPlanarCodes`.

## Main definition

* `Published3.Links.KauffmanLambda.toPlanarCodes`

## Main result

* `Published3.Links.KauffmanLambda.isKauffmanLambda_toPlanarCodes`
-/

noncomputable section

namespace Published3.Links.KauffmanLambda

open Diagram Diagram.PD

variable {R : Type*} [CommRing R]

open Classical in
/-- A function of official codes, read on the planar codes `Canon.UnorientedDiagram` with a
component; the others get the value zero. -/
def toPlanarCodes (Λ : PD → R) (D : Canon.UnorientedDiagram) : R :=
  if h : D.IsPlanar ∧ D.numComponents ≠ 0 then Λ (ofUnoriented D h.1) else 0

theorem toPlanarCodes_of_isPlanar (Λ : PD → R) {D : Canon.UnorientedDiagram} (h : D.IsPlanar)
    (hD : D.numComponents ≠ 0) : toPlanarCodes Λ D = Λ (ofUnoriented D h) :=
  dif_pos ⟨h, hD⟩

variable {a : Rˣ} {z : R} {Λ : PD → R}

/-- **Kauffman's invariants agree**: a function of official codes with the properties of Kauffman's
`Λ` has them in the sense of the other codes as well. -/
theorem isKauffmanLambda_toPlanarCodes (hΛ : LinkPoly.IsKauffmanLambda a z Λ) :
    Canon.IsKauffmanLambda a z (toPlanarCodes Λ) := by
  obtain ⟨hinv, hcirc, hpos, hneg, hskein⟩ := LinkPoly.isKauffmanLambda_iff.1 hΛ
  have hcongr : ∀ {D D' : Canon.UnorientedDiagram} (h : D.IsPlanar) (h' : D'.IsPlanar),
      D.numComponents = D'.numComponents →
      Λ (ofUnoriented D h) = Λ (ofUnoriented D' h') → toPlanarCodes Λ D = toPlanarCodes Λ D' := by
    intro D D' h h' hn hΛ
    by_cases h0 : D.numComponents = 0
    · rw [toPlanarCodes, toPlanarCodes, dif_neg fun hc => hc.2 h0,
        dif_neg fun hc => hc.2 (hn ▸ h0)]
    · rw [toPlanarCodes_of_isPlanar Λ h h0, toPlanarCodes_of_isPlanar Λ h' (hn ▸ h0), hΛ]
  have hne : ∀ {D : Canon.UnorientedDiagram}, Fin D.numCrossings → D.numComponents ≠ 0 :=
    fun {D} c => (Canon.UnorientedDiagram.numComponents_ne_zero_iff D).2 (.inl (Fin.pos c).ne')
  refine ⟨⟨fun D D' h h' hm => ?_, fun D D' c s e h h' hk he => ?_, fun D hD => ?_⟩, ?_,
    fun D hD => ?_, fun D h c => ?_⟩
  · refine hcongr h h' (Canon.UnorientedDiagram.RegularEquiv.of_move h h' hm).numComponents_eq
      (hinv _ _ ?_)
    rcases hm with hm | hm | hm
    · exact .inl (hm.iso_ofUnoriented h h')
    · exact .inr (.inl ⟨.inr (UnorientedMoves.addsBigon_ofUnoriented h' h hm), sameGenus _ _⟩)
    · exact .inr (.inr (.inl (UnorientedMoves.flipsTriangle_ofUnoriented h h' hm)))
  · rw [toPlanarCodes_of_isPlanar Λ h (hne c),
      toPlanarCodes_of_isPlanar Λ h' (he.numComponents_eq ▸ hne c)]
    have hc := UnorientedMoves.addsCurl_ofUnoriented h' h hk he
    by_cases hs : Even (s : ℕ)
    · rw [if_pos hs]
      exact hpos _ _ (decide_eq_true hs ▸ hc)
    · rw [if_neg hs]
      exact hneg _ _ (decide_eq_false hs ▸ hc)
  · exact dif_neg fun hc => hD hc.1
  · have h : (Canon.UnorientedDiagram.circles 1).IsPlanar := rfl
    have h1 : (Canon.UnorientedDiagram.circles 1).numComponents ≠ 0 :=
      (Canon.UnorientedDiagram.numComponents_ne_zero_iff _).2 (.inr one_ne_zero)
    rw [toPlanarCodes_of_isPlanar Λ h h1]
    exact hcirc _ rfl rfl
  · exact dif_neg fun hc => hc.2 hD
  · have hs : (D.switchCrossing c).IsPlanar := h.rotate _
    have hb := fun b => (Canon.UnorientedDiagram.numComponents_ne_zero_iff _).2
      (D.smooth_numCrossings_ne_zero_or c b)
    rw [toPlanarCodes_of_isPlanar Λ h (hne c), toPlanarCodes_of_isPlanar Λ hs (hne c),
      toPlanarCodes_of_isPlanar Λ (CodeSmoothing.isPlanar_smooth D h c false) (hb false),
      toPlanarCodes_of_isPlanar Λ (CodeSmoothing.isPlanar_smooth D h c true) (hb true),
      CodeSmoothing.ofUnoriented_smooth D h, CodeSmoothing.ofUnoriented_smooth D h,
      hinv _ _ (.inl (CrossingChange.iso_ofUnoriented_switchCrossing h c))]
    exact hskein _ _ _ _ ⟨c, rfl, rfl, rfl⟩

end Published3.Links.KauffmanLambda
