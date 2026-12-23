/-
The modified framed Kontsevich integral, read on a Morse link.
-/
import Canon.LMO.Invariant
import Canon.Lemmas.Kontsevich.FramedLinkInvariant

/-!
# The modified Kontsevich integral on a Morse link

The modified integral `Ž(L)` of a framed link is formed from its integral `Ẑ(L)`, which is read on
a Morse link isotopic to `L`. Every such Morse link gives the same series, and on a framed Morse
link the formula may be applied to the link itself.

## Main results

* `FurtherNotions.ModifiedIntegral.eq_foldr`: the formula on any Morse link isotopic to `L`.
* `FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse`: the formula on a framed Morse link.
* `FurtherNotions.ModifiedIntegral.eq_of_isotopicB`: isotopic links with the same framing numbers have
  the same modified integral.
-/

open scoped Manifold

noncomputable section

namespace FurtherNotions.ModifiedIntegral

open ChordDiagram Kontsevich

variable {k : ℕ} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}

/-- The modified integral of a framed link `L` is read on any Morse link `D` isotopic to the link
underlying `L`: it is the final framed integral of `D` with the framing numbers of `L`, with `ν`
joined to every component. -/
theorem eq_foldr {D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (h : L.toLink.IsotopicB D)
    (hD : D.IsMorse) :
    LMO.modifiedIntegral L = (List.finRange k).foldr
      (fun i x => Space.Completed.connectedSum i LMO.modifiedIntegral.nu x)
      (finalFramedIntegral D L.framing) := by
  rw [LMO.modifiedIntegral, framedLinkIntegral,
    finalFramedIntegral_eq_of_isotopic_of_isMorse (framedLinkIntegral.morsePosition L).2.2 hD
      ((framedLinkIntegral.morsePosition L).2.1.symm.trans h)]

/-- The modified integral of a framed Morse link is the final framed integral of the link itself,
with `ν` joined to every component. -/
theorem eq_foldr_of_isMorse (hL : L.toLink.IsMorse) :
    LMO.modifiedIntegral L = (List.finRange k).foldr
      (fun i x => Space.Completed.connectedSum i LMO.modifiedIntegral.nu x)
      (finalFramedIntegral L.toLink L.framing) :=
  eq_foldr (Knot.Link.IsotopicB.refl _) hL

/-- Framed links whose underlying links are isotopic and whose framing numbers agree have the same
modified integral, in whatever position they are. -/
theorem eq_of_isotopicB {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (h : L.toLink.IsotopicB L'.toLink) (hw : L.framing = L'.framing) :
    LMO.modifiedIntegral L = LMO.modifiedIntegral L' := by
  obtain ⟨D, hD, hm⟩ := L'.toLink.exists_isotopic_isMorse
  rw [eq_foldr (h.trans hD) hm, eq_foldr hD hm, hw]

end FurtherNotions.ModifiedIntegral

end
