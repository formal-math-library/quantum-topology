import Canon.Lemmas.Links.SimplicialComplex.OrientedFlip
import Canon.Lemmas.SimplicialComplex.StellarMove
import Canon.Published.SimplicialComplex.OrientedBistellarMove

/-!
# Oriented bistellar moves of singular 3-manifolds

The moves `PreAbstractSimplicialComplex.IsOrientedFlip` replace an oriented singular 3-manifold by
a flip on five vertices, with an orientation that is constructed from the given one.  They are the
moves `Published.SimplicialComplex.IsOrientedBistellarMove` of oriented complexes, restricted to
singular 3-manifolds.

## Main results

* `Published.Links.OrientedFlip.eq_flipOrientation`: an oriented bistellar move determines the new
  orientation.
* `Published.Links.OrientedFlip.isOrientedFlip_iff`: the two kinds of moves agree.
-/

namespace Published.Links.OrientedFlip

open PreAbstractSimplicialComplex Published.SimplicialComplex

variable {V : Type*} [DecidableEq V] {K L : PreAbstractSimplicialComplex V}
  {P Q : Set (Fin 4 → V)}

/-- The orientation that an oriented bistellar move carries over to the flip along `s` and `t` is
the orientation induced on the flip. -/
theorem eq_flipOrientation {s t : Finset V} (hf : K.Flippable s t) (hc : s.card + t.card = 5)
    (h : IsOrientedBistellarMove K P (K.flip s t) Q) : Q = flipOrientation P s t := by
  have hP := h.isOrientation_left
  refine h.isOrientation_right.eq_of_subset (hP.flip hf hc) fun w hw => ?_
  obtain ⟨hinj, hL⟩ := h.isOrientation_right.1 w hw
  by_cases hK : Finset.univ.image w ∈ K.faces
  · exact (mem_flipOrientation_iff_of_common hP hf hc w hK hL).1
      ((h.mem_iff_of_common w hK hL).2 hw)
  · obtain ⟨v, i, hv, hi⟩ := exists_exchange hf hc hinj hL hK
    exact (mem_flipOrientation_iff_of_exchange hP hf hc v w i hv ⟨hL, hK⟩ hi).1
      ((h.mem_iff_of_exchange v w i hv ⟨hL, hK⟩ hi).2 hw)

/-- **`PreAbstractSimplicialComplex.IsOrientedFlip` agrees with
`Published.SimplicialComplex.IsOrientedBistellarMove` on singular 3-manifolds.** The move from the
complex `K` with the orientation `P` to the complex `L` with the orientation `Q` is of the first
kind exactly when `K` is a singular 3-manifold and the move is of the second kind. -/
theorem isOrientedFlip_iff :
    IsOrientedFlip (K, P) (L, Q) ↔ K.IsSingularManifold ∧ IsOrientedBistellarMove K P L Q := by
  constructor
  · rintro ⟨hK, hP, s, t, hf, hc, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨hK, isBistellarMoveOfDim_flip hf hc, hP, hP.flip hf hc,
      mem_flipOrientation_iff_of_common hP hf hc, mem_flipOrientation_iff_of_exchange hP hf hc⟩
  · rintro ⟨hK, h⟩
    obtain ⟨s, t, hf, hc, rfl⟩ := exists_flippable h.isBistellarMove
    exact ⟨hK, h.isOrientation_left, s, t, hf, hc, Prod.ext rfl (eq_flipOrientation hf hc h)⟩

end Published.Links.OrientedFlip
