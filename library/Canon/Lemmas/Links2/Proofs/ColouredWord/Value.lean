/-
The values of a coloured braid word are the coloured HOMFLY-PT invariants of its closure.
-/
import Canon.Lemmas.LMOV.Assembly.ColouredUnique

/-!
# Values of coloured braid words

`LMOV.Cable.colouredValue` computes in a Hecke algebra: every strand of a labelled braid word is
replaced by as many strands as the colour of its label has cells, an idempotent of the colour is
put on one bundle of each label, and the result is closed.  If the word closes to a link with
framing zero on every component, and its labels are the components, then these values are the
coloured HOMFLY-PT invariants of the link, and nothing else is.
-/

namespace Published2.Links.ColouredWord

open scoped Manifold

variable {k m : ℕ}

/-- Let the closure of the braid word `w` be the link `L` with framing zero on every component,
and let `lab` tell on which component of `L` a strand lies.  A family is the family of coloured
HOMFLY-PT invariants of `L` if and only if it consists of the values of the word. -/
theorem isColouredHomfly_iff_eq_colouredValue
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {w : List (Fin (m - 1) × Bool)} {e : Fin k → ReshetikhinTuraev.Component w}
    {lab : Fin m → Fin k} (hfc : Braid.IsFramedClosure w ⟨L.toSphere, fun _ => 0⟩ e)
    (he : ∀ x, e (lab x) = ReshetikhinTuraev.Component.mk w x)
    (W : (Fin k → YoungDiagram) → Homfly.AQField) :
    Homfly.IsColouredHomfly L W ↔
      W = fun A =>
        LMOV.Cable.colouredValue m (LMOV.Cable.natWord w) (LMOV.Cable.natLab lab) A := by
  obtain ⟨lab', hperm, he', hsurj, hcyc⟩ := LMOV.Cable.exists_labels hfc
  obtain rfl : lab = lab' := funext fun x => hfc.bijective.1 ((he x).trans (he' x).symm)
  have h := LMOV.Cable.isColouredHomfly_colouredValue hfc hperm he hsurj hcyc
  exact ⟨fun hW => LMOV.Assembly.isColouredHomfly_eq hW h, fun hW => hW ▸ h⟩

end Published2.Links.ColouredWord
