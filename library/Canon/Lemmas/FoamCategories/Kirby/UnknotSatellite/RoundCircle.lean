/-
The homology of the satellite functors of a round circle.
-/
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.Homology

/-!
# The satellite functors of a round circle

* `FoamCat.nonempty_iso_unknotFunctor_of_isSatelliteFunctor`: their homology is the polynomial
  representation.
-/

open CategoryTheory

noncomputable section

namespace FoamCat

/-- **The homology of every satellite functor of a round circle is the polynomial representation.**
The circle is drawn with one cup and one cap. -/
theorem nonempty_iso_unknotFunctor_of_isSatelliteFunctor {k : Type} [Field k] [CharZero k]
    {T : FramedTangle 1 [] []} {Φ : (Fin 1 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0}
    (hT : T.layers = [([], .cup (some 0, true), []), ([], .cap (some 0, false), [])])
    (h : IsSatelliteFunctor T Φ) :
    Nonempty (Φ ⋙ tautologicalHomology k ≅ KirbyColour.unknotFunctor.toFunctor) := by
  obtain ⟨hΦ, M, hM, e, H⟩ := h
  exact nonempty_iso_unknotFunctor M hT hM e
    (fun t m a b hn => let ⟨f, hf, p⟩ := H .dot t m 0 a b hn
      ⟨f, hf, by rw [← Category.assoc, Iso.eq_comp_inv, p]⟩) hΦ

end FoamCat
