/-
Visible footprints determine marks.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Footprints
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.RigidTree

/-!
# Visible footprints determine marks

Let fibre classes with a large common stabiliser be equal, and let bare tori with a common element
that is not the identity be equal, as it is in the groups of most closed three-manifolds.  Then a
mark is determined by its footprint in a subgroup if the footprint is visible.

## Main results

* `UniversalPairing.Mark.eq_of_footprint_eq`: the statement above.
-/

open Function MulAction

namespace UniversalPairing

/-- **Visible footprints determine marks.** -/
theorem Mark.eq_of_footprint_eq {Γ P : Type} [Group Γ] [Group P]
    (hfibre : ∀ {c d : PowerClass Γ}, IsFibreClass c → IsFibreClass d →
      IsLarge (stabilizer Γ c ⊓ stabilizer Γ d) → c = d)
    (htorus : ∀ {T T' : Subgroup Γ}, IsBareTorus T → IsBareTorus T' → T ⊓ T' ≠ ⊥ → T = T')
    {f : P →* Γ} (hf : Injective f) {w w' : Mark Γ} (hw : (w.footprint f).IsVisible)
    (h : w'.footprint f = w.footprint f) : w' = w := by
  obtain ⟨h1, h2, h3⟩ := Footprint.ext_iff.1 h
  have hc : w'.colour = w.colour :=
    (colour_toFootprint w').symm.trans (h1.trans (colour_toFootprint w))
  match w, w', hc with
  | fibre c hc, fibre d hd, _ =>
    have e : d = c := by
      rcases hw with ⟨x, hx⟩ | hw
      · exact (h2.symm.subset hx : .mk (f x) = d).symm.trans hx
      · refine hfibre hd hc (((isLarge_map_iff hf).2 hw).mono ?_)
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨h3.ge hx, hx⟩
    subst e
    rfl
  | rigid K hK, rigid L hL, _ =>
    obtain ⟨x, hx, y, hy, hxy⟩ := hw
    have e : L = K := hL.1.eq_of_not_commute hK.1 (g := f x) (k := f y) ⟨h3.ge hx, hx⟩
      ⟨h3.ge hy, hy⟩ fun h => hxy (h.of_map hf)
    subst e
    rfl
  | torus T hT, torus T' hT', _ =>
    have e : T' = T := htorus hT' hT fun h => hw ((Subgroup.eq_bot_iff_forall _).2 fun x hx =>
      hf (((Subgroup.eq_bot_iff_forall _).1 h _ ⟨h3.ge hx, hx⟩).trans (map_one f).symm))
    subst e
    rfl

end UniversalPairing
