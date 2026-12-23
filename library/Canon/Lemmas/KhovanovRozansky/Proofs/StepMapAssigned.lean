import Canon.Lemmas.KhovanovRozansky.Proofs.StepMap

/-!
# The map of a step is the one that the assigned morphism induces

`KhovanovRozansky.IsStepMap` asks of the map of a step that every choice of marks, arcs and
isomorphisms gives it. For a step that a link cobordism shows, one choice is enough.

## Main results

* `KhovanovRozansky.isStepMap_iff_exists_isAssignedMap`
-/

namespace KhovanovRozansky

/-- **The map of a step is the map that Khovanov and Rozansky assign to it**: for `0 < n` and a step
that a link cobordism shows, `φ` is the map of the step exactly if, on some marks, an isomorphism of
the parts inside the disc (isotopies and Reidemeister moves) or one of the maps `ι`, `ε`, `η`
(births, deaths, saddles) induces it. The marks and the isomorphism may be chosen at will. A
Reidemeister move has to determine its disc. -/
theorem isStepMap_iff_exists_isAssignedMap {n : ℕ} (hn : 0 < n)
    {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
    {s : Knot.MovieStep X Y} {E : Knot.LinkCobordism F.link G.link} (hs : s.IsShownBy F G E)
    (hd : s.kind = .reidemeister → ∀ L L' : DiscMatching X Y,
      L.IsMadeBy s → L'.IsMadeBy s → L'.HasDiscOf L)
    {φ : homologyObject n X ⟶ homologyObject n Y} :
    IsStepMap n s φ ↔ ∃ (L : DiscMatching X Y) (g : _) (f : _), L.IsMadeBy s ∧
      L.IsAssignedMap n s.kind g ∧ φ = Quot.mk _ f ∧ L.Induces n (stepParity X Y s.kind) 0
        ((1 - (n : ℤ)) * stepEulerCharacteristic s.kind) g f.1 := by
  refine ⟨fun ⟨_, L, hL, ⟨g, f, hg, hφ, _, hf⟩, _⟩ => ⟨L, g, f, hL, hg, hφ, hf⟩, ?_⟩
  rintro ⟨L, g, f, hL, hg, rfl, hf⟩
  obtain ⟨ψ, hψ, -⟩ := exists_isStepMap hn hs
  obtain ⟨L', hL', -, h⟩ := hψ.2
  exact h L hL (fun k => hd k L' L hL' hL) g f hg hf ▸ hψ

end KhovanovRozansky
