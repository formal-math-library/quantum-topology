import Canon.Lemmas.Links.Proofs.KhovanovRozansky.MovieMap

/-!
# Every step of a movie has a map

A step of a movie that some link cobordism shows has a map on Khovanov-Rozansky homology.  It has
only one, unless it is a Reidemeister move that several discs can carry.

## Main results

* `KhovanovRozansky.exists_isStepMap`
-/

namespace KhovanovRozansky

/-- **Every step of a movie has a map.**  For `0 < n` each step that a link cobordism shows has a
map `KhovanovRozansky.IsStepMap`; it is the only one if the step is no Reidemeister move, and for a
Reidemeister move if the step determines its disc. -/
theorem exists_isStepMap {n : ℕ} (hn : 0 < n) {X Y : Σ P : Diagram.PD, P.Orientation}
    {F : Knot.Frame X} {G : Knot.Frame Y} {s : Knot.MovieStep X Y}
    {E : Knot.LinkCobordism F.link G.link} (hs : s.IsShownBy F G E) :
    ∃ φ, IsStepMap n s φ ∧
      ((s.kind = .reidemeister → ∀ L L' : DiscMatching X Y,
        L.IsMadeBy s → L'.IsMadeBy s → L'.HasDiscOf L) → ∀ ψ, IsStepMap n s ψ → ψ = φ) :=
  ⟨_, Published.Links.MovieMap.isStepMap_frameClass hn hs, fun h _ hψ =>
    Published.Links.MovieMap.isStepMap_unique h hψ
      (Published.Links.MovieMap.isStepMap_frameClass hn hs)⟩

end KhovanovRozansky
