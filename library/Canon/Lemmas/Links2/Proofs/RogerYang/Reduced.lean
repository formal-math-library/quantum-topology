import Canon.Lemmas.Skein.RogerYang.Span.Reduced

/-!
# Reduced links

The proof that the reduced links span the skein algebra of arcs and links uses the set of their
classes.  It asks for crossingless links without inessential components that have at most one end at
every puncture.  The official reduced multicurves satisfy the last condition by definition, since
they are embedded in the closed surface.

## Main result

* `reducedSet_eq`: the set of the proof is the set of the classes of the official reduced
  multicurves.
-/

open scoped Manifold ContDiff
open Set Skein.RogerYang

namespace Published2.Links.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {S : Type*}

/-- For every surface with punctures, every coefficient ring and all parameters, the reduced links
of the proof have the same classes in the skein module of arcs and links as the official reduced
multicurves. -/
theorem reducedSet_eq (ι : S → Sbar) (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*)
    [CommRing R] (s : Rˣ) (u : ↥(range ι)ᶜ → Rˣ) :
    Span.reducedSet ι o R s u =
      {x | ∃ (L : Link (range ι)ᶜ) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
        (a : Fin m → ℝ × ℝ → Sbar × ℝ), IsEssentialParam L c a ∧ SkeinModule.mk o R s u L = x} := by
  ext x
  constructor
  · rintro ⟨L, n, m, c, a, -, h, -, rfl⟩
    exact ⟨L, n, m, c, a, h, rfl⟩
  · rintro ⟨L, n, m, c, a, h, rfl⟩
    exact ⟨L, n, m, c, a, h.1, h, h.hasSimpleEnds, rfl⟩

end Published2.Links.RogerYang
