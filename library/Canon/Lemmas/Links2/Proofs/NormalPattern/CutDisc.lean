/-
The arcs that a cut disc leaves on the triangles: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.NormalPattern.Pattern
import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Pattern
import Canon.Published2.NormalSurface.Curve

/-!
# The arcs of a cut disc

A triangulated disc in a placed complex of tetrahedra, cut along the triangles, leaves a pattern of
arcs on them.  The proofs say directly which points are joined by an arc of the disc.  These are the
pairs of points that are joined by an official arc of the pattern.

## Main results

* `Published2.Links.NormalPattern.isArc_toArcPattern_iff`.
-/

open Finset Canon.DiscPattern

namespace Published2.Links.NormalPattern

variable {V : Type*} [LinearOrder V] {K : Canon.TetraComplex V} {x : V → EuclideanSpace ℝ (Fin 3)}
  [DecidableEq (EuclideanSpace ℝ (Fin 3))] {hK : K.IsEmbeddedAt x}
  {T T' : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}

/-- **The arcs of a cut disc.**  Two points are the ends of an official arc, in a triangle `F`, of
the pattern of a cut disc exactly when both are points of the disc on edges of `F` and an arc of the
disc joins them in `F`, in the sense of the proofs. -/
theorem isArc_toArcPattern_iff (h : IsCutDisc hK T T') {F : Finset V} {y z : Finset V × ℤ} :
    NormalSurface.IsArc (toArcPattern h.pattern) F y z ↔
      F ∈ K.triangles ∧ (y ∈ edgePoints K x T' ∧ y.1 ⊆ F) ∧ (z ∈ edgePoints K x T' ∧ z.1 ⊆ F) ∧
        Canon.DiscPattern.IsArc x T' F y z := by
  have hi (w : Finset V × ℤ) : Export.IsRimPoint (toComplex K) (toArcPattern h.pattern).points F w ↔
      F ∈ K.triangles ∧ w ∈ edgePoints K x T' ∧ w.1 ⊆ F :=
    isRimPoint_iff
  rw [NormalSurface.IsArc, hi]
  constructor
  · rintro ⟨⟨hF, hy, hyF⟩, hyz⟩
    rw [partner_toArcPattern ⟨hF, hy, hyF⟩] at hyz
    obtain ⟨h1, h2, h3⟩ := h.arcEnd_spec hF hy hyF
    subst hyz
    exact ⟨hF, ⟨hy, hyF⟩, ⟨h1, h2⟩, h3⟩
  · rintro ⟨hF, ⟨hy, hyF⟩, ⟨hz, hzF⟩, hyz⟩
    refine ⟨⟨hF, hy, hyF⟩, ?_⟩
    rw [partner_toArcPattern ⟨hF, hy, hyF⟩]
    exact (h.existsUnique_arc hF hy hyF).unique (h.arcEnd_spec hF hy hyF) ⟨hz, hzF, hyz⟩

end Published2.Links.NormalPattern
