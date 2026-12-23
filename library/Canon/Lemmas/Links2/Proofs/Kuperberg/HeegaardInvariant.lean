import Canon.Bridge.Proofs.Kuperberg.CodedValue
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode
import Canon.Kuperberg.HeegaardInvariant

/-!
# Two descriptions of the Kuperberg invariant of a closed oriented 3-manifold

`Canon.IsKuperbergInvariant` reads a scalar from a smooth Heegaard diagram with one base point, with
regular traces on the circles and the dimension of the Hopf algebra as normalisation.
`Heegaard.IsKuperbergInvariant` reads it from the code of a topological Heegaard diagram, with a
normalised pair of integrals. The two relations hold for the same scalars: for exactly one if the
manifold is connected and for none otherwise.

## Main results

* `Published2.Links.Kuperberg.isKuperbergInvariant_iff`: the relations agree for every closed
  oriented manifold.
* `Published2.Links.Kuperberg.isKuperbergInvariant_toOther_iff`: the same, starting from an official
  orientation.
-/

open Module
open scoped Manifold ContDiff

universe u v

namespace Published2.Links.Kuperberg

variable (k : Type u) [Field k] (H : Type v) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [Canon.IsInvolutoryHopf k H] [NeZero (finrank k H : k)]

/-- A scalar is a Kuperberg invariant of a closed oriented 3-manifold, read from a smooth Heegaard
diagram with regular traces, exactly when it is one in the official sense, read from a Heegaard code
with integrals. The Hopf algebra is involutory and its dimension is not zero in the field, as both
notions ask. -/
theorem isKuperbergInvariant_iff (T : Canon.ClosedOrientedManifold 3) (x : k) :
    Canon.IsKuperbergInvariant k H T x ↔
      Heegaard.IsKuperbergInvariant k H (Manifold.Orientation.ofOther T.orientation) x := by
  by_cases hT : ConnectedSpace T.carrier
  · obtain ⟨g, n, H₁, H₂, α, β, lower, upper, ε, hcode⟩ :=
      Manifold3.exists_isHeegaardCode_ofOther T
    obtain ⟨Λ, μ, hK, hV⟩ := _root_.Kuperberg.exists_isValue_iff_eq (k := k) (H := H)
      Canon.IsInvolutoryHopf.antipode_antipode (Manifold.Orientation.ofOther T.orientation) hcode
    rw [Manifold.Orientation.toOther_ofOther] at hK
    exact (⟨fun h => h.unique hK, fun h => h ▸ hK⟩ : _ ↔ _).trans (hV x).symm
  · refine iff_of_false (fun h => hT h.connectedSpace) ?_
    rintro ⟨-, -, -, -, -, Λ, μ, -, -, -, n, b, g, H₁, H₂, α, β, c, lower, upper, ε, hcode, -⟩
    exact hT hcode.1.isHeegaardSplitting.connectedSpace

/-- The official Kuperberg invariants of an oriented closed 3-manifold are those of the same
manifold with its orientation read through positive frames. -/
theorem isKuperbergInvariant_toOther_iff {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o : Manifold.Orientation (𝓡 3) N) (x : k) :
    Heegaard.IsKuperbergInvariant k H o x ↔
      Canon.IsKuperbergInvariant k H { carrier := N, orientation := o.toOther } x := by
  rw [isKuperbergInvariant_iff, Manifold.Orientation.ofOther_toOther]

end Published2.Links.Kuperberg
