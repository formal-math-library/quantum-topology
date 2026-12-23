import Canon.Jacobi.Operations
import Canon.Lemmas.Jacobi.KeepPlain

/-!
# The projection on the connected diagrams with plain colours

When all the sites are plain free colours, the identifications of diagrams and the AS and IHX
relations do not change whether a diagram is connected, so the connected diagrams span a direct
summand of the space of diagrams, and `Jacobi.TangleSpace.keepPlain` gives the projection on it.

This projection shows how the diagrammatic differential operator differs from the same sum
restricted to the gluings that give a connected diagram: the operator asks for a leg on each
connected component of the result, and there may be several components.

## Main definitions

* `Jacobi.TangleSpace.keepConnected k κ`: the projection on the span of the connected diagrams,
  when all sites are plain colours; the identity otherwise.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- Identified diagrams are connected together. -/
theorem connected_iso {κ : S → SiteKind} {D E : TangleDiagram S} (h : Iso κ D E) :
    E.graph.Connected ↔ D.graph.Connected := by
  obtain ⟨f, g, hg, -⟩ := h
  rw [hg]
  constructor
  · rintro ⟨hne, hl⟩
    exact ⟨hne.map (Sum.map f.symm g.symm), fun a b =>
      (Diagram.linked_map_sumCongr_iff D.graph f g a b).mp (hl _ _)⟩
  · rintro ⟨hne, hl⟩
    refine ⟨hne.map (Sum.map f g), fun a b => ?_⟩
    have := (Diagram.linked_map_sumCongr_iff D.graph f g (Sum.map f.symm g.symm a)
      (Sum.map f.symm g.symm b)).mpr (hl _ _)
    simpa using this

/-- Reversing the cyclic order at a trivalent vertex keeps a diagram connected. -/
theorem connected_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) :
    (D.swapSlots v i j).graph.Connected ↔ D.graph.Connected :=
  and_congr Iff.rfl (forall₂_congr (D.linked_swapSlots_iff v i j))

/-- The two other diagrams of an IHX relation are connected when the first is. -/
theorem connected_ihxSwap (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) :
    (D.ihxSwap v w j hD hj).graph.Connected ↔ D.graph.Connected :=
  and_congr Iff.rfl (forall₂_congr (D.linked_ihxSwap_iff v w j hD hj))

end TangleDiagram

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The projection of the space of diagrams with plain colours on the span of the connected
diagrams; the identity when some site is not a plain colour. -/
def keepConnected : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  keepPlain k κ (fun E => E.graph.Connected) (fun _ _ h => TangleDiagram.connected_iso h)
    (fun D v i j => D.connected_swapSlots v i j)
    (fun D v w j hD hj => D.connected_ihxSwap v w j hD hj)

open Classical in
/-- The class of a diagram under the projection `keepConnected`. -/
theorem keepConnected_of (E : TangleDiagram S) :
    keepConnected k κ (of k κ E)
      = if (∀ t, κ t = SiteKind.asterisk) → E.graph.Connected then of k κ E else 0 :=
  keepPlain_of k κ _ _ _ _ E

end TangleSpace

namespace TangleDiagram

variable {S : Type} (k : Type*) [CommRing k] (κ : S → SiteKind) (s : S)
  (C : TangleDiagram Unit) (D : TangleDiagram S)

open Classical in
/-- The sum over the gluings of `C` into `D` at the site `s` that, when all sites are plain
colours, give a connected diagram: it is the projection `keepConnected` of the sum over all the
gluings. -/
theorem sum_glueInto_connected :
    (∑ φ : C.L ↪ D.L,
      if h : (∀ l, φ l ∈ D.legs s) ∧ ∃ h : C.GlueAdmissible D φ,
          (∀ t, κ t = SiteKind.asterisk) → (C.glueInto D φ h).graph.Connected then
        TangleSpace.of k κ (C.glueInto D φ h.2.fst)
      else 0) = TangleSpace.keepConnected k κ (C.diffOp k κ s D) := by
  unfold diffOp
  rw [map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases h1 : (∀ l, φ l ∈ D.legs s) ∧ C.GlueAdmissible D φ
  · rw [dif_pos h1, TangleSpace.keepConnected_of]
    by_cases h2 : (∀ t, κ t = SiteKind.asterisk) → (C.glueInto D φ h1.2).graph.Connected
    · rw [if_pos h2, dif_pos ⟨h1.1, h1.2, h2⟩]
    · rw [if_neg h2, dif_neg]
      rintro ⟨-, _, h3⟩
      exact h2 h3
  · rw [dif_neg h1, map_zero, dif_neg]
    rintro ⟨h3, hadm, -⟩
    exact h1 ⟨h3, hadm⟩

end TangleDiagram

end Jacobi
