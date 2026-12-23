import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.TreeIso

/-!
# Diagrams with coloured legs

When all sites are free colours, a diagram is a graph with a colour on each leg. Two diagrams have
the same class when a bijection keeps the edges, the cyclic orders and the colours.

## Main results

* `Jacobi.TangleSpace.of_eq_of_site`: such diagrams have the same class.
* `Jacobi.SmallDiagram.site_strandChord`, `Jacobi.SmallDiagram.site_strandTripod`: the colours of
  the legs of a strut and of a tripod. -/

namespace Jacobi

namespace TangleDiagram

/-- A leg is listed at its colour alone. -/
theorem mem_legs_iff_site {S : Type} (D : TangleDiagram S) (l : D.L) (s : S) :
    l ∈ D.legs s ↔ D.site l = s :=
  ⟨site_eq_of_mem D, fun h => h ▸ mem_legs_site D l⟩

end TangleDiagram

/-- Diagrams with coloured legs have the same class when a bijection keeps the edges, the cyclic
orders and the colours. -/
theorem TangleSpace.of_eq_of_site {k : Type*} [CommRing k] {S : Type} {D E : TangleDiagram S}
    (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (hpair : ∀ x, E.graph.pair (TangleDiagram.halfEdgeEquiv f g x) =
      TangleDiagram.halfEdgeEquiv f g (D.graph.pair x))
    (hsite : ∀ l, E.site (g l) = D.site l) :
    of k (fun _ => SiteKind.asterisk) D = of k (fun _ => SiteKind.asterisk) E := by
  refine (of_iso (TangleDiagram.Iso.of_pair f g hpair fun s => ?_)).symm
  refine (List.perm_ext_iff_of_nodup (E.legs_nodup s) ((D.legs_nodup s).map g.injective)).2
    fun a => ?_
  obtain ⟨l, rfl⟩ := g.surjective a
  rw [List.mem_map_of_injective g.injective, E.mem_legs_iff_site, D.mem_legs_iff_site, hsite]

namespace SmallDiagram

variable {S : Type} [DecidableEq S]

/-- The colours of the ends of a strut. -/
theorem site_strandChord (a b : S) (l : Fin 2) : (strandChord a b).site l = ![a, b] l := by
  have h : ∀ l : Fin 2, l ∈ ((if ![a, b] l = a then [0] else []) ++
      if ![a, b] l = b then [1] else [] : List (Fin 2)) := fun l => by fin_cases l <;> simp
  exact TangleDiagram.site_eq_of_mem (strandChord a b) (h l)

/-- The colours of the legs of a tripod. -/
theorem site_strandTripod (a b c : S) (l : Fin 3) :
    (strandTripod a b c).site l = ![a, b, c] l := by
  have h : ∀ l : Fin 3, l ∈ ((if ![a, b, c] l = a then [0] else []) ++
      ((if ![a, b, c] l = b then [1] else []) ++ if ![a, b, c] l = c then [2] else []) :
        List (Fin 3)) := fun l => by fin_cases l <;> simp
  exact TangleDiagram.site_eq_of_mem (strandTripod a b c) (h l)

end SmallDiagram

end Jacobi
