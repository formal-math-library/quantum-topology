/-
The open diagram without colours does not depend on the order of its legs.
-/
import Canon.Jacobi.GluingPairing

/-!
# The order of the legs of a diagram without colours

The open diagram of one colour that underlies a coloured diagram lists its legs in an order that is
chosen.  Every diagram of one free colour with the same graph is identified with it, and can take
its place in the sum of the ways of joining legs.

## Main results

* `Jacobi.TangleDiagram.iso_forgetColours`: the identification.
* `Jacobi.TangleDiagram.joinSum_eq_glueSum_of_graph`: the sum of the joined diagrams.
-/

namespace Jacobi.TangleDiagram

variable {S Y : Type} (D : TangleDiagram Y) (E : TangleDiagram Unit) (f : D.V ≃ E.V) (g : D.L ≃ E.L)
  (h : E.graph = D.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g))

include h

/-- A diagram of one free colour with the same graph is identified with the diagram without colours,
in whatever order the legs are listed. -/
theorem iso_forgetColours : Iso (fun _ : Unit => SiteKind.asterisk) D.forgetColours E := by
  refine ⟨f, g, h, fun u => ?_⟩
  refine (List.perm_ext_iff_of_nodup (E.legs_nodup u)
    ((D.forgetColours.legs_nodup u).map g.injective)).2 fun l => ?_
  exact ⟨fun _ => List.mem_map.2 ⟨g.symm l, Finset.mem_toList.2 (Finset.mem_univ _),
    g.apply_symm_apply l⟩, fun _ => E.mem_legs_unit l⟩

/-- The sum of the ways of joining the legs of `D` to labelled legs of a mixed diagram can be formed
with any diagram of one colour that has the graph of `D`, in whatever order its legs are listed. -/
theorem joinSum_eq_glueSum_of_graph (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind)
    (C : TangleDiagram (S ⊕ Y)) :
    D.joinSum k κ C = E.glueSum k κ (fun l => Sum.inr (D.site (g.symm l))) C := by
  rw [joinSum_eq_glueSum]
  exact (glueSum_iso_left k κ (C := D.forgetColours) f g h _ C).symm

end Jacobi.TangleDiagram
