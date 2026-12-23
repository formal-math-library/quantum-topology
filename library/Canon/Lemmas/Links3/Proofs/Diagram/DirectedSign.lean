import Canon.Lemmas.LinkPoly.Mutation.InsideWrithe

/-!
# The local writhe for given directions

`Diagram.PD.signOf` reads the local writhe of a crossing off any directions of its darts.  It only
uses the directions of two neighbouring darts, and where these are the directions of an orientation
of the diagram it is the local writhe `Diagram.PD.sign`.

## Main results

* `Published3.Links.signOf_eq_sign`: the two local writhes agree.
-/

namespace Published3.Links

/-- **The local writhes agree**: for directions that are those of an orientation at the darts `0`
and `1` of a crossing, in particular for the directions of an orientation. -/
theorem signOf_eq_sign {D : Diagram.PD} {o : D.Orientation} {χ : D.Dart → Bool} {c : D.Crossing}
    (h₀ : χ (c, 0) = o.out (c, 0)) (h₁ : χ (c, 1) = o.out (c, 1)) : D.signOf χ c = D.sign o c := by
  rw [← D.signOf_out, Diagram.PD.signOf, h₀, h₁, Diagram.PD.signOf]

end Published3.Links
