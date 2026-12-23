import Canon.Lemmas.Homfly.TemplateRegular

/-!
# Switching a crossing of the system of arcs of a diagram

The proof of the skein-template algorithm walks on the system of arcs of an oriented link diagram,
and switches crossings there by `LinkPoly.Template.Net.switch`.  This is the official change of the
crossing of the diagram.

## Main results

* `Published3.Links.TemplateNet.netOf_crossingChange`: the system of arcs of the diagram with a
  crossing changed is the system of arcs of the diagram with that crossing switched.
-/

open Diagram LinkPoly.Template

namespace Published3.Links.TemplateNet

/-- **Change of a crossing.** The system of arcs of an oriented diagram with the crossing `x`
changed, all directions kept, is the system of arcs of the diagram with `x` switched. -/
theorem netOf_crossingChange (D : PD) (o : D.Orientation) (x : D.Crossing) :
    netOf (D.crossingChange x) (o.crossingChange x) = (netOf D o).switch x :=
  netOf_switched ⟨D, o⟩ x

end Published3.Links.TemplateNet
