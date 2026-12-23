import Canon.Other.Proofs.Lemmas.Manifold.RunTube.FaceList
import Canon.Published2.Prism.Basic

/-!
# The prisms in the triangulation of a tube

The proofs on exteriors of tubes cut the prism on a triangle between two levels into three
tetrahedra. This is the standard triangulation of a prism.

## Main results

* `Published2.Links.Prism.prism_eq`
-/

namespace Published2.Links.Prism

/-- **The triangulations of a prism agree.** The three lists of vertices between the levels `k` and
`k + 1` are the simplices of the standard triangulation of the prism on the triangle, in their
order. -/
theorem prism_eq (t : ℕ × ℕ × ℕ) (k : ℕ) : Canon.RunTube.prism t k =
    List.ofFn fun i : Fin 3 => List.ofFn (Published2.Prism.vertices
      (fun j => Canon.RunTube.levelVertex (![t.1, t.2.1, t.2.2] j) k)
      (fun j => Canon.RunTube.levelVertex (![t.1, t.2.1, t.2.2] j) (k + 1)) i) :=
  rfl

end Published2.Links.Prism
