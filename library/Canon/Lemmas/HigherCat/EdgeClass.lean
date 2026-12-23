import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Classes of edges in the homotopy category of an n-uple simplicial space

An arrow of the simplicial space of the levels `X_{m, 0, …, 0}` of an (n+1)-uple simplicial
space `X`, a point of `X_{1, 0, …, 0}`, gives a morphism of the homotopy category of `X`: the
class of the arrow with constant paths. The relations of the homotopy category are read off on
these morphisms.

## Main results

* `HigherCat.hoCat.homOfEdge_σ`: the class of a degenerate arrow is an identity.
* `HigherCat.hoCat.homOfEdge_comp_of_triangle`: a triangle composes the classes of its two
  short edges to the class of its long edge.
* `HigherCat.hoCat.exists_homOfEdge_comp_eq_id_of_triangle`: the class of the first short edge
  of a triangle with a degenerate long edge has a right inverse.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- An arrow `f` of the simplicial space of the levels `X_{m, 0, …, 0}` whose source and target
are the objects `x` and `y`, as an object of the space of arrows of `X` from `x` to `y`: the
arrow with constant paths. -/
noncomputable def hoCat.edgeArrow {x y : X.Obj} (f : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice f = X.objZero x) (ht : edgeTarget X.zeroSlice f = X.objZero y) :
    (X.homSpace x y).Obj :=
  mapSpace.point X.zeroSlice f hs ht

/-- The morphism of the homotopy category given by an edge is the class of the arrow with
constant paths. -/
theorem hoCat.homOfEdge_eq_homMk {x y : X.Obj} (f : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice f = X.objZero x) (ht : edgeTarget X.zeroSlice f = X.objZero y) :
    hoCat.homOfEdge f hs ht = hoCat.homMk (hoCat.edgeArrow X f hs ht) :=
  rfl

/-- The path component of the arrow with constant paths given by an edge, in the space of
arrows of the simplicial space of the levels `X_{m, 0, …, 0}`. -/
theorem hoCat.π₀_mk_edgeArrow {x y : X.Obj} (f : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice f = X.objZero x) (ht : edgeTarget X.zeroSlice f = X.objZero y) :
    (SSet.π₀.mk (hoCat.edgeArrow X f hs ht) :
        SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) =
      SSet.π₀.mk (mapSpace.point X.zeroSlice f hs ht) :=
  rfl

/-- Whether the class of an arrow is an isomorphism does not depend on the names of its end
points. -/
theorem hoCat.isIso_homOfEdge_congr {x y x' y' : X.Obj} (hx : x = x') (hy : y = y')
    (f : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource X.zeroSlice f = X.objZero x)
    (ht : edgeTarget X.zeroSlice f = X.objZero y)
    (hs' : edgeSource X.zeroSlice f = X.objZero x')
    (ht' : edgeTarget X.zeroSlice f = X.objZero y') :
    IsIso (hoCat.homOfEdge (x := x) (y := y) f hs ht) ↔
      IsIso (hoCat.homOfEdge (x := x') (y := y') f hs' ht') := by
  subst hx hy
  rfl

/-- Changing the names of the end points of an arrow conjugates its class by the identifications
of the objects. -/
theorem hoCat.homOfEdge_eq_eqToHom_comp {x y x' y' : X.Obj} (hx : x = x') (hy : y = y')
    (f : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource X.zeroSlice f = X.objZero x)
    (ht : edgeTarget X.zeroSlice f = X.objZero y)
    (hs' : edgeSource X.zeroSlice f = X.objZero x')
    (ht' : edgeTarget X.zeroSlice f = X.objZero y') :
    hoCat.homOfEdge (x := x) (y := y) f hs ht =
      eqToHom (congrArg hoCat.mk hx) ≫ hoCat.homOfEdge (x := x') (y := y') f hs' ht' ≫
        eqToHom (congrArg hoCat.mk hy.symm) := by
  subst hx hy
  simp

/-- The class of the degenerate arrow on an object is the identity of that object of the
homotopy category. -/
theorem hoCat.homOfEdge_σ (x : X.Obj) (p : (X.zeroSlice _⦋0⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) p) = X.objZero x)
    (ht : edgeTarget X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) p) = X.objZero x) :
    hoCat.homOfEdge ((X.zeroSlice.σ 0).app (op ⦋0⦌) p) hs ht = 𝟙 (hoCat.mk x) := by
  obtain rfl : p = X.objZero x := (mapSpace.edgeSource_σ X.zeroSlice p).symm.trans hs
  rw [← hoCat.homMk_idHom, idHom_eq_idPoint]
  rfl

/-- The class of a degenerate arrow is an isomorphism of the homotopy category. -/
theorem hoCat.isIso_homOfEdge_σ (x : X.Obj) (p : (X.zeroSlice _⦋0⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) p) = X.objZero x)
    (ht : edgeTarget X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) p) = X.objZero x) :
    IsIso (hoCat.homOfEdge ((X.zeroSlice.σ 0).app (op ⦋0⦌) p) hs ht) := by
  rw [hoCat.homOfEdge_σ]
  infer_instance

/-- The composition witness given by a triangle with vertices `x`, `y`, `z`, with constant
paths. -/
noncomputable def hoCat.triangleWitness {x y z : X.Obj} (t : (X.zeroSlice _⦋2⦌) _⦋0⦌)
    (hx : triangleVertex X.zeroSlice t 0 = X.objZero x)
    (hy : triangleVertex X.zeroSlice t 1 = X.objZero y)
    (hz : triangleVertex X.zeroSlice t 2 = X.objZero z) : (X.compSpace x y z).Obj :=
  compSpace.point X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) t
    hx hy hz

/-- The first side of the composition witness of a triangle is its edge from vertex `0` to
vertex `1`. -/
theorem hoCat.compFirst_triangleWitness {x y z : X.Obj} (t : (X.zeroSlice _⦋2⦌) _⦋0⦌)
    (hx : triangleVertex X.zeroSlice t 0 = X.objZero x)
    (hy : triangleVertex X.zeroSlice t 1 = X.objZero y)
    (hz : triangleVertex X.zeroSlice t 2 = X.objZero z) :
    objMap (X.compFirst x y z) (hoCat.triangleWitness X t hx hy hz) =
      hoCat.edgeArrow X ((X.zeroSlice.δ 2).app (op ⦋0⦌) t)
        ((edgeSource_δ X.zeroSlice t 2).trans hx) ((edgeTarget_δ X.zeroSlice t 2).trans hy) :=
  compSpace.first_point X.zeroSlice t hx hy hz

/-- The second side of the composition witness of a triangle is its edge from vertex `1` to
vertex `2`. -/
theorem hoCat.compSecond_triangleWitness {x y z : X.Obj} (t : (X.zeroSlice _⦋2⦌) _⦋0⦌)
    (hx : triangleVertex X.zeroSlice t 0 = X.objZero x)
    (hy : triangleVertex X.zeroSlice t 1 = X.objZero y)
    (hz : triangleVertex X.zeroSlice t 2 = X.objZero z) :
    objMap (X.compSecond x y z) (hoCat.triangleWitness X t hx hy hz) =
      hoCat.edgeArrow X ((X.zeroSlice.δ 0).app (op ⦋0⦌) t)
        ((edgeSource_δ X.zeroSlice t 0).trans hy) ((edgeTarget_δ X.zeroSlice t 0).trans hz) :=
  compSpace.second_point X.zeroSlice t hx hy hz

/-- The composite of the composition witness of a triangle is its edge from vertex `0` to
vertex `2`. -/
theorem hoCat.compComposite_triangleWitness {x y z : X.Obj} (t : (X.zeroSlice _⦋2⦌) _⦋0⦌)
    (hx : triangleVertex X.zeroSlice t 0 = X.objZero x)
    (hy : triangleVertex X.zeroSlice t 1 = X.objZero y)
    (hz : triangleVertex X.zeroSlice t 2 = X.objZero z) :
    objMap (X.compComposite x y z) (hoCat.triangleWitness X t hx hy hz) =
      hoCat.edgeArrow X ((X.zeroSlice.δ 1).app (op ⦋0⦌) t)
        ((edgeSource_δ X.zeroSlice t 1).trans hx) ((edgeTarget_δ X.zeroSlice t 1).trans hz) :=
  compSpace.composite_point X.zeroSlice t hx hy hz

/-- A triangle composes, in the homotopy category, the class of its edge from vertex `0` to
vertex `1` with the class of its edge from vertex `1` to vertex `2` to the class of its edge
from vertex `0` to vertex `2`. -/
theorem hoCat.homOfEdge_comp_of_triangle {x y z : X.Obj} (t : (X.zeroSlice _⦋2⦌) _⦋0⦌)
    (hx : triangleVertex X.zeroSlice t 0 = X.objZero x)
    (hy : triangleVertex X.zeroSlice t 1 = X.objZero y)
    (hz : triangleVertex X.zeroSlice t 2 = X.objZero z) :
    hoCat.homOfEdge (x := x) (y := y) ((X.zeroSlice.δ 2).app (op ⦋0⦌) t)
          ((edgeSource_δ X.zeroSlice t 2).trans hx) ((edgeTarget_δ X.zeroSlice t 2).trans hy) ≫
        hoCat.homOfEdge (x := y) (y := z) ((X.zeroSlice.δ 0).app (op ⦋0⦌) t)
          ((edgeSource_δ X.zeroSlice t 0).trans hy) ((edgeTarget_δ X.zeroSlice t 0).trans hz) =
      hoCat.homOfEdge (x := x) (y := z) ((X.zeroSlice.δ 1).app (op ⦋0⦌) t)
        ((edgeSource_δ X.zeroSlice t 1).trans hx) ((edgeTarget_δ X.zeroSlice t 1).trans hz) := by
  have k := hoCat.homMk_comp (X := X) (x := x) (y := y) (z := z)
    (hoCat.triangleWitness X t hx hy hz)
  rw [hoCat.compFirst_triangleWitness, hoCat.compSecond_triangleWitness,
    hoCat.compComposite_triangleWitness] at k
  rw [hoCat.homOfEdge_eq_homMk, hoCat.homOfEdge_eq_homMk, hoCat.homOfEdge_eq_homMk]
  exact k

/-- The class of an arrow, between given objects, depends only on the arrow. -/
theorem hoCat.homOfEdge_congr {x y : X.Obj} {f f' : (X.zeroSlice _⦋1⦌) _⦋0⦌} (h : f = f')
    (hs : edgeSource X.zeroSlice f = X.objZero x) (ht : edgeTarget X.zeroSlice f = X.objZero y)
    (hs' : edgeSource X.zeroSlice f' = X.objZero x)
    (ht' : edgeTarget X.zeroSlice f' = X.objZero y) :
    hoCat.homOfEdge f hs ht = hoCat.homOfEdge f' hs' ht' := by
  subst h
  rfl

/-- If an arrow `f` is the edge from vertex `0` to vertex `1` of a triangle whose edge from
vertex `0` to vertex `2` is degenerate, then the class of `f` in the homotopy category has a
right inverse, the class of the edge from vertex `1` to vertex `2`. -/
theorem hoCat.exists_homOfEdge_comp_eq_id_of_triangle {x y : X.Obj}
    (f : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource X.zeroSlice f = X.objZero x)
    (ht : edgeTarget X.zeroSlice f = X.objZero y) (t : (X.zeroSlice _⦋2⦌) _⦋0⦌)
    (p : (X.zeroSlice _⦋0⦌) _⦋0⦌) (h₂ : (X.zeroSlice.δ 2).app (op ⦋0⦌) t = f)
    (h₁ : (X.zeroSlice.δ 1).app (op ⦋0⦌) t = (X.zeroSlice.σ 0).app (op ⦋0⦌) p) :
    ∃ g : hoCat.mk y ⟶ hoCat.mk x, hoCat.homOfEdge f hs ht ≫ g = 𝟙 (hoCat.mk x) := by
  subst h₂
  have hx : triangleVertex X.zeroSlice t 0 = X.objZero x :=
    (edgeSource_δ X.zeroSlice t 2).symm.trans hs
  have hy : triangleVertex X.zeroSlice t 1 = X.objZero y :=
    (edgeTarget_δ X.zeroSlice t 2).symm.trans ht
  have hp : triangleVertex X.zeroSlice t 0 = p := by
    rw [← mapSpace.edgeSource_σ X.zeroSlice p, ← h₁]
    exact (edgeSource_δ X.zeroSlice t 1).symm
  have hz : triangleVertex X.zeroSlice t 2 = X.objZero x := by
    rw [← hx, hp, ← mapSpace.edgeTarget_σ X.zeroSlice p, ← h₁]
    exact (edgeTarget_δ X.zeroSlice t 1).symm
  refine ⟨hoCat.homOfEdge (x := y) (y := x) ((X.zeroSlice.δ 0).app (op ⦋0⦌) t)
    ((edgeSource_δ X.zeroSlice t 0).trans hy) ((edgeTarget_δ X.zeroSlice t 0).trans hz), ?_⟩
  have hσs : edgeSource X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) p) = X.objZero x :=
    h₁ ▸ (edgeSource_δ X.zeroSlice t 1).trans hx
  have hσt : edgeTarget X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) p) = X.objZero x :=
    h₁ ▸ (edgeTarget_δ X.zeroSlice t 1).trans hz
  exact (hoCat.homOfEdge_comp_of_triangle X t hx hy hz).trans
    ((hoCat.homOfEdge_congr X h₁ _ _ hσs hσt).trans (hoCat.homOfEdge_σ X x p hσs hσt))

end HigherCat
