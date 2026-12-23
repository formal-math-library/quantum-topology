import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Edges of the nerve of a category between arbitrary vertices

The edges of the nerve of a category correspond to the morphisms of the category.  Under this
correspondence the invertible edges are the isomorphisms, the composition witnesses are the
commutative triangles, and the edges that are coCartesian for the map of nerves induced by a
functor are the morphisms that are coCartesian in the sense of ordinary category theory.
These facts are stated here for edges between arbitrary vertices of the nerve.

## Main results

* `InfinityCat.isInvertibleEdge_iff_isIso_homEquiv`
* `InfinityCat.nonempty_compStruct_iff_homEquiv`
* `InfinityCat.isCoCartesianEdge_nerveMap_edge_iff`
* `InfinityCat.homEquiv_map_nerveMap`
* `InfinityCat.isCoCartesianEdge_nerveMap_id`
* `InfinityCat.monotone_setNonempty`: nonemptiness of subsets, a monotone map used as an
  example of a map of nerves that has lifts but no coCartesian ones.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {E B : Type u} [Category.{v} E] [Category.{v} B]

/-- An edge of the nerve of a category is invertible exactly when the morphism it stands for
is an isomorphism. -/
theorem isInvertibleEdge_iff_isIso_homEquiv {a b : ComposableArrows B 0}
    (e : (nerve B).Edge a b) :
    IsInvertibleEdge e ↔ IsIso (nerve.homEquiv e) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  exact ⟨isIso_of_isInvertibleEdge_edgeMk f, fun h => @isInvertibleEdge_edgeMk_of_isIso _ _ _ _ f h⟩

/-- Three edges of the nerve of a category bound a `2`-simplex exactly when the morphisms
they stand for form a commutative triangle. -/
theorem nonempty_compStruct_iff_homEquiv {a b c : ComposableArrows B 0}
    (e₀₁ : (nerve B).Edge a b) (e₁₂ : (nerve B).Edge b c) (e₀₂ : (nerve B).Edge a c) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) ↔
      nerve.homEquiv e₀₁ ≫ nerve.homEquiv e₁₂ = nerve.homEquiv e₀₂ := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e₀₁
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e₁₂
  obtain ⟨h, rfl⟩ := nerve.edgeMk_surjective e₀₂
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk]
  exact nerve.nonempty_compStruct_iff f g h

/-- An edge of the nerve of `E` is coCartesian for the map of nerves induced by a functor
`P : E ⥤ B` exactly when the morphism `f` it stands for is coCartesian over `B` in the sense of
ordinary category theory: every `g` out of the source of `f` whose image factors as
`P f ≫ w` factors uniquely as `f ≫ h` with `P h = w`. -/
theorem isCoCartesianEdge_nerveMap_edge_iff (P : E ⥤ B) {a b : ComposableArrows E 0}
    (e : (nerve E).Edge a b) :
    IsCoCartesianEdge (nerveMap P) e.edge ↔
      ∀ ⦃z : E⦄ (g : nerveEquiv a ⟶ z) (w : P.obj (nerveEquiv b) ⟶ P.obj z),
        P.map (nerve.homEquiv e) ≫ w = P.map g →
          ∃! h : nerveEquiv b ⟶ z, P.map h = w ∧ nerve.homEquiv e ≫ h = g := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  exact isCoCartesianEdge_nerveMap_mk₁_iff P f

/-- The image of an edge of the nerve of `E` under the map of nerves induced by a functor `P`
stands for the image under `P` of the morphism the edge stands for. -/
theorem homEquiv_map_nerveMap (P : E ⥤ B) {a b : ComposableArrows E 0}
    (e : (nerve E).Edge a b) :
    nerve.homEquiv (e.map (nerveMap P)) = P.map (nerve.homEquiv e) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  exact nerve.homEquiv_edgeMk_map_nerveMap f P

/-- A degenerate edge of the nerve of `E` is coCartesian for the map of nerves induced by any
functor. -/
theorem isCoCartesianEdge_nerveMap_id (P : E ⥤ B) (a : ComposableArrows E 0) :
    IsCoCartesianEdge (nerveMap P) (Edge.id (X := nerve E) a).edge := by
  rw [isCoCartesianEdge_nerveMap_edge_iff, nerve.homEquiv_id]
  intro z g w hw
  rw [P.map_id, Category.id_comp] at hw
  exact ⟨g, ⟨hw.symm, Category.id_comp g⟩, fun h hh => (Category.id_comp h).symm.trans hh.2⟩

/-- Nonemptiness of subsets is monotone, as a map to the truth values. -/
theorem monotone_setNonempty (α : Type u) : Monotone fun s : Set α => s.Nonempty :=
  fun _ _ h hs => hs.mono h

end InfinityCat
