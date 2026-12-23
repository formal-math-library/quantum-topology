import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CylinderNerve

/-!
# Functors with naturally equivalent nerves

A natural equivalence between the nerves of two functors is the map of a natural
transformation all of whose components are isomorphisms; so functors whose nerves are
naturally equivalent are naturally isomorphic.

## Main results

* `InfinityCat.isIso_of_isInvertibleEdge_edgeMk`: a morphism whose edge of the nerve is
  invertible is an isomorphism.
* `InfinityCat.nonempty_iso_of_areNaturallyEquivalent_nerveMap`: functors whose nerves are
  naturally equivalent are naturally isomorphic.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {J D : Type u} [Category.{v} J] [Category.{v} D]

/-- In the nerve of a category, a morphism whose edge is invertible is an isomorphism. -/
theorem isIso_of_isInvertibleEdge_edgeMk {x y : D} (f : x ⟶ y)
    (h : IsInvertibleEdge (nerve.edgeMk f)) : IsIso f := by
  obtain ⟨g, l, ⟨c⟩, ⟨d⟩⟩ := h
  obtain ⟨g', rfl⟩ := nerve.edgeMk_surjective g
  obtain ⟨l', rfl⟩ := nerve.edgeMk_surjective l
  rw [← nerve.edgeMk_id] at c d
  have h1 : f ≫ g' = 𝟙 x := (nerve.nonempty_compStruct_iff _ _ _).1 ⟨c⟩
  have h2 : l' ≫ f = 𝟙 y := (nerve.nonempty_compStruct_iff _ _ _).1 ⟨d⟩
  have h3 : l' = g' := by
    calc l' = l' ≫ (f ≫ g') := by rw [h1, Category.comp_id]
      _ = g' := by rw [← Category.assoc, h2, Category.id_comp]
  exact ⟨g', h1, h3 ▸ h2⟩

/-- Functors whose nerves are naturally equivalent are naturally isomorphic. -/
theorem nonempty_iso_of_areNaturallyEquivalent_nerveMap {A A' : J ⥤ D}
    (h : AreNaturallyEquivalent (nerveMap A) (nerveMap A')) : Nonempty (A ≅ A') := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have hθ := eq_nerveHomotopy H h₀ h₁
  generalize homotopyTransformation H h₀ h₁ = θ at hθ
  have : ∀ j, IsIso (θ.app j) := fun j => isIso_of_isInvertibleEdge_edgeMk _
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := nerve.edgeMk (θ.app j))
      (by rw [hθ]; exact component_nerveHomotopy θ j) (hH (nerveEquiv.symm j)))
  exact ⟨NatIso.ofComponents (fun j => asIso (θ.app j)) (fun g => θ.naturality g)⟩

end InfinityCat
