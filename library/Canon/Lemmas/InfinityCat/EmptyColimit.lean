import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.Slice

/-!
# Colimits of diagrams without vertices

A colimit of a diagram indexed by a simplicial set without vertices is an initial object.

* `InfinityCat.IsColimitCocone.nonempty_edge_of_isEmpty`: the vertex of a colimit cocone on a
  diagram without vertices has an edge to every vertex.
* `InfinityCat.isColimitCocone_of_subsingleton_hom`: in a simplicial set that receives at most
  one map from each simplicial set, every cocone is a colimit cocone.
* `InfinityCat.hasColimitsOfShape_fibre_nerveMap_π_iff_of_isEmpty`: a fibre of the nerve of a
  category of elements has colimits of a shape without vertices exactly when it is a point.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K C : SSet.{u}}

/-- The vertex of a colimit cocone on a diagram without vertices is joined by an edge to every
vertex. -/
theorem IsColimitCocone.nonempty_edge_of_isEmpty [IsEmpty (K _⦋0⦌)] {h : K ⊗ Δ[1] ⟶ C}
    {x : C _⦋0⦌} (hh : IsColimitCocone h x) (y : C _⦋0⦌) : Nonempty (Edge x y) := by
  obtain ⟨hx, hs⟩ := hh
  have hy : ι₁ ≫ h = const y := hom_ext_of_isEmpty_vertex _ _
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one (altSlice.coconeVertex h x hx)
    (altSlice.coconeVertex h y hy)
  obtain ⟨e⟩ := (boundary_one_extension_iff σ).1 (hs 0 σ h₀)
  rw [h₀, h₁] at e
  have e' := e.map (altSlice.proj (ι₀ ≫ h))
  have px : (altSlice.proj (ι₀ ≫ h)).app _ (altSlice.coconeVertex h x hx) = x :=
    yonedaEquiv_const x
  have py : (altSlice.proj (ι₀ ≫ h)).app _ (altSlice.coconeVertex h y hy) = y :=
    yonedaEquiv_const y
  rw [px, py] at e'
  exact ⟨e'⟩

/-- In a simplicial set that receives at most one map from each simplicial set, every cocone
is a colimit cocone, with any vertex. -/
theorem isColimitCocone_of_subsingleton_hom (hC : ∀ (X : SSet.{u}) (f g : X ⟶ C), f = g)
    (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) : IsColimitCocone h x := by
  refine ⟨hC _ _ _, fun n σ _ => ?_⟩
  refine ⟨yonedaEquiv.symm ⟨⟨const x, const x⟩, hC _ _ _, hC _ _ _⟩, ?_⟩
  ext m a
  exact altSlice.obj_ext (hC _ _ _) (hC _ _ _)

variable {B : Type u} [Category.{v} B] (F : B ⥤ Type u)

/-- A fibre of the nerve of a category of elements over an object at which the functor has at
most one element receives at most one map from each simplicial set. -/
theorem fibreElements_hom_subsingleton (b : B) [Subsingleton (F.obj b)] {X : SSet.{max u v}}
    (f g : X ⟶
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v})) :
    f = g :=
  fibreElements_hom_ext F fun _ _ => Subsingleton.elim _ _

/-- If a cocone on a diagram without vertices, in the fibre over `b` of the nerve of a category
of elements, is a colimit cocone, then the functor has exactly one element at `b`. -/
theorem IsColimitCocone.subsingleton_of_isEmpty_fibre_nerveMap_π (b : B) {K : SSet.{max u v}}
    [IsEmpty (K _⦋0⦌)]
    {h : K ⊗ Δ[1] ⟶ (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) :
      SSet.{max u v})}
    {x : (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) _⦋0⦌}
    (hh : IsColimitCocone h x) : Subsingleton (F.obj b) := by
  have key : ∀ y, y = x := fun y => by
    obtain ⟨e⟩ := hh.nonempty_edge_of_isEmpty y
    exact (e.tgt_eq.symm.trans (δ_one_eq_δ_zero_fibre_nerveMap_π F b e.edge).symm).trans e.src_eq
  refine ⟨fun a a' => (fibreElementsEquiv F b (op ⦋0⦌)).symm.injective ?_⟩
  exact (key _).trans (key _).symm

/-- A fibre of the nerve of a category of elements has colimits of a shape without vertices
exactly when the functor has exactly one element at the object under the fibre: the fibre has
no edges between distinct vertices, so it has an initial object only when it is a point. -/
theorem hasColimitsOfShape_fibre_nerveMap_π_iff_of_isEmpty (b : B) (K : SSet.{max u v})
    [IsEmpty (K _⦋0⦌)] :
    HasColimitsOfShape K
        (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v}) ↔
      Nonempty (Unique (F.obj b)) := by
  constructor
  · intro hK
    obtain ⟨p⟩ := nonempty_hom_of_isEmpty (X := K)
      (fibre (nerveMap (CategoryOfElements.π F)) (nerveEquiv.symm b) : SSet.{max u v})
    obtain ⟨h, x, -, hh⟩ := hK p
    have := hh.subsingleton_of_isEmpty_fibre_nerveMap_π F b
    exact ⟨⟨⟨fibreElementsEquiv F b (op ⦋0⦌) x⟩, fun _ => Subsingleton.elim _ _⟩⟩
  · rintro ⟨hu⟩ p
    refine ⟨fst _ _ ≫ p, (fibreElementsEquiv F b (op ⦋0⦌)).symm default, ?_, ?_⟩
    · rw [← Category.assoc, ι₀_fst, Category.id_comp]
    · exact isColimitCocone_of_subsingleton_hom
        (fun _ f g => fibreElements_hom_subsingleton F b f g) _ _

end InfinityCat
