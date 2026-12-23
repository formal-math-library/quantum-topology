import Canon.Lemmas.InfinityCat.IdempotentTransformation
import Canon.Lemmas.InfinityCat.Monadicity.Transfer

/-!
# A criterion for reflections

Let `η` be a transformation from the identity of a quasicategory to a map with values in a set `P`
of objects.  If some maps invert `η`, and together detect the invertible edges between objects in
`P`, then `η` is the unit of an adjunction with the inclusion of the full subcategory on `P`.

## Main results

* `InfinityCat.exists_adjunction_fullSubcomplex_of_conservative`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The inclusion of a full simplicial subset reflects invertible edges. -/
theorem isInvertibleEdge_of_map_fullSubcomplex_ι {X : SSet.{u}} {P : Set (X _⦋0⦌)}
    {x y : (fullSubcomplex X P : SSet.{u}) _⦋0⦌} {e : Edge x y}
    (he : IsInvertibleEdge (e.map (fullSubcomplex X P).ι)) : IsInvertibleEdge e :=
  isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl (isInvertibleEdge_fullSubcomplex _
    (isInvertibleEdge_of_edge_eq (f := e.map (fullSubcomplex X P).ι) rfl he))

/-- **Reflections.** A transformation `η` from the identity to a map with values in `P` is the unit
of an adjunction with the inclusion of the full subcategory on `P` if some maps `G i` invert it and
together detect the invertible edges between objects in `P`. -/
theorem exists_adjunction_fullSubcomplex_of_conservative {C : SSet.QCat.{u}} {P : Set (C.obj _⦋0⦌)}
    [Quasicategory (fullSubcomplex C.obj P : SSet.{u})] (η : C.obj ⊗ Δ[1] ⟶ C.obj)
    (η₀ : ι₀ ≫ η = 𝟙 C.obj) (hη : ∀ x, (ι₁ ≫ η).app _ x ∈ P) {ι : Type*} {Y : ι → SSet.{u}}
    [∀ i, Quasicategory (Y i)] (G : ∀ i, C.obj ⟶ Y i)
    (hG : ∀ x i, IsInvertibleEdge
      ((Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η))).map (G i)))
    (hP : ∀ ⦃x y : C.obj _⦋0⦌⦄ (e : Edge x y), x ∈ P → y ∈ P →
      (∀ i, IsInvertibleEdge (e.map (G i))) → IsInvertibleEdge e) :
    ∃ (F : C ⟶ ⟨fullSubcomplex C.obj P, inferInstance⟩)
      (adj : Adjunction F (ObjectProperty.homMk (fullSubcomplex C.obj P).ι)),
      adj.unit = η ∧ IsInvertibleTransformation adj.counit := by
  have := C.property
  let L := ι₁ ≫ η
  let c (x : C.obj _⦋0⦌) : Edge x (L.app _ x) :=
    Edge.mk (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η))
      ((δ_one_component _ _).trans (by rw [η₀]; rfl)) (δ_zero_component _ _)
  have hc (x) (i) : IsInvertibleEdge ((c x).map (G i)) :=
    isInvertibleEdge_of_edge_eq (f := (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 _) ≫ η))).map (G i))
      rfl (hG x i)
  have hL (i) : AreNaturallyEquivalent (G i) (L ≫ G i) :=
    ⟨η ≫ G i, by rw [← Category.assoc, η₀, Category.id_comp], (Category.assoc _ _ _).symm,
      fun x => isInvertibleEdge_of_edge_eq (f := (c x).map (G i)) rfl (hc x i)⟩
  obtain ⟨F, adj, -, hu, hF⟩ := exists_adjunction_fullSubcomplex_of_idempotent (P := P) L η η₀ rfl
    hη (fun x hx => isInvertibleEdge_of_edge_eq (f := c x) rfl (hP _ hx (hη x) (hc x)))
    fun x => isInvertibleEdge_of_edge_eq (f := (c x).map L) rfl (hP _ (hη x) (hη _) fun i =>
      (isInvertibleEdge_map_iff_of_areNaturallyEquivalent (hL i) (c x)).1 (hc x i))
  exact ⟨F, adj, hu, hF⟩

end InfinityCat
