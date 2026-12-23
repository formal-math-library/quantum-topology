import Canon.Lemmas.InfinityCat.HoEquivalence
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Homotopy classes of edges in a product, and along an equivalence

A vertex, an edge or a homotopy of edges in a product of simplicial sets is a family of these in
the factors.  If the map into a product given by some functors is an equivalence of
quasicategories, then its source has, up to invertible edges, every family of objects, and its
morphisms in the homotopy category are the families of morphisms between the values.

## Main results

* `InfinityCat.Operators.homMk_eq_of_pi`: edges of a product are homotopic componentwise.
* `InfinityCat.Operators.exists_lift_family_of_isEquivalence`: objects.
* `InfinityCat.Operators.exists_edge_family_of_isEquivalence`: existence for morphisms.
* `InfinityCat.Operators.homMk_eq_of_isEquivalence`: uniqueness for morphisms.
-/

universe u

open CategoryTheory SSet Simplicial Limits Opposite

namespace InfinityCat

namespace Operators

/-- An equality of classes of edges passes to edges with the same simplices. -/
theorem homMk_eq_of_edge_eq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {e f : Edge x y}
    {e' f' : Edge x' y'} (he : e.edge = e'.edge) (hf : f.edge = f'.edge)
    (h : Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk f.toTruncated) :
    Truncated.HomotopyCategory.homMk e'.toTruncated =
      Truncated.HomotopyCategory.homMk f'.toTruncated := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ he).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ he).trans e'.tgt_eq)
  obtain rfl := SSet.Edge.ext he
  obtain rfl := SSet.Edge.ext hf
  exact h

section

variable {I : Type} {Z : I → SSet.{u}}

/-- A family of simplices is a simplex of the product. -/
noncomputable def piSimplex {n : ℕ} (s : ∀ i, (Z i) _⦋n⦌) : (∏ᶜ Z) _⦋n⦌ :=
  SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (s i))

@[simp]
theorem π_piSimplex {n : ℕ} (s : ∀ i, (Z i) _⦋n⦌) (i : I) :
    (Pi.π Z i).app _ (piSimplex s) = s i := by
  rw [piSimplex, ← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]

/-- Simplices of a product with the same components are equal. -/
theorem piSimplex_ext {n : ℕ} {x y : (∏ᶜ Z) _⦋n⦌}
    (h : ∀ i, (Pi.π Z i).app _ x = (Pi.π Z i).app _ y) : x = y := by
  refine SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun i => SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact h i

/-- A family of edges is an edge of the product. -/
theorem exists_pi_edge {x y : (∏ᶜ Z) _⦋0⦌}
    (e : ∀ i, Edge ((Pi.π Z i).app _ x) ((Pi.π Z i).app _ y)) :
    ∃ E : Edge x y, ∀ i, E.map (Pi.π Z i) = e i := by
  refine ⟨Edge.mk (piSimplex fun i => (e i).edge) (piSimplex_ext fun i => ?_)
    (piSimplex_ext fun i => ?_), fun i => Edge.ext (π_piSimplex _ i)⟩
  · rw [δ_naturality_apply, π_piSimplex]
    exact (e i).src_eq
  · rw [δ_naturality_apply, π_piSimplex]
    exact (e i).tgt_eq

/-- Edges of a product that are homotopic in every factor are homotopic. -/
theorem homMk_eq_of_pi [Quasicategory (∏ᶜ Z)] [∀ i, Quasicategory (Z i)] {x y : (∏ᶜ Z) _⦋0⦌}
    {e e' : Edge x y}
    (h : ∀ i, Truncated.HomotopyCategory.homMk (e.map (Pi.π Z i)).toTruncated =
      Truncated.HomotopyCategory.homMk (e'.map (Pi.π Z i)).toTruncated) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  have s : ∀ i, Edge.CompStruct (e.map (Pi.π Z i)) (Edge.id _) (e'.map (Pi.π Z i)) := fun i =>
    ((TwoCells.nonempty_compStruct_iff _ _ _).2
      ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
        ((Category.comp_id _).trans (h i)))).some
  have t : Edge.CompStruct e (Edge.id y) e' := Edge.CompStruct.mk
    (piSimplex fun i => (s i).simplex)
    (piSimplex_ext fun i => by rw [δ_naturality_apply, π_piSimplex]; exact (s i).d₂)
    (piSimplex_ext fun i => by
      rw [δ_naturality_apply, π_piSimplex]
      exact (s i).d₀.trans (σ_naturality_apply _ _ _).symm)
    (piSimplex_ext fun i => by rw [δ_naturality_apply, π_piSimplex]; exact (s i).d₁)
  exact ((Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm)).trans
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩)

end

section

variable {Y : SSet.{u}} {I : Type} {Z : SSet.{u}} {F : I → (Y ⟶ Z)}

theorem π_app_lift_app (i : I) (v : Y _⦋0⦌) :
    (Pi.π (fun _ : I => Z) i).app _ ((Pi.lift F).app _ v) = (F i).app _ v := by
  exact congrArg (fun G : Y ⟶ Z => G.app _ v) (Pi.lift_π F i)

/-- Every family of objects is, up to invertible edges, the family of values of an object. -/
theorem exists_lift_family_of_isEquivalence [Quasicategory Z]
    (hF : IsEquivalence (Pi.lift F)) (z : I → Z _⦋0⦌) :
    ∃ y : Y _⦋0⦌, ∀ i, ∃ e : Edge ((F i).app _ y) (z i),
      IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  have := hF.1
  have := hF.2.1
  have := isEquivalence_hoFunctor_map hF
  let w : ((truncation 2).obj (∏ᶜ fun _ : I => Z)).HomotopyCategory :=
    Truncated.HomotopyCategory.mk (piSimplex z)
  obtain ⟨y', ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := (hoFunctor.map (Pi.lift F)).toFunctor) w
  obtain ⟨y, rfl⟩ : ∃ y : Y _⦋0⦌, Truncated.HomotopyCategory.mk y = y' :=
    Truncated.HomotopyCategory.mk_surjective y'
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (x := (Pi.lift F).app _ y) (y := piSimplex z) j.hom
  let d := fun i => e.map (Pi.π (fun _ : I => Z) i)
  refine ⟨y, fun i => ⟨Edge.mk (d i).edge ((d i).src_eq.trans (π_app_lift_app i y))
    ((d i).tgt_eq.trans (π_piSimplex z i)), ?_⟩⟩
  have hi : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := by
    rw [he]; exact j.isIso_hom
  have hd : IsIso (Truncated.HomotopyCategory.homMk (d i).toTruncated) :=
    ((Truncated.mapHomotopyCategory ((truncation 2).map (Pi.π (fun _ : I => Z) i))).mapIso
      (asIso (Truncated.HomotopyCategory.homMk e.toTruncated))).isIso_hom
  exact (isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_isIso_homMk (d i)).2 hd)

/-- Edges between the values come, up to homotopy, from one edge. -/
theorem exists_edge_family_of_isEquivalence [Quasicategory Z] [Quasicategory Y]
    (hF : IsEquivalence (Pi.lift F)) {x y : Y _⦋0⦌}
    (e : ∀ i, Edge ((F i).app _ x) ((F i).app _ y)) :
    ∃ E : Edge x y, ∀ i, Truncated.HomotopyCategory.homMk (E.map (F i)).toTruncated =
      Truncated.HomotopyCategory.homMk (e i).toTruncated := by
  have := hF.2.1
  have := isEquivalence_hoFunctor_map hF
  have hπ : ∀ (i : I) (v : Y _⦋0⦌),
      (Pi.π (fun _ : I => Z) i).app _ ((Pi.lift F).app _ v) = (F i).app _ v := π_app_lift_app
  obtain ⟨D, hD⟩ := exists_pi_edge (Z := fun _ : I => Z) (x := (Pi.lift F).app _ x)
    (y := (Pi.lift F).app _ y)
    fun i => Edge.mk (e i).edge ((e i).src_eq.trans (hπ i x).symm)
      ((e i).tgt_eq.trans (hπ i y).symm)
  let G := Truncated.mapHomotopyCategory ((truncation 2).map (Pi.lift F))
  have : G.IsEquivalence := isEquivalence_hoFunctor_map hF
  let d : G.obj (Truncated.HomotopyCategory.mk x) ⟶ G.obj (Truncated.HomotopyCategory.mk y) :=
    Truncated.HomotopyCategory.homMk D.toTruncated
  obtain ⟨m, hm⟩ := G.map_surjective d
  obtain ⟨E, rfl⟩ := TwoCells.exists_homMk_eq m
  refine ⟨E, fun i => ?_⟩
  have h₁ : Truncated.HomotopyCategory.homMk ((E.map (Pi.lift F)).map
      (Pi.π (fun _ : I => Z) i)).toTruncated =
      Truncated.HomotopyCategory.homMk (D.map (Pi.π (fun _ : I => Z) i)).toTruncated :=
    congrArg (fun t => (Truncated.mapHomotopyCategory
      ((truncation 2).map (Pi.π (fun _ : I => Z) i))).map t) hm
  exact homMk_eq_of_edge_eq (e := (E.map (Pi.lift F)).map (Pi.π (fun _ : I => Z) i))
    (f := D.map (Pi.π (fun _ : I => Z) i)) (e' := E.map (F i)) (f' := e i)
    (congrArg (fun (G : Y ⟶ Z) => G.app _ E.edge) (Pi.lift_π F i))
    ((congrArg Edge.edge (hD i)).trans rfl) h₁

/-- Edges with homotopic values are homotopic. -/
theorem homMk_eq_of_isEquivalence [Quasicategory Z] [Quasicategory Y]
    (hF : IsEquivalence (Pi.lift F)) {x y : Y _⦋0⦌} {E E' : Edge x y}
    (h : ∀ i, Truncated.HomotopyCategory.homMk (E.map (F i)).toTruncated =
      Truncated.HomotopyCategory.homMk (E'.map (F i)).toTruncated) :
    Truncated.HomotopyCategory.homMk E.toTruncated =
      Truncated.HomotopyCategory.homMk E'.toTruncated := by
  have := hF.2.1
  let G := Truncated.mapHomotopyCategory ((truncation 2).map (Pi.lift F))
  have : G.IsEquivalence := isEquivalence_hoFunctor_map hF
  refine G.map_injective ?_
  have e : ∀ (i : I) (e : Edge x y), (e.map (F i)).edge =
      ((e.map (Pi.lift F)).map (Pi.π (fun _ : I => Z) i)).edge := fun i e =>
    (congrArg (fun H : Y ⟶ Z => H.app _ e.edge) (Pi.lift_π F i)).symm
  exact homMk_eq_of_pi (Z := fun _ : I => Z) (e := E.map (Pi.lift F)) (e' := E'.map (Pi.lift F))
    fun i => homMk_eq_of_edge_eq (e i E) (e i E') (h i)

end

end Operators

end InfinityCat
