import Canon.Lemmas.SSet.KanHomotopy
import Canon.Other.Proofs.HigherCategory.PresentableQuasicategory

/-!
# Weak equivalences of simplicial sets and injective fibrations of diagrams

Two maps to a Kan complex are homotopic exactly when they lie in one connected component of the
simplicial set of maps.  So a map of simplicial sets induces bijections of the components of the
simplicial sets of maps to Kan complexes exactly when it induces bijections of homotopy classes of
these maps.  The injective fibrations of diagrams of simplicial sets, defined by lifting against
the monomorphisms that are such weak equivalences at each index, are the same for the two.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open SSet.KanHomotopy

namespace Published3.Links.InjectiveFibration

variable {X Y Z : SSet.{u}}

/-- Every vertex of the simplicial set of maps is the vertex of a map. -/
theorem funVertex_surjective : Function.Surjective (funVertex (X := X) (Y := Z)) := by
  intro v
  refine ⟨lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫ uncurry (yonedaEquiv.symm v), ?_⟩
  have h : fst X Δ[0] ≫ lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [funVertex, ← Category.assoc, h, Category.id_comp, curry_uncurry, Equiv.apply_symm_apply]

/-- Two vertices of a Kan complex lie in one connected component exactly when an edge joins
them. -/
theorem mk_eq_mk_iff_nonempty_edge [KanComplex Z] (x y : Z _⦋0⦌) :
    π₀.mk x = π₀.mk y ↔ Nonempty (Edge x y) :=
  (π₀.mk_eq_mk_iff x y).trans (Equivalence.eqvGen_iff
    ⟨fun x ↦ ⟨Edge.id x⟩, fun ⟨e⟩ ↦ exists_edge_symm e, fun ⟨e⟩ ⟨e'⟩ ↦ exists_edge_trans e e'⟩)

/-- Two maps to a Kan complex are homotopic exactly when they lie in one connected component of the
simplicial set of maps. -/
theorem mk_funVertex_eq_iff [KanComplex Z] (f g : X ⟶ Z) :
    π₀.mk (funVertex f) = π₀.mk (funVertex g) ↔ Nonempty (Homotopy f g) :=
  (mk_eq_mk_iff_nonempty_edge _ _).trans
    ⟨fun ⟨e⟩ ↦ ⟨homotopyOfFunEdge e⟩, fun ⟨H⟩ ↦ ⟨homotopyEdge H⟩⟩

/-- Precomposition with `f` takes the vertex of a map `h` to the vertex of `f ≫ h`. -/
theorem pre_funVertex (f : X ⟶ Y) (h : Y ⟶ Z) :
    ((MonoidalClosed.pre f).app Z).app _ (funVertex h) = funVertex (f ≫ h) := by
  rw [funVertex, ← SSet.yonedaEquiv_comp, curry_pre_app]
  rfl

/-- A map of simplicial sets is a weak equivalence in the one sense exactly when it is one in the
other. -/
theorem isWeakEquivalence_iff (f : X ⟶ Y) :
    Canon.IsWeakEquivalence f ↔ SSet.weakEquivalences f := by
  refine forall_congr' fun Z ↦ forall_congr' fun hZ ↦ ?_
  have hmap (h : Y ⟶ Z) : mapπ₀ ((MonoidalClosed.pre f).app Z) (π₀.mk (funVertex h)) =
      π₀.mk (funVertex (f ≫ h)) := by rw [mapπ₀_mk, pre_funVertex]
  constructor
  · intro hf
    refine ⟨fun g ↦ ?_, fun h h' H ↦ ?_⟩
    · obtain ⟨c, hc⟩ := hf.2 (π₀.mk (funVertex g))
      obtain ⟨v, rfl⟩ := c.mk_surjective
      obtain ⟨h, rfl⟩ := funVertex_surjective v
      exact ⟨h, (mk_funVertex_eq_iff _ _).1 ((hmap h).symm.trans hc)⟩
    · refine (mk_funVertex_eq_iff _ _).1 (hf.1 ?_)
      rw [hmap, hmap]
      exact (mk_funVertex_eq_iff _ _).2 H
  · rintro ⟨hs, hi⟩
    refine ⟨fun c c' hcc ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := c.mk_surjective
      obtain ⟨h, rfl⟩ := funVertex_surjective v
      obtain ⟨v', rfl⟩ := c'.mk_surjective
      obtain ⟨h', rfl⟩ := funVertex_surjective v'
      rw [hmap, hmap] at hcc
      exact (mk_funVertex_eq_iff _ _).2 (hi _ _ ((mk_funVertex_eq_iff _ _).1 hcc))
    · obtain ⟨v, rfl⟩ := c.mk_surjective
      obtain ⟨g, rfl⟩ := funVertex_surjective v
      obtain ⟨h, hh⟩ := hs g
      exact ⟨π₀.mk (funVertex h), (hmap h).trans ((mk_funVertex_eq_iff _ _).2 hh)⟩

/-- A map of diagrams of simplicial sets is an injective fibration in the one sense exactly when it
is one in the other. -/
theorem isInjectiveFibration_iff {J : Type} [SmallCategory J] {E B : J ⥤ SSet.{u}} (p : E ⟶ B) :
    Canon.IsInjectiveFibration p ↔ SimplicialPresheaf.injectiveFibrations J p := by
  have h : ∀ {A A' : J ⥤ SSet.{u}} (i : A ⟶ A'), Mono i ∧ Canon.IsLevelwiseWeakEquivalence i ↔
      (SimplicialPresheaf.injectiveCofibrations J ⊓
        SimplicialPresheaf.injectiveWeakEquivalences J) i := fun i ↦
    and_congr (NatTrans.mono_iff_mono_app i) (forall_congr' fun j ↦ isWeakEquivalence_iff _)
  exact ⟨fun hp A A' i hi ↦ hp i ((h i).2 hi).1 ((h i).2 hi).2,
    fun hp A A' i hi hw ↦ hp i ((h i).1 ⟨hi, hw⟩)⟩

end Published3.Links.InjectiveFibration
