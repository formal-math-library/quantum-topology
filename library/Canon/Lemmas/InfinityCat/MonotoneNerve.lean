import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.TwoCells
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Monotone maps in the homotopy 2-category of quasicategories

The nerves of partially ordered sets are objects of the homotopy 2-category of quasicategories.
A transformation between functors into such a nerve is invertible exactly when the functors
agree on elements, and adjunctions between monotone maps are the Galois connections.

## Main results

* `InfinityCat.MonotoneNerve.isIso_iff_vertexMap`
* `InfinityCat.MonotoneNerve.galoisConnection_of_adjunction`
* `InfinityCat.MonotoneNerve.adjunctionOfGaloisConnection`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.MonotoneNerve

attribute [local instance] TwoCells.homCategoryQCat

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- The functor of nerves of a monotone map. -/
abbrev monotoneMap (f : P →o Q) : nerveQCat P ⟶ nerveQCat Q :=
  nerveQCatMap f.monotone.functor

/-- The map of elements of a functor between nerves of partially ordered sets. -/
def vertexMap (f : nerveQCat P ⟶ nerveQCat Q) (x : P) : Q :=
  nerveEquiv (show (nerve Q) _⦋0⦌ from
    f.hom.app (Opposite.op ⦋0⦌) (show (nerve P) _⦋0⦌ from nerveEquiv.symm x))

/-- The map of elements of a monotone map. -/
theorem vertexMap_monotoneMap (f : P →o Q) (x : P) : vertexMap (monotoneMap f) x = f x :=
  rfl

/-- The map of elements of a composite is the composite. -/
theorem vertexMap_comp {R : Type u} [PartialOrder R] (f : nerveQCat P ⟶ nerveQCat Q)
    (g : nerveQCat Q ⟶ nerveQCat R) (x : P) :
    vertexMap (f ≫ g) x = vertexMap g (vertexMap f x) := by
  unfold vertexMap
  exact congrArg (fun y : (nerve Q) _⦋0⦌ => nerveEquiv (show (nerve R) _⦋0⦌ from
    g.hom.app (Opposite.op ⦋0⦌) y))
    (nerveEquiv.symm_apply_apply (show (nerve Q) _⦋0⦌ from
      f.hom.app (Opposite.op ⦋0⦌) (show (nerve P) _⦋0⦌ from nerveEquiv.symm x))).symm

/-- An edge of the nerve of a partially ordered set is an inequality. -/
theorem le_of_edge {a b : (nerve P) _⦋0⦌} (e : Edge a b) : nerveEquiv a ≤ nerveEquiv b :=
  leOfHom (nerve.homEquiv e)

/-- A functor between nerves of partially ordered sets is monotone. -/
theorem vertexMap_mono (f : nerveQCat P ⟶ nerveQCat Q) : Monotone (vertexMap f) :=
  fun _ _ h => le_of_edge ((nerve.edgeMk (homOfLE h)).map f.hom)

/-- A transformation between functors to the nerve of a partially ordered set is invertible
exactly when the functors agree on elements. -/
theorem isIso_iff_vertexMap {f g : nerveQCat P ⟶ nerveQCat Q} (m : f ⟶ g) :
    IsIso m ↔ ∀ x, vertexMap f x = vertexMap g x := by
  obtain ⟨h, h₀, h₁, rfl⟩ := TwoCells.exists_twoCell_eq m
  constructor
  · intro hi x
    have hh := TwoCells.isInvertibleTransformation_of_isIso_twoCell h h₀ h₁
    obtain ⟨e, -, -, -⟩ := isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
      (f' := TwoCells.componentEdge h h₀ h₁ (nerveEquiv.symm x)) rfl (hh (nerveEquiv.symm x))
    exact le_antisymm (le_of_edge (TwoCells.componentEdge h h₀ h₁ (nerveEquiv.symm x)))
      (le_of_edge e)
  · intro hx
    refine TwoCells.isIso_twoCell h h₀ h₁ fun k => ?_
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective k
    refine isInvertibleEdge_of_edge_eq
      (f := TwoCells.componentEdge h h₀ h₁ (nerveEquiv.symm x)) rfl ?_
    have key : ∀ {a b : (nerve Q) _⦋0⦌} (e : Edge a b), a = b → IsInvertibleEdge e := by
      rintro a _ e rfl
      rw [show e = Edge.id a from nerve.homEquiv.injective (Subsingleton.elim _ _)]
      exact isInvertibleEdge_id a
    exact key _ (nerveEquiv.injective (by exact hx x))

/-- A left adjoint of the nerve of a monotone map is given by a Galois connection. -/
theorem galoisConnection_of_adjunction {F : nerveQCat Q ⟶ nerveQCat P} {G : P →o Q}
    (adj : Bicategory.Adjunction F (monotoneMap G)) : GaloisConnection (vertexMap F) G := by
  obtain ⟨η, ε, -, -⟩ := adj
  obtain ⟨uh, u₀, u₁, -⟩ := TwoCells.exists_twoCell_eq η
  obtain ⟨ch, c₀, c₁, -⟩ := TwoCells.exists_twoCell_eq ε
  have hu : ∀ d, d ≤ G (vertexMap F d) := fun d => by
    have h := le_of_edge (P := Q) (TwoCells.componentEdge (f := 𝟙 _) (g := F ≫ monotoneMap G)
      uh u₀ u₁ (nerveEquiv.symm d))
    have h' : vertexMap (𝟙 _ : nerveQCat Q ⟶ nerveQCat Q) d ≤ vertexMap (F ≫ monotoneMap G) d := h
    rw [vertexMap_comp, vertexMap_monotoneMap] at h'
    exact (le_of_eq (nerveEquiv.apply_symm_apply d).symm).trans h'
  have hc : ∀ c, vertexMap F (G c) ≤ c := fun c => by
    have h := le_of_edge (P := P) (TwoCells.componentEdge (f := monotoneMap G ≫ F) (g := 𝟙 _)
      ch c₀ c₁ (nerveEquiv.symm c))
    have h' : vertexMap (monotoneMap G ≫ F) c ≤ vertexMap (𝟙 _ : nerveQCat P ⟶ nerveQCat P) c := h
    rw [vertexMap_comp, vertexMap_monotoneMap] at h'
    exact h'.trans (le_of_eq (nerveEquiv.apply_symm_apply c))
  exact fun d c => ⟨fun h => (hu d).trans (G.monotone h),
    fun h => (vertexMap_mono F h).trans (hc c)⟩

/-- The adjunction of the homotopy 2-category given by a Galois connection. -/
noncomputable def adjunctionOfGaloisConnection {F : Q →o P} {G : P →o Q}
    (gc : GaloisConnection F G) : Bicategory.Adjunction (monotoneMap F) (monotoneMap G) :=
  let a := gc.adjunction
  { unit := TwoCells.twoCell (f := 𝟙 _) (g := monotoneMap F ≫ monotoneMap G)
      (nerveHomotopy a.unit) (ι₀_nerveHomotopy a.unit) (ι₁_nerveHomotopy a.unit)
    counit := TwoCells.twoCell (f := monotoneMap G ≫ monotoneMap F) (g := 𝟙 _)
      (nerveHomotopy a.counit) (ι₀_nerveHomotopy a.counit) (ι₁_nerveHomotopy a.counit)
    left_triangle := (TwoCells.leftZigzag_twoCell_iff _ _ _ _ _ _).2
      (exists_prisms_of_adjunction a).1
    right_triangle := (TwoCells.rightZigzag_twoCell_iff _ _ _ _ _ _).2
      (exists_prisms_of_adjunction a).2 }

/-- The inclusion of `1` into `{0 < 1}`. -/
def pickTop : PUnit.{1} →o Fin 2 := ⟨fun _ => 1, fun _ _ _ => le_rfl⟩

/-- The inclusion of `0` into `{0 < 1}`. -/
def pickBot : PUnit.{1} →o Fin 2 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- The map of `{0 < 1}` to the point. -/
def collapse : Fin 2 →o PUnit.{1} := ⟨fun _ => PUnit.unit, fun _ _ _ => le_rfl⟩

/-- The projection to the point is left adjoint to the inclusion of the top element. -/
theorem collapse_pickTop : GaloisConnection collapse pickTop := fun x _ =>
  ⟨fun _ => Fin.le_last x, fun _ => le_rfl⟩

/-- The inclusion of the bottom element is left adjoint to the projection to the point. -/
theorem pickBot_collapse : GaloisConnection pickBot collapse := fun _ x =>
  ⟨fun _ => le_rfl, fun _ => Fin.zero_le x⟩

end InfinityCat.MonotoneNerve
