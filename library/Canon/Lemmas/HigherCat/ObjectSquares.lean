import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.SegalPasting
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete
import Canon.Lemmas.HigherCat.VertexPowerSegal

/-!
# Fully faithful maps of simplicial spaces, in all degrees

A simplicial space whose levels need not be Kan complexes presents an `∞`-category when it satisfies
the Segal condition up to homotopy.  A map of simplicial spaces is fully faithful in degree `a` when
the `a`-simplices of its source are, up to homotopy, those of its target with objects of the source
at their vertices.

## Main definitions

* `HigherCat.HasSegalSquares X`: the Segal condition up to homotopy.
* `HigherCat.toVertexObjects X`: the objects at the vertices of the simplices.
* `HigherCat.IsFullyFaithfulAt φ a`: full faithfulness in degree `a`.

## Main results

* `HigherCat.hasSegalSquares_of_forall_one`
* `HigherCat.isFullyFaithfulAt_of_isWeakEquivalence`
* `HigherCat.IsFullyFaithfulAt.comp_iff`
-/

universe u

open CategoryTheory Simplicial Opposite
open CobordismSingularities.Pullback (isHomotopyPullback_iff_of_isWeakEquivalence_right
  isHomotopyPullback_paste_iff)

namespace HigherCat

variable {X Y Z X' Y' : SimplicialObject SSet.{u}} {φ : X ⟶ Y}

/-- Simplicial spaces have functorial replacements with Kan complexes as levels. -/
theorem exists_functor_isWeakEquivalence_levels :
    ∃ (R : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u}) (ι : 𝟭 _ ⟶ R),
      (∀ X a, SSet.KanComplex ((R.obj X).obj a)) ∧ ∀ X a, IsWeakEquivalence ((ι.app X).app a) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  exact ⟨(Functor.whiskeringRight _ _ _).obj R, (Functor.whiskeringRight _ _ _).map η,
    fun _ _ => hR _, fun _ _ => hη _⟩

/-! ### The Segal condition -/

/-- The Segal condition for a simplicial space whose levels need not be Kan complexes. -/
def HasSegalSquares (X : SimplicialObject SSet.{u}) : Prop :=
  ∀ m n : ℕ, IsHomotopyPullback
    (X.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
    (X.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
    (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)

/-- The Segal squares are invariant under levelwise weak homotopy equivalences. -/
theorem isHomotopyPullback_subinterval_iff (hφ : ∀ a, IsWeakEquivalence (φ.app a)) (m n : ℕ) :
    IsHomotopyPullback
      (X.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
      (X.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) ↔
    IsHomotopyPullback
      (Y.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
      (Y.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
      (Y.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) :=
  isHomotopyPullback_iff_of_isWeakEquivalence (hφ _) (hφ _) (hφ _) (hφ _) (φ.naturality _)
    (φ.naturality _) (φ.naturality _) (φ.naturality _) (map_subinterval_comp_map_const X m n)
    (map_subinterval_comp_map_const Y m n)

/-- The Segal condition is invariant under levelwise weak homotopy equivalences. -/
theorem hasSegalSquares_iff_of_isWeakEquivalence (hφ : ∀ a, IsWeakEquivalence (φ.app a)) :
    HasSegalSquares X ↔ HasSegalSquares Y :=
  forall₂_congr (isHomotopyPullback_subinterval_iff hφ)

/-- The Segal condition follows from its cases `(m, 1)`. -/
theorem hasSegalSquares_of_forall_one (h : ∀ m : ℕ, IsHomotopyPullback
      (X.map (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).op)
      (X.map (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)) : HasSegalSquares X := by
  obtain ⟨R, ι, hR, hι⟩ := exists_functor_isWeakEquivalence_levels.{u}
  exact (hasSegalSquares_iff_of_isWeakEquivalence (hι X)).2
    (isHomotopyPullback_subinterval_of_forall_one _ (fun m => hR X _) fun m =>
      (isHomotopyPullback_subinterval_iff (hι X) m 1).1 (h m))

/-! ### Full faithfulness -/

/-- The objects at the vertices of the simplices of a simplicial space. -/
def toVertexObjects (X : SimplicialObject SSet.{u}) : X ⟶ vertexPower.flip.obj (X _⦋0⦌) where
  app a := vertexPower.lift a fun v => X.map (SimplexCategory.const ⦋0⦌ a.unop v).op
  naturality a a' θ := vertexPower.hom_ext fun v => by
    rw [Category.assoc, Category.assoc, vertexPower.flip_obj_map_π, vertexPower.lift_π,
      vertexPower.lift_π, ← X.map_comp]
    exact congrArg (fun t => X.map t.op) (SimplexCategory.const_comp _ _ _)

/-- The objects at the vertices are natural. -/
theorem toVertexObjects_naturality (φ : X ⟶ Y) (a : SimplexCategoryᵒᵖ) :
    φ.app a ≫ (toVertexObjects Y).app a =
      (toVertexObjects X).app a ≫ (vertexPower.obj a).map (φ.app (op ⦋0⦌)) :=
  vertexPower.hom_ext fun v => (φ.naturality (SimplexCategory.const ⦋0⦌ a.unop v).op).symm

/-- A map of simplicial spaces is fully faithful in degree `a` when the `a`-simplices of its source
are, up to homotopy, those of its target with objects of the source at their vertices. -/
def IsFullyFaithfulAt (φ : X ⟶ Y) (a : SimplexCategoryᵒᵖ) : Prop :=
  IsHomotopyPullback (φ.app a) ((toVertexObjects X).app a) ((toVertexObjects Y).app a)
    ((vertexPower.obj a).map (φ.app (op ⦋0⦌)))

/-- Powers of weak homotopy equivalences are weak homotopy equivalences. -/
theorem isWeakEquivalence_vertexPower_map {A B : SSet.{u}} {f : A ⟶ B} (hf : IsWeakEquivalence f)
    (a : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((vertexPower.obj a).map f) := by
  induction a using Opposite.rec with
  | _ a =>
  induction a using SimplexCategory.rec with
  | _ n =>
  induction n with
  | zero =>
    have e : (vertexPower.obj (op ⦋0⦌)).map f ≫ (vertexPowerZeroIso B).hom =
      (vertexPowerZeroIso A).hom ≫ f := rfl
    exact .of_comp_right (isWeakEquivalence_of_isIso _)
      (e ▸ (isWeakEquivalence_of_isIso _).comp hf)
  | succ n ih =>
    have e : (vertexPower.obj (op ⦋n + 1⦌)).map f ≫ (vertexPowerSuccIso n B).hom =
      (vertexPowerSuccIso n A).hom ≫ MonoidalCategoryStruct.whiskerRight f _ ≫
        MonoidalCategoryStruct.whiskerLeft _ ((vertexPower.obj (op ⦋n⦌)).map f) := rfl
    exact .of_comp_right (isWeakEquivalence_of_isIso _)
      (e ▸ (isWeakEquivalence_of_isIso _).comp ((hf.tensor_right _).comp (ih.tensor_left _)))

/-- Levelwise weak homotopy equivalences are fully faithful in all degrees. -/
theorem isFullyFaithfulAt_of_isWeakEquivalence (hφ : ∀ a, IsWeakEquivalence (φ.app a))
    (a : SimplexCategoryᵒᵖ) : IsFullyFaithfulAt φ a :=
  (isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
    (isWeakEquivalence_vertexPower_map (hφ _) a)).2 ⟨toVertexObjects_naturality φ a, hφ a⟩

/-- Full faithfulness of a map followed by a fully faithful one. -/
theorem IsFullyFaithfulAt.comp_iff {ψ : Y ⟶ Z} {a : SimplexCategoryᵒᵖ}
    (hψ : IsFullyFaithfulAt ψ a) : IsFullyFaithfulAt (φ ≫ ψ) a ↔ IsFullyFaithfulAt φ a := by
  have h := isHomotopyPullback_paste_iff hψ (toVertexObjects_naturality φ a)
  rw [← Functor.map_comp] at h
  exact h.symm

/-- Full faithfulness is invariant under levelwise weak homotopy equivalences. -/
theorem isFullyFaithfulAt_iff_of_isWeakEquivalence {φ' : X' ⟶ Y'} {α : X ⟶ X'} {β : Y ⟶ Y'}
    (w : φ ≫ β = α ≫ φ') (hα : ∀ a, IsWeakEquivalence (α.app a))
    (hβ : ∀ a, IsWeakEquivalence (β.app a)) (a : SimplexCategoryᵒᵖ) :
    IsFullyFaithfulAt φ a ↔ IsFullyFaithfulAt φ' a := by
  have w₀ : ∀ a, φ.app a ≫ β.app a = α.app a ≫ φ'.app a := NatTrans.congr_app w
  refine isHomotopyPullback_iff_of_isWeakEquivalence (hα a) (hβ a)
    (isWeakEquivalence_vertexPower_map (hα _) a) (isWeakEquivalence_vertexPower_map (hβ _) a)
    (w₀ a) (toVertexObjects_naturality α a).symm (toVertexObjects_naturality β a).symm ?_
    (toVertexObjects_naturality φ a) (toVertexObjects_naturality φ' a)
  rw [← Functor.map_comp, ← Functor.map_comp, w₀]

end HigherCat
