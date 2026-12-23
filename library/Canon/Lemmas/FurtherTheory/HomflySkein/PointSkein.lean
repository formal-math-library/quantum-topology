/-
The framed HOMFLY-PT skein category of all framed point sets of the square, over a commutative
ring.
-/
import Canon.Lemmas.FurtherTheory.HomflySkein.CubeInsertion
import Canon.Lemmas.FurtherTheory.HomflySkein.PlacedRelations
import Mathlib.CategoryTheory.Quotient.Linear

/-!
# The skein category of all framed point sets

Two combinations of framed tangles between framed point sets are identified when they differ by
skein relations: combinations of framed tangles that agree outside an embedded cube and form one of
the three local relations inside it.  This is a linear category over every commutative ring.

## Main definitions

* `FurtherTheory.HomflySkein.CubeRelation`: the skein relations.
* `FurtherTheory.HomflySkein.PointSkein`: the skein category of all framed point sets.
* `FurtherTheory.HomflySkein.pointClass`: the class of a framed tangle.
-/

open CategoryTheory MonoidalCategory TangleB RibbonGraphB

universe w

noncomputable section

namespace FurtherTheory.HomflySkein

attribute [local instance] DefectTQFT.PointCategory.rightRigid

variable {R : Type w} [CommRing R] (x v : Rˣ) (z δ : R)

/-- The skein relations: the combinations of framed tangles that agree outside an embedded cube and
are inside it the framed tangles of one of the three local relations, with its coefficients. -/
inductive CubeRelation : ∀ {A B : FreeLinear R PointTangles}, (A ⟶ B) → Prop
  | mk {A B : FreeLinear R PointTangles} {u w : List Bool} {n : ℕ} {c : Fin n → R}
      {t : Fin n → (FT.of u ⟶ FT.of w)} {T : Fin n → (A.obj ⟶ B.obj)}
      (h : LocalRelation x v z δ c t) (hT : IsInserted t T) :
      CubeRelation (∑ i, c i • FreeLinear.single (T i) : A ⟶ B)

/-- Two combinations of framed tangles are identified when their difference is a combination of
skein relations. -/
def pointSkeinRel : HomRel (FreeLinear R PointTangles) := fun A B f g =>
  f - g ∈ Submodule.span R {h : A ⟶ B | CubeRelation x v z δ h}

variable {x v z δ} {A A' B B' : FreeLinear R PointTangles}

/-- The skein relations are kept by stacking on a combination of framed tangles. -/
theorem comp_mem_span_cubeRelation (f : A' ⟶ A) {g : A ⟶ B}
    (hg : g ∈ Submodule.span R {h : A ⟶ B | CubeRelation x v z δ h}) :
    f ≫ g ∈ Submodule.span R {h : A' ⟶ B | CubeRelation x v z δ h} := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    induction f using FreeLinear.hom_induction with
    | zero => rw [Limits.zero_comp]; exact zero_mem _
    | add f f' h h' => rw [Preadditive.add_comp]; exact add_mem h h'
    | smul r f h => rw [Linear.smul_comp]; exact Submodule.smul_mem _ r h
    | hsingle a =>
      obtain ⟨h, hT⟩ := hg
      refine Submodule.subset_span ?_
      rw [Preadditive.comp_sum]
      simp only [Linear.comp_smul, FreeLinear.single_comp_single]
      exact .mk h (hT.comp_left a)
  | zero => rw [Limits.comp_zero]; exact zero_mem _
  | add g g' _ _ h h' => rw [Preadditive.comp_add]; exact add_mem h h'
  | smul r g _ h => rw [Linear.comp_smul]; exact Submodule.smul_mem _ r h

/-- The skein relations are kept by stacking a combination of framed tangles on them. -/
theorem mem_span_cubeRelation_comp {f : A ⟶ B} (g : B ⟶ B')
    (hf : f ∈ Submodule.span R {h : A ⟶ B | CubeRelation x v z δ h}) :
    f ≫ g ∈ Submodule.span R {h : A ⟶ B' | CubeRelation x v z δ h} := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction g using FreeLinear.hom_induction with
    | zero => rw [Limits.comp_zero]; exact zero_mem _
    | add g g' h h' => rw [Preadditive.comp_add]; exact add_mem h h'
    | smul r g h => rw [Linear.comp_smul]; exact Submodule.smul_mem _ r h
    | hsingle b =>
      obtain ⟨h, hT⟩ := hf
      refine Submodule.subset_span ?_
      rw [Preadditive.sum_comp]
      simp only [Linear.smul_comp, FreeLinear.single_comp_single]
      exact .mk h (hT.comp_right b)
  | zero => rw [Limits.zero_comp]; exact zero_mem _
  | add g g' _ _ h h' => rw [Preadditive.add_comp]; exact add_mem h h'
  | smul r g _ h => rw [Linear.smul_comp]; exact Submodule.smul_mem _ r h

instance : Congruence (pointSkeinRel x v z δ) where
  equivalence :=
    { refl f := by
        rw [pointSkeinRel, sub_self]
        exact zero_mem _
      symm h := by
        rw [pointSkeinRel, ← neg_sub]
        exact neg_mem h
      trans h h' := by
        rw [pointSkeinRel, ← sub_add_sub_cancel]
        exact add_mem h h' }
  comp_left f _ _ h := by
    rw [pointSkeinRel, ← Preadditive.comp_sub]
    exact comp_mem_span_cubeRelation f h
  comp_right g h := by
    rw [pointSkeinRel, ← Preadditive.sub_comp]
    exact mem_span_cubeRelation_comp g h

theorem pointSkeinRel_add ⦃A B : FreeLinear R PointTangles⦄ (f f' g g' : A ⟶ B)
    (h : pointSkeinRel x v z δ f f') (h' : pointSkeinRel x v z δ g g') :
    pointSkeinRel x v z δ (f + g) (f' + g') := by
  rw [pointSkeinRel, add_sub_add_comm]
  exact add_mem h h'

theorem pointSkeinRel_smul (r : R) ⦃A B : FreeLinear R PointTangles⦄ (f f' : A ⟶ B)
    (h : pointSkeinRel x v z δ f f') : pointSkeinRel x v z δ (r • f) (r • f') := by
  rw [pointSkeinRel, ← smul_sub]
  exact Submodule.smul_mem _ r h

variable (R x v z δ) in
/-- The framed HOMFLY-PT skein category of all framed point sets over a commutative ring: the
objects are the framed point sets of the open square, and the morphisms are the combinations of
isotopy classes of framed tangles modulo the skein relations. -/
abbrev PointSkein : Type := CategoryTheory.Quotient (pointSkeinRel (R := R) x v z δ)

instance : Preadditive (PointSkein R x v z δ) :=
  Quotient.preadditive _ pointSkeinRel_add

instance : (Quotient.functor (pointSkeinRel (R := R) x v z δ)).Additive :=
  Quotient.functor_additive _ pointSkeinRel_add

instance : Linear R (PointSkein R x v z δ) :=
  Quotient.linear R _ pointSkeinRel_smul

instance : (Quotient.functor (pointSkeinRel (R := R) x v z δ)).Linear R :=
  Quotient.linear_functor R _ pointSkeinRel_smul

variable (R) in
/-- The framed tangles between framed point sets as combinations with one term. -/
def single : PointTangles ⥤ FreeLinear R PointTangles where
  obj A := ⟨A⟩
  map T := FreeLinear.single T

variable (R x v z δ) in
/-- The class of a framed tangle between framed point sets in their skein category. -/
def pointClass : PointTangles ⥤ PointSkein R x v z δ :=
  single R ⋙ Quotient.functor _

/-- The combinations of framed tangles that vanish are the combinations of skein relations. -/
theorem functor_map_eq_zero_iff (f : A ⟶ B) :
    (Quotient.functor (pointSkeinRel x v z δ)).map f = 0 ↔
      f ∈ Submodule.span R {h : A ⟶ B | CubeRelation x v z δ h} := by
  rw [← Functor.map_zero, Quotient.functor_map_eq_iff, pointSkeinRel, sub_zero]

end FurtherTheory.HomflySkein

end
