import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The comma object of a map over a base

For maps `q : C ⟶ S`, `p : D ⟶ S` and `G : D ⟶ C` over `S`, the relative comma object has as
simplices the pairs of a simplex `d` of `D` and a cylinder in `C` that ends at `G d` and lies
over the constant cylinder on `p d`. Its vertices are the arrows `c ⟶ G d` over degenerate
edges of `S`.

## Main definitions

* `InfinityCat.relComma`: the relative comma object.
* `InfinityCat.relComma.src`, `InfinityCat.relComma.cod`, `InfinityCat.relComma.arrow`: the
  source, the object of `D` and the cylinder of a map into it.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {C D S T T' : SSet.{u}}

/-- The evaluation of arrows at an end. -/
noncomputable abbrev evalEnd (ε : Fin 2) (X : SSet.{u}) : (ihom (Δ[1] : SSet.{u})).obj X ⟶ X :=
  endIncl ε _ ≫ (ihom.ev Δ[1]).app X

/-- Evaluation of a family of arrows at an end is the end of the cylinder of the family. -/
theorem comp_evalEnd (a : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (ε : Fin 2) :
    a ≫ evalEnd ε C = endIncl ε T ≫ uncurry a := by
  rw [uncurry_eq, ← Category.assoc, endIncl_naturality, Category.assoc]

/-- The comma object of `G : D ⟶ C` over the base `S`. -/
noncomputable abbrev relComma (q : C ⟶ S) (p : D ⟶ S) (G : D ⟶ C) : SSet.{u} :=
  pullback (lift (evalEnd 1 C) ((ihom (Δ[1] : SSet.{u})).map q))
    (lift G (p ≫ curry (snd (Δ[1] : SSet.{u}) S)))

namespace relComma

variable {q : C ⟶ S} {p : D ⟶ S} {G : D ⟶ C}

/-- The object of `D` of a family in the comma object. -/
noncomputable def cod (m : T ⟶ relComma q p G) : T ⟶ D :=
  m ≫ pullback.snd _ _

/-- The cylinder in `C` of a family in the comma object. -/
noncomputable def arrow (m : T ⟶ relComma q p G) : Δ[1] ⊗ T ⟶ C :=
  uncurry (m ≫ pullback.fst _ _)

/-- The source map from the comma object. -/
noncomputable def src (q : C ⟶ S) (p : D ⟶ S) (G : D ⟶ C) : relComma q p G ⟶ C :=
  pullback.fst _ _ ≫ evalEnd 0 C

/-- The object of a composite. -/
theorem cod_comp (f : T' ⟶ T) (m : T ⟶ relComma q p G) : cod (f ≫ m) = f ≫ cod m :=
  Category.assoc _ _ _

/-- The cylinder of a composite. -/
theorem arrow_comp (f : T' ⟶ T) (m : T ⟶ relComma q p G) :
    arrow (f ≫ m) = Δ[1] ◁ f ≫ arrow m := by
  rw [arrow, Category.assoc, uncurry_natural_left]
  rfl

/-- The cylinder starts at the source. -/
theorem endIncl_zero_arrow (m : T ⟶ relComma q p G) :
    endIncl 0 T ≫ arrow m = m ≫ src q p G := by
  rw [arrow, ← comp_evalEnd, Category.assoc]
  rfl

/-- The cylinder ends at the image of the object. -/
theorem endIncl_one_arrow (m : T ⟶ relComma q p G) :
    endIncl 1 T ≫ arrow m = cod m ≫ G := by
  rw [arrow, ← comp_evalEnd, cod, Category.assoc, Category.assoc]
  have h := pullback.condition (f := lift (evalEnd 1 C) ((ihom (Δ[1] : SSet.{u})).map q))
    (g := lift G (p ≫ curry (snd (Δ[1] : SSet.{u}) S))) =≫ fst _ _
  simp only [Category.assoc, lift_fst] at h
  rw [h]

/-- The cylinder lies over the constant one. -/
theorem arrow_comp_proj (m : T ⟶ relComma q p G) :
    arrow m ≫ q = snd _ _ ≫ cod m ≫ p := by
  have h := m ≫= pullback.condition (f := lift (evalEnd 1 C) ((ihom (Δ[1] : SSet.{u})).map q))
    (g := lift G (p ≫ curry (snd (Δ[1] : SSet.{u}) S))) =≫ snd _ _
  simp only [Category.assoc, lift_snd] at h
  rw [arrow, ← uncurry_natural_right, Category.assoc, h, cod, ← Category.assoc,
    ← Category.assoc, uncurry_natural_left, uncurry_curry, whiskerLeft_snd,
    Category.assoc]

/-- A family in the comma object is given by its object and its cylinder. -/
theorem exists_lift (d : T ⟶ D) (H : Δ[1] ⊗ T ⟶ C) (h₁ : endIncl 1 T ≫ H = d ≫ G)
    (hq : H ≫ q = snd _ _ ≫ d ≫ p) :
    ∃ m : T ⟶ relComma q p G, cod m = d ∧ arrow m = H := by
  refine ⟨pullback.lift (curry H) d ?_, pullback.lift_snd _ _ _, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst]
      rw [comp_evalEnd, uncurry_curry, h₁]
    · simp only [Category.assoc, lift_snd]
      rw [← curry_natural_right, hq, ← curry_natural_left, ← Category.assoc,
        ← curry_natural_left, whiskerLeft_snd, whiskerLeft_snd_assoc, Category.assoc]
  · rw [arrow, pullback.lift_fst, uncurry_curry]

/-- Two families in the comma object with the same object and cylinder are equal. -/
theorem hom_ext {m m' : T ⟶ relComma q p G} (hd : cod m = cod m') (ha : arrow m = arrow m') :
    m = m' :=
  pullback.hom_ext (uncurry_injective ha) hd

/-- The base point of a family is the image of its object, and of its source. -/
theorem src_comp_proj (m : T ⟶ relComma q p G) : (m ≫ src q p G) ≫ q = cod m ≫ p := by
  rw [← endIncl_zero_arrow, Category.assoc, arrow_comp_proj, lift_snd_assoc, Category.id_comp]

end relComma

end InfinityCat
