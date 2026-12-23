/-
The corners of a linear Gray monoid are finite semisimple with adjoints.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Multifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Corner
import Canon.Lemmas.FurtherProofs.UniversalMonoid.Mates

/-!
# Corners are finite semisimple

## Main results

* `FurtherProofs.MultifusionClassification.isFiniteSemisimple_of_killed`: the quotient of a finite
  semisimple category by the morphisms that a natural idempotent kills is finite semisimple.
* `FurtherProofs.MultifusionClassification.isFiniteSemisimple_corner`: the categories of
  2-morphisms of the corners of a linear Gray monoid.
* `FurtherProofs.MultifusionClassification.hasAdjoints_corner`: their 1-morphisms have adjoints.
* `FurtherProofs.Cells.adjunctionOfCells`: adjunctions by triangle identities in cells.
-/

universe w u v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion Limits

namespace FurtherProofs.MultifusionClassification

/-- A quotient of a finite semisimple category is finite semisimple if a natural idempotent kills
just the morphisms that are zero in it. -/
theorem isFiniteSemisimple_of_killed {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A]
    [Preadditive A] [Linear k A] {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B]
    (Q : A ⥤ B) [Q.Full] [Q.EssSurj] [Q.Additive] [Q.Linear k] (ε : ∀ X : A, X ⟶ X)
    (hn : ∀ {X Y : A} (f : X ⟶ Y), ε X ≫ f = f ≫ ε Y) (hε : ∀ X, ε X ≫ ε X = ε X)
    (hQ : ∀ {X Y : A} (f : X ⟶ Y), Q.map f = 0 ↔ ε X ≫ f = 0)
    (hA : Linear.IsFiniteSemisimple k A) : Linear.IsFiniteSemisimple k B := by
  have := hA.1
  let P : ObjectProperty A := fun X => ε X = 𝟙 X
  have hP {X Y : A} (hX : P X) (r : Retract Y X) : P Y := by
    change ε Y = 𝟙 Y
    rw [← Category.comp_id (ε Y), ← r.retract, ← Category.assoc, hn, show ε X = 𝟙 X from hX,
      Category.comp_id]
  have hfull : Linear.IsFiniteSemisimple k P.FullSubcategory :=
    Reduction.isFiniteSemisimple_of_closed P.ι (fun X Y r => ⟨⟨Y, hP X.2 r⟩, ⟨Iso.refl _⟩⟩)
      (fun X => ⟨⟨⨁ fun i => (X i).obj, biproduct.hom_ext' _ _ fun i => by
        rw [← hn, show ε (X i).obj = 𝟙 _ from (X i).2, Category.id_comp, Category.comp_id]⟩,
        biproduct.bicone _, ⟨biproduct.isBilimit _⟩, ⟨Iso.refl _⟩⟩) hA
  let F := P.ι ⋙ Q
  have : F.Faithful := ⟨fun {X Y f g} h => by
    have h : Q.map (f.hom - g.hom) = 0 := by rw [Q.map_sub]; exact sub_eq_zero.2 h
    rw [hQ, show ε X.obj = 𝟙 _ from X.2, Category.id_comp] at h
    exact P.ι.map_injective (sub_eq_zero.1 h)⟩
  have : F.EssSurj := ⟨fun Y => by
    obtain ⟨X', i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split _ _ (hε (Q.objPreimage Y))
    have h : Q.map (e ≫ i) = 𝟙 _ := by
      rw [h₂, ← Q.map_id, ← sub_eq_zero, ← Q.map_sub, hQ, Preadditive.comp_sub, hε,
        Category.comp_id, sub_self]
    refine ⟨⟨X', ?_⟩, ⟨(⟨Q.map i, Q.map e, by rw [← Q.map_comp, h₁, Q.map_id],
      by rw [← Q.map_comp, h]⟩ : Q.obj X' ≅ _) ≪≫ Q.objObjPreimageIso Y⟩⟩
    change ε X' = 𝟙 X'
    rw [← Category.comp_id (ε X'), ← h₁, ← Category.assoc, hn, ← h₂, Category.assoc,
      Category.assoc, h₁, Category.comp_id, h₁]⟩
  have : F.IsEquivalence := { }
  exact isFiniteSemisimple_of_isEquivalence F hfull

end FurtherProofs.MultifusionClassification

namespace FurtherProofs.Cells

section

variable {B : Type u₁} [Bicategory.{w, v₁} B] [Strict B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The triangle identity of a right adjoint, in cells. -/
theorem cell_right_triangle (adj : Bicategory.Adjunction f g) :
    left g (cell adj.unit) * right g (cell adj.counit) = 1 := by
  simpa [rightZigzag, bicategoricalComp, cell_comp, ← left_cell, ← right_cell,
    cell_associator_inv, cell_leftUnitor_inv, cell_rightUnitor_hom] using
      congrArg cell adj.right_triangle

/-- An adjunction of a strict bicategory with given unit and counit. -/
def adjunctionOfCells (η : 𝟙 a ⟶ f ≫ g) (θ : g ≫ f ⟶ 𝟙 b)
    (h₁ : right f (cell η) * left f (cell θ) = 1) (h₂ : left g (cell η) * right g (cell θ) = 1) :
    Bicategory.Adjunction f g where
  unit := η
  counit := θ
  left_triangle := cell_injective (by
    simpa [leftZigzag, bicategoricalComp, cell_comp, ← left_cell, ← right_cell,
      cell_associator_hom, cell_leftUnitor_hom, cell_rightUnitor_inv] using h₁)
  right_triangle := cell_injective (by
    simpa [rightZigzag, bicategoricalComp, cell_comp, ← left_cell, ← right_cell,
      cell_associator_inv, cell_leftUnitor_inv, cell_rightUnitor_hom] using h₂)

end

/-- The class of an adjunction. -/
def classAdjunction {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k}
    (I : GrayCategories.TwoIdeal B) {P : B → Prop} {x y : I.quotient P} {f : x.1 ⟶ y.1}
    {g : y.1 ⟶ x.1} (adj : Bicategory.Adjunction f g) :
    Bicategory.Adjunction (I.of (x := x) (y := y) f) (I.of (x := y) (y := x) g) :=
  adjunctionOfCells (I.cls (x := x) (y := x) adj.unit) (I.cls (x := y) (y := y) adj.counit)
    (by
      have h := congrArg (classes I P) (cell_left_triangle adj)
      rw [map_mul, map_one] at h
      exact (congrArg₂ (· * ·) (classes_right I P (x := x) (y := x) (z := y) f adj.unit)
        (classes_left I P (x := x) (y := y) (z := y) f adj.counit)).symm.trans h)
    (by
      have h := congrArg (classes I P) (cell_right_triangle adj)
      rw [map_mul, map_one] at h
      exact (congrArg₂ (· * ·) (classes_left I P (x := y) (y := x) (z := x) g adj.unit)
        (classes_right I P (x := y) (y := y) (z := x) g adj.counit)).symm.trans h)

end FurtherProofs.Cells

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} (C : LinearGrayCat.{w, u} k (Fin 1))
  (e : ι → (𝟙 (C.unit 0) ⟶ 𝟙 (C.unit 0)))

/-- The categories of 2-morphisms of the corners are finite semisimple. -/
theorem isFiniteSemisimple_corner (he : ∀ i, e i ≫ e i = e i)
    (hC : ∀ x y : C.hom 0 0, Linear.IsFiniteSemisimple k (x ⟶ y)) (i j : ι)
    (x y : (cornerPart C e).toGrayCat.hom i j) : Linear.IsFiniteSemisimple k (x ⟶ y) := by
  let I := (cornerPart C e).ideal i j
  let Q : (x.1 ⟶ y.1) ⥤ (x ⟶ y) := I.projection x.1 y.1
  have : Q.Full := ⟨fun {f g} θ => Submodule.Quotient.mk_surjective (I.mem f g) θ⟩
  have : Q.EssSurj := ⟨fun f => ⟨f, ⟨Iso.refl _⟩⟩⟩
  have : Q.Additive := inferInstanceAs (I.projection x.1 y.1).Additive
  have : Q.Linear k := inferInstanceAs ((I.projection x.1 y.1).Linear k)
  exact isFiniteSemisimple_of_killed Q (scaled C (e i)) (scaled_comp C (e i))
    (fun f => by
      refine Cells.cell_injective ?_
      rw [Cells.cell_comp, cell_scaled, ← map_mul, ← map_mul, ← Cells.cell_comp, he])
    (fun θ => (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl) (hC x.1 y.1)

/-- The 1-morphisms of the corners have adjoints. -/
theorem hasAdjoints_corner (hC : ∀ {x y : C.hom 0 0} (f : x ⟶ y), HasAdjoints f) {i j : ι}
    {x y : (cornerPart C e).toGrayCat.hom i j} (f : x ⟶ y) : HasAdjoints f :=
  have h := hC (x := x.1) (y := y.1) f
  ⟨h.1.imp fun _ ⟨adj⟩ => ⟨Cells.classAdjunction _ adj⟩,
    h.2.imp fun _ ⟨adj⟩ => ⟨Cells.classAdjunction _ adj⟩⟩

end FurtherProofs.MultifusionClassification
