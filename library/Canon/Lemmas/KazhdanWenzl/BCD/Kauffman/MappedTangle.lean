/-
Values of tangle diagrams along a braided functor.
-/
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.CategoryTheory.DeligneEnvelope.Transport
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleValue

/-!
# Tangle diagrams along a braided functor

A braided functor `F` carries an object `V` with a pairing to `F.obj V` with the image of the
pairing, and the tensor powers of `V` to those of `F.obj V`.

* `TubaWenzl.mapPow`: the morphism between tensor powers of `F.obj V` that a morphism between
  tensor powers of `V` gives.
* `TubaWenzl.IsTangleValue.mapPow`: the value of a tangle diagram gives the value of the same
  diagram.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D]

section Monoidal

variable (F : C ⥤ D) [F.Monoidal] (V : C)

/-- The morphism between tensor powers of the image of `V` that a morphism between tensor powers
of `V` gives. -/
def mapPow {n m : ℕ} (f : BraidRep.tensorPow V n ⟶ BraidRep.tensorPow V m) :
    BraidRep.tensorPow (F.obj V) n ⟶ BraidRep.tensorPow (F.obj V) m :=
  (BraidRep.tensorPowIso F V n).hom ≫ F.map f ≫ (BraidRep.tensorPowIso F V m).inv

/-- The image of a cup on the first two strands. -/
theorem map_leftCup {X : C} {A : D} (a : A ≅ F.obj X) (η : 𝟙_ C ⟶ V ⊗ V) :
    a.hom ≫ F.map ((λ_ X).inv ≫ η ▷ X ≫ (α_ V V X).hom) ≫ δ F V (V ⊗ X) ≫
        F.obj V ◁ (δ F V X ≫ F.obj V ◁ a.inv) =
      (λ_ A).inv ≫ (ε F ≫ F.map η ≫ δ F V V) ▷ A ≫ (α_ (F.obj V) (F.obj V) A).hom := by
  simp only [Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp,
    Functor.Monoidal.whiskerLeft_μ_δ_assoc, comp_whiskerRight]
  rw [← associator_naturality_right, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- The image of a cap on the first two strands. -/
theorem map_leftCap {X : C} {A : D} (a : A ≅ F.obj X) (e : V ⊗ V ⟶ 𝟙_ C) :
    (F.obj V ◁ (F.obj V ◁ a.hom ≫ μ F V X) ≫ μ F V (V ⊗ X)) ≫
        F.map ((α_ V V X).inv ≫ e ▷ X ≫ (λ_ X).hom) ≫ a.inv =
      (α_ (F.obj V) (F.obj V) A).inv ≫ (μ F V V ≫ F.map e ≫ η F) ▷ A ≫ (λ_ A).hom := by
  simp only [Functor.map_comp, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp,
    Functor.Monoidal.whiskerLeft_μ_δ_assoc, comp_whiskerRight]
  rw [← leftUnitor_naturality, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- The image of the identity. -/
theorem mapPow_id (n : ℕ) : mapPow F V (𝟙 (BraidRep.tensorPow V n)) = 𝟙 _ := by
  simp [mapPow]

/-- The image of a composite. -/
theorem mapPow_comp {n m l : ℕ} (f : BraidRep.tensorPow V n ⟶ BraidRep.tensorPow V m)
    (g : BraidRep.tensorPow V m ⟶ BraidRep.tensorPow V l) :
    mapPow F V (f ≫ g) = mapPow F V f ≫ mapPow F V g := by
  simp [mapPow]

/-- The image of a morphism with a further strand on the left. -/
theorem mapPow_strand {n m : ℕ} (f : BraidRep.tensorPow V n ⟶ BraidRep.tensorPow V m) :
    mapPow F V (n := n + 1) (m := m + 1) (V ◁ f) = F.obj V ◁ mapPow F V f :=
  (F.whiskerLeft_conj_aux V (BraidRep.tensorPowIso F V n) (BraidRep.tensorPowIso F V m) f).symm

end Monoidal

variable [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided] {V : C}

/-- The image of the crossing of the first two strands. -/
theorem mapPow_crossing (n : ℕ) :
    mapPow F V (n := n + 2) (m := n + 2)
        (BraidRep.braidFirst V (BraidRep.tensorPow V n)).hom =
      (BraidRep.braidFirst (F.obj V) (BraidRep.tensorPow (F.obj V) n)).hom := by
  have h := BraidRep.map_gen F V (n + 1) 0
  exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 h)

/-- The image of the inverse crossing of the first two strands. -/
theorem mapPow_crossingInv (n : ℕ) :
    mapPow F V (n := n + 2) (m := n + 2)
        (BraidRep.braidFirst V (BraidRep.tensorPow V n)).inv =
      (BraidRep.braidFirst (F.obj V) (BraidRep.tensorPow (F.obj V) n)).inv := by
  refine (Iso.comp_hom_eq_id (BraidRep.braidFirst (F.obj V) (BraidRep.tensorPow (F.obj V) n))).1 ?_
  rw [← mapPow_crossing]
  exact (mapPow_comp F V (n := n + 2) (m := n + 2) (l := n + 2) _ _).symm.trans
    ((congrArg (mapPow F V (n := n + 2) (m := n + 2))
      (Iso.inv_hom_id (BraidRep.braidFirst V (BraidRep.tensorPow V n)))).trans
        (mapPow_id F V (n + 2)))

/-- **Tangle diagrams along a braided functor.** A braided functor carries the value of a tangle
diagram to the value of the same diagram, for the image of the pairing. -/
theorem IsTangleValue.mapPow {p : ExactPairing V V} {n m : ℕ}
    {f : BraidRep.tensorPow V n ⟶ BraidRep.tensorPow V m} (hf : IsTangleValue p n m f) :
    IsTangleValue (letI := p; Functor.Monoidal.mapExactPairing F V V) n m
      (TubaWenzl.mapPow F V f) := by
  induction hf with
  | id n =>
    rw [mapPow_id]
    exact .id n
  | comp _ _ hf hg =>
    rw [mapPow_comp]
    exact hf.comp hg
  | strand _ hf =>
    rw [mapPow_strand]
    exact hf.strand
  | cup n =>
    exact Eq.mp (congrArg _ (map_leftCup F V (BraidRep.tensorPowIso F V n) p.coevaluation').symm)
      (IsTangleValue.cup (p := letI := p; Functor.Monoidal.mapExactPairing F V V) n)
  | cap n =>
    exact Eq.mp (congrArg _ (map_leftCap F V (BraidRep.tensorPowIso F V n) p.evaluation').symm)
      (IsTangleValue.cap (p := letI := p; Functor.Monoidal.mapExactPairing F V V) n)
  | crossing n =>
    rw [mapPow_crossing]
    exact .crossing n
  | crossingInv n =>
    rw [mapPow_crossingInv]
    exact .crossingInv n

end TubaWenzl
