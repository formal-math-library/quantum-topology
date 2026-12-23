/-
The negligible combinations of framed tangles form the ideal of a trace.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.ClosureTrace
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.NegligibleTangles
import Canon.Published3.TensorCat.NegligibleIdeal
import Canon.TensorCat.FreeLinear

/-!
# The tensor ideal of the negligible combinations of tangles

The closures of the combinations of framed tangles, valued by Kauffman's relations, give a trace on
the linear category of framed tangles without directions.  Its negligible morphisms form a tensor
ideal, whose members are the negligible combinations of tangles.

## Main definitions

* `FurtherNotions.FramedTangleAlgebra.closureValue`: the value of the closure.
* `FurtherNotions.FramedTangleAlgebra.negligibleIdeal`: the ideal of the negligible combinations.

## Main results

* `Published3.mem_negligibleIdeal_iff_of_whiskerLeft`: the members of the ideal of a trace in a
  braided category.
* `FurtherNotions.FramedTangleAlgebra.negligibleIdeal_hom`: the members of the ideal of the tangles.
-/

open CategoryTheory MonoidalCategory
open FurtherNotions.UndirectedTangle

noncomputable section

namespace Published3

universe w' w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {M : Type w'} [AddCommGroup M] [Module k M] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] M}
  {h : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f)}

/-- If the negligible morphisms of a trace on a braided category are negligible also with an object
on their left, they are the members of the ideal of the trace. -/
theorem mem_negligibleIdeal_iff_of_whiskerLeft
    (hl : ∀ (W X Y : C) (f : X ⟶ Y), (∀ g, tr X (f ≫ g) = 0) → ∀ g, tr (W ⊗ X) (W ◁ f ≫ g) = 0)
    {X Y : C} {f : X ⟶ Y} :
    f ∈ (negligibleIdeal tr h).hom X Y ↔ ∀ g, tr X (f ≫ g) = 0 := by
  refine ⟨fun hf g => ?_, fun hf W Z g => ?_⟩
  · have := hf (𝟙_ C) (𝟙_ C) ((ρ_ _).hom ≫ (λ_ Y).hom ≫ g ≫ (λ_ X).inv ≫ (ρ_ _).inv)
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h] at this
    simpa using this
  · calc tr _ ((W ◁ f) ▷ Z ≫ g)
      _ = tr _ ((β_ _ Z).hom ≫ Z ◁ W ◁ f ≫ (β_ _ Z).inv ≫ g) := by
        rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id_assoc]
      _ = tr _ ((Z ◁ W ◁ f ≫ (β_ _ Z).inv ≫ g) ≫ (β_ _ Z).hom) := h _ _
      _ = 0 := by
        simpa only [Category.assoc] using
          hl Z _ _ _ (hl W X Y f hf) ((β_ _ Z).inv ≫ g ≫ (β_ _ Z).hom)

end Published3

namespace FurtherNotions.FramedTangleAlgebra

universe w

variable {k : Type w} [Field k] (lam : kˣ) (δ z : k)
  {W X Y : FreeLinear k UndirectedTangleCat}

/-- The value of the closure of a combination of framed tangles by Kauffman's relations. -/
def closureValue (X : FreeLinear k UndirectedTangleCat) :
    (X ⟶ X) →ₗ[k] FramedTangleAlgebra k lam δ z 0 :=
  Finsupp.linearCombination k fun x => mk lam δ z (closure x)

/-- The trace of a tangle. -/
theorem closureValue_single (f : X.obj ⟶ X.obj) :
    closureValue lam δ z X (FreeLinear.single f) = mk lam δ z (closure f) :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

/-- The value of the closure of a composite does not depend on the order. -/
theorem closureValue_comp_comm (f : X ⟶ Y) (g : Y ⟶ X) :
    closureValue lam δ z X (f ≫ g) = closureValue lam δ z Y (g ≫ f) := by
  induction f using FreeLinear.hom_induction with
  | zero => simp
  | add f f' h h' => simp [h, h']
  | smul c f h => simp [h]
  | hsingle f =>
    induction g using FreeLinear.hom_induction with
    | zero => simp
    | add f f' h h' => simp [h, h']
    | smul c f h => simp [h]
    | hsingle g =>
      rw [FreeLinear.single_comp_single, FreeLinear.single_comp_single, closureValue_single,
        closureValue_single]
      exact congrArg _ (closure_comp_comm f g)

/-- The tensor ideal of the negligible combinations of framed tangles, that of the trace. -/
def negligibleIdeal : TensorIdeal k (FreeLinear k UndirectedTangleCat) :=
  Published3.negligibleIdeal (closureValue lam δ z) (closureValue_comp_comm lam δ z)

/-- The trace of a combination composed with a tangle. -/
theorem closureValue_comp_single (f : X ⟶ Y) (y : Y.obj ⟶ X.obj) :
    closureValue lam δ z X (f ≫ FreeLinear.single y) = Finsupp.linearCombination k
      (fun x => mk lam δ z (closure (comp x y))) f := by
  induction f using FreeLinear.hom_induction with
  | zero => simp
  | add f f' h h' => simp [h, h']
  | smul c f h => simp [h]
  | hsingle f =>
    rw [FreeLinear.single_comp_single, closureValue_single, FreeLinear.single,
      Finsupp.linearCombination_single, one_smul]
    rfl

/-- The negligible combinations are those that have trace zero with all others. -/
theorem mem_negligible_iff {f : X ⟶ Y} :
    f ∈ negligible lam δ z X.obj.card Y.obj.card ↔ ∀ g, closureValue lam δ z X (f ≫ g) = 0 := by
  refine ⟨fun h g => ?_, fun h => (Submodule.mem_iInf _).2 fun y =>
    (closureValue_comp_single lam δ z f y).symm.trans (h _)⟩
  induction g using FreeLinear.hom_induction with
  | zero => simp
  | add f f' h h' => simp [h, h']
  | smul c f h => simp [h]
  | hsingle g => exact (closureValue_comp_single lam δ z f g).trans ((Submodule.mem_iInf _).1 h g)

/-- **The negligible combinations of tangles** are the members of the ideal. -/
theorem negligibleIdeal_hom (X Y : FreeLinear k UndirectedTangleCat) :
    (negligibleIdeal lam δ z).hom X Y = negligible lam δ z X.obj.card Y.obj.card := by
  ext f
  refine (Published3.mem_negligibleIdeal_iff_of_whiskerLeft fun W X Y f hf g => ?_).trans
    (mem_negligible_iff lam δ z).symm
  induction g using FreeLinear.hom_induction with
  | zero => simp
  | add f f' h h' => simp [h, h']
  | smul c f h => simp [h]
  | hsingle g =>
    obtain ⟨y, hy⟩ := exists_closure_strands W.obj.card g
    rw [← hf (FreeLinear.single y)]
    clear hf
    induction f using FreeLinear.hom_induction with
    | zero => simp
    | add f f' h h' => simp [h, h']
    | smul c f h => simp [h]
    | hsingle f =>
      rw [FreeLinear.whiskerLeft_single, FreeLinear.single_comp_single,
        FreeLinear.single_comp_single, closureValue_single, closureValue_single]
      exact congrArg _ (hy f)

end FurtherNotions.FramedTangleAlgebra
