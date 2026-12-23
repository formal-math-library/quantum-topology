import Canon.Lemmas.HigherFusion.FusionTwo.CentralEndTransparent
import Canon.Lemmas.FurtherNotions.WittBimodule.WittEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Summand
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.TensorBraiding

/-!
# Central endomorphisms are determined at one object

Let the unit of one object of a linear Gray category generate the endomorphisms of this object, and
let every two objects be joined by 1-morphisms that detect the unit.  Central endomorphisms of the
category are determined by their values at this object.

## Main definitions

* `FurtherProofs.Cells.IsDeterminedAt`: the condition.

## Main results

* `FurtherProofs.Cells.eq_of_tensorLeft`: tensoring with an object is faithful if the unit is a
  condensate of its product with another object.
* `FurtherProofs.Cells.IsDeterminedAt.isEquivalence_lift`: the functor to the central
  endomorphisms is an equivalence.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat Limits

namespace FurtherProofs.Cells

open MultifusionClassification ShortProofs.HigherFusion

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l o : ι}

/-- Tensoring with `x` on the left is faithful if the unit is a condensate of `y ⊗ x`. -/
theorem eq_of_tensorLeft {y : D.hom j i} {x : D.hom i j}
    (h : (D.hom j j).IsCondensate (fun _ : PUnit.{1} => D.tensor y x) (D.unit j)) {u v : D.hom j l}
    {f g : u ⟶ v} {θ θ' : f ⟶ g} (e : tensorLeft D x (cell θ) = tensorLeft D x (cell θ')) :
    θ = θ' := by
  have h₁ : ((D.left (D.unit j)).map u v).map θ = ((D.left (D.unit j)).map u v).map θ' := by
    refine eq_of_isCondensate_map (D.right v) h fun _ t => cell_injective ?_
    have h₂ (θ : f ⟶ g) := congrArg (· * cross D t g) (crossInv_natural_right D t θ)
    simp only [mul_assoc, crossInv_mul_cross, mul_one, tensorLeft_tensor] at h₂
    rw [← right_cell, ← right_cell, ← mapFun_cell, ← mapFun_cell, h₂, h₂, e]
  refine cell_injective ?_
  rw [← tensorLeft_unit D (cell θ), ← tensorLeft_unit D (cell θ'), mapFun_cell, mapFun_cell, h₁]

/-- The half-braiding past a tensor product. -/
theorem cell_halfBraiding_tensor (z : D.CentralEnd) (x : D.hom o i) (y : D.hom i j) :
    cell (z.halfBraiding (D.tensor x y)).hom = tensorRight D y (cell (z.halfBraiding x).hom) *
      tensorLeft D x (cell (z.halfBraiding y).hom) :=
  (congrArg cell (z.tensor x y)).trans
    (CentralExtension.cell_tensorBraiding (fun x => z.halfBraiding x) x y)

section

variable {z z' : D.CentralEnd} (ν : z.app o ⟶ z'.app o)

/-- A 2-morphism between the values of two central endomorphisms at one object, carried past an
object. -/
def carried (w : D.hom o i) : (D.actLeft w).obj (z.app i) ⟶ (D.actLeft w).obj (z'.app i) :=
  (z.halfBraiding w).inv ≫ (D.actRight w).map ν ≫ (z'.halfBraiding w).hom

/-- The carried 2-morphisms are natural. -/
theorem legsComm_carried {w w' : D.hom o i} (f : w ⟶ w') :
    LegsComm (D.swapLeft (z.app i) f) (D.swapLeft (z'.app i) f) (carried ν w) (carried ν w') :=
  (LegsComm.inv (z.halfBraiding w) (z.halfBraiding w') (z.natural f)).comp
    ((legsComm_swapRight D ν f).comp (z'.natural f))

end

/-- A linear Gray category is *determined at* `o` if its categories of 2-morphisms are finite
semisimple, the unit of `o` generates the endomorphisms of `o` and the unit of each object is a
condensate of a product of 1-morphisms through each other one. -/
structure IsDeterminedAt (D : LinearGrayCat.{w, u} k ι) (o : ι) : Prop where
  /-- The categories of 2-morphisms are finite semisimple. -/
  isFiniteSemisimple (i j : ι) (x y : D.hom i j) : Linear.IsFiniteSemisimple k (x ⟶ y)
  /-- The unit of `o` generates its endomorphisms. -/
  generates_unit : (D.hom o o).Generates fun _ : PUnit.{1} => D.unit o
  /-- The units are condensates of products. -/
  exists_isCondensate (i j : ι) : ∃ (x : D.hom i j) (y : D.hom j i),
    (D.hom j j).IsCondensate (fun _ : PUnit.{1} => D.tensor y x) (D.unit j)

namespace IsDeterminedAt

variable (hD : IsDeterminedAt D o)

include hD

/-- An object that detects the unit of its target generates the morphisms out of `o`. -/
theorem generates_single {x : D.hom o i} {y : D.hom i o}
    (hy : (D.hom i i).IsCondensate (fun _ : PUnit.{1} => D.tensor y x) (D.unit i)) :
    (D.hom o i).Generates fun _ : PUnit.{1} => x := by
  have h₁ : (D.hom o i).Generates fun v => D.tensor v x := fun w => by
    have h₁ := hy.map (D.left w)
    simp only [D.tensor_unit, ← D.tensor_assoc] at h₁
    obtain ⟨m, a, h₁⟩ := h₁
    exact ⟨m, fun _ => D.tensor w y, h₁⟩
  refine h₁.trans fun v => ?_
  have h₂ := (hD.generates_unit v).map (D.right x)
  simpa only [D.unit_tensor] using h₂

/-- A 2-morphism between values of the action at such an object is a value if it commutes with all
exchanges. -/
theorem exists_actLeft_map {x : D.hom o j} {y : D.hom j o}
    (hy : (D.hom j j).IsCondensate (fun _ : PUnit.{1} => D.tensor y x) (D.unit j))
    {b b' : D.EndUnit j} {η : (D.actLeft x).obj b ⟶ (D.actLeft x).obj b'}
    (hη : WittBimodule.IsCentral D η) : ∃ θ : b ⟶ b', (D.actLeft x).map θ = η := by
  have hfin (a b : ι) (u v : D.hom a b) : IsSemisimpleCategory (u ⟶ v) :=
    (hD.isFiniteSemisimple a b u v).1
  have := hfin o o (D.tensor x y) (D.unit o)
  have := hfin o o (D.unit o) (D.tensor x y)
  have := hfin j j (D.tensor y x) (D.unit j)
  have := hfin j j (D.unit j) (D.tensor y x)
  obtain ⟨p, q, η₀, θ₀, hq⟩ := ShortProofs.WeakEquivalence.isCondensate_const_iff.1
    (hD.generates_unit (D.tensor x y))
  obtain ⟨f, g, S₀, R₀, hS⟩ := ShortProofs.WeakEquivalence.isCondensate_const_iff.1 hy
  exact ⟨_, WittBimodule.map_descend D η₀ θ₀ hq hS hη⟩

variable {z z' : D.CentralEnd}

/-- The carried 2-morphisms are the values of one 2-morphism. -/
theorem exists_map_eq_carried (ν : z.app o ⟶ z'.app o) (i : ι) :
    ∃ θ : z.app i ⟶ z'.app i, ∀ w : D.hom o i, (D.actLeft w).map θ = carried ν w := by
  obtain ⟨x, y, hy⟩ := hD.exists_isCondensate o i
  obtain ⟨θ, hθ⟩ := hD.exists_actLeft_map hy (η := carried ν x) fun c => legsComm_carried ν c
  refine ⟨θ, fun w => eq_of_isCondensate (hD.generates_single hy w) fun _ f => ?_⟩
  refine (cancel_mono (D.swapLeft (z'.app i) f).hom).1
    ((WittBimodule.legsComm_swapLeft D θ f).trans (Eq.trans ?_ (legsComm_carried ν f).symm))
  rw [hθ]

/-- Central endomorphisms have as many morphisms as their values at one object. -/
theorem exists_hom_app (ν : z.app o ⟶ z'.app o) : ∃ m : z ⟶ z', m.app o = ν := by
  choose θ hθ using hD.exists_map_eq_carried ν
  have h (i : ι) (w : D.hom o i) :
      cell (z.halfBraiding w).hom * tensorLeft D w (cell (θ i)) =
        tensorRight D w (cell ν) * cell (z'.halfBraiding w).hom := by
    rw [← cell_actLeft, hθ, ← cell_comp, carried, Iso.hom_inv_id_assoc, cell_comp, cell_actRight]
  refine ⟨{ app := θ, comm := fun {i j} y => ?_ }, ?_⟩
  · obtain ⟨x, x', hx'⟩ := hD.exists_isCondensate o i
    refine eq_of_tensorLeft hx' ?_
    have h₁ := h j (D.tensor x y)
    have h₂ : cell (z.halfBraiding x).inv * cell (z.halfBraiding x).hom = 1 := by
      rw [← cell_comp, Iso.inv_hom_id, cell_id]
    have h₃ := congrArg (tensorRight D y) (h i x)
    rw [map_mul, map_mul, ← tensorLeft_tensorRight] at h₃
    rw [cell_halfBraiding_tensor, cell_halfBraiding_tensor, tensorLeft_tensor, tensorRight_tensor,
      ← mul_assoc (tensorRight _ _ (tensorRight _ _ _)), ← h₃, mul_assoc, mul_assoc] at h₁
    replace h₁ := congrArg (tensorRight D y (cell (z.halfBraiding x).inv) * ·) h₁
    simp only [← mul_assoc, ← map_mul, h₂, map_one, one_mul] at h₁
    rw [cell_comp, cell_comp, cell_actRight, cell_actLeft, h₁]
  · refine cell_injective ?_
    have h₁ (z : D.CentralEnd) : cell (z.halfBraiding (D.unit o)).hom = 1 :=
      (cell_heq rfl rfl (heq_of_eq (LinearGrayCat.CentralEnd.actRight_unit_obj o _))
        (heq_of_eq (LinearGrayCat.CentralEnd.actLeft_unit_obj o _))
        (LinearGrayCat.CentralEnd.halfBraiding_unit z o)).trans (cell_id (z.app o))
    have h₂ := h o (D.unit o)
    rwa [h₁, h₁, one_mul, mul_one, tensorLeft_unit, tensorRight_unit] at h₂

/-- Morphisms of central endomorphisms agree if they do at one object. -/
theorem hom_eq_of_app {m m' : z ⟶ z'} (h : m.app o = m'.app o) : m = m' := by
  refine LinearGrayCat.CentralEnd.Hom.ext (funext fun i => ?_)
  obtain ⟨x, x', hx'⟩ := hD.exists_isCondensate o i
  refine eq_of_tensorLeft hx' ?_
  rw [← cell_actLeft, ← cell_actLeft,
    (cancel_epi (z.halfBraiding x).hom).1 ((m.comm x).symm.trans (h ▸ m'.comm x))]

omit hD in
/-- **The centre is determined by one unit**: the functor to the central endomorphisms is an
equivalence if it is one to the transparent endomorphisms of this unit. -/
theorem isEquivalence_lift {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] {X : CentralCat.{w, u} k ι E}
    (hX : IsDeterminedAt X.toGrayCat o) (h : (X.central.fn o).Full ∧ (X.central.fn o).Faithful ∧
      (X.central.fn o).essImage = mugerCenter (X.toGrayCat.EndUnit o)) :
    X.central.lift.IsEquivalence := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  let ev : X.toGrayCat.CentralEnd ⥤ X.toGrayCat.EndUnit o := LinearGrayCat.CentralEnd.eval o
  have : ev.Full := ⟨fun ν => hX.exists_hom_app ν⟩
  have : ev.Faithful := ⟨fun h => hX.hom_eq_of_app h⟩
  have : (X.central.lift ⋙ ev).Full := h₁
  have : (X.central.lift ⋙ ev).Faithful := h₂
  have := Functor.Faithful.of_comp X.central.lift ev
  have := Functor.Full.of_comp_faithful X.central.lift ev
  have : X.central.lift.EssSurj := ⟨fun z => by
    obtain ⟨e, ⟨i⟩⟩ : (X.central.fn o).essImage (z.app o) := by
      rw [h₃]; exact LinearGrayCat.CentralEnd.mugerCenter_app z o
    exact ⟨e, ⟨ev.preimageIso i⟩⟩⟩
  exact { }

end IsDeterminedAt

end FurtherProofs.Cells
