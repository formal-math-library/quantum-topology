import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CentreAtObject

/-!
# The centre of a Morita context

A Morita context is a linear Gray category whose central endomorphisms are determined at each
object.  So the central endomorphisms of a Morita context over `sVect` form `sVect`.

## Main definitions

* `FurtherProofs.Cells.IsConnectedAt`: linear Gray categories in which one unit generates.

## Main results

* `FurtherProofs.Cells.IsConnectedAt.exists_generates`: one object generates each 2-category of
  morphisms.
* `FurtherProofs.Cells.IsConnectedAt.isDeterminedAt`: central endomorphisms are determined by
  their values at one object.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat Limits

namespace FurtherProofs.Cells

open MultifusionClassification ShortProofs.HigherFusion

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l o : ι}

/-- A linear Gray category is *connected at* `o` if its categories of 2-morphisms are finite
semisimple, it has adjoints, duals and fusion units, none of its 2-categories of morphisms is zero
and the unit of `o` generates the endomorphisms of `o`. -/
structure IsConnectedAt (D : LinearGrayCat.{w, u} k ι) (o : ι) : Prop where
  /-- The categories of 2-morphisms are finite semisimple. -/
  isFiniteSemisimple (i j : ι) (x y : D.hom i j) : Linear.IsFiniteSemisimple k (x ⟶ y)
  /-- Every 1-morphism of the 2-categories of morphisms has adjoints. -/
  hasAdjoints {i j : ι} {x y : D.hom i j} (f : x ⟶ y) : HasAdjoints f
  /-- Every object has duals. -/
  hasDuals : D.HasDuals
  /-- The endomorphisms of each unit form a fusion category. -/
  isFusion (i : ι) : IsFusion k (D.EndUnit i)
  /-- No 2-category of morphisms is zero. -/
  exists_not_isZero (i j : ι) : ∃ x : D.hom i j, ¬ IsZero (𝟙 x)
  /-- The unit of `o` generates its endomorphisms. -/
  generates_unit : (D.hom o o).Generates fun _ : PUnit.{1} => D.unit o

/-- A Morita context is connected at each object. -/
theorem _root_.ShortProofs.HigherFusion.InvertibleContext.isConnectedAt {E : Type u₁}
    [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
    {X : CentralCat.{w, u} k ι E} (hX : InvertibleContext k X) (o : ι) :
    IsConnectedAt X.toGrayCat o :=
  ⟨hX.isFiniteSemisimple, hX.hasAdjoints, hX.hasDuals, hX.isFusion, hX.exists_not_isZero,
    WittInvertible.generates_unit hX o⟩

namespace IsConnectedAt

variable (hD : IsConnectedAt D o)

include hD

/-- The unit of the target of a nonzero object is a condensate of a product with it. -/
theorem exists_isCondensate {x : D.hom i j} (hx : ¬ IsZero (𝟙 x)) :
    ∃ y : D.hom j i,
      (D.hom j j).IsCondensate (fun _ : PUnit.{1} => D.tensor y x) (D.unit j) := by
  obtain ⟨-, y, hyx⟩ := hD.hasDuals x
  have := hD.isFusion j
  exact ⟨y, ShortProofs.FusionTwo.isCondensate_unit_dual D hD.hasAdjoints
    (FurtherNotions.WittBimodule.not_isZero_id_leftDual hyx hx) hyx⟩

/-- It is determined at `o`. -/
theorem isDeterminedAt : IsDeterminedAt D o where
  isFiniteSemisimple := hD.isFiniteSemisimple
  generates_unit := hD.generates_unit
  exists_isCondensate i j := (hD.exists_not_isZero i j).imp fun _ hx => hD.exists_isCondensate hx

/-- **One object generates each 2-category of morphisms.** -/
theorem exists_generates (i j : ι) :
    ∃ x : D.hom i j, (D.hom i j).Generates fun _ : PUnit.{1} => x := by
  obtain ⟨x, hx⟩ := hD.exists_not_isZero i o
  obtain ⟨y, hy⟩ := hD.exists_not_isZero o j
  obtain ⟨⟨z, hxz⟩, -⟩ := hD.hasDuals x
  have := hD.isFusion i
  have h₁ := ShortProofs.FusionTwo.isCondensate_unit_dual D hD.hasAdjoints hx hxz
  have h₂ : (D.hom i j).Generates fun v => D.tensor x v := fun w => by
    have h₂ := h₁.map (D.right w)
    simp only [D.unit_tensor, D.tensor_assoc] at h₂
    obtain ⟨m, a, h₂⟩ := h₂
    exact ⟨m, fun _ => D.tensor z w, h₂⟩
  obtain ⟨z, hz⟩ := hD.exists_isCondensate hy
  exact ⟨D.tensor x y, h₂.trans fun v => (hD.isDeterminedAt.generates_single hz v).map (D.left x)⟩

end IsConnectedAt

end FurtherProofs.Cells
