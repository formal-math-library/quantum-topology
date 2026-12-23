/-
The 1-morphisms of the centre of a connected fusion 2-category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorRetraction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SubcategorySemisimple
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Linear
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingSum
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitConstraint
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.ConnectedCentre

/-!
# 1-morphisms of the centre of a connected fusion 2-category

Let every nonzero object of a fusion 2-category receive a nonzero 1-morphism from the unit. Then the
1-morphisms between two half-braided objects are those below that commute with all endomorphisms of
the unit. They form a finite semisimple category, and they have adjoints.

* `FurtherProofs.EmergentFermions.exists_hom_iff_commutesWith`
* `FurtherProofs.EmergentFermions.isFiniteSemisimple_halfBraided`
* `FurtherProofs.EmergentFermions.hasAdjoints_halfBraided`
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

/-- When every object is a retract of the unit, the 1-morphisms of the centre are those below that
commute with the endomorphisms of the unit. -/
theorem exists_hom_iff_commutesWith (r : ∀ x, PointRetraction MC.tensorUnit.unit x)
    {X Y : HalfBraided MC} {f : X.obj ⟶ Y.obj} :
    (∃ F : X ⟶ Y, TwoHalfBraiding.Hom.hom F = f) ↔
      CommutesWith ⊤ X.braiding.squares Y.braiding.squares f :=
  ⟨fun ⟨F, hF⟩ => hF ▸ .of_cellNatural (TwoHalfBraiding.Hom.natural F), fun ⟨γ, hγ⟩ =>
    exists_hom_of_unit_cell r X.braiding Y.braiding f γ fun p => hγ p trivial⟩

variable {k : Type w₀} [Field k] [IsAlgClosed k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] (hC : IsFusionTwoCategory k MC)
  (hconn : ∀ c : M, ¬ IsZero (𝟙 c) → ∃ f : MC.tensorUnit.unit ⟶ c, ¬ IsZero f)
  {X Y : HalfBraided MC}
include hC hconn

/-- **The 1-morphisms of the centre** of a connected fusion 2-category form finite semisimple
categories. -/
theorem isFiniteSemisimple_halfBraided :
    letI := preadditiveHalfBraided hC.isLinear
    letI := linearHalfBraided hC.isLinear
    Linear.IsFiniteSemisimple k (X ⟶ Y) := by
  let _ := preadditiveHalfBraided hC.isLinear
  let _ := linearHalfBraided hC.isLinear
  have := hC.isLinear.toLocallyLinear
  have hM := hC.isFiniteSemisimpleTwoCategory
  choose r _ _ using Reduction.exists_pointRetraction_of_connected hM MC.tensorUnit.unit hconn
  let V : (X ⟶ Y) ⥤ (X.obj ⟶ Y.obj) := (HalfBraided.forget MC).mapFunctor X Y
  have : V.Full := ⟨fun η => ⟨⟨η, cellCompatible_of_retraction r η⟩, rfl⟩⟩
  have : V.Faithful := ⟨fun h => Subtype.ext h⟩
  have : V.Additive := ⟨rfl⟩
  have : V.Linear k := ⟨fun _ _ => rfl⟩
  have hV := hM.isFiniteSemisimple X.obj Y.obj
  refine Reduction.isFiniteSemisimple_of_closed V (fun f g t => ?_) (fun {n} f => ?_) hV
  · obtain ⟨F, hF⟩ := (exists_hom_iff_commutesWith r).2 (.of_retract (nonempty_app_lApp_iso _)
      (nonempty_app_lApp_iso _) t ((exists_hom_iff_commutesWith r).1 ⟨f, rfl⟩))
    exact ⟨F, ⟨eqToIso hF⟩⟩
  · have := hV.1
    let b := biproduct.bicone fun i => V.obj (f i)
    obtain ⟨F, hF⟩ := (exists_hom_iff_commutesWith r).2 (.of_sum (f := b.pt)
      (nonempty_app_lApp_iso _) (nonempty_app_lApp_iso _) hC.isLinear Finset.univ b.ι b.π
        biproduct.total fun j _ => (exists_hom_iff_commutesWith r).1 ⟨f j, rfl⟩)
    exact ⟨F, b, ⟨biproduct.isBilimit _⟩, ⟨eqToIso hF⟩⟩

/-- **Every 1-morphism of the centre** of a connected fusion 2-category has adjoints. -/
theorem hasAdjoints_halfBraided (f : X ⟶ Y) : HasAdjoints f := by
  have := hC.isLinear.toLocallyLinear
  have hM := hC.isFiniteSemisimpleTwoCategory
  choose r _ _ using Reduction.exists_pointRetraction_of_connected hM MC.tensorUnit.unit hconn
  have hf := (exists_hom_iff_commutesWith r).1 ⟨f, rfl⟩
  obtain ⟨⟨g, ⟨adj⟩⟩, ⟨g', ⟨adj'⟩⟩⟩ := hM.hasAdjoints (TwoHalfBraiding.Hom.hom f)
  constructor
  · obtain ⟨G, rfl⟩ := (exists_hom_iff_commutesWith r).2 (.of_adjunction (nonempty_app_lApp_iso _)
      (nonempty_app_lApp_iso _) adj hf)
    exact ⟨G, ⟨⟨adj.unit, cellCompatible_of_retraction r _⟩,
      ⟨adj.counit, cellCompatible_of_retraction r _⟩, Subtype.ext adj.left_triangle,
      Subtype.ext adj.right_triangle⟩⟩
  · obtain ⟨G, rfl⟩ := (exists_hom_iff_commutesWith r).2 (.of_adjunction' (nonempty_app_lApp_iso _)
      (nonempty_app_lApp_iso _) adj' hf)
    exact ⟨G, ⟨⟨adj'.unit, cellCompatible_of_retraction r _⟩,
      ⟨adj'.counit, cellCompatible_of_retraction r _⟩, Subtype.ext adj'.left_triangle,
      Subtype.ext adj'.right_triangle⟩⟩

end FurtherProofs.EmergentFermions
