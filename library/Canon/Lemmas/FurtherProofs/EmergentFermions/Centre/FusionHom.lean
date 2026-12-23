/-
1-morphisms of the centre of a fusion 2-category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConnectedDual
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.LocallyLinear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SemisimpleHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Invariance
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.ProductLines
import Canon.Lemmas.ShortProofs.HigherFusion.FiniteSemisimpleTransfer

/-!
# 1-morphisms of the centre of a fusion 2-category

Every fusion 2-category has the Drinfeld centre of a connected one. So the 1-morphisms between two
half-braided objects form a finite semisimple category, and they have adjoints.

* `FurtherProofs.EmergentFermions.isFiniteSemisimple_centre`
* `FurtherProofs.EmergentFermions.hasAdjoints_centre`
* `FurtherProofs.EmergentFermions.simple_id_centre`
* `FurtherProofs.EmergentFermions.exists_pointRetraction_centre`
* `FurtherProofs.EmergentFermions.nonempty_retract_centre`
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction FarTopology.Fusion Limits
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} {k : Type w₀} [Field k]
  [IsAlgClosed k] [CharZero k] [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  (hC : IsFusionTwoCategory k MC)
include hC

private theorem isFiniteSemisimple_and_hasAdjoints :
    letI := preadditiveHalfBraided hC.isLinear
    letI := linearHalfBraided hC.isLinear
    (∀ X Y : HalfBraided MC, Linear.IsFiniteSemisimple k (X ⟶ Y)) ∧
      ∀ {X Y : HalfBraided MC} (f : X ⟶ Y), HasAdjoints f := by
  let _ := preadditiveHalfBraided hC.isLinear
  let _ := linearHalfBraided hC.isLinear
  obtain ⟨M, _, _, _, _, A, _, hM, hA, ⟨F⟩, _, hE, hconn⟩ :=
    exists_connected_dual_of_freeRetraction hC
  let _ := preadditiveHalfBraided hE.isLinear
  let _ := linearHalfBraided hE.isLinear
  obtain ⟨m, hm⟩ := hA.1
  obtain ⟨-, -, K, hK, hl⟩ := (isLinearDrinfeldCentre_dual_iff hC hE hM F hm).1
    ((centreLaws_of_isFusionTwoCategory hC).isLinearDrinfeldCentre hC.isLinear)
  have he (X Y : HalfBraided MC) : ((toHalfBraided K).mapFunctor X Y).IsEquivalence :=
    hK.isEquivalence_lift X Y
  have (X Y : HalfBraided MC) : ((toHalfBraided K).mapFunctor X Y).Additive :=
    ⟨fun {_ _ _ _} => Subtype.ext (hl.additive X Y).map_add⟩
  have (X Y : HalfBraided MC) : ((toHalfBraided K).mapFunctor X Y).Linear k :=
    ⟨fun η r => Subtype.ext ((hl.linear X Y).map_smul η r)⟩
  have h := ShortProofs.HigherFusion.isFiniteSemisimple_hom_of_equivalence (toHalfBraided K) he
    fun _ _ => isFiniteSemisimple_halfBraided hE hconn
  have (X Y : HalfBraided MC) : IsIdempotentComplete (X ⟶ Y) :=
    have := (h X Y).1
    inferInstance
  refine ⟨h, ShortProofs.HigherFusion.hasAdjoints_of_equivalence (toHalfBraided K) he (fun Y => ?_)
    (hasAdjoints_halfBraided hE hconn)⟩
  obtain ⟨b, f, e, he'⟩ := hK.exists_equivalence Y.obj Y.braiding
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_of_below (X := (toHalfBraided K).obj b) (Y := Y) f
    (he' ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩)
  exact ⟨b, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩⟩

/-- **The 1-morphisms of the centre** of a fusion 2-category form finite semisimple categories. -/
theorem isFiniteSemisimple_centre (X Y : HalfBraided MC) :
    letI := preadditiveHalfBraided hC.isLinear
    letI := linearHalfBraided hC.isLinear
    Linear.IsFiniteSemisimple k (X ⟶ Y) :=
  (isFiniteSemisimple_and_hasAdjoints hC).1 X Y

/-- **Every 1-morphism of the centre** of a fusion 2-category has adjoints. -/
theorem hasAdjoints_centre {X Y : HalfBraided MC} (f : X ⟶ Y) : HasAdjoints f :=
  (isFiniteSemisimple_and_hasAdjoints hC).2 f

/-- A half-braided object is simple if its object is. -/
theorem simple_id_centre {X : HalfBraided MC} (hX : Simple (𝟙 X.obj)) :
    letI := preadditiveHalfBraided hC.isLinear
    Simple (𝟙 X) := by
  let _ := preadditiveHalfBraided hC.isLinear
  let _ := linearHalfBraided hC.isLinear
  have := hC.isLinear.toLocallyLinear
  have := (isFiniteSemisimple_centre hC X X).1
  refine simple_of_scalar_end (k := k) (fun h => Simple.not_isZero (𝟙 X.obj) ?_) fun η => ?_
  · exact (IsZero.iff_id_eq_zero _).2 (congrArg Subtype.val ((IsZero.iff_id_eq_zero _).1 h))
  · obtain ⟨c, hc⟩ := exists_eq_smul_id_of_simple
      (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple _ _) (S := 𝟙 X.obj) η.1
    exact ⟨c, Subtype.ext hc⟩

/-- **1-morphisms to a simple object exhibit it as a retract** in the centre. -/
theorem exists_pointRetraction_centre {X Y : HalfBraided MC} (hY : Simple (𝟙 Y.obj)) (f : X ⟶ Y)
    (hf : ¬ IsZero (TwoHalfBraiding.Hom.hom f)) :
    ∃ r : PointRetraction X Y, r.point = f ∧ Nonempty (f ⊣ r.back) := by
  let _ := preadditiveHalfBraided hC.isLinear
  let _ := linearHalfBraided hC.isLinear
  have := hC.isLinear.toLocallyLinear
  have := locallyLinear_halfBraided hC.isLinear
  obtain ⟨⟨g, ⟨adj⟩⟩, -⟩ := hasAdjoints_centre hC f
  have := (isFiniteSemisimple_centre hC Y Y).1
  have := simple_id_centre hC hY
  obtain ⟨s, hs⟩ := exists_section_of_simple (counit_ne_zero (k := k) adj fun h => hf
    ((IsZero.iff_id_eq_zero _).2 (congrArg Subtype.val ((IsZero.iff_id_eq_zero _).1 h))))
  exact ⟨⟨f, g, s, adj.counit, hs⟩, rfl, ⟨adj⟩⟩

/-- The identity of a simple object is a retract of the monad of an adjunction in the centre. -/
theorem nonempty_retract_centre {X Y : HalfBraided MC} (hX : Simple (𝟙 X.obj)) {f : X ⟶ Y}
    {g : Y ⟶ X} (adj : f ⊣ g) (hf : ¬ IsZero (TwoHalfBraiding.Hom.hom f)) :
    Nonempty (Retract (𝟙 X) (f ≫ g)) := by
  let _ := preadditiveHalfBraided hC.isLinear
  let _ := linearHalfBraided hC.isLinear
  have := hC.isLinear.toLocallyLinear
  have := locallyLinear_halfBraided hC.isLinear
  have := (isFiniteSemisimple_centre hC X X).1
  have := simple_id_centre hC hX
  obtain ⟨r, hr⟩ := exists_retraction_of_simple (unit_ne_zero (k := k) adj fun h => hf
    ((IsZero.iff_id_eq_zero _).2 (congrArg Subtype.val ((IsZero.iff_id_eq_zero _).1 h))))
  exact ⟨⟨adj.unit, r, hr⟩⟩

end FurtherProofs.EmergentFermions
