/-
A crossed braiding determines the structures of its translations.
-/
import Canon.Lemmas.TensorCat.GCentre.FusionAnchor
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedFunctor

/-!
# A crossed braiding determines the structures of its translations

Let two braided `G`-crossed structures on a fusion category have the same, faithful, grading. A
family of natural isomorphisms between their translations that carries the one crossed braiding to
the other is monoidal and compatible with the compositions of translations: tensor structures and
compositions can be read off from the crossed braiding by the two hexagons.

* `FurtherNotions.CrossedRigidity.isMonoidal`: the isomorphisms are monoidal.
* `FurtherNotions.CrossedRigidity.composition`: they are compatible with the compositions.
-/

noncomputable section

namespace FurtherNotions.CrossedRigidity

open CategoryTheory MonoidalCategory TensorCat TensorCat.BraidedGCrossed
open Functor.LaxMonoidal

universe w v u t

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type t} [Group G] {D : Type u}
  [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
  {B B' : BraidedGCrossed k G D} (hf : B'.grading.IsFaithful)
  (hB : ∀ g X, B.grading.component g X → B'.grading.component g X)
  (θ : ∀ g, B.action.F g ≅ B'.action.F g)
  (hθ : ∀ g X (hX : B.grading.component g X) Y,
    (B.braiding g X hX Y).hom ≫ (θ g).hom.app Y ▷ X = (B'.braiding g X (hB g X hX) Y).hom)

/-- The identity functor from the one structure to the other. -/
def identity : Tensorator (fun _ _ _ => (1 : kˣ)) B B' where
  functor := 𝟭 D
  map_component := hB
  tensorIso _ _ := Iso.refl _
  tensorIso_naturality _ _ := by simp
  tensorIso_assoc _ _ _ := by simp

include hθ

omit [IsAlgClosed k] [IsFusion k D] in
/-- It carries braidings to braidings. -/
theorem mapsBraiding_identity : (identity hB).MapsBraiding θ := fun g X hX Y =>
  (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((hθ g X hX Y).trans (Category.id_comp _).symm)

include hf

/-- **Translations with one crossed braiding have one tensor structure.** -/
theorem isMonoidal (g : G) : NatTrans.IsMonoidal (θ g).hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  obtain ⟨a⟩ := Grading.nonempty_anchor_of_isFaithful k B'.grading hf
  refine isMonoidal_of_tensor (θ g) fun Y Z => ?_
  have h := (identity hB).tensor_of_mapsBraiding (a' := a) (fun _ _ _ => rfl)
    (mapsBraiding_identity hB θ hθ) g Y Z
  simpa [identity] using h

/-- **Translations with one crossed braiding have one composition.** -/
theorem composition (g h : G) (Y : D) :
    (θ g).hom.app ((B.action.F h).obj Y) ≫ (B'.action.F g).map ((θ h).hom.app Y) ≫
        (B'.action.γ g h).hom.app Y =
      (B.action.γ g h).hom.app Y ≫ (θ (g * h)).hom.app Y := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  obtain ⟨a⟩ := Grading.nonempty_anchor_of_isFaithful k B'.grading hf
  exact (identity hB).compatible_γ_of_mapsBraiding (a' := a) g h (fun _ => ⟨rfl, rfl, rfl⟩)
    (mapsBraiding_identity hB θ hθ) Y

end FurtherNotions.CrossedRigidity
