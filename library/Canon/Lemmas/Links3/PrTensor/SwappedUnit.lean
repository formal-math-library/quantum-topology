/-
A presentation of a centered bimodule category as its composite with a regular one that is not given
by the left action.
-/
import Canon.BraidedDualizability.BimoduleAdjunction
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.PointProduct
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.Vertical
import Canon.Lemmas.BraidedDualizability.RelativeProductUnit
import Canon.Lemmas.PrTensor.RegularCentral

/-!
# The left action followed by an exchange of indices

The pairs of vector spaces are a centered bimodule category over the vector spaces.

* `Published3.swappedUnit k`: the presentation of it as the composite of the regular centered
  bimodule and itself by `(c, m) ↦ (p ↦ c ⊗ m (σ p))`, where `σ` exchanges the two indices.
* `Published3.not_isLeftUnitBimodComposite_swappedUnit`: this is not the left action.
-/

namespace Published3

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor
open BraidedDualizability BraidedDualizability.FamilyDual
open scoped MonoidalLeftAction MonoidalRightAction

universe u

attribute [local instance] famPreadditive famLinear

/-- The vector spaces as a central algebra over themselves. -/
noncomputable abbrev pointAlg (k : Type u) [Field k] :
    CentralAlg (famBr k PUnit.{u + 1}) (famBr k PUnit.{u + 1}) :=
  famAlg id id

/-- The pairs of vector spaces as a centered bimodule category over the vector spaces. -/
noncomputable abbrev pairBimod (k : Type u) [Field k] : CenteredBimod (pointAlg k) (pointAlg k) :=
  famCentered id id id id (fun _ : ULift.{u} Bool => PUnit.unit) (fun _ => PUnit.unit)
    (fun _ => rfl) (fun _ => rfl)

/-- The exchange of the two indices. -/
def swapIndex (x : ULift.{u} Bool) : ULift.{u} Bool := ⟨!x.down⟩

/-- The left action on pairs followed by the exchange of the two indices, as a presentation of the
composite of the regular centered bimodule and the pairs. -/
noncomputable def swappedUnit (k : Type u) [Field k] :
    CenteredBimod.Composite (CenteredBimod.regular (pointAlg k)) (pairBimod k) (pairBimod k) := by
  let b : ULift.{u} Bool → PUnit.{u + 1} := fun _ => PUnit.unit
  let e' : ULift.{u} Bool ≃ PUnit.{u + 1} × ULift.{u} Bool :=
    { toFun := fun x => (PUnit.unit, swapIndex x)
      invFun := fun y => swapIndex y.2
      left_inv := fun x => ULift.ext _ _ (Bool.not_not x.down)
      right_inv := fun y => Prod.ext rfl (ULift.ext _ _ (Bool.not_not y.2.down)) }
  letI := leftActionAlong (k := k) b
  letI := rightActionAlong (k := k) b
  letI := leftActionAlong (k := k) (id : PUnit.{u + 1} → PUnit.{u + 1})
  letI := rightActionAlong (k := k) (id : PUnit.{u + 1} → PUnit.{u + 1})
  let B := pointwiseBalanced (k := k) (g := id) (q := b) (α := b) (β := swapIndex) fun _ => rfl
  refine CenteredBimod.Composite.ofCenteringEq
    { functor := B
      bimoduleStructure :=
        pointwiseBimoduleStructure (k := k) (g := id) (q := b) (α := b) (β := swapIndex) id b
          fun _ => rfl
      isRelativeDeligneKellyProduct :=
        isRelativeDeligneKellyProduct_of_isDeligneKellyProduct B
          ((isDeligneKellyProduct_famTensor (k := k) e').of_iso
            (NatIso.ofComponents
              (fun x => NatIso.ofComponents (fun y => Iso.refl _) fun {y y'} f => funext fun p => by
                change (𝟙 (x (b p)) ⊗ₘ f (swapIndex p)) ≫ 𝟙 _ = 𝟙 _ ≫ x (b p) ◁ f (swapIndex p)
                simp)
              fun {x x'} f => NatTrans.ext (funext fun y => funext fun p => by
                change (f (b p) ⊗ₘ 𝟙 (y (swapIndex p))) ≫ 𝟙 _ = 𝟙 _ ≫ f (b p) ▷ y (swapIndex p)
                simp)))
          (fun x => (rightActionAlong_bilinear (k := k) id).2 x) natTrans_ext_unit }
    fun r x y => funext fun p => ?_
  change (centeringAt r.1 r.2 rfl rfl (x (b p) ⊗ y (swapIndex p))).hom =
    (α_ (r.1 (b p) ⊗ r.2 (b p)) (x (b p)) (y (swapIndex p))).inv ≫
      (β_ (r.1 (b p) ⊗ r.2 (b p)) (x (b p))).hom ▷ y (swapIndex p) ≫
        (balancingAt (x (b p)) (fun i => r.1 i ⊗ r.2 i) (rfl : b p = b p) (y (swapIndex p))).hom ≫
          x (b p) ◁ (centeringAt r.1 r.2 rfl rfl (y (swapIndex p))).hom ≫
            (α_ (x (b p)) (y (swapIndex p)) (r.1 (b p) ⊗ r.2 (b p))).inv
  simp only [centeringAt_rfl, balancingAt, eqToIso_refl, whiskerRightIso_refl,
    whiskerLeftIso_refl, Iso.trans_refl]
  exact BraidedCategory.braiding_tensor_right_hom _ _ _

/-- The left action followed by the exchange of the two indices is not isomorphic to the left
action: it sends the unit object and the pair of the field and the zero space to the exchanged
pair. -/
theorem not_isLeftUnitBimodComposite_swappedUnit (k : Type u) [Field k] :
    ¬ IsLeftUnitBimodComposite (swappedUnit k).toComposite := by
  rintro ⟨e, -⟩
  let x : Fam k (ULift.{u} Bool) := fun l =>
    match l with
    | ⟨true⟩ => 𝟙_ (ModuleCat.{u} k)
    | ⟨false⟩ => ModuleCat.of k PUnit.{u + 1}
  have h₀ : IsZero (𝟙_ (ModuleCat.{u} k) ⊗ x ⟨false⟩) :=
    (tensorLeft (𝟙_ (ModuleCat.{u} k))).map_isZero
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit.{u + 1}))
  have h₁ : IsZero (𝟙_ (ModuleCat.{u} k) ⊗ x ⟨true⟩) :=
    h₀.of_iso
      { hom := (e (𝟙_ _) x).inv ⟨true⟩
        inv := (e (𝟙_ _) x).hom ⟨true⟩
        hom_inv_id := congrFun (e (𝟙_ _) x).inv_hom_id _
        inv_hom_id := congrFun (e (𝟙_ _) x).hom_inv_id _ }
  exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k (h₁.of_iso (λ_ _).symm)

end Published3
