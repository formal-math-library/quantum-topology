/-
Functors out of the product of two regular module categories along vector spaces.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.ZigzagObjects
import Canon.Lemmas.FusionFieldTheory.Separable.Composite
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence
import Canon.Lemmas.TensorCat.TCSep.VectSeparable

/-!
# The free bimodule category of rank one

The product along vector spaces of the regular left module category of `A` and the regular right
one of `B` is free on the pure tensor of the two units: for separable `A` every object of a
bimodule category from `A` to `B` is the value there of a bimodule functor. For `A = B` and the
unit this is the tensor product, obtained from the counit of an adjunction.

## Main results

* `FusionFieldTheory.Dualizable.exists_hom_regular_pure_unit`: the tensor product.
* `FusionFieldTheory.Dualizable.exists_hom_pure_unit`: functors to every object.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

universe w

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k}

/-- A bimodule functor from the product of the two regular module categories to the tensor
category that takes the pair of units to the unit. -/
theorem exists_hom_regular_pure_unit [PerfectField k] (hA : IsSeparable k A.carrier)
    {P : FinBimodCat k A A} (c : Composite (regularVect A) (vectRegular A) P) :
    ∃ μ : P ⟶ regular A,
      Nonempty (μ.toFunctor.obj (pureTensor c (𝟙_ A.carrier) (𝟙_ A.carrier)) ≅ 𝟙_ A.carrier) := by
  have : IsSemisimple (regularVect A).carrier := hA.2.1.toIsSemisimple
  obtain ⟨N₀, adj, -⟩ :=
    (Separable.exists_adjunction hA FinTensorCat.isSeparable_vect (regularVect A)).2
  obtain ⟨X, Y, cX, cY, h₁, a, a', h₂, ⟨i₁, -⟩, ⟨-, -, -, -, ia, -⟩, -, ⟨χ⟩, ⟨i₂, -⟩, ⟨φ⟩⟩ :=
    adj.right_zigzag
  let u : A.carrier := 𝟙_ A.carrier
  obtain ⟨a₀, ⟨e₀⟩⟩ := exists_iso_pureTensor_unit_right adj.compGF
    (adj.unit.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier))
  obtain ⟨g, hg⟩ := exists_vectRegular_hom a₀
  obtain ⟨h, ⟨ih, -⟩⟩ := exists_isInduced c adj.compFG (𝟙 (regularVect A)) g
  let v : (regularVect A).carrier := u
  let q : A.carrier := adj.counit.toFunctor.obj (pureTensor adj.compFG v a₀)
  -- the zigzag at the unit
  let e₁ : h₁.toFunctor.obj v ≅ pureTensor cX v (pureTensor adj.compGF a₀ u) :=
    h₁.toFunctor.mapIso (ρᵣ v).symm ≪≫ i₁ v (𝟙_ (FinTensorCat.vect k).carrier) ≪≫
      pureTensorIso cX (Iso.refl _) e₀
  let e₂ : pureTensor cY (pureTensor adj.compFG v a₀) v ≅
      a'.toFunctor.obj (h₁.toFunctor.obj v) :=
    (objIso χ _).symm ≪≫ a'.toFunctor.mapIso (ia v a₀ v ≪≫ e₁.symm)
  let e₃ : (q ⊗ u : A.carrier) ≅ u :=
    (i₂ _ v).symm ≪≫ h₂.toFunctor.mapIso e₂ ≪≫ objIso φ v
  exact ⟨h ≫ adj.counit, ⟨adj.counit.toFunctor.mapIso
    (ih v u ≪≫ pureTensorIso adj.compFG (Iso.refl _) ((hg u).some ≪≫ ρᵣ a₀)) ≪≫
      (ρ_ q).symm ≪≫ e₃⟩⟩

/-- Every object of a bimodule category is the value on the pair of units of a bimodule functor
from the product of the two regular module categories. -/
theorem exists_hom_pure_unit [PerfectField k] (hA : IsSeparable k A.carrier)
    {N₀ : FinBimodCat k A B} (c₀ : Composite (regularVect A) (vectRegular B) N₀)
    {N : FinBimodCat k A B} (n : N.carrier) :
    ∃ f : N₀ ⟶ N,
      Nonempty (f.toFunctor.obj (pureTensor c₀ (𝟙_ A.carrier) (𝟙_ B.carrier)) ≅ n) := by
  obtain ⟨P, ⟨c⟩⟩ := exists_composite (regularVect A) (vectRegular A)
  obtain ⟨μ, ⟨eμ⟩⟩ := exists_hom_regular_pure_unit hA c
  obtain ⟨X, ⟨cX⟩⟩ := exists_composite P N
  obtain ⟨Q, ⟨cQ⟩⟩ := exists_composite (vectRegular A) N
  obtain ⟨Y, ⟨cY⟩⟩ := exists_composite (regularVect A) Q
  obtain ⟨a, a', ⟨-, -, -, -, ia, -⟩, ⟨χ⟩, -⟩ := Composite.exists_isAssociator c cX cQ cY
  obtain ⟨g, hg⟩ := exists_vectRegular_hom (pureTensor cQ (𝟙_ A.carrier) n)
  obtain ⟨h, ⟨ih, -⟩⟩ := exists_isInduced c₀ cY (𝟙 (regularVect A)) g
  obtain ⟨l, ⟨il, -⟩⟩ := exists_isInduced cX (Composite.leftUnit N) μ (𝟙 N)
  exact ⟨h ≫ a' ≫ l, ⟨(a' ≫ l).toFunctor.mapIso (ih _ _ ≪≫
      pureTensorIso cY (Iso.refl _) ((hg (𝟙_ B.carrier)).some ≪≫ ρᵣ _) ≪≫
        (ia (𝟙_ A.carrier) (𝟙_ A.carrier) n).symm) ≪≫
    l.toFunctor.mapIso (objIso χ _) ≪≫ il _ n ≪≫
      ((MonoidalLeftAction.curriedAction A.carrier N.carrier).mapIso eμ).app n ≪≫ λₗ n⟩⟩

end

end FusionFieldTheory.Dualizable
