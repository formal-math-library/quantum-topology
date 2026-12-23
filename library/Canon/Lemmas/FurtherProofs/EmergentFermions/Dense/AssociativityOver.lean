/-
Associativity cells from those at the images of a dense monoidal homomorphism.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.AssociativityImages
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Comparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Lift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit

/-!
# Associativity cells over associativity cells

The associativity cells of a comparison of tensor products, given at the images of a monoidal
homomorphism `H` whose images cover, extend to all objects.

## Main definitions and results

* `FurtherProofs.EmergentFermions.tensorData`: homomorphism data from a comparison of tensor
  products and its associativity cells.
* `FurtherProofs.EmergentFermions.exists_assoc_over`: the associativity cells.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory TensorComparison MonoidalHomomorphismData
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

section Data

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'} {F : M ⥤ᵖ M'}
  (χ : Bicategory.Equivalence ((F.prod F).comp MB'.tensor) (MB.tensor.comp F))
  (e : Bicategory.Equivalence MB'.tensorUnit.unit (F.obj MB.tensorUnit.unit))
  (ω : ∀ x y z, AssocCell (S := MB.toTensorAssociator) (S' := MB'.toTensorAssociator) χ.hom x y z)
  (hω : AssocCellNatural χ.hom ω)

include e hω in
/-- Natural associativity cells have natural unit cells, without any axiom. -/
theorem exists_unitCells_of_assoc :
    ∃ (ι : Bicategory.Equivalence MB'.tensorUnit.unit (F.obj MB.tensorUnit.unit))
      (γ : ∀ x, LeftUnitCell χ.hom ι.hom x) (δ : ∀ x, RightUnitCell χ.hom ι.hom x),
      LeftUnitCellNatural χ.hom ι.hom γ ∧ RightUnitCellNatural χ.hom ι.hom δ := by
  have hχ : ∀ A B, Bicategory.IsEquivalence (χApp χ.hom A B) := fun A B =>
    (TensorComparison.isEquivalence_app χ (A, B)).1
  obtain ⟨ι, hι, ⟨δ₀⟩⟩ := exists_rightEdge_iso χ.hom (x := e.hom) ⟨_, ⟨e.unit⟩, ⟨e.counit⟩⟩
    (hχ _ _)
  obtain ⟨γ, hγ, tγ⟩ := exists_leftUnitCell hχ MB.twoUnitors MB'.twoUnitors hι hω δ₀
  obtain ⟨δ, hδ, tδ⟩ := exists_rightUnitCell hχ MB.twoUnitors MB'.twoUnitors hι hω
    (γ MB.tensorUnit.unit) (hγ (𝟙 _))
  obtain ⟨ι', ⟨η⟩, ⟨ε⟩⟩ := hι
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, γ, δ, hγ, hδ⟩

/-- Homomorphism data from a comparison of tensor products and its associativity cells. -/
def tensorData : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit where
  toPseudofunctor := F
  χ := χ
  ι := (exists_unitCells_of_assoc χ e ω hω).choose
  ω := ω
  ω_naturality := hω
  γ := (exists_unitCells_of_assoc χ e ω hω).choose_spec.choose
  γ_naturality := (exists_unitCells_of_assoc χ e ω hω).choose_spec.choose_spec.choose_spec.1
  δ := (exists_unitCells_of_assoc χ e ω hω).choose_spec.choose_spec.choose
  δ_naturality := (exists_unitCells_of_assoc χ e ω hω).choose_spec.choose_spec.choose_spec.2

end Data

section Extension

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MA : MonoidalBicategory A} {MM : MonoidalBicategory M}
  {MD : MonoidalBicategory D} (H : MonoidalHomomorphism MA MM) (K : MonoidalHomomorphism MA MD)
  (G : M ⥤ᵖ D) (τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp G)
  {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)]
  [∀ a b : M, (G.mapFunctor a b).Additive]

/-- **A comparison of tensor products has associativity cells over those of a dense monoidal
homomorphism**: if the comparison of `K` lies over that of `H`, then there are natural associativity
cells for which those of `K` lie over those of `H`. -/
theorem exists_assoc_over (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a))
    (hobj : ∀ X : M, ∃ c : ObjectCover H.obj X, ∑ i, c.part i = 𝟙 (𝟙 X))
    (hmor : ∀ {a b : A} (x : H.obj a ⟶ H.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (H.map f)))
    (hMD : MD.IsLinear k)
    (χ : Bicategory.Equivalence ((G.prod G).comp MD.tensor) (MM.tensor.comp G))
    (e : Bicategory.Equivalence MD.tensorUnit.unit (G.obj MM.tensorUnit.unit))
    (square : ∀ a b : A, K.χApp a b ≫ τ.app (MA.tensorObj a b) ≅
        (MD.tensorHom (τ.app a) (τ.app b) ≫ χApp χ.hom (H.obj a) (H.obj b)) ≫ G.map (H.χApp a b))
    (hs : ∀ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b'),
        G.OverCell
          (G.compOver (tensorUnder H K G τ f g (χNat χ.hom (H.map f) (H.map g))) (square a' b'))
          (G.compOver (square a b) (τ.naturality (MA.tensorHom f g)))
          (tensorComparisonNat K.χ.hom f g).hom (tensorComparisonNat H.χ.hom f g).hom) :
    ∃ (ω : ∀ x y z, AssocCell (S := MM.toTensorAssociator) (S' := MD.toTensorAssociator)
        χ.hom x y z) (hω : AssocCellNatural χ.hom ω),
      Nonempty (TensorOver H.toMonoidalHomomorphismData K.toMonoidalHomomorphismData
        (tensorData χ e ω hω) τ) := by
  have := hMD.toLocallyLinear
  have hG (X : M) : ∃ c : ObjectCover H.obj X, c.Splits G := by
    obtain ⟨c, hc⟩ := hobj X
    exact ⟨c, ObjectCover.Splits.comp (F := Pseudofunctor.id M) hc G⟩
  obtain ⟨ω₀, h₁, h₂⟩ := exists_assocCell_images (H := H.toMonoidalHomomorphismData)
    (K := K.toMonoidalHomomorphismData) (χ := χ.hom) (square := square) hτ hs
  let R (i : (A × A) × A) : (M × M) × M := ((H.obj i.1.1, H.obj i.1.2), H.obj i.2)
  let θ := assocSideLeft (S := MM.toTensorAssociator) (S' := MD.toTensorAssociator) χ.hom
  let θ' := assocSideRight (S := MM.toTensorAssociator) (S' := MD.toTensorAssociator) χ.hom
  have hR (X : (M × M) × M) : ∃ c : ObjectCover R X,
      c.Splits (((G.prod G).prod G).comp (tensorLeftAssoc MD.tensor)) := by
    obtain ⟨a, ha⟩ := hG X.1.1
    obtain ⟨b, hb⟩ := hG X.1.2
    obtain ⟨c, hc⟩ := hG X.2
    exact ⟨(a.prod b).prod c, (ha.tensor hMD hb).tensor hMD hc⟩
  have he {i j : (A × A) × A} (c : R i ⟶ R j) :
      SquareComm (θ.naturality c) (θ'.naturality c) (ω₀ i.1.1 i.1.2 i.2).hom
        (ω₀ j.1.1 j.1.2 j.2).hom := by
    obtain ⟨f, ⟨r⟩⟩ := hmor c.1.1
    obtain ⟨g, ⟨r'⟩⟩ := hmor c.1.2
    obtain ⟨h, ⟨r''⟩⟩ := hmor c.2
    exact Pseudofunctor.StrongTrans.commutes_of_retract (θ := θ) (θ' := θ')
      (g := (H.map f ×ₘ H.map g) ×ₘ H.map h) ⟨(r.i ×ₘ r'.i) ×ₘ r''.i, (r.r ×ₘ r'.r) ×ₘ r''.r,
        Prod.ext (Prod.ext r.retract r'.retract) r''.retract⟩ (h₂ f g h)
  obtain ⟨m, hm, hm'⟩ := exists_isoFamily_of_cover k hR (θ := θ) (θ' := θ')
    (fun i => ω₀ i.1.1 i.1.2 i.2) he
  refine ⟨fun x y z => m ((x, y), z), fun {x y z x' y' z'} f g h => hm ((f ×ₘ g) ×ₘ h),
    ⟨⟨square, hs, fun a b c => ?_⟩⟩⟩
  have h := h₁ a b c
  have e₁ : m ((H.obj a, H.obj b), H.obj c) = ω₀ a b c := hm' ((a, b), c)
  rw [← e₁] at h
  exact h

end Extension

end FurtherProofs.EmergentFermions

end
