/-
Monoidal structures pass forward along dense local equivalences.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.PushAssociahedron
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.PushAssociator
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.PushPentagonator
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.Coherence

/-!
# Monoidal structures pass forward

Let `J` be a pseudofunctor from a monoidal bicategory that is an equivalence on every category of
1-morphisms and whose values cover all objects, with an equivalence between `J x ⊗ J y` and
`J (x ⊗ y)`. Then the target has a monoidal structure with the same tensor product and the same unit
for which `J` is monoidal.

* `FurtherProofs.EmergentFermions.exists_pushed_monoidalBicategory`.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}
  {N : Type u₂} [Bicategory.{w₂, v₂} N] [∀ a b : N, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : N, Linear k (a ⟶ b)] {MN₀ : MonoidalBicategory N}
  (hN : MN₀.IsLinear k) (hid : ∀ a b : N, IsIdempotentComplete (a ⟶ b))
  [∀ a b : N, HasFiniteBiproducts (a ⟶ b)]
  {J : B ⥤ᵖ N} [∀ a b, (J.mapFunctor a b).IsEquivalence]
  (hJ : ∀ X, ∃ c : ObjectCover J.obj X, ∑ i, c.part i = 𝟙 (𝟙 X))
  (χ : Bicategory.Equivalence ((J.prod J).comp MN₀.tensor) (MB.tensor.comp J))

include hN hid hJ χ

/-- **A monoidal structure passes forward** along a dense local equivalence that respects tensor
products. -/
theorem exists_pushed_monoidalBicategory :
    ∃ MN : MonoidalBicategory N, MN.tensor = MN₀.tensor ∧
      MN.tensorUnit.unit = MN₀.tensorUnit.unit ∧ MN.IsLinear k ∧
        ∃ H : MonoidalHomomorphism MB MN, H.toPseudofunctor = J := by
  obtain ⟨a, ω, hω⟩ := exists_pushed_associator hN hJ hid χ
  obtain ⟨π, hπ⟩ := exists_pushed_pentagonator hN hid hJ χ hω
  obtain ⟨e⟩ := exists_unit_image hN hid hJ χ
  let U : TensorUnit ⟨MN₀.tensor, a⟩ :=
    ⟨MN₀.tensorUnit.unit, MN₀.tensorUnit.leftUnitor, MN₀.tensorUnit.rightUnitor⟩
  let MN := monoidalOfUnit (pushed_associahedron hN hid hJ χ hω hπ) U
  exact ⟨MN, rfl, rfl, { hN with }, homomorphismOfTensor (MB' := MN) χ e ω hω hπ, rfl⟩

end FurtherProofs.EmergentFermions
