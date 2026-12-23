/-
The unit passes forward along a dense local equivalence.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Transformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.Unit

/-!
# The unit passes forward

Let `J` be a pseudofunctor between monoidal bicategories that is an equivalence on every category of
1-morphisms and whose values cover all objects, with an equivalence between `J x ⊗ J y` and
`J (x ⊗ y)`. Then `J` carries the unit to the unit
(`FurtherProofs.EmergentFermions.exists_unit_image`).
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits Pseudofunctor StrongTrans TensorComparison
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

open Checks.MonoidalBicategory

include hN hid hJ χ

/-- **The unit passes forward** along a dense local equivalence that respects tensor products. -/
theorem exists_unit_image :
    Nonempty (Bicategory.Equivalence MN₀.tensorUnit.unit (J.obj MB.tensorUnit.unit)) := by
  have := hN.toLocallyLinear
  let u := MB.tensorUnit.unit
  let F : N ⥤ᵖ N := (Bicategory.Prod.sectL N (J.obj u)).toPseudofunctor.comp MN₀.tensor
  let E₁ := assocSource (assocTarget (postWhisker (unitRight J (𝟙 (J.obj u))) MN₀.tensor))
  let E₂ := assocTarget' (preWhisker (Bicategory.Prod.sectL B u).toPseudofunctor χ.hom)
  let E₃ := postWhisker MB.tensorUnit.rightUnitor.hom J
  let t : J.comp F ⟶ J.comp (Pseudofunctor.id N) :=
    recast (E₁ ≫ E₂ ≫ E₃) rfl ((id_comp J).trans (comp_id J).symm) (E₁ ≫ E₂ ≫ E₃).app
      (E₁ ≫ E₂ ≫ E₃).naturality HEq.rfl HEq.rfl
  have ht (x : B) : Bicategory.IsEquivalence (t.app x) :=
    (isEquivalence_map MN₀.tensor (isEquivalence_id _)).comp ((isEquivalence_app χ (x, u)).1.comp
      (isEquivalence_map J (isEquivalence_app MB.tensorUnit.rightUnitor x).1))
  have hR (X : N) : ∃ c : ObjectCover J.obj X, c.Splits F ∧ c.Splits (Pseudofunctor.id N) := by
    obtain ⟨c, hc⟩ := hJ X
    refine ⟨c, ?_, hc⟩
    exact (tensorHom₂_sum hN _ _ _).symm.trans ((congrArg (MN₀.tensorHom₂ · (𝟙 (𝟙 _))) hc).trans
      (MN₀.tensor.map₂_id _))
  obtain ⟨θ, -⟩ := exists_equivalence_of_localEquivalence k hR hid t ht
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := (isEquivalence_app θ MN₀.tensorUnit.unit).1
  obtain ⟨_, ⟨η'⟩, ⟨ε'⟩⟩ := IsEquivalence.comp (f := g) ⟨_, ⟨ε.symm⟩, ⟨η.symm⟩⟩
    (isEquivalence_app MN₀.tensorUnit.leftUnitor (J.obj u)).1
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η' ε'⟩

end FurtherProofs.EmergentFermions
