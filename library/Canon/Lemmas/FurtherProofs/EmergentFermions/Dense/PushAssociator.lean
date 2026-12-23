/-
Associators pass forward along dense local equivalences.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Transformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.Associator

/-!
# Associators pass forward along dense local equivalences

Let `J` be a homomorphism from a monoidal bicategory to a bicategory `N` with a linear tensor
product, with an equivalence `χ` between `J x ⊗ J y` and `J (x ⊗ y)`. If `J` is an equivalence on
every category of 1-morphisms and its values cover all objects, then the tensor product of `N` has
an associator over the given one.

## Main results

* `FurtherProofs.EmergentFermions.exists_cover_triple`: triples are covered by triples of values,
  for both products of three objects.
* `FurtherProofs.EmergentFermions.exists_pushed_associator`: the associator.
-/

universe w w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory Limits Pseudofunctor StrongTrans TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- Products of local equivalences are local equivalences. -/
instance isEquivalence_mapFunctor_prod {A : Type u₁} [Bicategory.{w₁, v₁} A] {A' : Type u₂}
    [Bicategory.{w₂, v₂} A'] {D : Type u₃} [Bicategory.{w₃, v₃} D] {D' : Type u₄}
    [Bicategory.{w₄, v₄} D'] (F : A ⥤ᵖ A') (G : D ⥤ᵖ D') [∀ a b, (F.mapFunctor a b).IsEquivalence]
    [∀ a b, (G.mapFunctor a b).IsEquivalence] (a b : A × D) :
    ((F.prod G).mapFunctor a b).IsEquivalence :=
  inferInstanceAs ((F.mapFunctor a.1 b.1).asEquivalence.prod
    (G.mapFunctor a.2 b.2).asEquivalence).functor.IsEquivalence

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  [∀ a b : N, Preadditive (a ⟶ b)] {k : Type w} [Field k] [∀ a b : N, Linear k (a ⟶ b)]
  {MN₀ : MonoidalBicategory N} (hN : MN₀.IsLinear k) {J : B ⥤ᵖ N}
  (hJ : ∀ X, ∃ c : ObjectCover J.obj X, ∑ i, c.part i = 𝟙 (𝟙 X))

include hN hJ

/-- Triples are covered by triples of values, for both products of three objects. -/
theorem exists_cover_triple (X : (N × N) × N) :
    ∃ c : ObjectCover ((J.prod J).prod J).obj X,
      c.Splits (tensorLeftAssoc MN₀.tensor) ∧ c.Splits (tensorRightAssoc MN₀.tensor) := by
  obtain ⟨c, hc⟩ := hJ X.1.1
  obtain ⟨d, hd⟩ := hJ X.1.2
  obtain ⟨e, he⟩ := hJ X.2
  have hc' : c.Splits (Pseudofunctor.id N) := hc
  have hd' : d.Splits (Pseudofunctor.id N) := hd
  have he' : e.Splits (Pseudofunctor.id N) := he
  refine ⟨(c.prod d).prod e, (hc'.tensor hN hd').tensor hN he', ?_⟩
  have h := hc'.tensor hN (hd'.tensor hN he')
  exact (Fintype.sum_equiv (Equiv.prodAssoc c.index d.index e.index) _ _ fun _ => rfl).trans h

/-- **An associator passes forward** along a homomorphism that is an equivalence on every category
of 1-morphisms and whose values cover all objects, to a given linear tensor product. -/
theorem exists_pushed_associator {MB : MonoidalBicategory B}
    (hid : ∀ a b : N, IsIdempotentComplete (a ⟶ b)) [∀ a b : N, HasFiniteBiproducts (a ⟶ b)]
    [∀ a b, (J.mapFunctor a b).IsEquivalence]
    (χ : Bicategory.Equivalence ((J.prod J).comp MN₀.tensor) (MB.tensor.comp J)) :
    ∃ (a : Bicategory.Equivalence (tensorLeftAssoc MN₀.tensor) (tensorRightAssoc MN₀.tensor))
      (ω : ∀ x y z, AssocCell (S := MB.toTensorAssociator) (S' := ⟨MN₀.tensor, a⟩) χ.hom x y z),
      AssocCellNatural (S := MB.toTensorAssociator) (S' := ⟨MN₀.tensor, a⟩) χ.hom ω := by
  have := hN.toLocallyLinear
  let E := assocTarget' (preWhisker (MB.tensor.prod (Pseudofunctor.id B)) χ.hom)
  let A : (tensorLeftAssoc MB.tensor).comp J ⟶ (tensorRightAssoc MB.tensor).comp J :=
    postWhisker MB.associator.hom J
  let R := tripleRight χ.hom
  have hχ (X : B × B) : Bicategory.IsEquivalence (χ.hom.app X) := (isEquivalence_app χ X).1
  have hE (X : (B × B) × B) : Bicategory.IsEquivalence ((tripleLeft χ.hom ≫ E).app X) :=
    (isEquivalence_map MN₀.tensor (isEquivalence_prod (hχ X.1) (isEquivalence_id _))).comp (hχ _)
  have hR (X : (B × B) × B) : Bicategory.IsEquivalence (R.app X) :=
    (isEquivalence_map MN₀.tensor (isEquivalence_prod (isEquivalence_id _) (hχ _))).comp (hχ _)
  obtain ⟨ρ, ⟨u⟩, ⟨v⟩⟩ := isEquivalence_of_app R hR
  let t := (tripleLeft χ.hom ≫ E) ≫ A ≫ ρ
  have ht (X : (B × B) × B) : Bicategory.IsEquivalence (t.app X) :=
    (hE X).comp ((isEquivalence_map J (isEquivalence_app MB.associator X).1).comp
      (isEquivalence_app (Bicategory.Equivalence.mkOfAdjointifyCounit u v) X).2)
  obtain ⟨a, ⟨m⟩⟩ := exists_equivalence_of_localEquivalence (J := (J.prod J).prod J) k
    (exists_cover_triple hN hJ) hid t ht
  let f : (A ≫ ρ) ≫ R ≅ A := α_ _ _ _ ≪≫ whiskerLeftIso A v ≪≫ ρ_ _
  let e : t ≫ R ≅ tripleLeft χ.hom ≫ E ≫ A :=
    α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ f)
  let m' := (whiskerRightIso m R ≪≫ e).symm
  exact ⟨a, fun x y z => MonoidalBicategory.modIso m' ((x, y), z),
    fun f g h => m'.hom.as.naturality ((f ×ₘ g) ×ₘ h)⟩

end FurtherProofs.EmergentFermions

end
