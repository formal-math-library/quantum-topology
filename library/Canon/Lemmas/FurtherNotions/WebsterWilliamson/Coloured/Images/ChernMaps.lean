import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Twists
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ChernPowers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ChernProducts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.SquareImage

/-!
# Chern classes as maps of degree zero

The twist by `b` of the constant sheaf of a quotient stack has a shift by `2 b`. So the products
with Chern classes are maps of degree zero. They commute, and they are natural.

## Main definitions

* `FurtherNotions.WebsterWilliamson.compositeIso`: the inverse image for a composite of two maps.
* `FurtherNotions.WebsterWilliamson.chernPow c χ i h`: the product with a power of a Chern class.

## Main results

* `FurtherNotions.WebsterWilliamson.chernPow_comp_chernPow`: the products commute.
* `FurtherNotions.WebsterWilliamson.map_chernPow`: the inverse image of a product.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime] {S T U V : QuotientStack k}

section Composite

variable {φ : Map S T} (hφ : φ.IsSmooth) {θ : Map U S} (hθ : θ.IsSmooth) {π : Map U T}
  (hπ : π.IsSmooth) (h : φ.comp θ = π)

/-- The inverse image for a composite of two maps. -/
def compositeIso : inverseImage (F := F) hφ ℤ_[ℓ] ⋙ inverseImage hθ ℤ_[ℓ] ≅
    inverseImage hπ ℤ_[ℓ] := by
  subst h
  exact inverseImageCompNatIso F ℓ hθ hφ

/-- The inverse images for composites of three maps. -/
theorem compositeIso_assoc {ρ : Map V U} (hρ : ρ.IsSmooth) {σ : Map V T} (hσ : σ.IsSmooth)
    (h₁ : π.comp ρ = σ) {τ : Map V S} (hτ : τ.IsSmooth) (h₂ : θ.comp ρ = τ) (h₃ : φ.comp τ = σ)
    (X : WeilSheaf T F ℤ_[ℓ]) :
    (inverseImage hρ ℤ_[ℓ]).map ((compositeIso F ℓ hφ hθ hπ h).hom.app X) ≫
        (compositeIso F ℓ hπ hρ hσ h₁).hom.app X =
      (compositeIso F ℓ hθ hρ hτ h₂).hom.app ((inverseImage hφ ℤ_[ℓ]).obj X) ≫
        (compositeIso F ℓ hφ hτ hσ h₃).hom.app X := by
  subst h h₁ h₂
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_))
  exact congrArg₂ (· ≫ ·) (rfl : _ = 𝟙 _) (rfl : _ = 𝟙 _)

/-- The inverse image of the constant sheaf, for a composite of two maps. -/
theorem map_constantIso_comp [NeZero (ℓ : k)] (b : ℤ) :
    (inverseImage hθ ℤ_[ℓ]).map (constantIso F hφ ℓ b).hom ≫ (constantIso F hθ ℓ b).hom =
      (compositeIso F ℓ hφ hθ hπ h).hom.app (constantSheaf F ℓ ∅ b) ≫
        (constantIso F hπ ℓ b).hom := by
  subst h
  exact map_constantIso hθ hφ b

end Composite

variable (S) [NeZero (ℓ : k)] in
/-- The twist by `b` of the constant sheaf of a quotient stack, with a shift by `2 b`. -/
abbrev constantTwist (b : ℤ) :
    Plus (Sheaf (QuotientStack.etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :=
  twist (Charts.constantSheaf F ℓ ∅) b

variable {F ℓ} [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) (χ χ' : Character S) {b b' b'' : ℤ} {i j : ℕ}

/-- The product with a Chern class. -/
def chernMap (h : b + 1 = b') : constantTwist F ℓ S b ⟶ constantTwist F ℓ S b' :=
  twistExt (c.chern χ h) (by push_cast; lia)

/-- The product with a power of a Chern class. -/
def chernPow (i : ℕ) (h : b + i = b') : constantTwist F ℓ S b ⟶ constantTwist F ℓ S b' :=
  twistExt (c.pow χ i h) (by push_cast; lia)

/-- The product with the power of exponent zero is the identity. -/
theorem chernPow_zero (h : b + (0 : ℕ) = b) : chernPow c χ 0 h = 𝟙 _ :=
  twistExt_id (add_zero _)

/-- The product with a power is a product with a Chern class and with a smaller power. -/
theorem chernPow_succ (h : b + (i + 1 : ℕ) = b'') (h₁ : b + 1 = b') (h₂ : b' + i = b'') :
    chernPow c χ (i + 1) h = chernMap c χ h₁ ≫ chernPow c χ i h₂ := by
  subst h₁
  exact (twistExt_comp ..).symm

section Commute

variable [IsAlgClosed F]

/-- Products with Chern classes commute. -/
theorem chernMap_comp_chernMap (h : b + 1 = b') (h' : b' + 1 = b'') :
    chernMap c χ h ≫ chernMap c χ' h' = chernMap c χ' h ≫ chernMap c χ h' := by
  refine (twistExt_comp _ _ _ _ rfl).trans (Eq.trans ?_ (twistExt_comp _ _ _ _ rfl).symm)
  rw [c.chern_comp_chern χ χ' h h' rfl]

/-- A product with a Chern class commutes with a product with a power. -/
theorem chernMap_comp_chernPow {b₁ : ℤ} (h : b + 1 = b') (h' : b' + i = b'') (g : b + i = b₁)
    (g' : b₁ + 1 = b'') :
    chernMap c χ h ≫ chernPow c χ' i h' = chernPow c χ' i g ≫ chernMap c χ g' := by
  induction i generalizing b b' with
  | zero =>
    obtain rfl : b' = b'' := by simpa using h'
    obtain rfl : b = b₁ := by simpa using g
    rw [chernPow_zero, chernPow_zero, Category.comp_id, Category.id_comp]
  | succ i ih =>
    rw [chernPow_succ c χ' h' rfl (by push_cast at h'; lia), chernPow_succ c χ' g h
      (by push_cast at g; lia), ← Category.assoc, chernMap_comp_chernMap, Category.assoc,
      Category.assoc, ih]

/-- Products with powers of Chern classes commute. -/
theorem chernPow_comp_chernPow {b₁ : ℤ} (h : b + i = b') (h' : b' + j = b'') (g : b + j = b₁)
    (g' : b₁ + i = b'') :
    chernPow c χ i h ≫ chernPow c χ' j h' = chernPow c χ' j g ≫ chernPow c χ i g' := by
  induction i generalizing b b₁ with
  | zero =>
    obtain rfl : b = b' := by simpa using h
    obtain rfl : b₁ = b'' := by simpa using g'
    rw [chernPow_zero, chernPow_zero, Category.comp_id, Category.id_comp]
  | succ i ih =>
    have h₁ : b + 1 + i = b' := by push_cast at h; lia
    have h₂ : b₁ + 1 + i = b'' := by push_cast at g'; lia
    rw [chernPow_succ c χ h rfl h₁, chernPow_succ c χ g' rfl h₂, Category.assoc,
      ih h₁ (by lia) h₂, ← Category.assoc, ← Category.assoc, chernMap_comp_chernPow]

end Commute

section InverseImage

variable {φ : Map T S} (hφ : φ.IsSmooth) {χ' : Character T} (hχ : χ.pullback φ = χ')

include hχ

/-- The inverse image of the product with a Chern class. -/
theorem map_chernMap (h : b + 1 = b') :
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (chernMap c χ h) ≫
        (twistIso (constantIso F hφ ℓ) b').hom =
      (twistIso (constantIso F hφ ℓ) b).hom ≫ chernMap c χ' h := by
  subst hχ
  exact map_twistExt _ ((c.map_chern hφ (m := 1) (fun A _ _ g ↦ (zpow_one _).symm) h).trans
    (one_zsmul _)) _

/-- The inverse image of the product with a power of a Chern class. -/
theorem map_chernPow (h : b + i = b') :
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (chernPow c χ i h) ≫
        (twistIso (constantIso F hφ ℓ) b').hom =
      (twistIso (constantIso F hφ ℓ) b).hom ≫ chernPow c χ' i h := by
  induction i generalizing b with
  | zero =>
    obtain rfl : b = b' := by simpa using h
    rw [chernPow_zero, chernPow_zero, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp]
  | succ i ih =>
    have h₁ : b + 1 + i = b' := by push_cast at h; lia
    rw [chernPow_succ c χ h rfl h₁, chernPow_succ c χ' h rfl h₁, Functor.map_comp, Category.assoc,
      ih, ← Category.assoc, map_chernMap c χ hφ hχ, Category.assoc]

end InverseImage

end FurtherNotions.WebsterWilliamson
