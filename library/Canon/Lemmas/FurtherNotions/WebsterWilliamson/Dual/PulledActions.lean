import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChernConstant
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChernTransfer
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PulledParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TwistedClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TwistedConstants

/-!
# Products with Chern classes on inverse images

Let `φ : T ⟶ S` be a smooth map of quotient stacks. A character of the group of `T` has a Chern
class, which acts on the inverse image of each torsion complex on `S`. On the constant sheaf of a
closed part of `S` this is the product with the Chern class of the constant sheaf of `T`.

## Main definitions

* `FurtherNotions.WebsterWilliamson.pulledAction hφ J hK τ χ`: the product with the Chern class of a
  character `χ`.

## Main results

* `FurtherNotions.WebsterWilliamson.map_comp_pulledAction`: the products are natural.
* `FurtherNotions.WebsterWilliamson.pulledAction_constantTwist`: the constant sheaf.
* `FurtherNotions.WebsterWilliamson.pulledAction_partTwist`: the constant sheaf on a closed part.
-/

open CategoryTheory DerivedCategory StatementNotions.EtaleCohomology WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open QuotientStack Charts

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S T : QuotientStack k} {φ : Map T S} (hφ : φ.IsSmooth) {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {b b' : ℤ}

/-- The action on the constant sheaf of a closed part is determined by the projections from the
constant sheaf. -/
theorem eq_pulledMap {V : OpenPart S}
    {f : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (partTwist F ℓ V b) ⟶
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (partTwist F ℓ V b')}
    {g : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (constantTwist F ℓ S b) ⟶
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (constantTwist F ℓ S b')}
    {m : constantTwist F ℓ T b ⟶ constantTwist F ℓ T b'}
    (hf : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map ((toClosed F ℤ_[ℓ] V).app _) ≫ f =
      g ≫ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map ((toClosed F ℤ_[ℓ] V).app _))
    (hg : g ≫ (twistIso (constantIso F hφ ℓ) b').hom =
      (twistIso (constantIso F hφ ℓ) b).hom ≫ m) : f = pulledMap hφ V m := by
  have h (b : ℤ) : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map ((toClosed F ℤ_[ℓ] V).app _) ≫
      (pulledPartIso F ℓ hφ V b).hom =
        (twistIso (constantIso F hφ ℓ) b).hom ≫ (toClosed F ℤ_[ℓ] _).app _ :=
    comp_mapClosed hφ (respectsClosed_openPreimage φ V) _
  have key {X Y Z X' Y' Z' M M' : Plus (WeilSheaf T F ℤ_[ℓ])} {r : X ⟶ Y} {f : Y ⟶ Y'}
      {g : X ⟶ X'} {r' : X' ⟶ Y'} {i : X ⟶ Z} {i' : X' ⟶ Z'} {m : Z ⟶ Z'} {p : Y ⟶ M}
      {p' : Y' ⟶ M'} {t : Z ⟶ M} {t' : Z' ⟶ M'} {m' : M ⟶ M'} (h₁ : r ≫ f = g ≫ r')
      (h₂ : g ≫ i' = i ≫ m) (h₃ : r ≫ p = i ≫ t) (h₄ : r' ≫ p' = i' ≫ t')
      (h₅ : m ≫ t' = t ≫ m') :
      r ≫ f ≫ p' = (i ≫ m) ≫ t' ∧ r ≫ p ≫ m' = (i ≫ m) ≫ t' := by
    constructor
    · rw [reassoc_of% h₁, h₄, reassoc_of% h₂, Category.assoc]
    · rw [reassoc_of% h₃, Category.assoc, h₅]
  obtain ⟨h₁, h₂⟩ := key hf hg (h b) (h b') ((toClosed F ℤ_[ℓ] (openPreimage φ V)).naturality m)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact (Iso.eq_comp_inv _).2 ((eq_mapClosed hφ (respectsClosed_openPreimage φ V) h₁).trans
    (eq_mapClosed hφ (respectsClosed_openPreimage φ V) h₂).symm)

variable [IsAlgClosed F] (J : UnitsResolution.{0, 0} k) {K K' L L' : WeilComplex S F ℓ}
  (hK : IsLevelTorsion ℓ K) (hL : IsLevelTorsion ℓ L)

/-- The product with a Chern class on the inverse image of a complex, with values in the inverse
image of its Tate twist with a shift by two. -/
def pulledAction (τ : (tateShift F S ℓ).obj K ≅ K') (χ : Character T) :
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj K ⟶ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj K' :=
  twistedClass (tateShiftPullIso F ℓ hφ) (χ.chernAction ℓ J (hK.inverseImage hφ)) τ.hom

variable {τ : (tateShift F S ℓ).obj K ≅ K'} {σ : (tateShift F S ℓ).obj L ≅ L'}

/-- The products are natural. -/
theorem map_comp_pulledAction {g : K ⟶ L} {g' : K' ⟶ L'}
    (h : (tateShift F S ℓ).map g ≫ σ.hom = τ.hom ≫ g') (χ : Character T) :
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map g ≫ pulledAction hφ J hL σ χ =
      pulledAction hφ J hK τ χ ≫ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map g' :=
  map_comp_twistedClass (tateShiftPullIso F ℓ hφ) (χ.chernAction_naturality ℓ J
    ((inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map g) (hK.inverseImage hφ) (hL.inverseImage hφ)) h

/-- The products followed by a map to another complex. -/
theorem pulledAction_comp {M M' : WeilComplex T F ℓ} (hM : IsLevelTorsion ℓ M)
    {σ : (tateShift F T ℓ).obj M ≅ M'} {i : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj K ⟶ M}
    {i' : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj K' ⟶ M'}
    (h : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map τ.hom ≫ i' =
      (tateShiftPullIso F ℓ hφ).hom.app K ≫ (tateShift F T ℓ).map i ≫ σ.hom) (χ : Character T) :
    pulledAction hφ J hK τ χ ≫ i' = i ≫ χ.chernAction ℓ J hM ≫ σ.hom :=
  twistedClass_comp (tateShiftPullIso F ℓ hφ)
    (χ.chernAction_naturality ℓ J i (hK.inverseImage hφ) hM) h

section Constant

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {c : ChernClasses.{w} k F ℓ} (hc : ∀ {S : QuotientStack k} (χ : Character S) {b b' : ℤ}
    (h : b + 1 = b'), χ.chernAction ℓ J (isLevelTorsion_constantTwist F S ℓ b) ≫
      (tateShiftConstantIso F S ℓ h).hom = chernMap c χ h) (h : b + 1 = b')

include hc

/-- The products on the inverse image of the constant sheaf. -/
theorem pulledAction_constantTwist (χ : Character T) :
    pulledAction hφ J (isLevelTorsion_constantTwist F S ℓ b) (tateShiftConstantIso F S ℓ h) χ ≫
        (twistIso (constantIso F hφ ℓ) b').hom =
      (twistIso (constantIso F hφ ℓ) b).hom ≫ chernMap c χ h :=
  (pulledAction_comp hφ J (isLevelTorsion_constantTwist F S ℓ b)
    (isLevelTorsion_constantTwist F T ℓ b) (map_tateShiftConstantIso hφ h) χ).trans
      (congrArg (_ ≫ ·) (hc χ h))

/-- The products on the inverse image of the constant sheaf of a closed part. -/
theorem pulledAction_partTwist {V : OpenPart S} (hV : IsLevelTorsion ℓ (partTwist F ℓ V b))
    {τ : (tateShift F S ℓ).obj (partTwist F ℓ V b) ≅ partTwist F ℓ V b'}
    (hτ : (tateShift F S ℓ).map ((toClosed F ℤ_[ℓ] V).app (constantTwist F ℓ S b)) ≫ τ.hom =
      (tateShiftConstantIso F S ℓ h).hom ≫ (toClosed F ℤ_[ℓ] V).app _) (χ : Character T) :
    pulledAction hφ J hV τ χ = pulledMap hφ V (chernMap c χ h) :=
  eq_pulledMap hφ (map_comp_pulledAction hφ J (isLevelTorsion_constantTwist F S ℓ b) hV hτ χ)
    (pulledAction_constantTwist hφ J hc h χ)

end Constant

end FurtherNotions.WebsterWilliamson
