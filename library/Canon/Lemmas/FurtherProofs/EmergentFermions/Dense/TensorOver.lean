/-
Homomorphism data lying over others along a third.
-/
import Canon.Lemmas.Bicategory.LiftComparison
import Canon.Lemmas.Bicategory.OverTransformation

/-!
# Homomorphism data over homomorphism data

Let `H`, `K` and `P` be homomorphism data with a transformation `τ` from `K` to the composite of `H`
and `P`. If the tensor comparisons and the associativity cells of `K` lie over those of `H` along
`P`, so do the squares built from them.

## Main definitions and results

* `FurtherProofs.EmergentFermions.TensorOver`: tensor comparisons and associativity cells lying
  over others.
* `FurtherProofs.EmergentFermions.TensorOver.overCell_tensorSquare`,
  `FurtherProofs.EmergentFermions.TensorOver.overCell_ωSquareAt`: tensored squares and
  associativity squares.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory TensorComparison MonoidalHomomorphismData
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {SA : TensorAssociator A} {SM : TensorAssociator M}
  {SD : TensorAssociator D} {UA : TensorUnit SA} {UM : TensorUnit SM} {UD : TensorUnit SD}

/-- The tensor comparisons and associativity cells of `K` lie over those of `H`. -/
structure TensorOver (H : MonoidalHomomorphismData UA UM) (K : MonoidalHomomorphismData UA UD)
    (P : MonoidalHomomorphismData UM UD)
    (τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp P.toPseudofunctor) where
  /-- The square over a comparison. -/
  square (a b : A) : K.χApp a b ≫ τ.app (SA.tensorObj a b) ≅
    P.tensorEnd (τ.app a) (τ.app b) ≫ P.map (H.χApp a b)
  over_χ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b') :
    P.toPseudofunctor.OverCell
      (P.toPseudofunctor.compOver (P.tensorSquare (τ.naturality f) (τ.naturality g)) (square a' b'))
      (P.toPseudofunctor.compOver (square a b) (τ.naturality (SA.tensorHom f g)))
      (tensorComparisonNat K.χ.hom f g).hom (tensorComparisonNat H.χ.hom f g).hom
  over_ω (a b c : A) :
    P.toPseudofunctor.OverCell
      (P.toPseudofunctor.compOver
        (P.tensorSquare (square a b) (P.toPseudofunctor.idOver (τ.app c)))
        (P.toPseudofunctor.compOver (square (SA.tensorObj a b) c)
          (τ.naturality (SA.assocApp a b c))))
      (P.toPseudofunctor.compOver (P.ωSquareAt (τ.app a) (τ.app b) (τ.app c))
        (P.toPseudofunctor.compOver
          (P.tensorSquare (P.toPseudofunctor.idOver (τ.app a)) (square b c))
          (square a (SA.tensorObj b c))))
      (K.ω a b c).hom (H.ω a b c).hom

namespace TensorOver

variable {H : MonoidalHomomorphismData UA UM} {K : MonoidalHomomorphismData UA UD}
  {P : MonoidalHomomorphismData UM UD}
  {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp P.toPseudofunctor} (T : TensorOver H K P τ)

/-- The square over a tensored end. -/
abbrev endOver {p q : D} {p₀ q₀ : M} {a b : A} {i : p ⟶ P.obj p₀} {j : q ⟶ P.obj q₀}
    {x : p ⟶ K.obj a} {X : p₀ ⟶ H.obj a} {y : q ⟶ K.obj b} {Y : q₀ ⟶ H.obj b}
    (nx : x ≫ τ.app a ≅ i ≫ P.map X) (ny : y ≫ τ.app b ≅ j ≫ P.map Y) :=
  P.toPseudofunctor.compOver (P.tensorSquare nx ny) (T.square a b)

section Squares

variable {p q p' q' : D} {p₀ q₀ p₀' q₀' : M} {a b a' b' : A}
  {i : p ⟶ P.obj p₀} {j : q ⟶ P.obj q₀} {i' : p' ⟶ P.obj p₀'} {j' : q' ⟶ P.obj q₀'}
  {x : p ⟶ K.obj a} {X : p₀ ⟶ H.obj a} {nx : x ≫ τ.app a ≅ i ≫ P.map X}
  {y : q ⟶ K.obj b} {Y : q₀ ⟶ H.obj b} {ny : y ≫ τ.app b ≅ j ≫ P.map Y}
  {x' : p' ⟶ K.obj a'} {X' : p₀' ⟶ H.obj a'} {nx' : x' ≫ τ.app a' ≅ i' ≫ P.map X'}
  {y' : q' ⟶ K.obj b'} {Y' : q₀' ⟶ H.obj b'} {ny' : y' ≫ τ.app b' ≅ j' ≫ P.map Y'}
  {u : p ⟶ p'} {U₀ : p₀ ⟶ p₀'} {nu : u ≫ i' ≅ i ≫ P.map U₀}
  {v : q ⟶ q'} {V₀ : q₀ ⟶ q₀'} {nv : v ≫ j' ≅ j ≫ P.map V₀}

/-- A tensored square lies over a tensored square. -/
theorem overCell_tensorSquare {f : a ⟶ a'} {g : b ⟶ b'} {σ : u ≫ x' ≅ x ≫ K.map f}
    {σ' : U₀ ≫ X' ≅ X ≫ H.map f} {ρ : v ≫ y' ≅ y ≫ K.map g} {ρ' : V₀ ≫ Y' ≅ Y ≫ H.map g}
    (h : P.toPseudofunctor.OverCell (P.toPseudofunctor.compOver nu nx')
      (P.toPseudofunctor.compOver nx (τ.naturality f)) σ.hom σ'.hom)
    (h' : P.toPseudofunctor.OverCell (P.toPseudofunctor.compOver nv ny')
      (P.toPseudofunctor.compOver ny (τ.naturality g)) ρ.hom ρ'.hom) :
    P.toPseudofunctor.OverCell
      (P.toPseudofunctor.compOver (P.tensorSquare nu nv) (T.endOver nx' ny'))
      (P.toPseudofunctor.compOver (T.endOver nx ny) (τ.naturality (SA.tensorHom f g)))
      (K.tensorSquare σ ρ).hom (H.tensorSquare σ' ρ').hom :=
  Pseudofunctor.OverCell.pasteNat (overCell_tensorNat h h') (T.over_χ f g)

variable (nx ny) in
/-- A comparison of tensored ends lies over one. -/
theorem overCell_tensorEndIso {x₂ : p ⟶ K.obj a} {X₂ : p₀ ⟶ H.obj a}
    {nx₂ : x₂ ≫ τ.app a ≅ i ≫ P.map X₂} {y₂ : q ⟶ K.obj b} {Y₂ : q₀ ⟶ H.obj b}
    {ny₂ : y₂ ≫ τ.app b ≅ j ≫ P.map Y₂} {t : x ≅ x₂} {t' : y ≅ y₂} {t₀ : X ≅ X₂} {t₀' : Y ≅ Y₂}
    (h : P.toPseudofunctor.OverCell nx nx₂ t.hom t₀.hom)
    (h' : P.toPseudofunctor.OverCell ny ny₂ t'.hom t₀'.hom) :
    P.toPseudofunctor.OverCell (T.endOver nx ny) (T.endOver nx₂ ny₂)
      (K.tensorEndIso t t').hom (H.tensorEndIso t₀ t₀').hom :=
  (overCell_tensorHomIso h h').whiskerRight _

end Squares

/-- The square of an associativity cell of `K` lies over that of `H`. -/
theorem overCell_ωSquare (a b c : A) :
    P.toPseudofunctor.OverCell
      (P.toPseudofunctor.compOver (P.ωSquareAt (τ.app a) (τ.app b) (τ.app c))
        (T.endOver (P.toPseudofunctor.idOver (τ.app a)) (T.square b c)))
      (P.toPseudofunctor.compOver
        (T.endOver (T.square a b) (P.toPseudofunctor.idOver (τ.app c)))
        (τ.naturality (SA.assocApp a b c)))
      (K.ωSquare a b c).hom (H.ωSquare a b c).hom :=
  (T.over_ω a b c).inv.comp (Pseudofunctor.OverCell.associator_inv _ _ _)

variable (τ) in
/-- An identity square of `K` lies over one of `H`. -/
theorem overCell_idSquare (a : A) :
    P.toPseudofunctor.OverCell
      (P.toPseudofunctor.compOver (P.toPseudofunctor.idOver (τ.app a))
        (P.toPseudofunctor.idOver (τ.app a)))
      (P.toPseudofunctor.compOver (P.toPseudofunctor.idOver (τ.app a)) (τ.naturality (𝟙 a)))
      (K.idSquare a).hom (H.idSquare a).hom :=
  (Pseudofunctor.overCell_naturality_id τ a).inv.whiskerLeft _

/-- The comparison of the end of two identities of `K` lies over that of `H`. -/
theorem overCell_unitEnd (a b : A) :
    P.toPseudofunctor.OverCell
      (T.endOver (P.toPseudofunctor.idOver (τ.app a)) (P.toPseudofunctor.idOver (τ.app b)))
      (T.square a b) (K.unitEnd a b).hom (H.unitEnd a b).hom :=
  (overCell_tensorIdIso.whiskerRight _).comp (Pseudofunctor.OverCell.leftUnitor_hom _)

variable {p q r : D} {p₀ q₀ r₀ : M} {a b c : A} {i : p ⟶ P.obj p₀} {j : q ⟶ P.obj q₀}
  {k : r ⟶ P.obj r₀} {x : p ⟶ K.obj a} {X : p₀ ⟶ H.obj a} (nx : x ≫ τ.app a ≅ i ≫ P.map X)
  {y : q ⟶ K.obj b} {Y : q₀ ⟶ H.obj b} (ny : y ≫ τ.app b ≅ j ≫ P.map Y)
  {z : r ⟶ K.obj c} {Z : r₀ ⟶ H.obj c} (nz : z ≫ τ.app c ≅ k ≫ P.map Z)

/-- An associativity square of `K` lies over one of `H`. -/
theorem overCell_ωSquareAt :
    P.toPseudofunctor.OverCell
      (P.toPseudofunctor.compOver (P.ωSquareAt i j k) (T.endOver nx (T.endOver ny nz)))
      (P.toPseudofunctor.compOver (T.endOver (T.endOver nx ny) nz)
        (τ.naturality (SA.assocApp a b c)))
      (K.ωSquareAt x y z).hom (H.ωSquareAt X Y Z).hom := by
  have h₁ := overCell_tensor (H := P) (Pseudofunctor.OverCell.refl (T.endOver nx ny))
    (Pseudofunctor.OverCell.rightUnitor_hom nz)
  have h₂ := overCell_tensor (H := P) (Pseudofunctor.OverCell.rightUnitor_hom nx)
    (Pseudofunctor.OverCell.refl (T.endOver ny nz))
  exact Pseudofunctor.OverCell.conjSquare
    (Pseudofunctor.OverCell.pasteNat (overCell_assocNat nx ny nz).inv (T.overCell_ωSquare a b c))
    ((Pseudofunctor.OverCell.associator_inv _ _ _).comp
      (((overCell_tensorator _ _ _ _).comp h₁).whiskerRight _))
    ((Pseudofunctor.OverCell.associator_inv _ _ _).comp
      (((overCell_tensorator _ _ _ _).comp h₂).whiskerRight _))

end TensorOver

end FurtherProofs.EmergentFermions

end
