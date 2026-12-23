/-
The homomorphism to the Morita bicategory given by the Euler characteristic.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Lemmas.Bordism.CellLaws
import Canon.Lemmas.Bordism.TwoEulerChar
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.ScalarHomomorphism
import Mathlib.Analysis.Complex.Exponential

/-!
# The Euler characteristic homomorphism

The number `exp (κ * (χ(W) - χ(T)))` of a bordism with corners `W` to the bordism `T` is a weight
of the oriented bordism bicategory, so it gives a symmetric monoidal homomorphism to the Morita
bicategory over `ℂ`.

## Main definitions

* `BordismB.eulerCellWeight m κ`: the weight.
* `BordismB.eulerHom m κ`: the homomorphism.
-/

open CategoryTheory Bicategory AlgebraicTopology
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace BordismB

open TwoBordism.Class (eulerDefect)

namespace TwoBordism.Class

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {S T : BordismB M N}
  {S' T' : BordismB M' N'}

/-- A mapping cylinder has defect `0`. -/
theorem eulerDefect_eq_zero_of_isMappingCylinder {c : Class S T} {ψ : S.carrier → T.carrier}
    (h : c.IsMappingCylinder ψ) : eulerDefect c = 0 := by
  obtain ⟨Ψ, hΨ, hin, hout, -, rfl⟩ := h
  exact eulerDefect_ofDiffeo ⟨Ψ, hΨ, hin, hout⟩

/-- A class of a mapping cylinder along lines has defect `0`. -/
theorem eulerDefect_eq_zero_of_isLineClass {c : Class S T}
    {L : S.carrier → M.carrier ⊕ N.carrier → Prop} {L' : T.carrier → M.carrier ⊕ N.carrier → Prop}
    (h : c.IsLineClass L L') : eulerDefect c = 0 :=
  have ⟨_, hc, _⟩ := h
  eulerDefect_eq_zero_of_isMappingCylinder hc

/-- The defect of a disjoint union is the sum of the defects. -/
theorem eulerDefect_sum (f : Class S T) (g : Class S' T') :
    eulerDefect (sum f g) = eulerDefect f + eulerDefect g := by
  induction f using Quotient.inductionOn with
  | h W => induction g using Quotient.inductionOn with
    | h W' =>
      change eulerCharacteristic (W.sum W').carrier - eulerCharacteristic (T.sum T').carrier =
        (eulerCharacteristic W.carrier - eulerCharacteristic T.carrier) +
          (eulerCharacteristic W'.carrier - eulerCharacteristic T'.carrier)
      obtain ⟨n, hn⟩ := W.exists_isHomologyFinite
      obtain ⟨n', hn'⟩ := W'.exists_isHomologyFinite
      have h : eulerCharacteristic (W.sum W').carrier =
          eulerCharacteristic W.carrier + eulerCharacteristic W'.carrier :=
        ((hn.mono (le_max_left n n')).sum (hn'.mono (le_max_right n n'))).2
      rw [h, eulerCharacteristic_sum]
      ring

end TwoBordism.Class

variable {m : ℕ}

/-- The defect of a 2-cell of the bordism bicategory. -/
def cellDefect {a b : (BordismBicat m).carrier} {f g : a ⟶ b} (η : f ⟶ g) : ℤ :=
  eulerDefect η

section

variable {a b c d : (BordismBicat m).carrier}

/-- An identity has defect `0`. -/
theorem cellDefect_id (f : a ⟶ b) : cellDefect (𝟙 f) = 0 :=
  TwoBordism.Class.eulerDefect_id f

/-- The defect is additive under composition. -/
theorem cellDefect_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    cellDefect (η ≫ θ) = cellDefect η + cellDefect θ :=
  TwoBordism.Class.eulerDefect_vcomp η θ

/-- Whiskering on the left keeps the defect. -/
theorem cellDefect_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    cellDefect (f ◁ η) = cellDefect η :=
  (TwoBordism.Class.eulerDefect_hglue _ η).trans
    ((congrArg (· + cellDefect η) (TwoBordism.Class.eulerDefect_id f)).trans (zero_add _))

/-- Whiskering on the right keeps the defect. -/
theorem cellDefect_whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    cellDefect (η ▷ h) = cellDefect η :=
  (TwoBordism.Class.eulerDefect_hglue η _).trans
    ((congrArg (cellDefect η + ·) (TwoBordism.Class.eulerDefect_id h)).trans (add_zero _))

/-- The two directions of an isomorphism have opposite defects. -/
theorem cellDefect_inv {f g : a ⟶ b} (e : f ≅ g) : cellDefect e.inv = - cellDefect e.hom := by
  have h := cellDefect_comp e.hom e.inv
  rw [e.hom_inv_id, cellDefect_id] at h
  linarith

/-- The defect of a tensor product of 2-cells. -/
theorem cellDefect_tensor {x y : (BordismBicat m).carrier × (BordismBicat m).carrier}
    {f g : x ⟶ y} (η : f ⟶ g) :
    cellDefect ((BordismBicat m).monoidal.tensor.map₂ η) =
      cellDefect η.1 + cellDefect η.2 :=
  TwoBordism.Class.eulerDefect_sum η.1 η.2

end

open TwoBordism.Class (eulerDefect_eq_zero_of_isMappingCylinder eulerDefect_eq_zero_of_isLineClass)

/-- The unit constraint of the disjoint union has defect `0`. -/
theorem cellDefect_tensorId (x : (BordismBicat m).carrier × (BordismBicat m).carrier) :
    cellDefect ((BordismBicat m).monoidal.tensor.mapId x).hom = 0 :=
  eulerDefect_eq_zero_of_isLineClass ((BordismBicat.monoidalCells m).tensorId x.1 x.2)

/-- The composition constraint of the disjoint union has defect `0`. -/
theorem cellDefect_tensorComp {x y z : (BordismBicat m).carrier × (BordismBicat m).carrier}
    (f : x ⟶ y) (g : y ⟶ z) :
    cellDefect ((BordismBicat m).monoidal.tensor.mapComp f g).hom = 0 :=
  have ⟨_, h, _⟩ := (BordismBicat.monoidalCells m).tensorComp f.1 g.1 f.2 g.2
  eulerDefect_eq_zero_of_isMappingCylinder h

/-- The triangle cell of the unitors has defect `0`. -/
theorem cellDefect_μFig (A B : (BordismBicat m).carrier) :
    cellDefect ((BordismBicat m).monoidal.twoUnitors.μFig A B).hom = 0 := by
  have hμ : cellDefect ((BordismBicat m).monoidal.twoUnitors.mu A B).inv = 0 :=
    eulerDefect_eq_zero_of_isLineClass ((BordismBicat.monoidalCells m).twoUnitors A B).2.1
  have hr : cellDefect ((BordismBicat m).monoidal.tensorUnit.rightUnitor.counit.hom.as.app A) = 0 :=
    eulerDefect_eq_zero_of_isLineClass ((BordismBicat.monoidalCells m).rightUnitorUnit A).2
  have hl : cellDefect (Bicategory.leftUnitor (𝟙 B)).hom = 0 :=
    TwoBordism.Class.eulerDefect_ofDiffeo _
  simp only [TwoUnitors.μFig, TwoUnitors.middleApp, tensorator, TensorAssociator.tensorHomIso,
    TensorAssociator.tensorIdIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, cellDefect_comp, cellDefect_whiskerLeft, cellDefect_inv,
    cellDefect_tensorId, cellDefect_tensorComp, cellDefect_tensor] at hμ ⊢
  simp only [Iso.prod_hom, TensorUnit.rCounitIso, hμ, hl, neg_zero, zero_add, add_zero]
  exact hr

/-- The full twist of the syllepsis has defect `0`. -/
theorem cellDefect_fullTwistIso (A B : (BordismBicat m).carrier) :
    cellDefect ((BordismBicat m).sylleptic.syllepsis.fullTwistIso A B).hom = 0 := by
  have hs : cellDefect ((BordismBicat m).sylleptic.syllepsis.app A B).hom = 0 :=
    eulerDefect_eq_zero_of_isLineClass ((BordismBicat.monoidalCells m).syllepsis A B)
  have hb : cellDefect ((BordismBicat m).sylleptic.braiding.bCounitIso B A).hom = 0 :=
    eulerDefect_eq_zero_of_isLineClass ((BordismBicat.monoidalCells m).braidingUnit B A).2
  simp only [Syllepsis.fullTwistIso, Iso.trans_hom, whiskerRightIso_hom, cellDefect_comp,
    cellDefect_whiskerRight, hs, hb, add_zero]

/-- The exponential of `κ` times an integer `0` is `1`. -/
theorem exp_mul_defect_eq_one {κ : ℂ} {n : ℤ} (h : n = 0) : Complex.exp (κ * n) = 1 := by
  simp [h]

/-- The weight `exp (κ * (χ(W) - χ(T)))` of the class of a bordism with corners `W` to `T`. -/
def eulerCellWeight (m : ℕ) (κ : ℂ) : Morita.Alg2.CellWeight ℂ (BordismBicat m) where
  toFun η := Complex.exp (κ * cellDefect η)
  map_id f := exp_mul_defect_eq_one (cellDefect_id f)
  map_comp η θ := by rw [cellDefect_comp, Int.cast_add, mul_add, Complex.exp_add]
  map_whiskerLeft := by intros; rw [cellDefect_whiskerLeft]
  map_whiskerRight η h := by rw [cellDefect_whiskerRight]
  map_associator f g h := exp_mul_defect_eq_one (TwoBordism.Class.eulerDefect_ofDiffeo _)
  map_leftUnitor f := exp_mul_defect_eq_one (TwoBordism.Class.eulerDefect_ofDiffeo _)
  map_rightUnitor f := exp_mul_defect_eq_one (TwoBordism.Class.eulerDefect_ofDiffeo _)
  map_tensor η := by rw [cellDefect_tensor, Int.cast_add, mul_add, Complex.exp_add]
  map_tensorId x := exp_mul_defect_eq_one (cellDefect_tensorId x)
  map_tensorComp f g := exp_mul_defect_eq_one (cellDefect_tensorComp f g)
  map_assocNat f g h := exp_mul_defect_eq_one
    (have ⟨Θ, _⟩ := (BordismBicat.monoidalCells m).assocNat f g h
    eulerDefect_eq_zero_of_isMappingCylinder Θ.2.1)
  map_assocUnitIso a b c := exp_mul_defect_eq_one
    (eulerDefect_eq_zero_of_isLineClass ((BordismBicat.monoidalCells m).assocUnit a b c).1)
  map_pentagonator a b c d := exp_mul_defect_eq_one
    (eulerDefect_eq_zero_of_isLineClass ((BordismBicat.monoidalCells m).pentagonator a b c d))
  map_lNat f := exp_mul_defect_eq_one
    (have ⟨Θ, _⟩ := (BordismBicat.monoidalCells m).leftUnitorNat f
    eulerDefect_eq_zero_of_isMappingCylinder Θ.2.1)
  map_rNat f := exp_mul_defect_eq_one
    (have ⟨Θ, _⟩ := (BordismBicat.monoidalCells m).rightUnitorNat f
    eulerDefect_eq_zero_of_isMappingCylinder Θ.2.1)
  map_rUnitIso a := exp_mul_defect_eq_one
    ((cellDefect_inv ((BordismBicat m).monoidal.tensorUnit.rUnitIso a).symm).trans (neg_eq_zero.2
      (eulerDefect_eq_zero_of_isLineClass
        ((BordismBicat.monoidalCells m).rightUnitorUnit a).1)))
  map_μFig a b := exp_mul_defect_eq_one (cellDefect_μFig a b)
  map_bNat f g := exp_mul_defect_eq_one
    (have ⟨Θ, _⟩ := (BordismBicat.monoidalCells m).braidingNat f g
    eulerDefect_eq_zero_of_isMappingCylinder Θ.2.1)
  map_hexR a b c := exp_mul_defect_eq_one
    (eulerDefect_eq_zero_of_isLineClass ((BordismBicat.monoidalCells m).hexagonators a b c).1)
  map_hexS a b c := exp_mul_defect_eq_one
    (eulerDefect_eq_zero_of_isLineClass ((BordismBicat.monoidalCells m).hexagonators a b c).2)
  map_fullTwistIso a b := exp_mul_defect_eq_one (cellDefect_fullTwistIso a b)

/-- The **Euler characteristic homomorphism**: every manifold goes to `ℂ`, every bordism to the
identity and every bordism with corners `W` to the bordism `T` to the multiplication by
`exp (κ * (χ(W) - χ(T)))`. -/
def eulerHom (m : ℕ) (κ : ℂ) :
    SymmetricMonoidalHomomorphism (BordismBicat m) (Morita.Alg2.symMonBicat.{0} ℂ) :=
  Morita.Alg2.scalarHom (eulerCellWeight m κ)

end BordismB
