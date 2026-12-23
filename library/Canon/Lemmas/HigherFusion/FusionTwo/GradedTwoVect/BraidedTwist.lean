/-
Braided equivalences of graded 2-vector spaces with cohomologous hexagonators.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.BraidedHomomorphism
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Twist
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectHexagon
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectSelfCentre

/-!
# Braidings twisted by a function of two degrees

If two pairs of hexagonator scalars differ by the coboundary of a function `φ` of two degrees,
the identity of `2Vect_G` is a braided monoidal homomorphism between the two braided
2-categories, whose braiding cell multiplies the summands of degrees `a`, `b` by `φ (a, b)`.

## Main definitions

* `HigherFusion.GradedTwoVect.braidedTwistHomomorphism`: that homomorphism.
-/

universe u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (H H' : HexagonScalars k G)
  (φ : G → G → kˣ)

/-- The weight `φ` of the degrees of a pair of summands. -/
abbrev pairWeight (A B : GradedTwoVect k G)
    (x : ((tensorAssociator k G).tensorObj A B).ι) : kˣ :=
  φ (A.deg x.1) (B.deg x.2)

/-- The braiding cell of the twist: that of the identity, scaled by `φ`. -/
def twistU (A B : GradedTwoVect k G) :
    TensorComparison.BraidingCell (F := (idHomomorphism k G).toPseudofunctor)
      (idHomomorphism k G).χ.hom H.braided H'.braided A B :=
  idNat ((swapBraiding k G).bApp A B) ≪≫ scaleIso _ (pairWeight φ A B)

theorem scalesBy_twistU (A B : GradedTwoVect k G) :
    ScalesBy (twistU H H' φ A B).hom fun x => (pairWeight φ A B x : k) := by
  refine ((ScalesBy.of_isPlain (idNat ((swapBraiding k G).bApp A B)).hom
    (hη := ?_)).trans (scalesBy_scaleIso _ _)).congr fun _ => one_mul _
  unfold idNat
  infer_instance

theorem pairWeight_map {A B A' B' : GradedTwoVect k G} (f : A ⟶ A') (g : B ⟶ B')
    (b : ((tensorAssociator k G).tensorHom f g).basis) :
    pairWeight φ A' B' (((tensorAssociator k G).tensorHom f g).tgt b) =
      pairWeight φ A B (((tensorAssociator k G).tensorHom f g).src b) := by
  change φ (A'.deg (f.tgt b.1)) (B'.deg (g.tgt b.2)) = φ (A.deg (f.src b.1)) (B.deg (g.src b.2))
  rw [deg_eq f, deg_eq g]

theorem twistU_naturality :
    TensorComparison.BraidingCellNatural (idHomomorphism k G).χ.hom (twistU H H' φ) := by
  intro A B A' B' f g
  exact whisker_scaleIso_law _ _ (SymBicatId.core_u ((swapBraiding k G).bNat f g))
    (pairWeight φ A' B') (pairWeight φ A B) (pairWeight_map φ f g)

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
theorem twistU_bha1 (h : ∀ a b c, φ a (b * c) * H.r a b c = φ a b * φ a c * H'.r a b c)
    (A B C : GradedTwoVect k G) :
    (TensorComparison.bha1a (idHomomorphism k G).χ.hom (idHomomorphism k G).ω (twistU H H' φ)
        A B C).hom =
      (TensorComparison.bha1b (idHomomorphism k G).χ.hom (idHomomorphism k G).ω (twistU H H' φ)
        A B C).hom := by
  unfold TensorComparison.bha1a TensorComparison.bha1b TensorAssociator.tensorNat
    Pseudofunctor.mapComp₃ idHomomorphism
  dsimp only [MonoidalHomomorphism.ofData, SymBicatId.monoidalId, SymBicatId.chi,
    SymBicatId.chiHom, SymBicatId.lhs, SymBicatId.rhs, HexagonScalars.braided, untwisted,
    monoidal, Pseudofunctor.id,
    Pseudofunctor.comp, Pseudofunctor.prod, PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id,
    PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.map₂Iso,
    PrelaxFunctor.mapFunctor, Functor.mapIso, tensorComparisonNat, SymBicatId.omega]
  apply ScalesBy.eq
  case hg =>
    repeat' first
      | exact Function.injective_id
      | apply injective_src_tensorHom
      | apply injective_src_comp
  case hη =>
    repeat' first
      | with_reducible exact scalesBy_twistU H H' φ _ _
      | with_reducible exact H.scalesBy_hexR _ _ _
      | with_reducible exact H'.scalesBy_hexR _ _ _
      | with_reducible apply ScalesBy.comp
      | with_reducible apply ScalesBy.whiskerRight
      | with_reducible apply ScalesBy.whiskerLeft
      | with_reducible apply ScalesBy.trans
      | with_reducible apply ScalesBy.symm
      | with_reducible apply ScalesBy.inv
      | with_reducible apply scalesBy_tensorHomIso
      | with_reducible apply scalesBy_whiskerLeftIso
      | with_reducible apply scalesBy_whiskerRightIso
      | exact ScalesBy.of_isPlain _
      | exact moves_id _
      | exact moves_assocApp _ _ _ rfl
      | exact moves_bApp _ _ rfl
      | apply Moves.comp
      | apply moves_tensorHom
  case hθ =>
    repeat' first
      | with_reducible exact scalesBy_twistU H H' φ _ _
      | with_reducible exact H.scalesBy_hexR _ _ _
      | with_reducible exact H'.scalesBy_hexR _ _ _
      | with_reducible apply ScalesBy.comp
      | with_reducible apply ScalesBy.whiskerRight
      | with_reducible apply ScalesBy.whiskerLeft
      | with_reducible apply ScalesBy.trans
      | with_reducible apply ScalesBy.symm
      | with_reducible apply ScalesBy.inv
      | with_reducible apply scalesBy_tensorHomIso
      | with_reducible apply scalesBy_whiskerLeftIso
      | with_reducible apply scalesBy_whiskerRightIso
      | exact ScalesBy.of_isPlain _
      | exact moves_id _
      | exact moves_assocApp _ _ _ rfl
      | exact moves_bApp _ _ rfl
      | apply Moves.comp
      | apply moves_tensorHom
  rintro ⟨⟨a, b⟩, c⟩
  simp only [inv_one, one_mul, mul_one]
  have hc := congrArg Units.val (h (A.deg a) (B.deg b) (C.deg c))
  simp only [Units.val_mul] at hc
  change (H.r (A.deg a) (B.deg b) (C.deg c) : k)⁻¹ * (φ (A.deg a) (B.deg b * C.deg c) : k)⁻¹ =
    (φ (A.deg a) (B.deg b) : k)⁻¹ * ((φ (A.deg a) (C.deg c) : k)⁻¹ *
      (H'.r (A.deg a) (B.deg b) (C.deg c) : k)⁻¹)
  rw [← mul_inv, ← mul_inv, ← mul_inv, mul_comm, hc, mul_assoc]

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
theorem twistU_bha2 (h : ∀ a b c, φ (a * b) c * H.s a b c = φ a c * φ b c * H'.s a b c)
    (A B C : GradedTwoVect k G) :
    (TensorComparison.bha2a (idHomomorphism k G).χ.hom (idHomomorphism k G).ω (twistU H H' φ)
        A B C).hom =
      (TensorComparison.bha2b (idHomomorphism k G).χ.hom (idHomomorphism k G).ω (twistU H H' φ)
        A B C).hom := by
  unfold TensorComparison.bha2a TensorComparison.bha2b TensorComparison.ωStar
    TensorAssociator.tensorNat Pseudofunctor.mapComp₃ idHomomorphism
  dsimp only [MonoidalHomomorphism.ofData, SymBicatId.monoidalId, SymBicatId.chi,
    SymBicatId.chiHom, SymBicatId.lhs, SymBicatId.rhs, HexagonScalars.braided, untwisted,
    monoidal, Pseudofunctor.id,
    Pseudofunctor.comp, Pseudofunctor.prod, PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id,
    PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, PrelaxFunctor.map₂Iso,
    PrelaxFunctor.mapFunctor, Functor.mapIso, tensorComparisonNat, SymBicatId.omega]
  apply ScalesBy.eq
  case hg =>
    repeat' first
      | exact Function.injective_id
      | apply injective_src_tensorHom
      | apply injective_src_comp
  case hη =>
    repeat' first
      | with_reducible exact scalesBy_twistU H H' φ _ _
      | with_reducible exact H.scalesBy_hexS _ _ _
      | with_reducible exact H'.scalesBy_hexS _ _ _
      | with_reducible apply ScalesBy.comp
      | with_reducible apply ScalesBy.whiskerRight
      | with_reducible apply ScalesBy.whiskerLeft
      | with_reducible apply ScalesBy.trans
      | with_reducible apply ScalesBy.symm
      | with_reducible apply ScalesBy.inv
      | with_reducible apply scalesBy_tensorHomIso
      | with_reducible apply scalesBy_whiskerLeftIso
      | with_reducible apply scalesBy_whiskerRightIso
      | exact ScalesBy.of_isPlain _
      | exact moves_id _
      | exact moves_assocInvApp _ _ _ rfl
      | exact moves_assocApp _ _ _ rfl
      | exact moves_bApp _ _ rfl
      | apply Moves.comp
      | apply moves_tensorHom
  case hθ =>
    repeat' first
      | with_reducible exact scalesBy_twistU H H' φ _ _
      | with_reducible exact H.scalesBy_hexS _ _ _
      | with_reducible exact H'.scalesBy_hexS _ _ _
      | with_reducible apply ScalesBy.comp
      | with_reducible apply ScalesBy.whiskerRight
      | with_reducible apply ScalesBy.whiskerLeft
      | with_reducible apply ScalesBy.trans
      | with_reducible apply ScalesBy.symm
      | with_reducible apply ScalesBy.inv
      | with_reducible apply scalesBy_tensorHomIso
      | with_reducible apply scalesBy_whiskerLeftIso
      | with_reducible apply scalesBy_whiskerRightIso
      | exact ScalesBy.of_isPlain _
      | exact moves_id _
      | exact moves_assocInvApp _ _ _ rfl
      | exact moves_assocApp _ _ _ rfl
      | exact moves_bApp _ _ rfl
      | apply Moves.comp
      | apply moves_tensorHom
  rintro ⟨a, b, c⟩
  simp only [inv_one, one_mul, mul_one]
  have hc := congrArg Units.val (h (A.deg a) (B.deg b) (C.deg c))
  simp only [Units.val_mul] at hc
  change (H.s (A.deg a) (B.deg b) (C.deg c) : k)⁻¹ * (φ (A.deg a * B.deg b) (C.deg c) : k)⁻¹ =
    (φ (B.deg b) (C.deg c) : k)⁻¹ * ((φ (A.deg a) (C.deg c) : k)⁻¹ *
      (H'.s (A.deg a) (B.deg b) (C.deg c) : k)⁻¹)
  rw [← mul_inv, ← mul_inv, ← mul_inv, mul_comm, hc, mul_assoc, mul_left_comm]

/-- If the hexagonator scalars of `H'` differ from those of `H` by the coboundary of `φ`, the
identity with the braiding cell scaled by `φ` is a braided monoidal homomorphism. -/
def braidedTwistHomomorphism
    (hr : ∀ a b c, φ a (b * c) * H.r a b c = φ a b * φ a c * H'.r a b c)
    (hs : ∀ a b c, φ (a * b) c * H.s a b c = φ a c * φ b c * H'.s a b c) :
    BraidedMonoidalHomomorphism H.braided H'.braided where
  toMonoidalHomomorphism := idHomomorphism k G
  u := twistU H H' φ
  u_naturality := twistU_naturality H H' φ
  bha1 := twistU_bha1 H H' φ hr
  bha2 := twistU_bha2 H H' φ hs

/-- The coboundary of `φ`, as hexagonator scalars. -/
def coboundaryScalars : HexagonScalars k G where
  r a b c := φ a (b * c) / (φ a b * φ a c)
  s a b c := φ (a * b) c / (φ a c * φ b c)
  shuffleOneThree a b c d := Additive.ofMul.injective <| by
    simp only [ofMul_mul, ofMul_div, mul_assoc]
    abel
  shuffleThreeOne a b c d := Additive.ofMul.injective <| by
    simp only [ofMul_mul, ofMul_div, mul_assoc]
    abel
  shuffleTwoTwo a b c d := Additive.ofMul.injective <| by
    simp only [ofMul_mul, ofMul_div, mul_assoc]
    abel
  breen a b c := Additive.ofMul.injective <| by
    simp only [ofMul_mul, ofMul_div, mul_comm c b, mul_comm b a]
    abel

/-- The trivial hexagonator scalars. -/
def oneScalars : HexagonScalars k G where
  r _ _ _ := 1
  s _ _ _ := 1
  shuffleOneThree _ _ _ _ := rfl
  shuffleThreeOne _ _ _ _ := rfl
  shuffleTwoTwo _ _ _ _ := by simp
  breen _ _ _ := rfl

/-- The trivial braiding and that with the coboundary of `φ` as hexagonators are carried to one
another by the identity with braiding cell `φ`. -/
def coboundaryHomomorphism :
    BraidedMonoidalHomomorphism (oneScalars (k := k) (G := G)).braided
      (coboundaryScalars φ).braided :=
  braidedTwistHomomorphism oneScalars (coboundaryScalars φ) φ
    (fun _ _ _ => ((mul_one _).trans (mul_div_cancel _ _).symm))
    (fun _ _ _ => ((mul_one _).trans (mul_div_cancel _ _).symm))

end HigherFusion.GradedTwoVect

end
