/-
Braidings of untwisted graded 2-vector spaces with scalar hexagonators.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Scaled
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectCentre

/-!
# Scalar hexagonators

Functions `r` and `s` of three degrees scale the hexagonators of the exchange of summands in
`2Vect_G`.  They give a braided monoidal 2-category when `r` is a 2-cocycle in its last two
arguments, `s` one in its first two, and the two agree on the remaining shuffle polytopes.

## Main definitions

* `HigherFusion.GradedTwoVect.HexagonScalars`: pairs of functions with these equations.
* `HigherFusion.GradedTwoVect.HexagonScalars.braided`: the braided monoidal 2-category.
-/

universe u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]

theorem moves_bApp (A B : GradedTwoVect k G)
    {φ : ((tensorAssociator k G).tensorObj A B).ι → ((tensorAssociator k G).tensorObj B A).ι}
    (h : φ = fun x => Equiv.prodComm A.ι B.ι x) :
    Moves ((swapBraiding k G).bApp A B) φ :=
  fun _ => h ▸ rfl

variable (k G) in
/-- Scalars for the two hexagonators, with the equations of the four shuffle polytopes. -/
structure HexagonScalars where
  /-- The scalar of the first hexagonator. -/
  r : G → G → G → kˣ
  /-- The scalar of the second hexagonator. -/
  s : G → G → G → kˣ
  shuffleOneThree : ∀ a b c d, r a c d * r a b (c * d) = r a (b * c) d * r a b c
  shuffleThreeOne : ∀ a b c d, s a b d * s (a * b) c d = s a (b * c) d * s b c d
  shuffleTwoTwo : ∀ a b c d,
    r (a * b) c d * s a b c * s a b d = s a b (c * d) * r a c d * r b c d
  breen : ∀ a b c, r a b c * s a b c = r a c b * s b a c

namespace HexagonScalars

variable (H : HexagonScalars k G) {A B C D : GradedTwoVect k G}

/-- The hexagonators scaled by `r` and `s` of the three degrees. -/
def hexagonators : Hexagonators (swapBraiding k G) where
  hexR A B C := monoIso (hexREquiv A B C)
    (fun p => H.r (A.deg p.fst.1.1) (B.deg p.fst.1.2) (C.deg p.fst.2))
    (hexREquiv_src A B C) (hexREquiv_tgt A B C)
  hexR_naturality f g h := by
    simp only [pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq, assocNat_eq,
      bNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
      whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
    refine monoHom_congr (fun _ => rfl) (fun p => ?_)
    simp only [Units.val_one, inv_one, one_mul, mul_one]
    have hp : _ = p.snd.fst := p.meet
    rw [← hp]
    exact congrArg Units.val (congr (congrArg₂ H.r (deg_eq f _) (deg_eq g _)) (deg_eq h _))
  hexS A B C := monoIso (hexSEquiv A B C)
    (fun p => H.s (A.deg p.fst.1) (B.deg p.fst.2.1) (C.deg p.fst.2.2))
    (hexSEquiv_src A B C) (hexSEquiv_tgt A B C)
  hexS_naturality f g h := by
    simp only [pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq, assocInvNat_eq,
      bNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
      whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
    refine monoHom_congr (fun _ => rfl) (fun p => ?_)
    simp only [Units.val_one, inv_one, one_mul, mul_one]
    have hp : _ = p.snd.fst := p.meet
    rw [← hp]
    exact congrArg Units.val (congr (congrArg₂ H.s (deg_eq f _) (deg_eq g _)) (deg_eq h _))

theorem scalesBy_hexR (A B C : GradedTwoVect k G) : ScalesBy (H.hexagonators.hexR A B C).hom
    fun x => (H.r (A.deg x.1.1) (B.deg x.1.2) (C.deg x.2) : k) :=
  ⟨_, hexREquiv_src A B C, hexREquiv_tgt A B C, rfl⟩

theorem scalesBy_hexS (A B C : GradedTwoVect k G) : ScalesBy (H.hexagonators.hexS A B C).hom
    fun x => (H.s (A.deg x.1) (B.deg x.2.1) (C.deg x.2.2) : k) :=
  ⟨_, hexSEquiv_src A B C, hexSEquiv_tgt A B C, rfl⟩

theorem hexagonators_shuffleOneThree :
    H.hexagonators.ShuffleOneThree (onePentagonator k G) := by
  intro A B C D
  unfold Hexagonators.shuffleOneThreeA Hexagonators.shuffleOneThreeB
  apply ScalesBy.eq
  case hg => repeat' first
    | exact Function.injective_id
    | apply injective_src_tensorHom
    | apply injective_src_comp
  repeat' with_reducible first
    | exact H.scalesBy_hexR _ _ _
    | exact ScalesBy.inv (H.scalesBy_hexR _ _ _)
    | exact ScalesBy.symm (H.scalesBy_hexR _ _ _)
    | apply ScalesBy.bicategoricalComp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.tensorRightIso3
    | apply ScalesBy.tensorLeftIso3
    | apply ScalesBy.of_isPlain
  all_goals first | infer_instance | skip
  repeat' with_reducible first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | apply moves_bApp
    | exact moves_id _
    | apply Moves.tensorHom
    | apply Moves.comp
  all_goals first | exact rfl | skip
  rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
  have h := congrArg Units.val
    (H.shuffleOneThree (A.deg a) (B.deg b) (C.deg c) (D.deg d))
  simp only [one_mul, mul_one]
  change (H.r (A.deg a) (B.deg b) (C.deg c * D.deg d) : k) =
    H.r (A.deg a) (B.deg b * C.deg c) (D.deg d) *
      (H.r (A.deg a) (B.deg b) (C.deg c) * (H.r (A.deg a) (C.deg c) (D.deg d) : k)⁻¹)
  rw [← mul_assoc, eq_mul_inv_iff_mul_eq₀ (Units.ne_zero _), mul_comm]
  exact h

theorem hexagonators_shuffleThreeOne :
    H.hexagonators.ShuffleThreeOne (onePentagonator k G) := by
  intro A B C D
  unfold Hexagonators.shuffleThreeOneA Hexagonators.shuffleThreeOneB
  apply ScalesBy.eq
  case hg => repeat' first
    | exact Function.injective_id
    | apply injective_src_tensorHom
    | apply injective_src_comp
  repeat' with_reducible first
    | exact H.scalesBy_hexS _ _ _
    | exact ScalesBy.inv (H.scalesBy_hexS _ _ _)
    | exact ScalesBy.symm (H.scalesBy_hexS _ _ _)
    | apply ScalesBy.bicategoricalComp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.tensorRightIso3
    | apply ScalesBy.tensorLeftIso3
    | apply ScalesBy.of_isPlain
  all_goals first | infer_instance | skip
  repeat' with_reducible first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | apply moves_bApp
    | exact moves_id _
    | apply Moves.tensorHom
    | apply Moves.comp
  all_goals first | exact rfl | skip
  rintro ⟨a, b, c, d⟩
  have h := congrArg Units.val
    (H.shuffleThreeOne (A.deg a) (B.deg b) (C.deg c) (D.deg d))
  simp only [one_mul, mul_one]
  change (H.s (A.deg a * B.deg b) (C.deg c) (D.deg d) : k) =
    H.s (A.deg a) (B.deg b * C.deg c) (D.deg d) *
      (H.s (B.deg b) (C.deg c) (D.deg d) * (H.s (A.deg a) (B.deg b) (D.deg d) : k)⁻¹)
  rw [← mul_assoc, eq_mul_inv_iff_mul_eq₀ (Units.ne_zero _), mul_comm]
  exact h

theorem hexagonators_shuffleTwoTwo :
    H.hexagonators.ShuffleTwoTwo (onePentagonator k G) := by
  intro A B C D
  unfold Hexagonators.shuffleTwoTwoA Hexagonators.shuffleTwoTwoB
  apply ScalesBy.eq
  case hg => repeat' first
    | exact Function.injective_id
    | apply injective_src_tensorHom
    | apply injective_src_comp
  repeat' with_reducible first
    | exact H.scalesBy_hexR _ _ _
    | exact ScalesBy.inv (H.scalesBy_hexR _ _ _)
    | exact ScalesBy.symm (H.scalesBy_hexR _ _ _)
    | exact H.scalesBy_hexS _ _ _
    | exact ScalesBy.inv (H.scalesBy_hexS _ _ _)
    | exact ScalesBy.symm (H.scalesBy_hexS _ _ _)
    | apply ScalesBy.bicategoricalComp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.tensorRightIso3
    | apply ScalesBy.tensorLeftIso3
    | apply ScalesBy.of_isPlain
  all_goals first | infer_instance | skip
  repeat' with_reducible first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | apply moves_bApp
    | exact moves_id _
    | apply Moves.tensorHom
    | apply Moves.comp
  all_goals first | exact rfl | skip
  rintro ⟨⟨a, b, c⟩, d⟩
  have h := congrArg Units.val
    (H.shuffleTwoTwo (A.deg a) (B.deg b) (C.deg c) (D.deg d))
  simp only [one_mul, mul_one]
  change (H.r (A.deg a * B.deg b) (C.deg c) (D.deg d) : k)⁻¹ *
      H.s (A.deg a) (B.deg b) (C.deg c * D.deg d) =
    H.s (A.deg a) (B.deg b) (C.deg c) * (H.s (A.deg a) (B.deg b) (D.deg d) *
      ((H.r (A.deg a) (C.deg c) (D.deg d) : k)⁻¹ * (H.r (B.deg b) (C.deg c) (D.deg d) : k)⁻¹))
  simp only [Units.val_mul] at h
  field_simp
  exact h.symm

theorem scalesBy_hexR₁ (A B C : GradedTwoVect k G) : ScalesBy (H.hexagonators.hexR₁ A B C).hom
    fun x => (H.r (A.deg x.1) (B.deg x.2.1) (C.deg x.2.2) : k) := by
  simp only [Hexagonators.hexR₁, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  apply ScalesBy.congr
  repeat' with_reducible first
    | exact H.scalesBy_hexR _ _ _
    | apply ScalesBy.comp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.of_isPlain
  repeat' with_reducible first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | apply moves_bApp
    | exact moves_id _
    | apply Moves.tensorHom
    | apply Moves.comp
  all_goals first | exact rfl | skip
  rintro ⟨a, b, c⟩
  simp only [one_mul, mul_one]
  rfl

theorem hexagonators_breenPolytope : H.hexagonators.BreenPolytope := by
  intro A B C
  unfold Hexagonators.breenA Hexagonators.breenB
  apply ScalesBy.eq
  case hg => repeat' first
    | exact Function.injective_id
    | apply injective_src_tensorHom
    | apply injective_src_comp
  repeat' with_reducible first
    | exact H.scalesBy_hexR₁ _ _ _
    | exact ScalesBy.inv (H.scalesBy_hexR₁ _ _ _)
    | exact H.scalesBy_hexS _ _ _
    | exact ScalesBy.inv (H.scalesBy_hexS _ _ _)
    | apply ScalesBy.bicategoricalComp
    | apply ScalesBy.comp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.of_isPlain
  all_goals first | infer_instance | skip
  repeat' with_reducible first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | apply moves_bApp
    | exact moves_id _
    | apply Moves.tensorHom
    | apply Moves.comp
  all_goals first | exact rfl | skip
  rintro ⟨a, b, c⟩
  have h := congrArg Units.val (H.breen (A.deg a) (B.deg b) (C.deg c))
  simp only [one_mul, mul_one]
  change (H.r (A.deg a) (B.deg b) (C.deg c) : k)⁻¹ * H.r (A.deg a) (C.deg c) (B.deg b) =
    (H.s (B.deg b) (A.deg a) (C.deg c) : k)⁻¹ * H.s (A.deg a) (B.deg b) (C.deg c)
  simp only [Units.val_mul] at h
  field_simp
  exact h.symm

/-- `2Vect_G` with trivial cocycle, braided by the exchange of summands and hexagonators scaled
by `r` and `s`. -/
def braided : BraidedMonoidalBicategory (untwisted k G).toTensorAssociator
    (untwisted k G).pentagonator (untwisted k G).associahedron (untwisted k G).tensorUnit
    (untwisted k G).twoUnitors where
  braiding := swapBraiding k G
  hexagonators := H.hexagonators
  shuffleOneThree := H.hexagonators_shuffleOneThree
  shuffleThreeOne := H.hexagonators_shuffleThreeOne
  shuffleTwoTwo := H.hexagonators_shuffleTwoTwo
  breenPolytope := H.hexagonators_breenPolytope

/-! ### Trivialisations of the double braiding -/

variable {X : GradedTwoVect k G}
  {τ : ∀ W, (swapBraiding k G).bApp X W ≫ (swapBraiding k G).bApp W X ≅
    𝟙 ((tensorAssociator k G).tensorObj X W)} {t : X.ι → G → k}

theorem scalesBy_leftMap₂ (W : GradedTwoVect k G) {f g : A ⟶ B} {η : f ⟶ g} {w : A.ι → k}
    (hη : ScalesBy η w) :
    ScalesBy (leftMap₂ (S := tensorAssociator k G) W η) fun x => 1 * w x.2 :=
  (ScalesBy.of_isPlain (𝟙 (𝟙 W))).tensor₂ hη

theorem scalesBy_rightMap₂ (W : GradedTwoVect k G) {f g : A ⟶ B} {η : f ⟶ g} {w : A.ι → k}
    (hη : ScalesBy η w) :
    ScalesBy (rightMap₂ (S := tensorAssociator k G) η W) fun x => w x.1 * 1 :=
  hη.tensor₂ (ScalesBy.of_isPlain (𝟙 (𝟙 W)))

theorem scalesBy_trivialiseTensor (hτ : ∀ W, ScalesBy (τ W).hom fun x => t x.1 (W.deg x.2))
    (Y Z : GradedTwoVect k G) :
    ScalesBy (trivialiseTensor τ Y Z) fun x => t x.1.1 (Y.deg x.1.2 * Z.deg x.2) := by
  unfold trivialiseTensor
  apply ScalesBy.congr
  repeat' with_reducible first
    | exact hτ _
    | apply ScalesBy.bicategoricalComp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.of_isPlain
  all_goals first | infer_instance | skip
  repeat' with_reducible first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | apply moves_bApp
    | exact moves_id _
    | apply Moves.tensorHom
    | apply Moves.comp
  all_goals first | exact rfl | skip
  rintro ⟨⟨i, y⟩, z⟩
  simp only [one_mul, mul_one]
  rfl

theorem scalesBy_trivialiseFactors (hτ : ∀ W, ScalesBy (τ W).hom fun x => t x.1 (W.deg x.2))
    (Y Z : GradedTwoVect k G) :
    ScalesBy (trivialiseFactors H.hexagonators τ Y Z) fun x =>
      H.r (X.deg x.1.1) (Y.deg x.1.2) (Z.deg x.2) * H.s (Y.deg x.1.2) (Z.deg x.2) (X.deg x.1.1) *
        t x.1.1 (Z.deg x.2) * t x.1.1 (Y.deg x.1.2) := by
  unfold trivialiseFactors
  apply ScalesBy.congr
  repeat' with_reducible first
    | exact hτ _
    | exact H.scalesBy_hexR _ _ _
    | exact H.scalesBy_hexS _ _ _
    | apply scalesBy_leftMap₂
    | apply scalesBy_rightMap₂
    | apply ScalesBy.bicategoricalComp
    | apply ScalesBy.comp
    | apply ScalesBy.whiskerRight
    | apply ScalesBy.whiskerLeft
    | apply ScalesBy.of_isPlain
  all_goals first | infer_instance | skip
  repeat' with_reducible first
    | apply moves_assocApp
    | apply moves_assocInvApp
    | apply moves_bApp
    | exact moves_id _
    | apply Moves.tensorHom
    | apply Moves.comp
  all_goals first | exact rfl | skip
  rintro ⟨⟨i, y⟩, z⟩
  simp only [one_mul, mul_one, mul_assoc]
  rfl

end HexagonScalars

end HigherFusion.GradedTwoVect

end
