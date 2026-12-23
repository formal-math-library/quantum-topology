/-
The symmetric braiding of untwisted graded 2-vector spaces.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.PlainTensor

/-!
# Graded 2-vector spaces as a braided monoidal 2-category

For an abelian group `G` the untwisted 2-category `2Vect_G` of `G`-graded 2-vector spaces is
braided by exchanging the two summands of a pair; the hexagonators relabel bases.  For the
one-element group this is the braided monoidal 2-category of 2-vector spaces.

## Main results

* `HigherFusion.GradedTwoVect.untwisted`: the monoidal 2-category with cocycle one.
* `HigherFusion.GradedTwoVect.braided`: its braiding.
-/

universe u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable (k : Type u) [Field k] (G : Type v) [CommGroup G]

/-- The constant one is a normalised cocycle. -/
theorem isNormalizedCocycle_one : IsNormalizedCocycle (fun _ : Fin 4 → G => (1 : kˣ)) :=
  ⟨fun g => by simp [groupCohomology.mulCoboundaryOf], fun _ _ => rfl⟩

/-- `2Vect_G` with trivial cocycle. -/
abbrev untwisted : MonoidalBicategory (GradedTwoVect k G) :=
  monoidal (fun _ => 1) (isNormalizedCocycle_one k G)

/-- The reindexing `(x, y) ↦ (y, x)`. -/
theorem isReindexing_swap :
    IsReindexing (tensor k G)
      ((Bicategory.Prod.swap (GradedTwoVect k G) (GradedTwoVect k G)).toPseudofunctor.comp
        (tensor k G))
      (fun P => Equiv.prodComm P.1.ι P.2.ι) (fun f => Equiv.prodComm f.1.basis f.2.basis) := by
  refine ⟨fun P x => mul_comm _ _, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro _ _ _ _ η p q
    exact mul_comm _ _
  · intro P p x
    change (tensorMap₂ (𝟙 (𝟙 P.2)) (𝟙 (𝟙 P.1)) ≫ (relabel (Equiv.refl _)
        (tensorId_src P.2 P.1) (tensorId_tgt P.2 P.1)).hom).mat _ _ =
      (relabel (Equiv.refl _) (tensorId_src P.1 P.2) (tensorId_tgt P.1 P.2)).hom.mat _ _
    simp only [id_eq_monoHom, monoIso_hom, Units.val_one, tensorMap₂_monoHom, monoHom_comp]
    exact monoHom_mat_congr (Equiv.prodComm P.1.ι P.2.ι).injective.eq_iff (by simp only [mul_one])
  · intro _ _ _ f g p q h
    change (tensorMap₂ (𝟙 (f.2 ≫ g.2)) (𝟙 (f.1 ≫ g.1)) ≫
        (relabel (interchange f.2 g.2 f.1 g.1) (interchange_src f.2 g.2 f.1 g.1)
          (interchange_tgt f.2 g.2 f.1 g.1)).hom).mat _ _ =
      (relabel (interchange f.1 g.1 f.2 g.2) (interchange_src f.1 g.1 f.2 g.2)
          (interchange_tgt f.1 g.1 f.2 g.2)).hom.mat _ _
    simp only [id_eq_monoHom, monoIso_hom, Units.val_one, tensorMap₂_monoHom, monoHom_comp]
    exact monoHom_mat_congr
      ⟨fun e => Meet.ext ((Equiv.prodComm _ _).injective (congrArg Meet.fst e))
        ((Equiv.prodComm _ _).injective (congrArg Meet.snd e)),
      fun e => Meet.ext (congrArg (Equiv.prodComm _ _) (congrArg Meet.fst e))
        (congrArg (Equiv.prodComm _ _) (congrArg Meet.snd e))⟩
      (by simp only [mul_one])

/-- The braiding exchanges the two summands of a pair. -/
def swapBraiding : Braiding (tensorAssociator k G) :=
  (isReindexing_swap k G).toEquivalence

variable {k G} {A B C A' B' C' : GradedTwoVect k G}

instance isPlain_bNat (f : A ⟶ A') (g : B ⟶ B') :
    IsPlain ((swapBraiding k G).bNat f g).hom :=
  isPlain_reindex_naturality (isReindexing_swap k G) _

/-- The bijection of bases of a naturality square of the braiding. -/
def bNatEquiv (f : A ⟶ A') (g : B ⟶ B') :
    ((tensorAssociator k G).tensorHom f g ≫ (swapBraiding k G).bApp A' B').basis ≃
      ((swapBraiding k G).bApp A B ≫ (tensorAssociator k G).tensorHom g f).basis :=
  (isReindexing_swap k G).squareEquiv (f ×ₘ g)

theorem bNatEquiv_src (f : A ⟶ A') (g : B ⟶ B') : ∀ p,
    ((swapBraiding k G).bApp A B ≫ (tensorAssociator k G).tensorHom g f).src (bNatEquiv f g p) =
      ((tensorAssociator k G).tensorHom f g ≫ (swapBraiding k G).bApp A' B').src p :=
  fun _ => rfl

theorem bNatEquiv_tgt (f : A ⟶ A') (g : B ⟶ B') : ∀ p,
    ((swapBraiding k G).bApp A B ≫ (tensorAssociator k G).tensorHom g f).tgt (bNatEquiv f g p) =
      ((tensorAssociator k G).tensorHom f g ≫ (swapBraiding k G).bApp A' B').tgt p :=
  (isReindexing_swap k G).squareEquiv_tgt (f ×ₘ g)

theorem bNat_eq (f : A ⟶ A') (g : B ⟶ B') :
    (swapBraiding k G).bNat f g =
      relabel (bNatEquiv f g) (bNatEquiv_src f g) (bNatEquiv_tgt f g) :=
  rfl

/-! ### Hexagonators -/

section Hexagon

variable (A B C : GradedTwoVect k G)

/-- The long side of the first hexagon. -/
abbrev hexRSource :=
  (tensorAssociator k G).assocApp A B C ≫
    (swapBraiding k G).bApp A ((tensorAssociator k G).tensorObj B C) ≫
      (tensorAssociator k G).assocApp B C A

/-- The short side of the first hexagon. -/
abbrev hexRTarget :=
  (tensorAssociator k G).tensorHom ((swapBraiding k G).bApp A B) (𝟙 C) ≫
    (tensorAssociator k G).assocApp B A C ≫
      (tensorAssociator k G).tensorHom (𝟙 B) ((swapBraiding k G).bApp A C)

/-- The long side of the second hexagon. -/
abbrev hexSSource :=
  (tensorAssociator k G).assocInvApp A B C ≫
    (swapBraiding k G).bApp ((tensorAssociator k G).tensorObj A B) C ≫
      (tensorAssociator k G).assocInvApp C A B

/-- The short side of the second hexagon. -/
abbrev hexSTarget :=
  (tensorAssociator k G).tensorHom (𝟙 A) ((swapBraiding k G).bApp B C) ≫
    (tensorAssociator k G).assocInvApp A C B ≫
      (tensorAssociator k G).tensorHom ((swapBraiding k G).bApp A C) (𝟙 B)

/-- The bijection of bases of the two sides of the first hexagon. -/
def hexREquiv : (hexRSource A B C).basis ≃ (hexRTarget A B C).basis where
  toFun p := Meet.mk p.fst (Meet.mk ((p.fst.1.2, p.fst.1.1), p.fst.2)
    (p.fst.1.2, (p.fst.1.1, p.fst.2)) rfl) rfl
  invFun q := Meet.mk q.fst (Meet.mk (q.fst.1.1, (q.fst.1.2, q.fst.2))
    ((q.fst.1.2, q.fst.2), q.fst.1.1) rfl) rfl
  left_inv p := Meet.ext rfl (Meet.ext p.meet
    ((congrArg (Equiv.prodComm _ _) p.meet).trans p.snd.meet))
  right_inv q := Meet.ext rfl (Meet.ext q.meet
    ((congrArg (Equiv.prodAssoc _ _ _) q.meet).trans q.snd.meet))

theorem hexREquiv_src : ∀ p,
    (hexRTarget A B C).src (hexREquiv A B C p) = (hexRSource A B C).src p :=
  fun _ => rfl

theorem hexREquiv_tgt : ∀ p,
    (hexRTarget A B C).tgt (hexREquiv A B C p) = (hexRSource A B C).tgt p :=
  fun p => congrArg (Equiv.prodAssoc _ _ _)
    ((congrArg (Equiv.prodComm _ _) p.meet).trans p.snd.meet)

/-- The bijection of bases of the two sides of the second hexagon. -/
def hexSEquiv : (hexSSource A B C).basis ≃ (hexSTarget A B C).basis where
  toFun p := Meet.mk p.fst (Meet.mk (p.fst.1, (p.fst.2.2, p.fst.2.1))
    ((p.fst.1, p.fst.2.2), p.fst.2.1) rfl) rfl
  invFun q := Meet.mk q.fst (Meet.mk ((q.fst.1, q.fst.2.1), q.fst.2.2)
    (q.fst.2.2, (q.fst.1, q.fst.2.1)) rfl) rfl
  left_inv p := Meet.ext rfl (Meet.ext p.meet
    ((congrArg (Equiv.prodComm _ _) p.meet).trans p.snd.meet))
  right_inv q := Meet.ext rfl (Meet.ext q.meet
    ((congrArg (Equiv.prodAssoc _ _ _).symm q.meet).trans q.snd.meet))

theorem hexSEquiv_src : ∀ p,
    (hexSTarget A B C).src (hexSEquiv A B C p) = (hexSSource A B C).src p :=
  fun _ => rfl

theorem hexSEquiv_tgt : ∀ p,
    (hexSTarget A B C).tgt (hexSEquiv A B C p) = (hexSSource A B C).tgt p :=
  fun p => congrArg (Equiv.prodAssoc _ _ _).symm
    ((congrArg (Equiv.prodComm _ _) p.meet).trans p.snd.meet)

end Hexagon

/-- The bijection of bases of a naturality square of the inverse associator. -/
def assocInvNatEquiv (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    ((tensorAssociator k G).tensorHom f ((tensorAssociator k G).tensorHom g h) ≫
        (tensorAssociator k G).assocInvApp A' B' C').basis ≃
      ((tensorAssociator k G).assocInvApp A B C ≫
        (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom f g) h).basis :=
  (isReindexing_assoc k G).symm.squareEquiv ((f ×ₘ g) ×ₘ h)

theorem assocInvNatEquiv_src (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') : ∀ p,
    ((tensorAssociator k G).assocInvApp A B C ≫
        (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom f g) h).src
        (assocInvNatEquiv f g h p) =
      ((tensorAssociator k G).tensorHom f ((tensorAssociator k G).tensorHom g h) ≫
        (tensorAssociator k G).assocInvApp A' B' C').src p :=
  fun _ => rfl

theorem assocInvNatEquiv_tgt (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') : ∀ p,
    ((tensorAssociator k G).assocInvApp A B C ≫
        (tensorAssociator k G).tensorHom ((tensorAssociator k G).tensorHom f g) h).tgt
        (assocInvNatEquiv f g h p) =
      ((tensorAssociator k G).tensorHom f ((tensorAssociator k G).tensorHom g h) ≫
        (tensorAssociator k G).assocInvApp A' B' C').tgt p :=
  (isReindexing_assoc k G).symm.squareEquiv_tgt ((f ×ₘ g) ×ₘ h)

theorem assocInvNat_eq (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    (tensorAssociator k G).assocInvNat f g h =
      relabel (assocInvNatEquiv f g h) (assocInvNatEquiv_src f g h)
        (assocInvNatEquiv_tgt f g h) :=
  rfl

variable (k G) in
/-- The hexagonators relabel bases. -/
def hexagonators : Hexagonators (swapBraiding k G) where
  hexR A B C := relabel (hexREquiv A B C) (hexREquiv_src A B C) (hexREquiv_tgt A B C)
  hexR_naturality f g h := by
    simp only [pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq, assocNat_eq,
      bNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
      whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)
  hexS A B C := relabel (hexSEquiv A B C) (hexSEquiv_src A B C) (hexSEquiv_tgt A B C)
  hexS_naturality f g h := by
    simp only [pasteNat, TensorAssociator.tensorNat, idNat, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, tensorHomIso_hom, tensorator_eq, assocInvNat_eq,
      bNat_eq, monoIso_hom, monoIso_inv, associator_eq, leftUnitor_eq, rightUnitor_eq,
      whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

instance isPlain_hexR (A B C : GradedTwoVect k G) :
    IsPlain ((hexagonators k G).hexR A B C).hom :=
  isPlain_monoIso _ _ _

instance isPlain_hexS (A B C : GradedTwoVect k G) :
    IsPlain ((hexagonators k G).hexS A B C).hom :=
  isPlain_monoIso _ _ _

/-! ### Plain cells -/

variable {D : GradedTwoVect k G}

/-- The pentagonator with cocycle one. -/
abbrev onePentagonator (k : Type u) [Field k] (G : Type v) [CommGroup G] :
    Pentagonator (tensorAssociator k G) :=
  pentagonator fun _ : Fin 4 → G => (1 : kˣ)

instance isPlain_pentagonator (A B C D : GradedTwoVect k G) :
    IsPlain ((onePentagonator k G).app A B C D).hom :=
  isPlain_monoIso _ _ _

instance isPlain_conjApp (A B C D : GradedTwoVect k G) :
    IsPlain ((onePentagonator k G).conjApp A B C D).hom := by
  unfold Pentagonator.conjApp
  infer_instance

instance isPlain_leftMate (A B C D : GradedTwoVect k G) :
    IsPlain ((onePentagonator k G).leftMate A B C D) := by
  unfold Pentagonator.leftMate
  infer_instance

instance isPlain_rightMate (A B C D : GradedTwoVect k G) :
    IsPlain ((onePentagonator k G).rightMate A B C D) := by
  unfold Pentagonator.rightMate
  infer_instance

instance isPlain_hexR₁ (A B C : GradedTwoVect k G) :
    IsPlain ((hexagonators k G).hexR₁ A B C).hom := by
  unfold Hexagonators.hexR₁
  infer_instance

/-! ### Coherence -/

theorem injective_src_tensorHom {f : A ⟶ A'} {g : B ⟶ B'} (hf : Function.Injective f.src)
    (hg : Function.Injective g.src) :
    Function.Injective ((tensorAssociator k G).tensorHom f g).src :=
  fun _ _ h => Prod.ext (hf (congrArg Prod.fst h)) (hg (congrArg Prod.snd h))

theorem hexagonators_shuffleOneThree :
    (hexagonators k G).ShuffleOneThree (onePentagonator k G) := by
  intro A B C D
  unfold Hexagonators.shuffleOneThreeA Hexagonators.shuffleOneThreeB
  apply eq_of_isPlain
  repeat' first
    | exact Function.injective_id
    | apply injective_src_tensorHom
    | apply injective_src_comp

theorem hexagonators_shuffleThreeOne :
    (hexagonators k G).ShuffleThreeOne (onePentagonator k G) := by
  intro A B C D
  unfold Hexagonators.shuffleThreeOneA Hexagonators.shuffleThreeOneB
  apply eq_of_isPlain
  repeat' first
    | exact Function.injective_id
    | apply injective_src_tensorHom
    | apply injective_src_comp

theorem hexagonators_shuffleTwoTwo :
    (hexagonators k G).ShuffleTwoTwo (onePentagonator k G) := by
  intro A B C D
  unfold Hexagonators.shuffleTwoTwoA Hexagonators.shuffleTwoTwoB
  refine @eq_of_isPlain _ _ _ _ _ _ _ ?_ _ _ ?_ ?_
  · repeat' first
      | exact Function.injective_id
      | apply injective_src_tensorHom
      | apply injective_src_comp
  all_goals repeat' with_reducible
    refine @isPlain_bicategoricalComp _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_
  all_goals infer_instance

theorem hexagonators_breenPolytope : (hexagonators k G).BreenPolytope := by
  intro A B C
  unfold Hexagonators.breenA Hexagonators.breenB
  apply eq_of_isPlain
  repeat' first
    | exact Function.injective_id
    | apply injective_src_tensorHom
    | apply injective_src_comp

variable (k G) in
/-- `2Vect_G` with trivial cocycle, braided by exchanging the summands of a pair. -/
def braided : BraidedMonoidalBicategory (untwisted k G).toTensorAssociator
    (untwisted k G).pentagonator (untwisted k G).associahedron (untwisted k G).tensorUnit
    (untwisted k G).twoUnitors where
  braiding := swapBraiding k G
  hexagonators := hexagonators k G
  shuffleOneThree := hexagonators_shuffleOneThree
  shuffleThreeOne := hexagonators_shuffleThreeOne
  shuffleTwoTwo := hexagonators_shuffleTwoTwo
  breenPolytope := hexagonators_breenPolytope

end HigherFusion.GradedTwoVect

end
