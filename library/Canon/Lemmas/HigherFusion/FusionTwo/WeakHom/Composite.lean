import Canon.Lemmas.Bicategory.EndFunctorComposite
import Canon.Lemmas.Bicategory.EquivalenceBiequivalence
import Canon.Lemmas.FurtherTheory.FusionTwo.MonoidalEquivalenceTrans
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Equivalences
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.UnitCells
import Canon.TensorCat.Suspension.CompositeHomomorphism

/-!
# Composites of weak compatible monoidal equivalences

Weak compatible monoidal equivalences compose, and a monoidal 2-functor out of the target of one
that is surjective on objects is one when the composite is.

## Main definitions

* `HigherFusion.LinearGrayCat.weakEndComp`: a composite on the endomorphisms of the units.
* `HigherFusion.IdentifiedMultifusion.WeakHom.comp`: composites.

## Main results

* `HigherFusion.LinearGrayCat.Carries.comp` and `of_comp`: central endomorphisms along composites.
* `HigherFusion.IdentifiedMultifusion.WeakHom.centralSquare_comp` and `centreSquare_comp`: the
  squares of a composite.
* `HigherFusion.IdentifiedMultifusion.WeakHom.exists_comp_eq`: factors.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory FurtherProofs.EmergentFermions

noncomputable section

namespace HigherFusion

variable {k : Type w} [Field k]

namespace LinearGrayCat

variable {C D E : LinearGrayCat.{w, u} k (Fin 1)}
  (J : MonoidalHomomorphism (C.monoidalBicategory 0) (D.monoidalBicategory 0))
  (K : MonoidalHomomorphism (D.monoidalBicategory 0) (E.monoidalBicategory 0))

/-- The functor that a composite induces on the endomorphisms of the units is the composite of the
induced functors. -/
def weakEndComp : weakEndMap (FurtherNotions.compHomomorphism J K) ≅ weakEndMap J ⋙ weakEndMap K :=
  J.compEndFunctorIso K.toPseudofunctor J.ι K.ι

instance : NatTrans.IsMonoidal (weakEndComp J K).hom :=
  J.isMonoidal_compEndFunctorIso K.toPseudofunctor J.ι K.ι

section Carries

variable {H : MonoidalHomomorphism (C.monoidalBicategory 0) (D.monoidalBicategory 0)}

/-- The cells of a central endomorphism are natural. -/
theorem cellNatural_ofHalfBraiding (z : C.CentralEnd) :
    CellNatural (fun g => (unitBraid (C.monoidalBicategory 0)).naturality g)
      (fun g => (unitBraid (C.monoidalBicategory 0)).naturality g)
      (FurtherNotions.CentralEnd.ofHalfBraiding C 0 z.halfBraiding) :=
  (FurtherNotions.CentralEnd.cellNatural_iff _).2 fun g => by
    rw [FurtherNotions.CentralEnd.toHalfBraiding_ofHalfBraiding,
      FurtherNotions.CentralEnd.toHalfBraiding_ofHalfBraiding]
    exact z.natural g

/-- A monoidal 2-functor carries central endomorphisms to one another when it does so at its
values. -/
theorem carries_iff_cellAtOver (hH : H.toPseudofunctor.IsEquivalence) {z : C.CentralEnd}
    {z' : D.CentralEnd} (i : (weakEndMap H).obj (z.app 0) ≅ z'.app 0) :
    Carries H z z' i ↔ ∀ x : C.hom 0 0,
      CellAtOver (Supplements.unitBraidSquares H.toMonoidalHomomorphismData)
        (Supplements.unitBraidSquares H.toMonoidalHomomorphismData) (H.ι.conjSquare i)
        (𝟙 (H.obj x)) (FurtherNotions.CentralEnd.ofHalfBraiding D 0 z'.halfBraiding (H.obj x))
        (FurtherNotions.CentralEnd.ofHalfBraiding C 0 z.halfBraiding x) :=
  have (a b : C.hom 0 0) :
      (H.toMonoidalHomomorphismData.toPseudofunctor.mapFunctor a b).IsEquivalence :=
    hH.isBiequivalence.2 a b
  cellsOver_iff_cellAtOver ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩ Supplements.squaresNatural_unit
    Supplements.squaresNatural_unit (cellNatural_ofHalfBraiding z) (cellNatural_ofHalfBraiding z')

variable {J K} (hJ : IsLinearBiequivalence k J.toPseudofunctor)
  (hK : IsLinearBiequivalence k K.toPseudofunctor) {z : C.CentralEnd} {z' : D.CentralEnd}
  {z'' : E.CentralEnd} {i : (weakEndMap J).obj (z.app 0) ≅ z'.app 0} (hi : Carries J z z' i)
  {j : (weakEndMap K).obj (z'.app 0) ≅ z''.app 0}

include hJ hK hi

/-- A composite carries central endomorphisms to one another when its second factor does so at the
values of the first one. -/
theorem carries_comp_iff : Carries (FurtherNotions.compHomomorphism J K) z z''
      ((weakEndComp J K).app (z.app 0) ≪≫ (weakEndMap K).mapIso i ≪≫ j) ↔ ∀ x : C.hom 0 0,
      CellAtOver (Supplements.unitBraidSquares K.toMonoidalHomomorphismData)
        (Supplements.unitBraidSquares K.toMonoidalHomomorphismData) (K.ι.conjSquare j)
        (𝟙 (K.obj (J.obj x)))
        (FurtherNotions.CentralEnd.ofHalfBraiding E 0 z''.halfBraiding (K.obj (J.obj x)))
        (FurtherNotions.CentralEnd.ofHalfBraiding D 0 z'.halfBraiding (J.obj x)) :=
  (carries_iff_cellAtOver (FurtherTheory.isLinearBiequivalence_comp hJ hK).isEquivalence _).trans <|
    forall_congr' fun x => Supplements.cellAtOver_composite_iff
      (J := J.toMonoidalHomomorphismData) (K := K.toMonoidalHomomorphismData)
      (J.conjSquare_compEndFunctorIso K.toPseudofunctor J.ι K.ι i j)
      ((carries_iff_cellAtOver hJ.isEquivalence i).1 hi x)

/-- Composites carry central endomorphisms to one another when their factors do. -/
theorem Carries.comp (hj : Carries K z' z'' j) : Carries (FurtherNotions.compHomomorphism J K) z z''
    ((weakEndComp J K).app (z.app 0) ≪≫ (weakEndMap K).mapIso i ≪≫ j) :=
  (carries_comp_iff hJ hK hi).2 fun x =>
    (carries_iff_cellAtOver hK.isEquivalence j).1 hj (J.obj x)

/-- If `J` carries a central endomorphism to another one, `K` carries the latter to a third one when
the composite carries the first to the third one. -/
theorem Carries.of_comp (hs : Function.Surjective J.obj)
    (h : Carries (FurtherNotions.compHomomorphism J K) z z''
      ((weakEndComp J K).app (z.app 0) ≪≫ (weakEndMap K).mapIso i ≪≫ j)) : Carries K z' z'' j :=
  (carries_iff_cellAtOver hK.isEquivalence j).2 <|
    hs.forall.2 ((carries_comp_iff hJ hK hi).1 h)

end Carries

variable {A : Type*} [Category A] {P : A ⥤ C.EndUnit 0} {Q : A ⥤ D.EndUnit 0}

/-- A functor isomorphic to the image of `P` under `J` has the image under `K` that `P` has under
the composite. -/
def weakEndCompIso (α : P ⋙ weakEndMap J ≅ Q) :
    P ⋙ weakEndMap (FurtherNotions.compHomomorphism J K) ≅ Q ⋙ weakEndMap K :=
  Functor.isoWhiskerLeft P (weakEndComp J K) ≪≫
    (Functor.associator P (weakEndMap J) (weakEndMap K)).symm ≪≫
      Functor.isoWhiskerRight α (weakEndMap K)

instance [MonoidalCategory A] [P.Monoidal] [Q.Monoidal] (α : P ⋙ weakEndMap J ≅ Q)
    [NatTrans.IsMonoidal α.hom] : NatTrans.IsMonoidal (weakEndCompIso J K α).hom := by
  dsimp only [weakEndCompIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

variable {J K}

/-- The components of the comparison. -/
theorem weakEndCompIso_hom_app (α : P ⋙ weakEndMap J ≅ Q) (a : A) :
    (weakEndCompIso J K α).hom.app a =
      (weakEndComp J K).hom.app (P.obj a) ≫ (weakEndMap K).map (α.hom.app a) :=
  congrArg (_ ≫ ·) (Category.id_comp _)

/-- The comparison followed by another isomorphism. -/
theorem weakEndCompIso_trans_app (α : P ⋙ weakEndMap J ≅ Q) {R : A ⥤ E.EndUnit 0}
    (β : Q ⋙ weakEndMap K ≅ R) (a : A) : (weakEndCompIso J K α ≪≫ β).app a =
      (weakEndComp J K).app (P.obj a) ≪≫ (weakEndMap K).mapIso (α.app a) ≪≫ β.app a :=
  Iso.ext <| (congrArg (· ≫ _) (weakEndCompIso_hom_app α a)).trans (Category.assoc _ _ _)

/-- The squares of the comparison followed by another isomorphism are pasted. -/
theorem conjSquare_weakEndCompIso (α : P ⋙ weakEndMap J ≅ Q) {R : A ⥤ E.EndUnit 0}
    (β : Q ⋙ weakEndMap K ≅ R) (a : A) :
    (FurtherNotions.compHomomorphism J K).ι.conjSquare ((weakEndCompIso J K α ≪≫ β).app a) =
      pasteNat (K.ι.conjSquare (β.app a)) (K.mapSquare (J.ι.conjSquare (α.app a))) :=
  (congrArg _ (weakEndCompIso_trans_app α β a)).trans
    (J.conjSquare_compEndFunctorIso K.toPseudofunctor J.ι K.ι (α.app a) (β.app a))

/-- Commuting squares have commuting images. -/
theorem map_comp_weakEndCompIso {A' : Type*} [Category A'] {P' : A' ⥤ C.EndUnit 0}
    {Q' : A' ⥤ D.EndUnit 0} {α : P ⋙ weakEndMap J ≅ Q} {α' : P' ⋙ weakEndMap J ≅ Q'} {a : A}
    {a' : A'} {s : P.obj a ⟶ P'.obj a'} {t : Q.obj a ⟶ Q'.obj a'}
    (h : (weakEndMap J).map s ≫ α'.hom.app a' = α.hom.app a ≫ t) :
    (weakEndMap (FurtherNotions.compHomomorphism J K)).map s ≫ (weakEndCompIso J K α').hom.app a' =
      (weakEndCompIso J K α).hom.app a ≫ (weakEndMap K).map t := by
  rw [weakEndCompIso_hom_app, weakEndCompIso_hom_app, NatTrans.naturality_assoc, Category.assoc,
    ← Functor.map_comp, ← h, Functor.map_comp, Functor.comp_map]

end LinearGrayCat

namespace IdentifiedMultifusion

open LinearGrayCat

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  {W X Y : IdentifiedMultifusion.{w, u} (k := k) π}

namespace WeakHom

/-- The composite of two weak compatible monoidal equivalences. -/
def comp (G : WeakHom W X) (H : WeakHom X Y) : WeakHom W Y where
  hom := FurtherNotions.compHomomorphism G.hom H.hom
  isLinearBiequivalence :=
    FurtherTheory.isLinearBiequivalence_comp G.isLinearBiequivalence H.isLinearBiequivalence
  centralIso := weakEndCompIso G.hom H.hom G.centralIso ≪≫ H.centralIso
  centralIso_isMonoidal :=
    have := G.centralIso_isMonoidal
    have := H.centralIso_isMonoidal
    .comp (weakEndCompIso G.hom H.hom G.centralIso).hom H.centralIso.hom
  carries e := by
    rw [weakEndCompIso_trans_app]
    exact (G.carries e).comp G.isLinearBiequivalence H.isLinearBiequivalence (H.carries e)
  centreIso := weakEndCompIso G.hom H.hom G.centreIso ≪≫ H.centreIso
  centreIso_isMonoidal :=
    have := G.centreIso_isMonoidal
    have := H.centreIso_isMonoidal
    .comp (weakEndCompIso G.hom H.hom G.centreIso).hom H.centreIso.hom
  square e := by
    have h := map_comp_weakEndCompIso (K := H.hom) (s := W.identification.square.hom.app e)
      (α' := G.centreIso) (G.square e)
    rw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, Category.assoc]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (H.square e))

/-- The squares of a composite on central endomorphisms are pasted. -/
theorem centralSquare_comp (G : WeakHom W X) (H : WeakHom X Y) (e : E) :
    (G.comp H).centralSquare e =
      pasteNat (H.centralSquare e) (H.hom.mapSquare (G.centralSquare e)) :=
  conjSquare_weakEndCompIso G.centralIso H.centralIso e

/-- The squares of a composite on Müger centres are pasted. -/
theorem centreSquare_comp (G : WeakHom W X) (H : WeakHom X Y) (z : F) :
    (G.comp H).centreSquare z =
      pasteNat (H.centreSquare z) (H.hom.mapSquare (G.centreSquare z)) :=
  conjSquare_weakEndCompIso G.centreIso H.centreIso z

/-- A weak compatible monoidal equivalence factors through another one that is surjective on objects
when its monoidal 2-functor does. -/
theorem exists_comp_eq (G : WeakHom W X) (hG : Function.Surjective G.hom.obj) (L : WeakHom W Y)
    {K : MonoidalHomomorphism (X.toCentralCat.toGrayCat.monoidalBicategory 0)
      (Y.toCentralCat.toGrayCat.monoidalBicategory 0)}
    (hK : IsLinearBiequivalence k K.toPseudofunctor)
    (hL : L.hom = FurtherNotions.compHomomorphism G.hom K) :
    ∃ H : WeakHom X Y, H.hom = K ∧ G.comp H = L := by
  obtain ⟨_, hL', α, hα, hα', β, hβ, h⟩ := L
  subst hL
  have := G.centralIso_isMonoidal
  have := G.centreIso_isMonoidal
  obtain ⟨α, rfl⟩ : ∃ α', α = weakEndCompIso G.hom K G.centralIso ≪≫ α' :=
    ⟨_, (Iso.self_symm_id_assoc _ _).symm⟩
  obtain ⟨β, rfl⟩ : ∃ β', β = weakEndCompIso G.hom K G.centreIso ≪≫ β' :=
    ⟨_, (Iso.self_symm_id_assoc _ _).symm⟩
  refine ⟨⟨K, hK, α, ?_, fun e => ?_, β, ?_, fun e => ?_⟩, rfl, rfl⟩
  · have := NatTrans.IsMonoidal.comp (weakEndCompIso G.hom K G.centralIso).inv
      (weakEndCompIso G.hom K G.centralIso ≪≫ α).hom
    rwa [Iso.trans_hom, Iso.inv_hom_id_assoc] at this
  · have := hα' e
    rw [weakEndCompIso_trans_app] at this
    exact (G.carries e).of_comp G.isLinearBiequivalence hK hG this
  · have := NatTrans.IsMonoidal.comp (weakEndCompIso G.hom K G.centreIso).inv
      (weakEndCompIso G.hom K G.centreIso ≪≫ β).hom
    rwa [Iso.trans_hom, Iso.inv_hom_id_assoc] at this
  · have h₁ := map_comp_weakEndCompIso (K := K) (s := W.identification.square.hom.app e)
      (α' := G.centreIso) (G.square e)
    have h₂ := h e
    rw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, Category.assoc] at h₂
    refine (cancel_epi ((weakEndCompIso G.hom K G.centralIso).hom.app e)).1 (Eq.trans ?_ h₂)
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) h₁).symm.trans (Category.assoc _ _ _)

end WeakHom

end IdentifiedMultifusion

end HigherFusion
