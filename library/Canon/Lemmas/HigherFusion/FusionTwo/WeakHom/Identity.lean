import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.IdentityCells
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.IdentityEnd

/-!
# The identity weak compatible monoidal equivalence

* `HigherFusion.IdentifiedMultifusion.WeakHom.id`: the identity.
* `HigherFusion.IdentifiedMultifusion.WeakHom.id_comp` and `comp_id`: it is a unit for composition,
  up to equivalence.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory FurtherProofs.EmergentFermions

noncomputable section

namespace HigherFusion

open LinearGrayCat

variable {k : Type w} [Field k]

/-- The squares of the isomorphism of the identity with itself are identities. -/
theorem LinearGrayCat.conjSquare_weakEndId (C : LinearGrayCat.{w, u} k (Fin 1)) {A : Type*}
    [Category A] (P : A ⥤ C.EndUnit 0) (a : A) : (idHom C).ι.conjSquare
      ((Functor.isoWhiskerLeft P (weakEndId C) ≪≫ Functor.rightUnitor P).app a) =
        idNat (P.obj a) :=
  (congrArg _ (Iso.ext (Category.comp_id _))).trans (Pseudofunctor.conjSquare_idEndIso _ _)

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]

namespace IdentifiedMultifusion

variable {W X Y Z : IdentifiedMultifusion.{w, u} (k := k) π}

namespace WeakHom

variable (X) in
/-- The identity. -/
protected def id : WeakHom X X where
  hom := idHom _
  isLinearBiequivalence := isLinearBiequivalence_refl k
  centralIso := Functor.isoWhiskerLeft _ (weakEndId _) ≪≫ Functor.rightUnitor _
  centralIso_isMonoidal := by
    dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  carries e := (carries_iff_cellAtOver (isLinearBiequivalence_refl k).isEquivalence _).2 fun _ => by
    refine Eq.mpr (congrArg (fun s => CellAtOver _ _ s _ _ _) ?_) (Supplements.cellAtOver_id _)
    exact conjSquare_weakEndId _ _ _
  centreIso := Functor.isoWhiskerLeft _ (weakEndId _) ≪≫ Functor.rightUnitor _
  centreIso_isMonoidal := by
    dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  square e := by
    simp

variable (X) in
/-- The squares of the identity on central endomorphisms are identities. -/
theorem centralSquare_id (e : E) : (WeakHom.id X).centralSquare e = idNat _ :=
  conjSquare_weakEndId _ _ _

variable (X) in
/-- The squares of the identity on Müger centres are identities. -/
theorem centreSquare_id (z : F) : (WeakHom.id X).centreSquare z = idNat _ :=
  conjSquare_weakEndId _ _ _

/-- The identity is a left unit. -/
theorem id_comp (H : WeakHom X Y) : (WeakHom.id X).comp H ≈ H := by
  refine ⟨Equivalence.ofSquares (Supplements.idCompTransformation H.hom) (fun _ => .id _)
    (fun e => ?_) fun z => ?_⟩
  · rw [centralSquare_comp, centralSquare_id]
    exact H.hom.toMonoidalHomomorphismData.unitsAlong_leftUnit _
  · rw [centreSquare_comp, centreSquare_id]
    exact H.hom.toMonoidalHomomorphismData.unitsAlong_leftUnit _

/-- The identity is a right unit. -/
theorem comp_id (H : WeakHom X Y) : H.comp (WeakHom.id Y) ≈ H := by
  refine ⟨Equivalence.ofSquares (Supplements.compIdTransformation H.hom) (fun _ => .id _)
    (fun e => ?_) fun z => ?_⟩
  · rw [centralSquare_comp, centralSquare_id]
    exact H.hom.toMonoidalHomomorphismData.unitsAlong_rightUnit _
  · rw [centreSquare_comp, centreSquare_id]
    exact H.hom.toMonoidalHomomorphismData.unitsAlong_rightUnit _

end WeakHom

end IdentifiedMultifusion

end HigherFusion
