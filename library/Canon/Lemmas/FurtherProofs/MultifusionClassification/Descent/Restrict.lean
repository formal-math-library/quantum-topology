import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Cone
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Orbits

/-!
# Families over the orbits of the parity

An equivariant family of linear Gray monoids over `sVect`, indexed by a model of the spectrum of
`E`, is a family of linear Gray monoids over `E` on which the parity acts trivially.

## Main definitions

* `FurtherProofs.MultifusionClassification.orbitFamily P D`: the family over the orbits of the
  parity.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E]

/-- The actions of the parity on a super fibre functor and on a central functor cancel. -/
theorem restrictOver_twist_comp (t : SuperFiberFunctor k E)
    (X : CentralCat.{u, u} k (Fin 1) (SuperVec k).1) :
    (restrictOver t.functor).map ((CentralCat.twist (parity k)).app X) ≫
      (restrictAlong.map (SuperFiberFunctor.parityAction.app t)).app X =
        𝟙 (restricted t.functor X) :=
  CentralCat.Hom.ext' (Category.comp_id (𝟙 X.toGrayCat)) fun i e => heq_of_eq (by
    refine (CentralCat.comp_app _ _ i e).trans ((Category.id_comp _).trans ?_)
    refine (congrArg₂ (· ≫ ·) ((restrictIso_app t.functor _ i e).trans
      (CentralCat.Hom.twist_app _ X i _)) (changeIso_app _ X i e)).trans ?_
    refine ((X.central.fn i).map_comp _ _).symm.trans ?_
    refine (congrArg (X.central.fn i).map ?_).trans ((X.central.fn i).map_id _)
    refine (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
    exact (parity k).toIdInvolution.square (t.functor.obj e))

/-- The parity acts trivially on the restrictions of an equivariant family. -/
theorem restrictFamily_map_parity (P : FreeModel k E) (D : P.Obj ⥤ SuperMultifusion k) (p : P.Obj)
    (hD : D.map (P.parity.app p) = SuperMultifusion.parityAction.app (D.obj p)) :
    (restrictFamily P D).map (P.parity.app p) = 𝟙 _ := by
  have h := restrictOver_twist_comp (P.fiber.obj p) (D.obj p).toCentralCat
  rw [← P.fiber_parity] at h
  exact (congrArg (fun Φ : D.obj p ⟶ D.obj p => (restrictOver (P.fiber.obj p).functor).map Φ.1 ≫ _)
    hD).trans h

/-- The restrictions of an equivariant family, over the orbits of the parity. -/
def orbitFamily (P : FreeModel k E) (D : P.Obj ⥤ SuperMultifusion k)
    (hD : ∀ p, D.map (P.parity.app p) = SuperMultifusion.parityAction.app (D.obj p)) :
    Orbits P.parity ⥤ CentralCat.{u, u} k (Fin 1) E :=
  Orbits.lift (restrictFamily P D) fun p => restrictFamily_map_parity P D p (hD p)

end FurtherProofs.MultifusionClassification
