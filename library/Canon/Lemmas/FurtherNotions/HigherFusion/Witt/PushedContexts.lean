import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.IdentifiedContexts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Lift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.WeakEquivalence

/-!
# The identification that a weak equivalence gives

A weak equivalence from a string of Witt equivalences over `E` to a linear Gray category identifies
`E` with the centre of its target.

## Main definitions

* `FurtherNotions.MugerFibre.pushedIdentification`: the identification.
* `FurtherNotions.MugerFibre.toIdentified`: the weak equivalence as a morphism to the string that this
  identification gives.
-/

universe w u

open CategoryTheory Opposite HigherFusion TensorCat
open FurtherProofs FurtherProofs.MultifusionClassification
open FurtherProofs.Cells (mapFun)

namespace FurtherNotions.MugerFibre

/-- Weak equivalences are additively dense. -/
theorem isAdditivelyDense {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι}
    {Φ : D ⟶ D'} (h : LinearGrayCat.Functor.IsWeakEquivalence Φ) : IsAdditivelyDense Φ where
  exists_sum {i j x y} g := by
    have := h.isEquivalence i j x y
    let e := ((Φ.fn i j).map x y).objObjPreimageIso g
    exact ⟨1, fun _ => _, fun _ => e.inv, fun _ => e.hom, (Fin.sum_univ_one _).trans e.inv_hom_id⟩
  generates := h.generates

variable {k : Type 1} [Field k] {n : ℕ} {A : SymmetricMultifusion k}
  (X : ContextOver.{1, 1, 1, 1} k A.carrier n) {Y : Grothendieck (contexts k n)}
  {f : Y.fiber.1.toGrayCat ⟶ X.1.toGrayCat} (hf : LinearGrayCat.Functor.IsWeakEquivalence f)

/-- The image of the central functor along a weak equivalence. -/
noncomputable abbrev pushedFunctor : X.1.toGrayCat.CentralFunctor Y.base.unop.carrier :=
  extendedCentral Y.fiber.1.central (isAdditivelyDense hf)

/-- The identification that a weak equivalence gives. -/
noncomputable def pushedIdentification : Identified (centre X) where
  source := Y.base.unop
  map :=
    { functor := (pushedFunctor X hf).lift
      braided := (inferInstance : (pushedFunctor X hf).lift.Braided)
      additive := inferInstanceAs (pushedFunctor X hf).lift.Additive
      linear := inferInstanceAs ((pushedFunctor X hf).lift.Linear k)
      isEquivalence := isEquivalence_lift_of_isWeakEquivalence
        (toPushed Y.fiber.1 (isAdditivelyDense hf)) hf (isEquivalence_lift Y.fiber) }

/-- The central functor of the identification is the image of the given one. -/
theorem mk_pushedFunctor_eq : CentralCat.mk X.1.toGrayCat (pushedFunctor X hf) =
    (identified X (pushedIdentification X hf)).fiber.1 :=
  congrArg (CentralCat.mk X.1.toGrayCat) (CentralEnd.ext_centralFunctor rfl (heq_of_eq (funext
    fun _ => Functor.Braided.toMonoidal_injective _ (Functor.Monoidal.toLaxMonoidal_injective _
      (Functor.LaxMonoidal.ext
        (Eq.trans (congrArg (· ≫ _) (Category.id_comp _)) (Category.id_comp _)).symm
        (funext₂ fun _ _ =>
          (Eq.trans (congrArg (· ≫ _) (Category.id_comp _)) (Category.id_comp _)).symm))))) HEq.rfl)

/-- The context on the target of a weak equivalence. -/
noncomputable def pushedContext : ContextOver.{1, 1, 1, 1} k Y.base.unop.carrier n :=
  ⟨CentralCat.mk X.1.toGrayCat (pushedFunctor X hf),
    mk_pushedFunctor_eq X hf ▸ (identified X (pushedIdentification X hf)).fiber.2⟩

/-- It is the context of the identification. -/
theorem pushedContext_eq :
    pushedContext X hf = (identified X (pushedIdentification X hf)).fiber :=
  Subtype.ext (mk_pushedFunctor_eq X hf)

/-- A weak equivalence as a morphism of contexts. -/
noncomputable def toPushedContext : Y.fiber ⟶ pushedContext X hf :=
  ⟨toPushed Y.fiber.1 (isAdditivelyDense hf), isEquivalence_endMap hf⟩

/-- A weak equivalence as a morphism of identified contexts. -/
noncomputable def toIdentified : Y ⟶ identified X (pushedIdentification X hf) where
  base := 𝟙 Y.base
  fiber := eqToHom (Functor.congr_obj
    (congrArg Cat.Hom.toFunctor ((contexts k n).map_id Y.base)) Y.fiber) ≫
      toPushedContext X hf ≫ eqToHom (pushedContext_eq X hf)

/-- Its functor is the weak equivalence. -/
theorem functorOf_toIdentified : functorOf (toIdentified X hf) = f :=
  eq_of_heq ((functor_eqToHom_comp _ _).trans (functor_comp_eqToHom _ _))

/-- Its cells are trivial. -/
theorem contextCell_toPushedContext (i : Fin (n + 1)) (e : Y.base.unop.carrier) :
    contextCell (toPushedContext X hf) i e = 1 := Cells.cell_id _

/-- Its cells are trivial. -/
theorem cellOf_toIdentified (i : Fin (n + 1)) (e : Y.base.unop.carrier) :
    cellOf (toIdentified X hf) i e = 1 := by
  have h₁ := contextCell_eqToHom_comp (Functor.congr_obj
    (congrArg Cat.Hom.toFunctor ((contexts k n).map_id Y.base)) Y.fiber)
      (toPushedContext X hf ≫ eqToHom (pushedContext_eq X hf)) i e
  have h₂ := contextCell_comp_eqToHom (toPushedContext X hf) (pushedContext_eq X hf) i e
  rw [contextCell_toPushedContext] at h₂
  exact h₁.trans (eq_of_heq h₂)

end FurtherNotions.MugerFibre
