import Canon.Lemmas.TensorCat.TCSep.CenterLift
import Canon.Published2.DeligneCentre

/-!
# The centre of a factor in the centre of a Deligne product

The proofs embed the Drinfeld centre of a finite tensor category `C` in that of a Deligne product
`C ⊠ D` by `TensorCat.FinTensorCat.Product.centerLift`. This is the official embedding, with the
same half-braidings on the objects `X ⊠ 𝟙`.

## Main statements

* `Published2.Links.DeligneCentre.centerLiftBraiding_eq`
* `Published2.Links.DeligneCentre.centerLift_eq`
-/

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

namespace Published2.Links.DeligneCentre

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k}
  (T : FinTensorCat.Product C D E)

/-- **The half-braidings of `X ⊠ 𝟙`** agree. -/
theorem centerLiftBraiding_eq (X : DrinfeldCenter C.carrier) :
    T.centerLiftBraiding X = Published2.DeligneCentre.halfBraiding T X := by
  refine Published2.DeligneCentre.halfBraiding_ext T fun p => ?_
  rw [T.centerLiftBraiding_β_hom X p.1 p.2, Published2.DeligneCentre.halfBraiding]
  generalize_proofs h
  exact (h.choose_spec p.1 p.2).symm

/-- **The embeddings of the Drinfeld centre** of `C` in that of `C ⊠ D` agree. -/
theorem centerLift_eq : T.centerLift = (Published2.DeligneCentre.embedding T).toFunctor := by
  have h : T.centerLiftBraiding = Published2.DeligneCentre.halfBraiding T :=
    funext (centerLiftBraiding_eq T)
  have key {Z Z' : E.carrier} {b b' : HalfBraiding Z} {c c' : HalfBraiding Z'} (hb : b = b')
      (hc : c = c') (g : Z ⟶ Z') (hg hg') :
      HEq (DrinfeldCenter.homMk (X := .mk Z b) (Y := .mk Z' c) g hg)
        (DrinfeldCenter.homMk (X := .mk Z b') (Y := .mk Z' c') g hg') := by
    subst hb hc
    rfl
  exact CategoryTheory.Functor.hext (fun X => congrArg (DrinfeldCenter.mk _) (congrFun h X))
    fun X Y f => key (congrFun h X) (congrFun h Y) _ _ _

end Published2.Links.DeligneCentre
