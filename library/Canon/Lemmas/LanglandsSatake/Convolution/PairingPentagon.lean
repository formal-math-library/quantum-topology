import Canon.Lemmas.LanglandsSatake.Convolution.CarriedSections
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothSpaces
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Components of associators of products

The projections of an iterated product of schemes over a field through the associator, and the
smoothness of products of smooth schemes.

## Main results

* `LanglandsSatake.associator_fst`, `LanglandsSatake.associator_snd_fst`,
  `LanglandsSatake.associator_snd_snd`, `LanglandsSatake.smooth_hom_prod`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace LanglandsSatake

section Associator

variable {k : Type u} [Field k] {P Q R : Over (Spec (CommRingCat.of k))}

/-- The first component of an associator. -/
theorem associator_fst {f : (P ⨯ Q) ⨯ R ⟶ P ⨯ (Q ⨯ R)} (hf : f = (prod.associator P Q R).hom) :
    (prod.fst : (P ⨯ Q) ⨯ R ⟶ _) ≫ prod.fst = f ≫ prod.fst := by
  subst hf
  exact (prod.lift_fst _ _).symm

/-- The middle component of an associator. -/
theorem associator_snd_fst {f : (P ⨯ Q) ⨯ R ⟶ P ⨯ (Q ⨯ R)}
    (hf : f = (prod.associator P Q R).hom) :
    (prod.fst : (P ⨯ Q) ⨯ R ⟶ _) ≫ prod.snd = f ≫ prod.snd ≫ prod.fst := by
  subst hf
  exact ((prod.lift_snd_assoc _ _ _).trans (prod.lift_fst _ _)).symm

/-- The last component of an associator. -/
theorem associator_snd_snd {f : (P ⨯ Q) ⨯ R ⟶ P ⨯ (Q ⨯ R)}
    (hf : f = (prod.associator P Q R).hom) :
    (prod.snd : (P ⨯ Q) ⨯ R ⟶ _) = f ≫ prod.snd ≫ prod.snd := by
  subst hf
  exact ((prod.lift_snd_assoc _ _ _).trans (prod.lift_snd _ _)).symm

end Associator

/-- Products of schemes smooth over a field are smooth, for use as a local instance. -/
theorem smooth_hom_prod {k : Type u} [Field k] (X Y : Over (Spec (CommRingCat.of k)))
    [hX : Smooth X.hom] [hY : Smooth Y.hom] : Smooth (X ⨯ Y).hom :=
  (SmoothSpace.prod ⟨X, hX⟩ ⟨Y, hY⟩).smooth

end LanglandsSatake

end
