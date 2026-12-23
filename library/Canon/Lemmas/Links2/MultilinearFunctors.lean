/-
The category of functors of several variables that are cocontinuous and linear in each variable.
-/
import Canon.PrTensor.KellyDeligne
import Canon.PrTensor.Multilinear

/-!
# The category of cocontinuous multilinear functors

The functors of several variables between linear categories that are cocontinuous and linear in each
variable, with all natural transformations, and composition with such a functor.
-/

namespace Published2.DeligneKelly

open CategoryTheory CategoryTheory.Limits

universe u

variable (k : Type u) [CommRing k] {I : Type} [DecidableEq I] {C : I → Type (u + 1)}
  [∀ i, Category.{u} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]

variable (C) in
/-- The functors of the variables `x i` in `C i`, with values in `L`, that are cocontinuous and
linear in each variable. -/
def multilinearFunctors : ObjectProperty ((∀ i, C i) ⥤ L) :=
  fun F => PrTensor.IsCocontinuousMultilinear k F

/-- Composition with the functor `T` of several variables, from the cocontinuous linear functors
`P ⥤ L` to the functors of several variables that are cocontinuous and linear in each variable. -/
def composition (T : (∀ i, C i) ⥤ P) (hT : PrTensor.IsCocontinuousMultilinear k T) :
    (PrTensor.cocontFunctors k P L).FullSubcategory ⥤
      (multilinearFunctors k C L).FullSubcategory :=
  (multilinearFunctors k C L).lift
    ((PrTensor.cocontFunctors k P L).ι ⋙ (Functor.whiskeringLeft _ P L).obj T)
    fun G i x => PrTensor.cocontFunctors_comp k L (F := PrTensor.single x i ⋙ T) (hT i x) G.property

end Published2.DeligneKelly
