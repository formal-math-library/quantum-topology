import Canon.Lemmas.ClassicalLanglands.Connection.TensorFamily
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.LinePullback

/-!
# The class of the line of a torsor of the multiplicative group

The line of a torsor is invertible, and the line of an inverse image is the inverse image of the
line; so taking the class of the line commutes with inverse images.

## Main results

* `AlgebraicGeometry.SchemeTorsor.nonempty_pullback_characterLine_iso`: lines commute with inverse
  images.
* `AlgebraicGeometry.SchemeTorsor.mk_characterLine_pullback`: the same on classes.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

variable {k : Type u} [Field k] {Y Y' : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor (multiplicativeGroup k) Y)

/-- **The line of an inverse image is the inverse image of the line.** -/
theorem nonempty_pullback_characterLine_iso (f : Y' ⟶ Y) :
    Nonempty ((Scheme.Modules.pullback f.left).obj P.characterLine ≅
      (P.pullback f).characterLine) := by
  let m := MapOver.ofPullback P f
  have := isIso_adjoint_of_isGenerator f.left
    (bundleComparison m (FDComod.character k (1 : ℤ))) P.isInvertible_characterLine fun z => by
      obtain ⟨U, e, hy, he, -⟩ := P.exists_isUnit_lineFun (f.left z)
      exact ⟨U, e, hy, he, isGenerator_of_isUnit_lineFun (isUnit_lineFun_bundleComparison m he)⟩
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- Classes of lines commute with inverse images. -/
theorem mk_characterLine_pullback (f : Y' ⟶ Y) :
    Scheme.LineClass.mk _ (P.pullback f).isInvertible_characterLine =
      Scheme.LineClass.pullback f.left (Scheme.LineClass.mk _ P.isInvertible_characterLine) := by
  rw [Scheme.LineClass.pullback_mk]
  exact Scheme.LineClass.mk_eq_mk_iff.2 ((P.nonempty_pullback_characterLine_iso f).map Iso.symm)

end AlgebraicGeometry.SchemeTorsor

end
