import Canon.Lemmas.ClassicalLanglands.WeilPairing.FibreValues
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.PushedPairs

/-!
# Values of sections over tensor products

A section of a line bundle `E` on `X_R` has a value at a point `x` of `X` over `A`.  It lies in the
line `x^*E` over `R ⊗ A`.

## Main definitions

* `LanglandsStatement.pairLines D`: the lines `x^*E`, for a diagram `D` of points of `X`.
* `LanglandsStatement.pairValue`: the values of sections.

## Main results

* `LanglandsStatement.pairLines_map_pairValue`: the values are natural.
* `LanglandsStatement.pairValue_smul`, `LanglandsStatement.surjective_pairValue`.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry ClassicalLanglands
open CartesianMonoidalCategory (fst snd)

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {J : Type (u + 1)}
  [Category.{u} J] (D : J ⥤ (schemePrestack X).obj) (c : (picardPrestack X).obj × J)

/-- The graph of a point over a tensor product. -/
def pairGraph : Spec (.of ((pairAlgebras D).obj c)) ⟶ totalOver X ((pairAlgebras D).obj c) :=
  (pairSections X).obj (op ((pushedPairs D).obj c))

/-- It is a section. -/
theorem pairGraph_snd : pairGraph D c ≫
    (snd X ((algSpec (CommRingCat.of k)).obj (op ((pairAlgebras D).obj c)))).left = 𝟙 _ :=
  (pairSections X).comp_snd _

/-- It is the graph of the inverse image of the point. -/
theorem pairGraph_fst : pairGraph D c ≫
    (fst X ((algSpec (CommRingCat.of k)).obj (op ((pairAlgebras D).obj c)))).left =
      CommaMorphism.left (((pushedPoints D).obj c).2 : _ ⟶ X) := by
  refine (Limits.pullback.lift_fst _ _ _).trans ?_
  have e : (eqToHom (StackLine.comp_spectra (ClassicalPrestack.fiberProductSnd
      (picardPrestack X).toFinal (schemePrestack X).toFinal)).symm).app
        (op ((pushedPairs D).obj c)) = 𝟙 _ := by
    rw [eqToHom_app]
    exact eqToHom_refl _ _
  exact congrArg CommaMorphism.left ((congrArg (· ≫ (schemePrestackPoint X).app
    (op ((pushedPoints D).obj c))) e).trans (Category.id_comp _))

/-- **The lines** `x^*E` over `R ⊗ A`. -/
abbrev pairLines : (picardPrestack X).obj × J ⥤ LinePoint k :=
  pushedPairs D ⋙ (pairLine X).toLines.toFunctor

variable {D c} {c' : (picardPrestack X).obj × J} {U : (totalOver X c.1.base).Opens}
  {V : (totalOver X ((pairAlgebras D).obj c)).Opens} {U' : (totalOver X c'.1.base).Opens}
  {V' : (totalOver X ((pairAlgebras D).obj c')).Opens}
  (h : V ≤ totalBase X ((toPushedBundles D).app c).base ⁻¹ᵁ U) (h₁ : ⊤ ≤ pairGraph D c ⁻¹ᵁ V)
  (h' : V' ≤ totalBase X ((toPushedBundles D).app c').base ⁻¹ᵁ U')
  (h₁' : ⊤ ≤ pairGraph D c' ⁻¹ᵁ V')

/-- **The value of a section** over an open set that contains the point. -/
def pairValue : Γ(bundleAt c.1, U) →+ (pairLine X).module ((pushedPairs D).obj c) :=
  fibreValue (E := c.1) (d := (pushedPairs D).obj c) ((toPushedBundles D).app c) h h₁

theorem pairValue_apply (t : Γ(bundleAt c.1, U)) : pairValue h h₁ t =
    fibreValue (E := c.1) (d := (pushedPairs D).obj c) ((toPushedBundles D).app c) h h₁ t :=
  rfl

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The values of sections are semilinear. -/
theorem pairValue_smul {r : Γ(totalOver X c.1.base, U)} {z : (pairAlgebras D).obj c}
    (hr : (pairGraph D c).appLE V ⊤ h₁
      ((totalBase X ((toPushedBundles D).app c).base).appLE U V h r) =
        (Scheme.ΓSpecIso (.of ((pairAlgebras D).obj c))).inv z) (t : Γ(bundleAt c.1, U)) :
    pairValue h h₁ (r • t) = (show ((pairLines D).obj c).base from z) • pairValue h h₁ t :=
  fibreValue_smul (E := c.1) (d := (pushedPairs D).obj c) ((toPushedBundles D).app c) h h₁ hr t

/-- All elements are values of sections over an affine open set that has enough functions. -/
theorem surjective_pairValue (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hr : ∀ z : (pairAlgebras D).obj c, ∃ r, (pairGraph D c).appLE V ⊤ h₁
      ((totalBase X ((toPushedBundles D).app c).base).appLE U V h r) =
        (Scheme.ΓSpecIso (.of ((pairAlgebras D).obj c))).inv z) :
    Function.Surjective (pairValue h h₁) :=
  surjective_fibreValue (E := c.1) (d := (pushedPairs D).obj c) ((toPushedBundles D).app c) h h₁
    hU hV hr

/-- **The values of sections are natural.** -/
theorem pairLines_map_pairValue (f : c ⟶ c') (hU : U' ≤ totalBase X f.1.base ⁻¹ᵁ U)
    (hV : V' ≤ totalBase X ((pushedBundles D).map f).base ⁻¹ᵁ V) (t : Γ(bundleAt c.1, U)) :
    ((pairLines D).map f).map (pairValue h h₁ t) =
      pairValue h' h₁' (bundleSectionMap f.1 hU t) := by
  have e : bundleSectionMap ((pushedPairs D).map f).fst hV (bundleSectionMap
      (E' := ((pushedPairs D).obj c).fst) ((toPushedBundles D).app c) h t) =
        bundleSectionMap (E' := ((pushedPairs D).obj c').fst) ((toPushedBundles D).app c') h'
          (bundleSectionMap f.1 hU t) :=
    bundleSectionMap_naturality (toPushedBundles D) f h hV hU h' t
  rw [pairValue_apply, pairValue_apply]
  exact pairLine_map_fibreValue (E := c.1) (E' := c'.1) (d := (pushedPairs D).obj c)
    (d' := (pushedPairs D).obj c') ((toPushedBundles D).app c) ((toPushedBundles D).app c')
      ((pushedPairs D).map f) h h₁ h' h₁' hV e

end LanglandsStatement

end
