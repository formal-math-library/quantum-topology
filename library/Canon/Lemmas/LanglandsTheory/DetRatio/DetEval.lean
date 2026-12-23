import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.TwoCover
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.SquareMap
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Along
import Canon.LanglandsStatement.DetRatio

/-!
# Values of a line on the stack of bundles at resolutions on two charts

For two affine opens of the curve a line on the stack of bundles may have values in the
determinant lines of the two-chart complexes of the adjoint bundles, semilinearly, spanning and
compatibly with morphisms of points, as the determinant line has.

## Main definitions

* `LanglandsTheory.DetEval L U₀ U₁`: such values of the line `L`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}

/-- The adjoint bundle at a point. -/
abbrev pointBundle (a : BunPoint X (hopfGroup k H)) :
    (Total X.hom (testScheme a.algebra)).Modules :=
  a.torsor.associatedBundle (adjointComodule k H)

/-- The functions on the spectrum restricted to an open. -/
@[reducible] def openParam (R : CommAlgCat.{u} k) (W : (testScheme R).left.affineOpens) :
    R →+* Γ((testScheme R).left, W.1) :=
  (((testScheme R).left.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op).hom).comp
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

/-- The map of sections on a box along a morphism of points. -/
abbrev pointBoxHom {a b : BunPoint X (hopfGroup k H)} (φ : a ⟶ b)
    {W : (testScheme a.algebra).left.affineOpens} {W' : (testScheme b.algebra).left.affineOpens}
    (h : W'.1 ≤ (testHom φ.map).left ⁻¹ᵁ W.1) (U : X.left.Opens) :
    Γ(pointBundle a, box X.hom (testScheme a.algebra) U W.1) →+
      Γ(pointBundle b, box X.hom (testScheme b.algebra) U W'.1) :=
  comparisonHom φ.torsor (adjointComodule k H) (box_le_preimage_whisker (testHom φ.map) U h)

/-- The determinant line of the two-chart complex of the adjoint bundle at a point. -/
abbrev PointDetLine (U₀ U₁ : X.left.affineOpens) (a : BunPoint X (hopfGroup k H))
    (W : (testScheme a.algebra).left.affineOpens) :=
  _root_.DetCohomology.detLine (pairDiff (pointBundle a) W.1 U₀.1 U₁.1)

/-- Values at resolutions go to those at the images of the resolutions along a morphism. -/
def IsEvalNatural (L : StackLine (bunStack X (hopfGroup k H))) (U₀ U₁ : X.left.affineOpens)
    (eval : ∀ (a : BunPoint X (hopfGroup k H)) (W : (testScheme a.algebra).left.affineOpens),
      L.module a →+ PointDetLine U₀ U₁ a W)
    {a b : BunPoint X (hopfGroup k H)} (φ : a ⟶ b)
    (W : (testScheme a.algebra).left.affineOpens) (W' : (testScheme b.algebra).left.affineOpens)
    (h : W'.1 ≤ (testHom φ.map).left ⁻¹ᵁ W.1) : Prop :=
  ∀ (h₀ : ((testHom φ.map).left.appLE W.1 W'.1 h).hom.IsBaseChangeMap
      ((pointBoxHom φ h U₀.1).prodMap (pointBoxHom φ h U₁.1)))
    (h₁ : ((testHom φ.map).left.appLE W.1 W'.1 h).hom.IsBaseChangeMap
      (pointBoxHom φ h (U₀.1 ⊓ U₁.1)))
    (hd : ∀ m, pairDiff (pointBundle b) W'.1 U₀.1 U₁.1
      ((pointBoxHom φ h U₀.1).prodMap (pointBoxHom φ h U₁.1) m) =
        pointBoxHom φ h (U₀.1 ⊓ U₁.1) (pairDiff (pointBundle a) W.1 U₀.1 U₁.1 m))
    [Module.Projective Γ((testScheme a.algebra).left, W.1)
      Γ(pointBundle a, box X.hom (testScheme a.algebra) (U₀.1 ⊓ U₁.1) W.1)]
    (r : _root_.DetCohomology.Res (pairDiff (pointBundle a) W.1 U₀.1 U₁.1)) (x : L.module a),
    (eval b W' (L.map φ x)).1 ⟨_, _root_.DetCohomology.Approx.isQuis_mapAlong h₀ h₁ hd r.2⟩ =
      (testHom φ.map).left.appLE W.1 W'.1 h ((eval a W x).1 r)

/-- The values of a line on the stack of bundles at the resolutions on two charts of the adjoint
bundles: semilinear, spanning and compatible with morphisms of points. -/
structure DetEval (L : StackLine (bunStack X (hopfGroup k H))) (U₀ U₁ : X.left.affineOpens) where
  /-- The values. -/
  eval (a : BunPoint X (hopfGroup k H)) (W : (testScheme a.algebra).left.affineOpens) :
    L.module a →+ PointDetLine U₀ U₁ a W
  eval_smul (a : BunPoint X (hopfGroup k H)) (W : (testScheme a.algebra).left.affineOpens)
    (r : a.algebra) (x : L.module a) :
    eval a W (r • x) = openParam a.algebra W r • eval a W x
  span_range_eval (a : BunPoint X (hopfGroup k H)) (W : (testScheme a.algebra).left.affineOpens) :
    Submodule.span Γ((testScheme a.algebra).left, W.1) (Set.range (eval a W)) = ⊤
  eval_map {a b : BunPoint X (hopfGroup k H)} (φ : a ⟶ b)
    (W : (testScheme a.algebra).left.affineOpens) (W' : (testScheme b.algebra).left.affineOpens)
    (h : W'.1 ≤ (testHom φ.map).left ⁻¹ᵁ W.1) : IsEvalNatural L U₀ U₁ eval φ W W' h

end LanglandsTheory

end
