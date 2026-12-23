/-
The pull back of the cohomology of the tautological line over any map of the bases.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoOpenClass
import Canon.Lemmas.GromovWitten.PointSurface.LinePullback

/-!
# The pull back of classes of the tautological line over a change of the base

Let `C` and `C'` be schemes over `Spec A` and `Spec A'`, with maps `φ` and `φ'` to the projective
line, and let `g` be a morphism from `C'` to `C` over a map `A ⟶ A'` and over the line.  It pulls
classes from `H¹(C, φ^* O(-1))` back to `H¹(C', φ'^* O(-1))`, as it does with sections.  An example
is the inclusion of a fibre of a family of curves.

## Main definition

* `GromovWitten.lineCohomologyPullback`: the pull back of the classes.

## Main results

* `GromovWitten.lineCohomologyPullback_twoOpenClass`: the pull back of the class of a section.
* `GromovWitten.lineCohomologyPullback_id`: over one base it is `lineCohomologyMap`.
-/

open CategoryTheory AlgebraicGeometry StableMappingClass.Moduli StatementNotions
open AlgebraicGeometry.Scheme.Modules (cohomologyFunctor cohomologyModule cohomologyPullback
  twoOpenClass)

noncomputable section

namespace GromovWitten

variable {k : Type} [Field k]

section

variable {A A' : CommRingCat.{0}} {σ : A ⟶ A'} {C C' : Scheme.{0}} (f : C ⟶ Spec A)
  (f' : C' ⟶ Spec A') (g : C' ⟶ C) (hg : g ≫ f = f' ≫ Spec.map σ) {φ : C ⟶ (projectiveLine k).left}
  {φ' : C' ⟶ (projectiveLine k).left} (h : g ≫ φ = φ') [HasDerivedCategory.{1} C.Modules]
  [HasDerivedCategory.{1} C'.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} A)]
  [HasDerivedCategory.{1} (ModuleCat.{0} A')]

/-- The pull back of the first cohomology of the tautological line along a morphism over the
projective line and over any map of the bases. -/
def lineCohomologyPullback :
    cohomologyModule f (pullbackTautologicalLine φ) 1 →ₛₗ[σ.hom]
      cohomologyModule f' (pullbackTautologicalLine φ') 1 :=
  let P := cohomologyPullback f f' g hg (pullbackTautologicalLine φ) 1
  let u := (cohomologyFunctor f' 1).map (tautologicalPullback h)
  { toFun := fun a => u (P a)
    map_add' := fun a b => (congrArg u (map_add P.hom a b)).trans (map_add u.hom _ _)
    map_smul' := fun r a => (congrArg u (map_smul P.hom r a)).trans (map_smul u.hom (σ.hom r) _) }

/-- **The pull back of the class of a section** is the class of its pull back. -/
theorem lineCohomologyPullback_twoOpenClass {U V : C.Opens} (hUV : U ⊔ V = ⊤)
    (hUV' : g ⁻¹ᵁ U ⊔ g ⁻¹ᵁ V = ⊤) (s : Γ(pullbackTautologicalLine φ, U ⊓ V)) :
    lineCohomologyPullback f f' g hg h (twoOpenClass f (pullbackTautologicalLine φ) hUV s) =
      twoOpenClass f' (pullbackTautologicalLine φ') hUV'
        ((tautologicalPullbackHom h).app (U ⊓ V) s) := by
  refine (congrArg ((cohomologyFunctor f' 1).map (tautologicalPullback h))
    (Scheme.Modules.cohomologyPullback_twoOpenClass f f' g hg hUV hUV' s)).trans ?_
  refine (Scheme.Modules.cohomologyFunctor_map_twoOpenClass f' (tautologicalPullback h) hUV' hUV'
    le_rfl le_rfl _).trans (congrArg (twoOpenClass f' (pullbackTautologicalLine φ') hUV') ?_)
  refine (congrArg ((tautologicalPullback h).app (g ⁻¹ᵁ (U ⊓ V)))
    ((Scheme.Modules.res_self _).trans (Scheme.Modules.res_self _))).trans ?_
  exact Scheme.Modules.homEquiv_symm_app_pullbackSec g _ _ s

end

/-- Over one field it is the pull back of classes along morphisms of curves. -/
theorem lineCohomologyPullback_id {X X' : Over (Spec (CommRingCat.of k))} {φ : X ⟶ projectiveLine k}
    {φ' : X' ⟶ projectiveLine k} (g : X' ⟶ X) (h : g ≫ φ = φ')
    [HasDerivedCategory.{1} X.left.Modules] [HasDerivedCategory.{1} X'.left.Modules]
    [HasDerivedCategory.{1} (ModuleCat.{0} k)]
    (a : cohomologyModule X.hom (pullbackTautologicalLine φ.left) 1) :
    lineCohomologyPullback (σ := 𝟙 _) X.hom X'.hom g.left
        ((Over.w g).trans (by rw [Spec.map_id, Category.comp_id]))
          (congrArg CommaMorphism.left h) a = lineCohomologyMap g h a :=
  rfl

end GromovWitten
