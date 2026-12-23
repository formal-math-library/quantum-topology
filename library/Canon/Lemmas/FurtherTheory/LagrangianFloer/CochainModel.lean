/-
Vanishing cycles made of singular cochains.
-/
import Canon.TopologicalTheories.SkeinFloer.VanishingCycles
import Canon.Manifold.SpinCovering

/-!
# Vanishing cycles made of singular cochains

For a map `q : Q → U`, the sheaf of complexes associated with `V ↦ C^•(q⁻¹V; k)` is `Rq_* k`, and
the cochains on a double cover which change their sign under the exchange of the sheets are the
cochains with values in its local system.  The vanishing cycles of the local system are the cone of
the pull back of such cochains to the cover by logarithms.

## Main definitions

* `FurtherTheory.LagrangianFloer.oddVanishingCycles k f i q τ`: the cone.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology.SkeinFloer (cochainSheaf restrictedCochains cochainSheafPullback
  restrictedCochainsPullback cochainPresheaf sheafify sheafifyAdjunction cochainFunctor
  pushforwardSheafifyCounit oddPart oddPartMap oddPartBaseChange oddPartBaseChange_naturality)

variable (k : Type) [Field k] {U P : TopCat.{0}}

/-- The pull back `Q̃ → Q` of the universal cover `exp : ℂ → ℂ ∖ {0}` along a function `f` on the
base of a space `Q`, as a functor of spaces over `U`. -/
def logCover (f : U → ℂ) : Over U ⥤ Over U where
  obj q := Over.mk (Y := TopCat.of {p : ↑q.left × ℂ // Complex.exp p.2 = f (q.hom p.1)})
    (TopCat.ofHom ⟨fun p => q.hom p.1.1, by fun_prop⟩)
  map {q r} g := Over.homMk (TopCat.ofHom ⟨fun p => ⟨(g.left p.1.1, p.1.2), by
    rw [p.2]; exact congrArg f (ConcreteCategory.congr_hom (Over.w g) p.1.1).symm⟩, by fun_prop⟩)
    (by ext p; exact ConcreteCategory.congr_hom (Over.w g) p.1.1)

/-- The projection of the cover. -/
def logProjection (f : U → ℂ) : logCover f ⟶ 𝟭 (Over U) where
  app q := Over.homMk (TopCat.ofHom ⟨fun p => p.1.1, by fun_prop⟩)

/-- The pull back of odd cochains from a double cover `q` of `U`, with exchange of sheets `τ`, to
its pull back to the cover by logarithms. -/
def nearbyComparison (f : U → ℂ) (i : P ⟶ U) (q : Over U) (τ : q ⟶ q) :
    oddPart (restrictedCochains k i) q τ ⟶
      oddPart (restrictedCochains k i) ((logCover f).obj q) ((logCover f).map τ) :=
  oddPartMap _ ((logProjection f).app q) ((logProjection f).naturality τ)

/-- The vanishing cycles made of odd cochains. -/
def oddVanishingCycles (f : U → ℂ) (i : P ⟶ U) (q : Over U) (τ : q ⟶ q) :
    CochainComplex (P.Sheaf (ModuleCat.{0} k)) ℤ :=
  CochainComplex.mappingCone (nearbyComparison k f i q τ)

section Cover

variable {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}

/-- A double cover as a space over its base. -/
def coverOver (hp : IsDoubleCovering p) : Over (TopCat.of U) :=
  Over.mk (TopCat.ofHom ⟨p, hp.1.continuous⟩)

/-- The exchange of the two sheets of a double cover. -/
def coverSwap (hp : IsDoubleCovering p) : coverOver hp ⟶ coverOver hp :=
  Over.homMk (TopCat.ofHom ⟨hp.sheetSwap, hp.sheetSwap.continuous⟩)
    (by ext y; exact hp.apply_otherPoint y)

end Cover

end FurtherTheory.LagrangianFloer

end
