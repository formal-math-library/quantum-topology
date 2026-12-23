/-
Stalks of vanishing cycles with constant coefficients.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.DerivedMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ReducedGerms
import Canon.Lemmas.FurtherTheory.LagrangianFloer.StalkFunctor

/-!
# Stalks of vanishing cycles with constant coefficients

The stalk at `p` of the vanishing cycles of the constant sheaf is the cone of the constants in the
cochains of the logarithms near `p`.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal FarTopology.CochainSheaf

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable (k : Type) [CommRing k] {U P : TopCat.{0}} (i : P ⟶ U) (p : P) (f : U → ℂ)
  [T2Space (expCover f)]
  (hX : ∀ V : Opens (expCover f), ParacompactSpace V)
  (hc : ∀ (y : expCover f) (V : Opens (expCover f)), y ∈ V →
    ∃ W : Opens (expCover f), W ≤ V ∧ y ∈ W ∧ ContractibleSpace W)

/-- **The stalks of the vanishing cycles of the constant sheaf.** -/
def stalkCyclesIso : DerivedCategory.Q.obj ((stalkFunctor k p).obj ((vanishingCycleFunctor k f
    i).obj ((CochainComplex.singleFunctor _ 0).obj (unitSheaf k U)))) ≅
      DerivedCategory.Q.obj (constantsCone k (expProjection f) (i p)) :=
  derivedIso (moduleStalk k p) ((constantCycles k f hX hc).iso i) ≪≫
    DerivedCategory.Q.mapIso (stalkConeIso k i p (constantCycles k f hX hc).β)

end FurtherTheory.LagrangianFloer

end
