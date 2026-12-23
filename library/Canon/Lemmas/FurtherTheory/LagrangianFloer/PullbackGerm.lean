/-
The pull back of vanishing cycles on germs.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CochainPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ConePullback

/-!
# The pull back of vanishing cycles on germs

On germs, pull back of vanishing cycles is pull back of cones of odd cochains over open sets
(`coneGerm_pullback`).
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal CochainComplex

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology.SkeinFloer (stalkComplexMap cochainFunctor)

variable (k : Type) [Field k] {U U' : TopCat.{0}} {G : U' ⟶ U} {W : Opens U} {W' : Opens U'}
  (hW : Set.MapsTo G W' W) {q : Over U} {τ : q ⟶ q} {q' : Over U'} {τ' : q' ⟶ q'}
  (m : (Over.map G).obj q' ⟶ q) (hm : (Over.map G).map τ' ≫ m = m ≫ τ)

/-- Pull back of cones of odd cochains along a map of covers. -/
abbrev logConePullback {f : U → ℂ} {f' : U' → ℂ} (hf : ∀ u, f' u = f (G u)) :
    coneOver k f τ W ⟶ coneOver k f' τ' W' :=
  conePullback k hW m hm (logCoverMap hf m) (logCoverMap_comm hf m hm) (Over.OverMorphism.ext rfl)

/-- **Pull back of vanishing cycles is pull back of cochains.** -/
theorem coneGerm_pullback {P P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P}
    (h : j ≫ i = i' ≫ G) {f : U → ℂ} {f' : U' → ℂ} (hf : ∀ u, f' u = f (G u)) {x : P'}
    (hx : i (j x) ∈ W) (hx' : i' x ∈ W') :
    coneGerm k f i τ W hx ≫ stalkComplexMap k j (oddVanishingCyclesPullback k h hf m hm) x =
      logConePullback k hW m hm hf ≫ coneGerm k f' i' τ' W' hx' :=
  coneGerm_coneBaseChange k hW m hm (logCoverMap hf m) (logCoverMap_comm hf m hm) _ h hx hx'

end FurtherTheory.LagrangianFloer

end
