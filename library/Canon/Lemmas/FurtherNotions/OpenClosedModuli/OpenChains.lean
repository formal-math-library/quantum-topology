/-
Chains of classes of surfaces with open boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenClasses
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenSurfaces

/-!
# Chains of classes of open surfaces

The two ways to write chains of open surfaces as chains of classes agree.

## Main results

* `FurtherNotions.OpenClosedModuli.equiv_open`
-/

open CategoryTheory Simplicial ChainFactorization StatementNotions.OpenModuli OrientedSimplicialSet

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L K : Type u} [CommRing K] {d e : ℤ} {α β : OpenBoundary L} {n : ℕ}

theorem line_ofOriented_open (x : OrientedFamily α.1 β.1 n) :
    TwistedSimplex.line (α := α) (β := β) (ofOriented (K := K) (d := d) x) =
      (1 : K) • (openOrientation x.2).power K d :=
  relativeEquiv_eq (line_ofOriented x)

variable (K d) in
/-- **The chains of classes** of chains of open surfaces. -/
theorem equiv_open (x : SurfaceChains (StatementNotions.OpenModuli.det K d α β)) :
    SurfaceChains.equiv K d α β x = (openMap α β).mapChains K d (classEquiv K d α.1 β.1 x) := by
  refine LinearMap.congr_fun (f := (SurfaceChains.equiv K d α β).toLinearMap)
    (g := (openMap α β).mapChains K d ∘ₗ (classEquiv K d α.1 β.1).toLinearMap)
    (hom_ext_ofOriented fun {n} x => ?_) x
  have h₁ : SurfaceChains.equiv K d α β (surfaceChain (ofOriented (K := K) (d := d) x)) =
      (1 : K) • chain K d x.toOpen.cls :=
    (SurfaceChains.equiv_surfaceChain _).trans
      (TwistedSimplex.toChain_eq (line_ofOriented_open x))
  have h₂ : classEquiv K d α.1 β.1 (surfaceChain (ofOriented (K := K) (d := d) x)) =
      chain K d x.cls := toClassChains_ofOriented x
  exact h₁.trans ((one_smul K _).trans (((congrArg ((openMap α β).mapChains K d) h₂).trans
    (Hom.mapChains_chain _ _)).trans (congrArg _ (openMap_cls x))).symm)

end FurtherNotions.OpenClosedModuli
