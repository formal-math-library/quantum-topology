/-
The thick part of a quotient of hyperbolic space.
-/
import Canon.Hyperbolic.GeometricNearness
import Canon.Lemmas.Hyperbolic.QuotientLoops
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The thick part of a quotient of hyperbolic space

In a quotient `N_Γ` by a group that acts freely and properly discontinuously a loop is
contractible exactly when its lifts close, so the point below `p` lies in the `ε`-thick part
exactly when every element of `Γ` other than the identity moves `p` by at least `ε`.

## Main results

* `Hyperbolic.QuotientManifold.mk_mem_thickPart_iff`: the thick part of `N_Γ`.
-/

open Set Topology Filter Metric unitInterval
open scoped ENNReal

noncomputable section

namespace Hyperbolic

variable {n : ℕ}

namespace QuotientManifold

variable {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
  (hfree : ∀ γ ∈ Γ, ∀ x : HalfSpaceModel n, γ x = x → γ = 1)
  (hpd : ∀ (c : HalfSpaceModel n) (r : ℝ),
    {γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n |
      γ ∈ Γ ∧ (γ '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)

include hfree hpd

/-- The thick part of `N_Γ`: the point below `p` lies in it exactly when each element other than
the identity moves `p` by at least `ε`. -/
theorem mk_mem_thickPart_iff {p : HalfSpaceModel n} {ε : ℝ} :
    mk Γ p ∈ (manifoldStructure hfree hpd).thickPart ε ↔
      ∀ g ∈ Γ, g ≠ 1 → ε ≤ dist p (g p) := by
  have hcov := (isQuotientCoveringMap_mk hfree hpd).isCoveringMap
  constructor
  · intro hp g hg hg1
    obtain ⟨γ, hγ, hlen⟩ := exists_loop hfree hpd hg hg1 p
    have h1 := hp γ hγ
    rw [show (manifoldStructure hfree hpd).pathLength γ = edist p (g p) from hlen, edist_dist,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
    exact h1
  · intro hp γ hγ
    let a := hcov.liftPath γ.toContinuousMap p γ.source
    have ha : ∀ t, mk Γ (a t) = γ t := congrFun (hcov.liftPath_lifts _ _ _)
    have ha0 : a 0 = p := hcov.liftPath_zero _ _ _
    have hrel : mk Γ (a 1) = mk Γ p := (ha 1).trans γ.target
    obtain ⟨⟨g, hg⟩, hgp⟩ := Quotient.exact hrel
    have hgp : g p = a 1 := hgp
    have hg1 : g ≠ 1 := fun h1 => hγ <| by
      let b : Path p p := ⟨a, ha0, by change a 1 = p; rw [← hgp, h1]; rfl⟩
      have hb := (SimplyConnectedSpace.paths_homotopic b (Path.refl p)).map
        ⟨mk Γ, hcov.continuous⟩
      have e1 : b.map hcov.continuous = γ := Path.ext (funext ha)
      have e2 : (Path.refl p).map hcov.continuous = Path.refl (mk Γ p) := Path.ext rfl
      rw [← e1, ← e2]
      exact hb
    rw [show (manifoldStructure hfree hpd).pathLength γ = eVariationOn a univ from
      eVariationOn_metrized_eq_lift hfree hpd γ a ha]
    refine le_trans ?_ (eVariationOn.edist_le a (mem_univ (0 : I)) (mem_univ (1 : I)))
    rw [ha0, ← hgp, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hp g hg hg1)

end QuotientManifold

end Hyperbolic

end
