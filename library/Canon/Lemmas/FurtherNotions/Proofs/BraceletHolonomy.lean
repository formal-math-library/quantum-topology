/-
The class of a closed curve that winds along a simple loop, as a bracelet.
-/
import Canon.Export.Skein.ClassicalPowerLoop.Proofs
import Canon.MarkedSurface.Lamination

/-!
# Bracelets by holonomy

The `k`-th bracelet of a simple loop with the holonomy `γ` is the taut loop with the holonomy
`γ ^ k`.  A taut loop has no null segment, that is, no piece of it that returns to its starting
point contracts (`FurtherNotions.Bracelet.track_ne_refl_of_isTaut`); and every loop with the holonomy
`γ ^ k` and without null segments has as its class the bracelet of the simple loop with the weight
`k`.

* `FurtherNotions.Bracelet.mk_eq_bracelet_of_isConj`: the class of such a loop.
* `FurtherNotions.Bracelet.mk_eq_bracelet_of_isTaut`, in `TautBracelet.lean`: the class of a taut loop.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherNotions.Bracelet

/-- **Bracelets by holonomy.** Let `S` be a compact oriented surface with finitely many marked
points and `U` its interior without them.  Let the simple loop `γ` in `U` not contract, and let the
loop `α` in `U`, with transverse double points only, have no null segment.  If the holonomy of `α`
is the `k`-th power of that of `γ`, up to conjugation, then the class of `α` is the bracelet of `γ`
with the weight `k`. -/
theorem mk_eq_bracelet_of_isConj {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (Sg : Skein.PointedSurface S) (U : Set S)
    (hU : U = (𝓡∂ 2).interior S \ (Sg.marked : Set S)) (α γ : C(AddCircle (1 : ℝ), U))
    (hα : Surface.IsGenericLoop (𝓡∂ 2) ((ContinuousMap.mk Subtype.val).comp α))
    (hnull : MarkedSurface.HasNoNullSegment α)
    (hγ : Surface.IsGenericLoop (𝓡∂ 2) ((ContinuousMap.mk Subtype.val).comp γ))
    (hγe : Function.Injective γ)
    (a : Path (α 0) (α 0)) (ha : ∀ u : unitInterval, a u = α (u : ℝ))
    (b : Path (γ 0) (γ 0)) (hb : ∀ u : unitInterval, b u = γ (u : ℝ))
    (hγn : ¬ b.Homotopic (Path.refl (γ 0)))
    (x₀ : U) (p : Path x₀ (α 0)) (q : Path x₀ (γ 0)) (k : ℕ) (hk : 0 < k)
    (hconj : IsConj (FundamentalGroup.fromPath ⟦(p.trans a).trans p.symm⟧)
      (FundamentalGroup.fromPath ⟦(q.trans b).trans q.symm⟧ ^ k)) :
    MarkedSurface.SkeinAlgebra.mk (Sg.marked : Set S) (range fun θ => (α θ : S)) =
      MarkedSurface.bracelet (Sg.marked : Set S) (Finsupp.single (range fun θ => (γ θ : S)) k) := by
  have h0 : (range fun θ => (γ θ : S)) ∩ (Sg.marked : Set S) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨θ, rfl⟩, h⟩
    exact (hU ▸ (γ θ).2 : (γ θ : S) ∈ (𝓡∂ 2).interior S \ (Sg.marked : Set S)).2 h
  rw [MarkedSurface.bracelet, Finsupp.prod, Finsupp.support_single _ hk.ne', Finset.prod_singleton,
    Finsupp.single_eq_same, if_pos h0]
  exact Export.mk_eq_chebyshev_of_conj_zpow_proved Sg U hU α γ hα hnull hγ hγe a ha b hb hγn x₀ p q
    k (by exact_mod_cast hk.ne') (by rwa [zpow_natCast])

end FurtherNotions.Bracelet
