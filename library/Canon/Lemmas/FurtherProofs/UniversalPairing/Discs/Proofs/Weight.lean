/-
Cutting a surface along a circle which bounds no disc makes it simpler.
-/
import Canon.Bridge.Proofs.Waldhausen.SystemSurface
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.DiscCut

/-!
# The weight of the cut surface

A closed surface is cut along the core of an annulus and completed by two points.  If the core
bounds no disc in the surface, then the new surface has a smaller weight, the weight being the sum
of the squares of the first Betti numbers modulo two of the components.

## Main results

* `UniversalPairing.IsBand.surfaceWeight_lt`
-/

open Set Metric Filter Function Topology Manifold BordismB
open Canon hiding ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- The euclidean plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A closed surface as a topological manifold. -/
private theorem isTopologicalManifold (S : ClosedOrientedManifold 2) :
    IsTopologicalManifoldWithBoundary 2 S.carrier :=
  have := ChartedSpace.secondCountable_of_sigmaCompact E2 S.carrier
  isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    manifoldInterior_eq_univ_of_chartedSpace

variable {S S' : ClosedOrientedManifold 2} {k : Circle × ℝ → S.carrier} {i : E2 ⊕ E2 → S'.carrier}
  {e : S.carrier → S'.carrier}

/-- **The cut surface is simpler** if the core of the annulus bounds no disc. -/
theorem IsBand.surfaceWeight_lt (hk : IsBand k)
    (h : IsCapped (𝓡 2) (k '' {q | q.2 = 0}) (centres 0) (bandEnds planePolar k) i e)
    (hno : ¬ BoundsDiscIn univ (k '' {q | q.2 = 0})) :
    surfaceWeight S'.carrier < surfaceWeight S.carrier := by
  have hcl := hk.isClosed_core
  rw [show {q : Circle × ℝ | q.2 = 0} = univ ×ˢ {0} by ext; simp] at h hno hcl
  have hj := h.isOpenEmbedding hcl
  let c : C(Circle × ℝ, S.carrier) := ⟨k, hk.isOpenEmbedding.continuous⟩
  let j : C(Collar.rest c, S'.carrier) := ⟨_, hj.continuous⟩
  have hside : ∀ (b : Bool) {J : Set ℝ} (hJ : (0 : ℝ) ∉ J), (∀ s ∈ J, 0 < sideSign b * s) →
      Tendsto (fun z => j (Collar.side (e := c) hk.isOpenEmbedding hJ z)) (towardWall J)
        (𝓝 (i (onSide b 0))) := by
    intro b J hJ hb V hV
    have hi : Continuous fun v => i (onSide b v) := by
      refine h.isLocalDiffeomorph.contMDiff.continuous.comp ?_
      cases b
      exacts [continuous_inr, continuous_inl]
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (hi.continuousAt hV)
    refine ⟨_, ball_mem_nhds 0 hε, fun z hz => ?_⟩
    obtain ⟨v, hv, hvz⟩ := isPolar_planePolar.exists_eq b (z.1, (z.2 : ℝ)) (hb _ z.2.2)
    have h1 : e (k (z.1, z.2)) = i (onSide b v) := by
      rw [← hvz, ← bandEnds_onSide planePolar k]
      exact h.apply_eq _ fun h' => hv (onSide_mem_centres_iff.1 h')
    refine (h1 ▸ hεV (?_ : v ∈ ball 0 ε) : e (k (z.1, z.2)) ∈ V)
    rw [mem_ball_zero_iff, ← isPolar_planePolar.abs_snd b v, hvz]
    simpa using hz
  have hcut : IsCutAndCap (e := c) hk.isOpenEmbedding j (i (onSide true 0)) (i (onSide false 0)) :=
    { isOpenEmbedding := hj
      ne := fun h' => Bool.noConfusion (onSide_injective (h.injective h')).1
      mem_interior_left := ⟨chartAt E2 _, mem_chart_source E2 _⟩
      mem_interior_right := ⟨chartAt E2 _, mem_chart_source E2 _⟩
      range_eq := by
        rw [← image_pair]
        exact (range_domRestrict _ _).trans h.image_compl
      tendsto_left := hside true _ fun s hs => by simpa [sideSign] using hs
      tendsto_right := hside false _ fun s hs => by simpa [sideSign] using hs }
  exact hcut.surfaceWeight_lt (isTopologicalManifold S) (isTopologicalManifold S') hno
    fun y hy h1 => Chartwise.nonempty_connectedComponent_homeomorph_sphere
      (isTopologicalManifold S') y hy h1

end UniversalPairing
