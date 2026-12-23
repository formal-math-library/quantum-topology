/-
The topology of the loop group.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicGaugeCover

/-!
# The topology of the loop group

A closed embedding of a compact Lie group in a vector space embeds its loops of class `H^s` in the
functions of this class: loops are close exactly when their composites are close in `H^s`.

## Main results

* `FurtherTheory.LoopGroup.isEmbedding_comp`: the embedding of the loops.
* `FurtherTheory.LoopGroup.continuous_uncurry_apply`: the value of a loop at a point of the circle.
-/

open SobolevCircle LieGroup Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LoopGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- A closed immersion of the group in a vector space embeds the loops in the functions of class
`H^s`. -/
theorem isEmbedding_comp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {e : G → V} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    (hemb : IsClosedEmbedding e) (himm : ∀ g, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e g)) :
    IsEmbedding fun γ : SobolevLoop E G s => γ.comp e he := by
  obtain ⟨c⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  obtain ⟨Θ, hΘ, hΘs, hv⟩ := LoopGauge.exists_loopTransfer (s := s) c
  obtain ⟨g, hg, hge⟩ := Manifold.exists_contDiff_factor he hemb himm c.contMDiff_e
  let h : SobolevLoop E G s ≃ₜ c.sobolevLoops (1 : ℝ) hs.out :=
    ⟨Θ.toEquiv, hΘ.continuous, hΘs.continuous⟩
  let q : Vec V s → Fin c.n → Space s := fun w j =>
    ∑ i, (Module.finBasis ℝ (Fin c.n → ℝ) i) j • Vec.compMap (T := (1 : ℝ)) hs.out hg w i
  have hg' : Continuous (Vec.compMap (s := s) (T := (1 : ℝ)) hs.out hg) :=
    (Vec.contDiff_compMap hs.out hg).continuous
  have hq : Continuous q := continuous_pi fun j => continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hg').const_smul ((Module.finBasis ℝ (Fin c.n → ℝ) i) j)
  have hqe : (q ∘ fun γ : SobolevLoop E G s => γ.comp e he) = Subtype.val ∘ h := by
    refine funext fun γ => Space.tupleFun_injective (T := (1 : ℝ)) hs.out
      (ContinuousMap.ext fun x => funext fun j => ?_)
    have hcoord : ∀ i, Space.toFun hs.out
        (Vec.compMap (T := (1 : ℝ)) hs.out hg (γ.comp e he) i) x =
          Vec.coordEquiv (Fin c.n → ℝ) (c.e (γ x)) i := fun i => by
      rw [← Vec.coord_vals, Vec.vals_compMap, SobolevLoop.vals_comp, hge]
    have hθ : Space.tupleFun hs.out (Θ γ).1 x = c.e (γ x) := by
      rw [← hv γ x, c.e_toLoop]
    show Space.tupleFun hs.out (q (γ.comp e he)) x j = Space.tupleFun hs.out (Θ γ).1 x j
    rw [hθ, ← congrFun (Vec.sum_coord_smul (c.e (γ x))) j]
    simp [q, Space.tupleFun, hcoord, map_sum, mul_comm]
  refine ⟨IsInducing.of_comp (SobolevLoop.contMDiff_comp he).continuous hq ?_, fun γ δ hγδ => ?_⟩
  · rw [hqe]
    exact IsInducing.subtypeVal.comp h.isInducing
  · exact SobolevLoop.ext fun x => hemb.injective (by
      have := congrArg (fun w => Vec.vals (T := (1 : ℝ)) hs.out w x) hγδ
      simpa using this)

/-- The value of a loop at a point is continuous in both. -/
theorem continuous_uncurry_apply :
    Continuous fun p : SobolevLoop E G s × AddCircle (1 : ℝ) => p.1 p.2 := by
  obtain ⟨c⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  refine c.isClosedEmbedding_e.isInducing.continuous_iff.2 ?_
  have h : Continuous fun p : SobolevLoop E G s × AddCircle (1 : ℝ) =>
      Vec.vals (T := (1 : ℝ)) hs.out (p.1.comp c.e c.contMDiff_e) p.2 :=
    (((Vec.vals hs.out).continuous.comp (SobolevLoop.contMDiff_comp c.contMDiff_e).continuous).comp
      continuous_fst).eval continuous_snd
  exact h.congr fun p => SobolevLoop.vals_comp hs.out p.1 c.e c.contMDiff_e p.2

end FurtherTheory.LoopGroup
