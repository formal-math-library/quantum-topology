import Canon.Lemmas.HigherFusion.Ribbon.Bundles.ConicallySmooth

/-!
# Products of manifolds with walls and intervals

The product of a member of a family of manifolds with walls and an open interval has charts by
smooth parametrisations near each of its points, as the members themselves.

## Main results

* `HigherFusion.WalledFamily.IsManifold.exists_mem_wallCharts_prod`: the charts.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.WalledFamily

open OpenCone (height)

variable {Q : ParameterSpace} {W : WalledFamily Q} {B : Set Q.Point} {b : Q.Point} {I : Set ℝ}

variable (W b I) in
/-- The walls of the product of a member with an interval. -/
def prodWalls : Set (W.points b ×ˢ I : Set ((Fin W.dim → ℝ) × ℝ)) := {z | (z.1.1, b) ∈ W.wall}

/-- The projection to the member. -/
def prodFst (z : (W.points b ×ˢ I : Set ((Fin W.dim → ℝ) × ℝ))) : W.points b := ⟨z.1.1, z.2.1⟩

/-- The projection to the member is continuous. -/
theorem continuous_prodFst : Continuous (prodFst (W := W) (b := b) (I := I)) :=
  (continuous_fst.comp' continuous_subtype_val).subtype_mk _

/-- The walls of the product are closed. -/
theorem IsManifold.isClosed_prodWalls (hW : W.IsManifold B) : IsClosed (W.prodWalls b I) :=
  (hW.isClosed_walls b).preimage continuous_prodFst

/-- **The product of a member with an open interval** has charts in all neighbourhoods of its
points. -/
theorem IsManifold.exists_mem_wallCharts_prod (hW : W.IsManifold B) (hI : IsOpen I)
    (y : (W.points b ×ˢ I : Set ((Fin W.dim → ℝ) × ℝ))) {O : Set _} (hO : O ∈ 𝓝 y) :
    ∃ φ ∈ wallCharts (hW.isClosed_prodWalls (b := b) (I := I)), y ∈ range φ.map ∧
      range φ.map ⊆ O := by
  obtain ⟨n, s, φ, κ, h₀, h₁, h₂, h₃, h₄, h₅⟩ := hW.exists_chart (prodFst y)
  let e : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let r (a : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
    ((e.symm a.1).1, a.2)
  have hr : ContDiff ℝ ∞ r := by fun_prop
  have hry : Tendsto r (𝓝 (e ((φ y.1.1).1, y.1.2), (φ y.1.1).2)) (𝓝 (φ y.1.1)) :=
    hr.continuous.tendsto' _ _ (by simp [r])
  have hy : ContinuousAt Prod.fst y.1 := continuousAt_fst
  refine Topology.exists_mem_wallCharts (n := n + 1) (s := s)
    (φ := fun z => (e ((φ z.1).1, z.2), (φ z.1).2)) (κ := fun a => (κ (r a), (e.symm a.1).2)) h₀
      ?_ ?_ ?_ ?_ ?_ hO
  · filter_upwards [hy.eventually h₁] with z hz
    have h := hz.comp z contDiffAt_fst
    exact (e.contDiff.contDiffAt.comp z (h.fst.prodMk contDiffAt_snd)).prodMk h.snd
  · filter_upwards [hry.eventually h₂] with a ha
    exact (ha.comp a hr.contDiffAt).prodMk (by fun_prop)
  · filter_upwards [hry.eventually h₃] with a ha h
    simp [ha h, r]
  · filter_upwards [hy.eventually h₄, continuousAt_snd.eventually (hI.mem_nhds y.2.2)] with z hz hz'
    refine (and_iff_left hz').trans (hz.trans (and_congr_right fun _ => ?_))
    simp [r, Prod.ext_iff]
  · refine h₅.imp (fun h => continuous_prodFst.continuousAt.eventually h) fun h =>
      ⟨h.1, continuous_prodFst.continuousAt.eventually h.2⟩

end HigherFusion.WalledFamily
