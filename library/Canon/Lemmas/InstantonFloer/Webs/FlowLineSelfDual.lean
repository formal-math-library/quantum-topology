import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.GoodCylinder

/-!
# Trajectories and the perturbed anti-self-duality equation

A path `B` of connections on a 3-dimensional bifold `Y` is a connection without `dt`-component on
the product `ℝ × Y`.  The path is a trajectory of `CS + f` exactly if this connection solves the
anti-self-duality equation of the product metric, perturbed by `dt ∧ V` with `V` the gradient of
`f` at the values of `B`.

## Main results

* `InstantonWeb.isFlowLine_iff_selfDualPart_eq_zero`
-/

open scoped Manifold ContDiff Topology
open Set GaugeAnalysis.WebTemporalGauge GaugeAnalysis.WebProductCylinder InstantonWeb.CylinderModel

noncomputable section

namespace InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- The 2-form `dt ∧ v` on the product of the line with a 3-dimensional bifold, for a path `v` of
1-forms. -/
def dtWedge (v : ℝ → FrameOneForm A) : FrameTwoForm (atlas A) := fun q z =>
  Fin.cons (Fin.cons 0 (v (z 0) q.2 (spaceProj z)))
    fun k => Fin.cons (-v (z 0) q.2 (spaceProj z) k) 0

/-- The form `dt ∧ v` is alternating. -/
theorem dtWedge_swap (v : ℝ → FrameOneForm A) (q : (atlas A).Index) (z : Coord 4) (μ ν : Fin 4) :
    dtWedge v q z ν μ = -dtWedge v q z μ ν := by
  cases μ using Fin.cases <;> cases ν using Fin.cases <;> simp [dtWedge]

variable {P : BifoldBundle A} {α β : FrameOneForm A} {B : ℝ → FrameOneForm A}

/-- **Trajectories are the solutions of the perturbed anti-self-duality equation on the cylinder.**
A smooth path `B` of connections with exponential limits `α` and `β` is a trajectory exactly if, for
the product metric, the self-dual part of `F + dt ∧ V(B)` vanishes, with `F` the curvature of the
connection on `ℝ × Y` that `B` is, without `dt`-component. -/
theorem isFlowLine_iff_selfDualPart_eq_zero (g : BifoldMetric A) (π : Perturbation A U w)
    (L : SpinLift P (U \ (S ∪ w))) :
    IsFlowLine g π L α β B ↔ (∀ t, P.IsConnection (B t)) ∧
      (∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)) ∧
      (∀ q, ∀ z ∈ (atlas A).domain q, ∀ μ ν, selfDualPart (metric g)
        (curvature (flowForm B) + dtWedge fun t => π.gradient g L (B t)) q z μ ν = 0) ∧
      IsExpSmall (Iic 0) (fun t => ((0 : FrameZeroForm A), B t - α)) ∧
      IsExpSmall (Ici 0) (fun t => ((0 : FrameZeroForm A), B t - β)) := by
  refine and_congr_right fun hb => and_congr_right fun hs => and_congr_left fun _ => ?_
  have key : ∀ q, ∀ z ∈ (atlas A).domain q, (∀ μ ν, selfDualPart (metric g)
        (curvature (flowForm B) + dtWedge fun t => π.gradient g L (B t)) q z μ ν = 0) ↔
      ∀ k, deriv (fun s => B s q.2 (spaceProj z) k) (z 0) +
        vectorField g π L (B (z 0)) q.2 (spaceProj z) k = 0 := by
    intro q z hz
    have hanti : ∀ μ ν, (curvature (flowForm B) + dtWedge fun t => π.gradient g L (B t)) q z ν μ =
        -(curvature (flowForm B) + dtWedge fun t => π.gradient g L (B t)) q z μ ν := fun μ ν => by
      simp only [Pi.add_apply, neg_add, dtWedge_swap _ q z μ ν]
      congr 1
      simp only [curvature]
      abel
    have hG := g.posDef_gram q.2 _ hz.2
    obtain ⟨ha, hsd⟩ :=
      selfDualPart_spec (g := metric g) (i := q) (z := z) rfl hG.1 hG.det_pos hanti
    obtain ⟨c0, cs⟩ := curvature_flowForm hb hs hz
    have time : ∀ k : Fin 3, selfDualPart (metric g)
        (curvature (flowForm B) + dtWedge fun t => π.gradient g L (B t)) q z 0 k.succ =
        (2 : ℝ)⁻¹ • (deriv (fun s => B s q.2 (spaceProj z) k) (z 0) +
          vectorField g π L (B (z 0)) q.2 (spaceProj z) k) := fun k => by
      rw [selfDualPart, starFour_time (g := metric g) (i := q) (z := z) rfl hanti]
      simp only [Pi.add_apply, c0, cs, dtWedge, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply,
        add_zero, vectorField, starTwo]
      congr 1
      abel
    refine ⟨fun h k => ?_, fun h => ?_⟩
    · have h1 := (time k).symm.trans (h 0 k.succ)
      exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).1 h1
    · refine selfDual_ext (g := metric g) (i := q) (z := z) (β' := 0) rfl hG.1 ha
        (fun μ ν => by simp) hsd (fun μ ν => by
          simp [selfDualPart, starFour, FlatModel.smul_zero_end]) (fun k => ?_)
      rw [time, h k]
      exact FlatModel.smul_zero_end _
  refine ⟨fun h q z hz => (key q z hz).2 fun k => h (z 0) q.2 k _ hz.2, fun h t i μ x hx => ?_⟩
  have hz : joinTime t x ∈ (atlas A).domain (none, i) := ⟨trivial, by rwa [spaceProj_joinTime]⟩
  have := (key _ _ hz).1 (h _ _ hz) μ
  simpa using this

end InstantonWeb

end
