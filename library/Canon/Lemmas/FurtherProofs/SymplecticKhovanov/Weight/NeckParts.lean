/-
The parts in the fibre of the discs over the bigon, on the necks.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedSuspension
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckedStructure
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ProductTarget
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionLimits

/-!
# Discs on the necks

A structure with two necks may be changed away from them.  Over the half disc about a point of the
edges the discs over the bigon do not see the change.  So their parts in the fibre solve Floer's
equation with the term of the neck there.

## Main results

* `SeidelSmith.IsDiscBetween.exists_isTermSolution_neck`: the equation on the half disc.
-/

open Set HeegaardFloer EmbeddedKahler Function FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath)
open Metric (closedBall)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- Over the half discs about the two points of the edges the motion is halfway. -/
theorem bend_planeBigon_mem_Icc {b : Bool} {z : ℝ × ℝ} (hz : z ∈ HeegaardFloer.strip)
    (h : ‖edgeCoordinate b (z.1 + z.2 * Complex.I)‖ ≤ 1 / 16) :
    bend (rightCorner, stripForm planeBigon z) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have h1 : |z.2| ≤ 1 / 3 := by simpa using
    (abs_im_le_edgeCoordinate b _).trans (h.trans (by norm_num : _ ≤ (1 / 3 : ℝ)))
  have h2 := bend_planeBigon_mem hz h1
  refine mem_Icc_of_norm_edgeCoordinate_le (b := b) (s := z.1) h2 ?_
  rwa [stripTime_bend hz h2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {P Z : Type*}
  [TopologicalSpace P] [ChartedSpace (Fin d → ℂ) P] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ P]
  [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [Nonempty Z]
  {ι : Z → E} {C : Set Z} {j : Z → P} (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z} {O O' U : Set (P × PlanePair)}
  {A B : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair)} {N : Bool → NeckData d Z}
  {a r ρ : ℝ}

/-- **The part in the fibre of a disc over the bigon** solves the equation of the neck on the half
disc about the point `b` of the edges, for all structures near one with necks. -/
theorem IsDiscBetween.exists_isTermSolution_neck (hι : IsKahlerEmbedding (d := d) ι)
    (hP : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) P))
    (hC : IsClosed (j '' C)) (hJ : IsTamedFamily ι C J)
    (hJi : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), J t = complexStructurePath (d := d) Z)
    (hA : IsSuspension (fun t => hj.extendPath (J t)) O A)
    (hO : ∀ p ∈ O, bend p.2 ∉ Icc (1 / 4 : ℝ) (3 / 4)) (hN : ∀ b, (N b).IsTamed ι C) (ha : 0 < a)
    (hr : 0 < r) (hr' : r ≤ 1 / 16) (hU : ∀ p ∈ U, bend p.2 ∉ Icc (1 / 4 : ℝ) (3 / 4))
    (hB : B ∈ shearedOff (fun ζ => hj.extendPath (neckedFamily J N a r (bend ζ))) O' U
      (neckedStructure hj J N a r A)) {L V : Set Z} (hT : IsStraightPair (d := d) L V)
    (hJT : ∀ t, IsTamedPath L V (neckedFamily J N a r t)) {x y : P × PlanePair}
    {u : C(closedBall (0 : ℂ) 1, P × PlanePair)}
    (hu : IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) B x y u)
    (hu0 : IsOverBigon 0 u) (b : Bool) (hρ : ρ < 1 / 16) :
    ∃ D, IsTermSolution (j '' V) (j '' L)
        (fun z => hj.extendPath
          ((N b).fibres a r b (bend (rightCorner, stripForm planeBigon z))) z.1)
        (extend j (N b).velocity 0) (fun z => (N b).time a r b (z.1 + z.2 * Complex.I)) D
        (fun z => (stripForm u z).1) ∧
      (∀ z ∈ D, ‖edgeCoordinate b (z.1 + z.2 * Complex.I)‖ ≤ 1 / 16) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖edgeCoordinate b (z.1 + z.2 * Complex.I)‖ ≤ ρ →
        z ∈ D := by
  have h1 := isStraightPair_planes (hj.isStraightPair_image hT)
  have h2 := hB.1.isTamedPath_extendPath hj fun ζ => hJT (bend ζ)
  have h3 := isStripSolution_stripForm h2.1.1 hu.isWhitneyDisk hu.isHolomorphicDisk
    (h1.smooth_disc h2 hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk).1
  set D : Set (ℝ × ℝ) := {z | ‖edgeCoordinate b (z.1 + z.2 * Complex.I)‖ < 1 / 16} with hD
  have h4 : IsOpen D :=
    isOpen_lt ((contDiff_edgeCoordinate b).continuous.comp (by fun_prop)).norm continuous_const
  have h5 (z : ℝ × ℝ) (hz : z ∈ HeegaardFloer.strip) :
      (stripForm u z).2 = (rightCorner, stripForm planeBigon z) := by simpa using hu0 z hz
  have h6 : IsStripSolution (movingSet (fun _ => id) (j '' V)) (restingSet (j '' L))
      (fun z => neckedStructure hj J N a r A z.1) D (stripForm u) :=
    { h3.mono h4 (subset_univ D) with
      equation := fun z hz => by
        have h7 : z ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hz.2.1, mem_univ _⟩
        let F : ℝ × ℝ →L[ℝ] Fin (d + (1 + 1)) → ℂ :=
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (stripForm u) z
        exact (congrArg (fun T : (Fin (d + (1 + 1)) → ℂ) →L[ℝ] Fin (d + (1 + 1)) → ℂ =>
          F (1, 0) + T (F (0, 1))) (hB.2 z.1 h7.1 (stripForm u z) fun h => hU _ h
            (h5 z h7 ▸ bend_planeBigon_mem_Icc h7 hz.1.le))).symm.trans
              (h3.equation z ⟨mem_univ z, hz.2⟩) }
  have h7 := ((hA.neckedStructure hj hι hP hC hJ hJi hO hN ha hr hr').2 _ _ D _ h6
    fun z hz => h5 z hz.2).2 b fun z hz => hz.1.le
  refine ⟨D, { h7.congr (fun _ _ => rfl) (fun z hz => ?_) fun _ _ => .inr rfl with
    edge_zero := fun t ht => ?_
    edge_one := fun t ht => ?_ }, fun z hz => hz.le, fun z _ h => h.trans_lt hρ⟩
  · rw [h5 z ⟨Ioo_subset_Icc_self hz.2.1, hz.2.2⟩]
  · obtain ⟨p, hp, hpt⟩ := h7.edge_zero t ht
    obtain ⟨m, hm, hmp⟩ := hp.2.2
    exact hpt ▸ hmp ▸ hm
  · obtain ⟨p, hp, hpt⟩ := h7.edge_one t ht
    exact hpt ▸ hp.1

end SeidelSmith
