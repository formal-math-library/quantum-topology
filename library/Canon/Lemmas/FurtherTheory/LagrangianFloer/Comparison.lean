/-
The perverse sheaf of a pair of Lagrangians in a manifold and in a normed space.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.EmbeddedChart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SingleChart

/-!
# The perverse sheaf of a pair in an embedded symplectic manifold

For a pair of Lagrangians with trivial spin structures in a symplectic manifold embedded in a normed
space, the two descriptions of the perverse sheaf of the intersection agree.
-/

open CategoryTheory Limits TopologicalSpace Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

open FarTopology.SkeinFloer (PairData ChartFamily)

section

variable {n : ℕ} {A : LagrangianPair n}

/-- A point of the intersection in a chart is the image of a critical point. -/
theorem LZeroChart.exists_toIntersection_eq (c : LZeroChart A) {X : TopCat.{0}} {j : X → A.ambient}
    (hj : IsIntersection A j) {x : X} (hx : j x ∈ c.toChart.source) :
    ∃ z, c.toFamily.toIntersection hj z = x := by
  have h := hj.range_eq ▸ mem_range_self (f := j) x
  have h₀ := (c.mem_fst_iff _ hx).1 h.1
  have h₁ := (c.mem_snd_iff _ hx).1 h.2
  have e : ((c.toChart (j x)).1, (0 : Coord n)) = c.toChart (j x) := Prod.ext rfl h₀.symm
  refine ⟨⟨⟨(0, (c.toChart (j x)).1), ?_⟩, h₁.symm.trans h₀⟩, hj.isEmbedding.injective ?_⟩
  · show ((c.toChart (j x)).1, (0 : Coord n)) ∈ c.toChart.target
    rw [e]
    exact c.toChart.map_source hx
  · rw [c.toFamily.apply_toIntersection hj]
    exact (congrArg c.toChart.symm e).trans (c.toChart.left_inv hx)

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {L : PairData V}
  {A : LagrangianPair L.halfDim} [Nonempty A.ambient] {ι : A.ambient → V}
  {s₀ : ∀ x, A.fst.spin.fibre x} {s₁ : ∀ x, A.snd.spin.fibre x}
  (H : IsEmbeddedPair (L := L) ι s₀ s₁)
  {j : L.intersection → A.ambient} (hj : IsIntersection A j) (hι : ∀ x, ι (j x) = x.1)
include H hι

include hj in
theorem exists_chart_iff : (∀ x : L.intersection, ∃ c : ChartFamily L, c.paramDim = 0 ∧
    x ∈ range c.toIntersection) ↔ ∀ x, ∃ c : LZeroChart A, j x ∈ c.toChart.source := by
  refine forall_congr' fun x => ⟨?_, ?_⟩
  · rintro ⟨c, -, z, rfl⟩
    refine ⟨toLZeroChart H c z.1.1.1, ?_⟩
    have hz : (z.1.1.2, 0) ∈ (toChart H c z.1.1.1).target :=
      toChart_target H c _ ▸ ⟨z.1.2, z.1.2⟩
    have e : j (c.toIntersection z) = (toChart H c z.1.1.1).symm (z.1.1.2, 0) := by
      refine H.isSmoothEmbedding.isEmbedding.injective ?_
      rw [hι, toChart_symm, apply_liftMap H c z.1.2]
      rfl
    rw [toLZeroChart_source, e]
    exact (toChart H c z.1.1.1).map_target hz
  · rintro ⟨c, hc⟩
    obtain ⟨z, hz⟩ := c.exists_toIntersection_eq hj hc
    refine ⟨c.toFamily.toChartFamily H, rfl, ⟨z.1, ?_⟩, ?_⟩
    · exact (c.toFamily.coordGradient_eq z.1.2).trans z.2
    · rw [← hz]
      exact Subtype.ext ((congrArg ι (c.toFamily.apply_toIntersection hj z)).symm.trans (hι _))

/-- The perverse sheaf of a pair in a normed space is that of the pair in the manifold. -/
theorem isPerverseSheafOfPair_embedded_iff (k : Type) [Field k]
    (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))) :
    FarTopology.SkeinFloer.IsPerverseSheafOfPair L k K ↔ IsPerverseSheafOfPair k hj K := by
  rw [isPerverseSheafOfPair_iff_isGlued, isPerverseSheafOfPair_iff H.isSection₀ H.isSection₁ hj]
  refine and_congr (exists_chart_iff H hj hι) ⟨fun h => ?_, fun h => ?_⟩
  · refine h.comap (fun F => F.2.toChartFamily H) (fun F => F.2.manifoldDatum_eq H hj hι)
      fun F' F g => ⟨g.toEmbedded H, ?_⟩
    refine Datum.Hom.heq (F'.2.manifoldDatum_eq H hj hι) (F.2.manifoldDatum_eq H hj hι) _ _
      fun z₁ z₂ e => ?_
    obtain e : z₁.1 = z₂.1 := eq_of_heq e
    exact heq_of_eq (congrArg (fun z : Coord F'.1 × Coord L.halfDim => (g.param z.1, z.2)) e)
  · refine h.comap (fun c => ⟨c.paramDim, toLZeroChartFamily H c⟩)
      (fun c => embeddedDatum_eq H c hj hι) fun c' c g => ⟨toHom H g, ?_⟩
    refine Datum.Hom.heq (embeddedDatum_eq H c' hj hι) (embeddedDatum_eq H c hj hι) _ _
      fun z₁ z₂ e => ?_
    obtain e : z₁.1 = z₂.1 := eq_of_heq e
    exact heq_of_eq (congrArg (fun z : Coord c'.paramDim × Coord L.halfDim => (g.param z.1, z.2)) e)

end FurtherTheory.LagrangianFloer

end
