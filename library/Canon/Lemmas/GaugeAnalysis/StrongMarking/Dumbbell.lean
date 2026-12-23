/-
Markings of the dumbbell web near a vertex are strong.
-/
import Canon.Lemmas.GaugeAnalysis.SharpBridge
import Canon.Lemmas.GaugeAnalysis.StrongMarking.Tripod
import Canon.Lemmas.GaugeAnalysis.StrongMarking.Vertex

/-!
# A strong marking of the dumbbell

At each end of the segment of the dumbbell three arcs of the web meet, so every bifold atlas has a
chart there whose local group is the Klein four-group.  If a marking covers a neighbourhood of this
point, no marked connection has an automorphism other than the identity.

## Main results

* `GaugeAnalysis.StrongMarking.eq_one_of_dumbbell`: automorphisms over the dumbbell are trivial.
-/

noncomputable section

namespace GaugeAnalysis.StrongMarking

open scoped Manifold ContDiff Topology
open Set InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel GaugeAnalysis.WebAtlas
open GaugeAnalysis.SharpBridge

attribute [local instance] fact_four

/-- The three arcs of the dumbbell that start at the end `(1, 0, 0)` of the segment. -/
def dumbbellArc : Fin 3 → ℝ → Coord 3 :=
  ![fun t => pt (1 - t / 2) 0 0, fun t => pt (2 - Real.cos t) (Real.sin t) 0,
    fun t => pt (2 - Real.cos t) (-Real.sin t) 0]

/-- In space the inclusion into the sphere is continuous. -/
theorem continuous_toSphere : Continuous toSphere :=
  signedPoint_true ▸ continuous_signedPoint (standardSigns true)

/-- In space the inclusion into the sphere is injective. -/
theorem toSphere_injective : Function.Injective toSphere :=
  signedPoint_true ▸ signedPoint_injective (standardSigns true)

variable {K : Web} {r : ℝ} {A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K r)}
  {U w : Set ThreeSphere}

/-- Every atlas of the dumbbell has a chart centred at the end of the segment, with the Klein
four-group as local group. -/
theorem exists_vertex_dumbbell (hK : IsDumbbell K)
    (A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K r)) :
    ∃ i, A.axes i = Finset.univ ∧ (0 : Coord 3) ∈ A.domain i ∧
      A.chart i 0 = toSphere (pt 1 0 0) := by
  have hsin : ∀ t ∈ Icc (0 : ℝ) 1, Real.sin t = 0 → t = 0 := fun t ht h => by
    by_contra hne
    exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne ht.1 (Ne.symm hne))
      (by linarith [ht.2, Real.two_le_pi])).ne' h
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin t := fun t ht =>
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.two_le_pi])
  refine exists_vertex_of_arcs A (a := fun j t => toSphere (dumbbellArc j t)) (fun j => ?_)
    (fun j => ?_) (fun j t ht => ?_) fun j j' hne t ht t' ht' he => ?_
  · refine (continuous_toSphere.comp ?_).continuousOn
    fin_cases j <;> refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_) <;>
      fin_cases k <;> simp <;> fun_prop
  · fin_cases j <;> simp [dumbbellArc]
    all_goals norm_num
  · refine Or.inl (mem_image_of_mem _ (hK ▸ ?_))
    fin_cases j
    · exact Or.inl (Or.inl ⟨rfl, rfl, by simp [dumbbellArc]; linarith [ht.2],
        by simp [dumbbellArc]; linarith [ht.1]⟩)
    · exact Or.inl (Or.inr ⟨rfl, by simp [dumbbellArc]⟩)
    · exact Or.inl (Or.inr ⟨rfl, by simp [dumbbellArc]⟩)
  · have h := toSphere_injective he
    have h0 := congrArg (fun y : Coord 3 => y 0) h
    have h1 := congrArg (fun y : Coord 3 => y 1) h
    fin_cases j <;> fin_cases j' <;> simp [dumbbellArc] at h0 h1 hne
    · rw [hsin t' ht' h1.symm, Real.cos_zero] at h0
      linarith
    · rw [hsin t' ht' h1, Real.cos_zero] at h0
      linarith
    · exact hsin t ht h1
    · exact hsin t ht (le_antisymm (by linarith [hpos t' ht']) (hpos t ht))
    · exact hsin t ht h1
    · exact hsin t ht (le_antisymm (by linarith [hpos t' ht']) (hpos t ht))

/-- The sphere is connected. -/
theorem preconnectedSpace_threeSphere : PreconnectedSpace ThreeSphere :=
  isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)

/-- **A marking of the dumbbell that covers an end of its segment is strong**: no marked
connection has an automorphism other than the identity. -/
theorem eq_one_of_dumbbell (hK : IsDumbbell K) (hU : U \ w ∈ 𝓝 (toSphere (pt 1 0 0)))
    {c : MarkedConnection A U w} {τ : FrameZeroForm A} (hτ : c.IsIso c τ) {j : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain j) : τ j x = 1 := by
  have := preconnectedSpace_threeSphere
  obtain ⟨i, hi, h0, hp⟩ := exists_vertex_dumbbell hK A
  exact eq_one_of_vertex hτ hi h0 (hp ▸ hU) hx

end GaugeAnalysis.StrongMarking

end
