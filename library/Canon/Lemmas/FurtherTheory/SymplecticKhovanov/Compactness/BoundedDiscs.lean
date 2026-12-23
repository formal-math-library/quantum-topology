/-
The holomorphic discs of a confined pair are bounded strips.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.ChainLimits
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.ConfinedPair
import Canon.Lemmas.FloerAnalysis.CPT.DerivBounds
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain
import Canon.Lemmas.FloerAnalysis.REG.Removal.GradientDecay
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Target
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Pieces
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Velocity

/-!
# Compactness for confined pairs

The holomorphic discs between common points of a confined pair have a common bound on their energy
and on each derivative.  So every sequence of discs between two points has a subsequence that
converges to a chain of non-constant holomorphic discs.

## Main results

* `SeidelSmith.IsConfinedPair.exists_isBoundedStrip`: the common bounds.
* `SeidelSmith.IsConfinedPair.exists_chain`: **compactness up to breaking**.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TorusChart (coordIm coordRe)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {θ : W → W →L[ℝ] ℝ}
  {gα gβ : W → ℝ} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- A tamed path is tamed near a common point of a straight pair. -/
theorem IsStraightPair.isTamedCorner (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hx : x ∈ Tα ∩ Tβ) :
    IsTamedCorner Tβ Tα (fun (_ : Unit) z => J z.1) x := by
  obtain ⟨G, Ω, κ, hα, hβ, hskew, hΩα, hΩβ, hκ, htame⟩ := hT.exists_straightening_inter hJ hx
  obtain ⟨hxs, hx0⟩ := chartAt_trans_symm_centre hα.mem hα.apply_zero
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 G.open_source 0 hα.mem
  refine ⟨(chartAt (Fin d → ℂ) x).trans G.symm, _, _, Ω, κ, r, hxs, hx0,
    isStraightened_chartAt_trans_symm hβ.contDiffOn hβ.contDiffOn_symm hβ.mem_iff,
    isStraightened_chartAt_trans_symm hα.contDiffOn hα.contDiffOn_symm hα.mem_iff,
    fun v => by linarith [hskew v v], fun v hv w hw => hΩβ v w hv hw,
    fun v hv w hw => hΩα v w hv hw, hκ, hr, fun v hv => ?_, fun _ z hz v hv w => ?_⟩
  · exact ⟨hball hv, by simpa using hα.target_subset (G.map_source (hball hv))⟩
  · refine (htame z.1 (Ioo_subset_Icc_self hz.1) v (hball hv) w).trans_eq ?_
    rw [← chartCoeff_chartAt_trans_symm (fun _ : Unit => J) () hα.target_subset hα.contDiffOn
      hα.contDiffOn_symm z (hball hv)]
    rfl

namespace IsConfinedPair

variable (h : IsConfinedPair Tα Tβ J e θ gα gβ K)

include h

/-- A confined pair is a target for compactness. -/
theorem isStripTarget : IsStripTarget (E := Fin d → ℂ) Tβ Tα e :=
  h.straight.isStripTarget h.isClosed_fst h.isClosed_snd h.finite_inter h.contMDiff
    h.isClosedEmbedding h.injective_mfderiv

/-- The strip forms of the discs are solutions in the compact set. -/
theorem isStripSolution (hu : IsDiscBetween Tα Tβ J x y u) :
    IsStripSolution Tβ Tα (fun z => J z.1) univ (stripForm u) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z ∈ K := by
  refine ⟨isStripSolution_stripForm h.tamedPath.1.1 hu.isWhitneyDisk hu.isHolomorphicDisk
    (h.straight.smooth_disc h.tamedPath hu.left_mem hu.right_mem hu.isWhitneyDisk
      hu.isHolomorphicDisk).1, fun z hz => ?_⟩
  have := h.mem_of_disc x hu.left_mem y hu.right_mem u hu.isWhitneyDisk hu.isHolomorphicDisk
    (StripPath.stripPoint (z.2, ⟨z.1, hz.1⟩))
  rwa [← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm] at this

/-- Near its ends the strip form of a disc is near the two points. -/
theorem eventually_dist_stripForm_lt (hu : IsWhitneyDisk Tα Tβ x y u) {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ t in atBot, ∀ s ∈ Icc (0 : ℝ) 1, dist (e (stripForm u (s, t))) (e x) < ε) ∧
      ∀ᶠ t in atTop, ∀ s ∈ Icc (0 : ℝ) 1, dist (e (stripForm u (s, t))) (e y) < ε := by
  have he := h.isClosedEmbedding.continuous
  obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu
    ((he.tendsto x) (ball_mem_nhds (e x) hε))
  obtain ⟨R', hR'⟩ := StripDisc.exists_mapsTo_halfStrip_top hu
    ((he.tendsto y) (ball_mem_nhds (e y) hε))
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_le_atBot (-R)] with t ht s hs
    simpa using hR (x := (s, -t)) ⟨hs, le_neg.1 ht⟩
  · filter_upwards [eventually_ge_atTop R'] with t ht s hs using hR' (x := (s, t)) ⟨hs, ht⟩

/-- All derivatives are bounded, uniformly in the discs. -/
theorem exists_deriv_bound : ∃ C : ℕ → ℝ, ∀ x y u, IsDiscBetween Tα Tβ J x y u →
    ∀ k : ℕ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖iteratedFDerivWithin ℝ k (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C k := by
  let ι := {v : ℝ × ℝ → X // IsStripSolution Tβ Tα (fun z => J z.1) univ v ∧
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ∈ K}
  choose C hC using exists_deriv_bound_of_small_energy (D := fun _ : ι => univ)
    (v := fun i : ι => i.1) h.isStripTarget
    ((h.straight.isStructureFamily (J := fun _ => J) (fun _ => h.tamedPath) h.tamedPath
      tendsto_const_nhds).comp fun _ : ι => 0) (fun i => i.2.1) h.isCompact
    (fun i z hz => i.2.2 z hz.2) (fun η hη => by
      obtain ⟨r, hr, hsm⟩ := exists_small_energy_of_solution h.contMDiff
        (h.contDiff_form.of_le (by simp)) h.tamedPath.1 h.isCompact h.taming_pos
        (h.contDiff_snd.of_le (WithTop.coe_le_coe.2 le_top))
        (h.contDiff_fst.of_le (WithTop.coe_le_coe.2 le_top))
        h.isPrimitiveOn_snd h.isPrimitiveOn_fst hη
      exact ⟨r, hr, fun i z hz s hs _ => hsm i.1 i.2.1 i.2.2 z hz s hs⟩) one_pos
  exact ⟨C, fun x y u hu k z hz => hC k ⟨_, h.isStripSolution hu⟩ z hz (subset_univ _)⟩

/-- **The discs are bounded strips**, with common bounds. -/
theorem exists_isBoundedStrip : ∃ A, 0 ≤ A ∧ ∃ C : ℕ → ℝ, ∀ x y u,
    IsDiscBetween Tα Tβ J x y u → IsBoundedStrip Tβ Tα e J A C (stripForm u) := by
  obtain ⟨C, hC⟩ := h.exists_deriv_bound
  obtain ⟨A, hA, hle⟩ := exists_dirichletIntegral_le_of_solution h.contMDiff
    (h.contDiff_form.of_le (by simp)) h.tamedPath.1 h.isCompact h.taming_pos
    (h.contDiff_snd.of_le (WithTop.coe_le_coe.2 le_top))
    (h.contDiff_fst.of_le (WithTop.coe_le_coe.2 le_top)) h.isPrimitiveOn_snd h.isPrimitiveOn_fst
  obtain ⟨B, hB⟩ := ((h.finite_inter.prod h.finite_inter).image fun a : X × X =>
    A * (gα (e a.2) - gβ (e a.2) - (gα (e a.1) - gβ (e a.1)))).bddAbove
  refine ⟨max B 0, le_max_right _ _, C, fun x y u hu => ⟨(h.isStripSolution hu).1, ?_, hC x y u hu⟩⟩
  refine (hle _ (h.isStripSolution hu).1 (h.isStripSolution hu).2 ⟨C 1, fun z hz => ?_⟩ (e x) (e y)
    (fun ε hε => (h.eventually_dist_stripForm_lt hu.isWhitneyDisk hε).1)
    fun ε hε => (h.eventually_dist_stripForm_lt hu.isWhitneyDisk hε).2).trans
      (ENNReal.ofReal_le_ofReal ((hB ?_).trans (le_max_left _ _)))
  · rw [← norm_iteratedFDerivWithin_one _ (uniqueDiffOn_Icc_prod_univ z hz)]
    exact hC x y u hu 1 z hz
  · exact mem_image_of_mem (fun a : X × X =>
      A * (gα (e a.2) - gβ (e a.2) - (gα (e a.1) - gβ (e a.1))))
      (show (x, y) ∈ (Tα ∩ Tβ) ×ˢ (Tα ∩ Tβ) from ⟨hu.left_mem, hu.right_mem⟩)

/-- **Compactness up to breaking.**  A sequence of discs between two points has a subsequence that
converges to a chain of non-constant discs between them. -/
theorem exists_chain [FiniteDimensional ℝ W] {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hu : ∀ n, IsDiscBetween Tα Tβ J x y (u n)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ (m : ℕ) (p : Fin (m + 1) → X)
      (v : Fin m → C(closedBall (0 : ℂ) 1, X)) (c : ℕ → Fin m → ℝ),
      p 0 = x ∧ p (Fin.last m) = y ∧
      (∀ i, IsDiscBetween Tα Tβ J (p i.castSucc) (p i.succ) (v i) ∧ ∃ z z', v i z ≠ v i z') ∧
      IsChainLimit (fun n z => e (stripForm (u (j n)) z)) m (e ∘ p)
        (fun i z => e (stripForm (v i) z)) c := by
  obtain ⟨A, hA, C, hAC⟩ := h.exists_isBoundedStrip
  have hJ : ∀ (a : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ b ∈ (chartAt (Fin d → ℂ) a).target, Tendsto (fun p : ℕ × (Fin d → ℂ) =>
        chartCoeff (chartAt (Fin d → ℂ) a) (fun z => J z.1) (z, p.2)) (atTop ×ˢ 𝓝 b)
        (𝓝 (chartCoeff (chartAt (Fin d → ℂ) a) (fun z => J z.1) (z, b))) := fun a z hz b hb =>
    (((continuousOn_chartCoeff_pathFamily (P := fun _ : Unit => J) continuous_const
      (fun _ => h.tamedPath.1) (IsManifold.chart_mem_maximalAtlas a) z.2).comp
        (f := fun b : Fin d → ℂ => ((), (z.1, b))) (by fun_prop)
        fun b hb => ⟨mem_univ _, hz.1, hb⟩).continuousAt
          ((chartAt (Fin d → ℂ) a).open_target.mem_nhds hb)).tendsto.comp tendsto_snd
  obtain ⟨σ, m, p, w, c, hσ, hlim, hp, hw⟩ := exists_subseq_isChainLimit_of_mem h.isStripTarget
    h.isCompact (J := fun _ => J) hJ h.tamedPath.1.1
    (fun a ha => h.straight.isTamedCorner h.tamedPath ha.symm) hA (fun n => hAC x y (u n) (hu n))
    (fun n => (h.isStripSolution (hu n)).2) (x := fun _ => x) (y := fun _ => y)
    (fun n => (hu n).left_mem.symm) (fun n => (hu n).right_mem.symm)
    (fun n ε hε => (eventually_atBot.1
      (h.eventually_dist_stripForm_lt (hu n).isWhitneyDisk hε).1).imp' Neg.neg fun R hR z hz =>
        hR z.2 (by simpa using hz.2) z.1 hz.1)
    fun n ε hε => (eventually_atTop.1
      (h.eventually_dist_stripForm_lt (hu n).isWhitneyDisk hε).2).imp fun R hR z hz =>
        hR z.2 hz.2 z.1 hz.1
  obtain ⟨j, hj, m, p, v, c, hp, hx, hy, hv, hlim⟩ := HasChainSubseq.exists_discs
    ⟨σ, m, p, w, c, hσ, fun j => (hp j).symm, hw, hlim⟩ h.isClosedEmbedding.isEmbedding
    h.tamedPath.1 fun n => (hu n).isWhitneyDisk
  refine ⟨j, hj, m, p, v, c, hx, hy, fun i => ⟨?_, (hv i).2⟩, hlim⟩
  obtain ⟨-, -, hW, -, hhol⟩ := (hv i).1
  exact ⟨hp _, hp _, hW, hhol⟩

end IsConfinedPair

end SeidelSmith
