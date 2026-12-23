/-
The complement of the upper circles of a diagram of the torus has no cohomology of its own.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Fill
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Loops
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel
import Canon.Lemmas.FloerAnalysis.MOV.StarPotential
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Sutured.Slides.PotentialExtension

/-!
# Potentials off a system of circles

A surface of genus `n` cut along a system of `n` circles is a plane with punctures, and near a
puncture it lies near a circle.  So a local cocycle with a potential on each circle has one on
the complement of the circles.

## Main results

* `FloerTheory.BorderedUniqueness.killed_compl_of_isSystem`: potentials off a system.
* `FloerTheory.BorderedUniqueness.killed_compl_betaSet`: potentials off the β-circles.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function BorderedFloer FloerAnalysis FloerAnalysis.MOV

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {G : Type*} [Group G]

/-- A local cocycle with a potential on each circle of a system of a surface of genus `n` with `n`
circles has one off the circles. -/
theorem killed_compl_of_isSystem {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {n : ℕ} (hn : 0 < n) {avoid : Set X}
    {γ : Fin n → Circle → X} (hX : Surface.IsOfType X n 0 0) (hγ : IsSystem avoid γ)
    {φ : X → X → G} (hφ : IsLocalCocycle φ) (h : ∀ i, Killed φ (range (γ i))) :
    Killed φ (⋃ i, range (γ i))ᶜ := by
  classical
  obtain ⟨e, -, -, hmodel⟩ := exists_planeModel hX hγ
  obtain ⟨E⟩ : Nonempty (Fin n × Bool ≃ Option (Fin (2 * n - 1))) :=
    ⟨Fintype.equivOfCardEq (by simp; omega)⟩
  obtain ⟨f, g, δ, hf, hg, hinv, hfA, hgA, hδ, -, hend, -⟩ := hmodel E
  have hc : ∀ i, IsCompact (range (γ i)) := fun i =>
    isCompact_range (hγ.isSmoothEmbedding i).isEmbedding.continuous
  obtain ⟨N, hN, hKN, k, hk⟩ := (Killed.iUnion (fun i => (hc i).isClosed) hγ.disjoint
    h).exists_isOpen
    hφ (isCompact_iUnion hc)
  set P : Set ℂ := range fun l : Fin (2 * n - 1) => ((l : ℕ) : ℂ)
  -- near a puncture the model is near the circle at it
  have hnear : ∀ p ∈ P, ∃ r > 0, r ≤ 1 / 2 ∧ ∀ z ∈ ball p r, z ≠ p → f z ∈ N := by
    rintro _ ⟨l, rfl⟩
    obtain ⟨⟨i, b⟩, hib⟩ := E.surjective (some l)
    obtain ⟨-, A, hA, hAr⟩ := hend i b l hib
    have hopen : IsOpen (unitAnnulus δ ∩ A ⁻¹' N) :=
      hA.contMDiffOn.continuousOn.isOpen_inter_preimage (isOpen_unitAnnulus δ) hN
    have hsub : sphere (0 : ℂ) 1 ⊆ unitAnnulus δ ∩ A ⁻¹' N := fun z hz => by
      refine ⟨?_, hKN (mem_iUnion.2 ⟨i, hAr.subset (mem_image_of_mem A hz)⟩)⟩
      show |‖z‖ - 1| < δ
      rw [mem_sphere_zero_iff_norm.1 hz]
      simpa using hδ
    obtain ⟨ε, hε, hεN⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hopen hsub
    refine ⟨min ε (1 / 2), lt_min hε one_half_pos, min_le_right _ _, fun z hz hne => ?_⟩
    set w : ℂ := z - ((l : ℕ) : ℂ) with hw
    have hw0 : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hwε : ‖w‖ < ε := (mem_ball_iff_norm.1 hz).trans_le (min_le_left _ _)
    -- the point of the annulus over `z`
    set ζ : ℂ := ((1 + ‖w‖) / ‖w‖ : ℝ) • w
    have hnorm : ‖ζ‖ = 1 + ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw0.ne']
    have hdist : ζ ∈ thickening ε (sphere (0 : ℂ) 1) := by
      refine mem_thickening_iff.2 ⟨(‖w‖⁻¹ : ℝ) • w, mem_sphere_zero_iff_norm.2 ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hw0.ne']
      · rw [dist_eq_norm, ← sub_smul, norm_smul,
          show (1 + ‖w‖) / ‖w‖ - ‖w‖⁻¹ = 1 by field_simp; ring]
        simpa using hwε
    have hmem : A ζ ∈ N := (hεN hdist).2
    rw [hA.eq ζ (hεN hdist).1 (by linarith [hnorm]), radialMap, hnorm] at hmem
    convert hmem using 2
    rw [smul_smul, show (1 + ‖w‖ - 1 + 0) / (1 + ‖w‖) * ((1 + ‖w‖) / ‖w‖) = 1 by field_simp; ring,
      one_smul, hw, add_sub_cancel]
  choose! r hr hr' hrN using hnear
  have hdisj : P.PairwiseDisjoint fun p => ball p (r p) := by
    rintro _ ⟨l, rfl⟩ _ ⟨l', rfl⟩ hne
    refine ball_disjoint_ball ((add_le_add (hr' _ ⟨l, rfl⟩) (hr' _ ⟨l', rfl⟩)).trans ?_)
    rw [Complex.dist_eq, show ((l : ℕ) : ℂ) - ((l' : ℕ) : ℂ) = (((l : ℤ) - (l' : ℤ) : ℤ) : ℂ) by
      push_cast; ring, Complex.norm_intCast]
    have h1 : (l : ℤ) - (l' : ℤ) ≠ 0 := fun h0 =>
      hne (congrArg (fun n : ℕ => (n : ℂ)) (show (l : ℕ) = (l' : ℕ) by omega))
    norm_num
    exact_mod_cast Int.one_le_abs h1
  have hO : IsOpen Pᶜ := (finite_range _).isClosed.isOpen_compl
  obtain ⟨u, hu⟩ := exists_potential_punctured hφ (Ω := univ) isOpen_univ
    (convex_univ.starConvex (mem_univ (0 : ℂ))) (finite_range _) (g := f)
    (hf.continuousOn.mono fun z hz => hz.2) hr hdisj (κ := fun _ z => k (f z))
    fun p hp a ha hap => by
      have haP : a ∈ Pᶜ := fun h => hap
        (hdisj.elim h hp (not_disjoint_iff.2 ⟨a, mem_ball_self (hr _ h), ha⟩))
      exact (hf.continuousOn.continuousAt (hO.mem_nhds haP)).eventually
        (hk _ (hrN p hp a ha hap))
  refine ⟨u ∘ g, fun x hx => ?_⟩
  have hxo : (⋃ i, range (γ i))ᶜ ∈ 𝓝 x :=
    (isClosed_iUnion_of_finite fun i => (hc i).isClosed).isOpen_compl.mem_nhds hx
  refine nhdsWithin_le_nhds ?_
  filter_upwards [(hg.continuousOn.continuousAt hxo).eventually (hu (g x) ⟨mem_univ _, hgA hx⟩),
    hxo] with y hy hyo
  rwa [hinv.2 hx, hinv.2 hyo] at hy

variable (H : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle)

/-- The β-circles of a diagram of the torus are a system. -/
theorem isSystem_upperCircles : IsSystem ∅ (upperCircles H) where
  isSmoothEmbedding j := (H.circle_spec.1 _).1
  disjoint _ _ h := H.circle_spec.2.2.1 ((finCongr (add_comm H.alphaCount 1)).injective.ne h)
  disjoint_avoid _ := disjoint_empty _
  isPreconnected_compl := by
    rw [iUnion_range_upperCircles]
    exact Strips.isPreconnected_compl_betaSet H

/-- The surface of a diagram of the torus has genus one more than the number of its α-circles. -/
theorem isOfType_surface : Surface.IsOfType H.Surface (H.alphaCount + 1) 0 0 := by
  obtain ⟨h₀⟩ := H.genus_spec
  obtain ⟨h₁⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard (1 + H.alphaCount)
  rw [add_comm H.alphaCount 1]
  exact Surface.isOfType_of_homeomorph_standard (h₀.trans h₁)

/-- **A local cocycle with a potential on each β-circle has one off the β-circles.** -/
theorem killed_compl_betaSet {φ : H.Surface → H.Surface → G} (hφ : IsLocalCocycle φ)
    (h : ∀ j, Killed φ (range (upperCircles H j))) : Killed φ H.betaSetᶜ := by
  rw [← iUnion_range_upperCircles]
  exact killed_compl_of_isSystem (Nat.succ_pos _) (isOfType_surface H) (isSystem_upperCircles H)
    hφ h

end FloerTheory.BorderedUniqueness

end
