/-
Uniform bounds for the coefficients of the equation of a twisted map.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Twist

/-!
# Bounds for pulled back structures

For a compact family of paths of structures the coefficients in a chart of the paths pulled back by
a twist have bounded derivatives of all orders on compact sets, and so has the drift.

## Main results

* `BorderedFloer.Isotopy.Twist.hasUniformDerivBounds_pullCoeff`,
  `BorderedFloer.Isotopy.Twist.hasUniformDerivBounds_driftCoeff`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

/-- Bounds on small pieces of a compact set give bounds on the set. -/
theorem hasUniformDerivBounds_of_pieces {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ι → X → Y} {K : Set X} (hK : IsCompact K)
    (h : ∀ p ∈ K, ∃ ρ > 0, HasUniformDerivBounds ⊤ f (K ∩ closedBall p ρ)) :
    HasUniformDerivBounds ⊤ f K := by
  choose ρ hρ hb using h
  have hloc : ∀ (p : X) (hp : p ∈ K),
      K ∩ ball p (ρ p hp) = K ∩ closedBall p (ρ p hp) ∩ ball p (ρ p hp) := fun p hp => by
    rw [inter_assoc, inter_eq_self_of_subset_right ball_subset_closedBall]
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun p : K => ball (p : X) (ρ p p.2))
    (fun _ => isOpen_ball) fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, mem_ball_self (hρ _ _)⟩
  refine ⟨fun i => contDiffOn_of_locally_contDiffOn fun q hq =>
    ⟨ball q (ρ q hq), isOpen_ball, mem_ball_self (hρ _ _), ?_⟩, fun k hk => ?_⟩
  · rw [hloc]
    exact ((hb q hq).1 i).mono inter_subset_left
  · choose C hC using fun p : K => (hb p p.2).2 k hk
    refine ⟨∑ p ∈ s, |C p|, fun i q hq => ?_⟩
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hs hq)
    rw [← iteratedFDerivWithin_inter_open isOpen_ball hqp, hloc p p.2,
      iteratedFDerivWithin_inter_open isOpen_ball hqp]
    exact (hC p i q ⟨hq, ball_subset_closedBall hqp⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) hp))

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

namespace Twist

variable (T : Twist H) {φ : OpenPartialHomeomorph H.Surface ℂ}

/-- The drift has bounded derivatives on compact sets. -/
theorem hasUniformDerivBounds_driftCoeff {ι : Type*}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hu : UniqueDiffOn ℝ K) (hsub : K ⊆ univ ×ˢ φ.target) :
    HasUniformDerivBounds ⊤ (fun _ : ι => T.driftCoeff φ) K :=
  .of_contDiffOn_isCompact (T.contDiffOn_driftCoeff hφ)
    (uniqueDiffOn_univ.prod φ.open_target.uniqueDiffOn) hK hsub Subset.rfl hu

/-- **The pulled back structures have bounded derivatives** on compact convex sets, uniformly for a
compact family of paths. -/
theorem hasUniformDerivBounds_pullCoeff {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {P : ι → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hP : Continuous P)
    (hac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, ℂ) (P i))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) {K : Set (ℂ × (ℝ × ℂ))}
    (hK : IsCompact K) (hc : Convex ℝ K) (hne : (interior K).Nonempty)
    (hsub : K ⊆ univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target)) :
    HasUniformDerivBounds ⊤ (fun i => T.pullCoeff φ (P i)) K := by
  refine hasUniformDerivBounds_of_pieces hK fun p hp => ?_
  have hfam : IsStructureFamily (∅ : Set H.Surface) (∅ : Set H.Surface) (pathFamily P) :=
    isStructureFamily_pathFamily hP hac
      (fun φ L h i y hy hyL => absurd ((h.2 _ (φ.map_target hy)).2 (by rwa [φ.right_inv hy]))
        (notMem_empty _))
      fun φ L h i y hy hyL => absurd ((h.2 _ (φ.map_target hy)).2 (by rwa [φ.right_inv hy]))
        (notMem_empty _)
  set x₀ := T p.1 (φ.symm p.2.2)
  set ψ := chartAt ℂ x₀
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) x₀
  have hL : ContDiff ℝ ∞ fun q : ℂ × (ℝ × ℂ) => (q.1, q.2.2) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hmem : (p.1, p.2.2) ∈ T.readingDomain φ ψ := ⟨(hsub hp).2.2, mem_chart_source ℂ x₀⟩
  set g : ℂ × (ℝ × ℂ) → ℂ := fun q => T.reading φ ψ (q.1, q.2.2)
  set O : Set (ℂ × (ℝ × ℂ)) := (fun q => (q.1, q.2.2)) ⁻¹' T.readingDomain φ ψ
  have hO : IsOpen O := (T.isOpen_readingDomain φ ψ).preimage hL.continuous
  have hg : ContDiffOn ℝ ∞ g O := (T.contDiffOn_reading hφ hψ).comp hL.contDiffOn fun q hq => hq
  obtain ⟨σ, hσ, hσs⟩ := nhds_basis_closedBall.mem_iff.1
    (ψ.open_target.mem_nhds (show g p ∈ ψ.target from ψ.map_source hmem.2))
  obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem (hO.mem_nhds hmem)
    ((hg.continuousOn.continuousAt (hO.mem_nhds hmem)).preimage_mem_nhds (closedBall_mem_nhds _ hσ)))
  refine ⟨ρ, hρ, ?_⟩
  set B := K ∩ closedBall p ρ
  have hBc : IsCompact B := hK.inter_right isClosed_closedBall
  have hBO : B ⊆ O := fun q hq => (hρs hq.2).1
  have hBu : UniqueDiffOn ℝ B := by
    refine uniqueDiffOn_convex (hc.inter (convex_closedBall p ρ)) ?_
    obtain ⟨q, hq, hqp⟩ := mem_closure_iff_nhds.1 (hc.closure_interior_eq_closure_of_nonempty_interior
      hne ▸ subset_closure hp) (ball p ρ) (ball_mem_nhds p hρ)
    exact ⟨q, interior_maximal (inter_subset_inter interior_subset ball_subset_closedBall)
      (isOpen_interior.inter isOpen_ball) ⟨hqp, hq⟩⟩
  have hin : HasUniformDerivBounds ⊤ (fun (_ : ι) q => (((q.2.1, 0) : ℝ × ℝ), g q)) B :=
    .of_contDiffOn_isCompact (((contDiff_fst.comp contDiff_snd).prodMk
      contDiff_const).contDiffOn.prodMk hg) hO.uniqueDiffOn hBc hBO Subset.rfl hBu
  have hconj : HasUniformDerivBounds ⊤ (fun (_ : ι) q => T.conjugation φ ψ (q.1, q.2.2)) B :=
    .of_contDiffOn_isCompact ((T.contDiffOn_conjugation hφ hψ).comp hL.contDiffOn fun q hq => hq)
      hO.uniqueDiffOn hBc hBO Subset.rfl hBu
  have hball : UniqueDiffOn ℝ (closedBall (g p) σ) := uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨g p, ball_subset_interior_closedBall (mem_ball_self hσ)⟩
  have hout := (hfam.bounded ψ hψ (g p) σ hσ hσs).comp hin
    (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).prod hball) hBu
    fun i q hq => ⟨⟨(hsub hq.1).2.1, trivial⟩, (hρs hq.2).2⟩
  exact (hconj.clm_apply hout hBu).congr fun i q hq => T.pullCoeff_eq hφ hψ (P i) (hBO hq)

end Twist

end BorderedFloer.Isotopy
