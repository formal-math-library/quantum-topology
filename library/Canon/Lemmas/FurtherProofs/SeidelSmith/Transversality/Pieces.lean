/-
The pieces of discs form compact families over tamed paths.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.TR.PiecesFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting

/-!
# Compactness of the pieces

The discs of tamed paths in one piece have their values at a bounded distance from the common
points of the two subsets.  When the manifold is a closed subset of a Euclidean space these values
lie in a compact set, so the pieces are compact families without compactness of the manifold.

## Main results

* `SeidelSmith.IsStraightPair.eq_zero_of_mem_fst`, `_snd`: the subsets are totally real.
* `SeidelSmith.IsStraightPair.isSeqCompactFamily_pieceSet`: the pieces are compact families.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The values of a disc in a piece are at a bounded distance from its ends. -/
theorem mem_closedBall_of_isPieceDisk {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : X → W} {x y : X} {K : ℝ} (hK : 0 < K) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsPieceDisk e x y K u) {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    e (stripForm u z) ∈ closedBall (0 : W) (K + ‖e x‖ + ‖e y‖) := by
  have hle : ∀ (a : ℝ) (w : W), a ≤ 0 → dist (e (stripForm u z)) w ≤ K * Real.exp (a / K) →
      ‖e (stripForm u z)‖ ≤ K + ‖w‖ := fun a w ha h => by
    have h1 : K * Real.exp (a / K) ≤ K :=
      mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ha hK.le))
    have h2 := norm_le_norm_add_norm_sub' (e (stripForm u z)) w
    rw [dist_eq_norm] at h
    linarith
  rw [mem_closedBall_zero_iff]
  rcases le_total z.2 0 with h | h
  · linarith [hle z.2 _ h (hu.dist_left_le z ⟨hz.1, h⟩), norm_nonneg (e y)]
  · linarith [hle (-z.2) _ (neg_nonpos.2 h) (hu.dist_right_le z ⟨hz.1, h⟩), norm_nonneg (e x)]

namespace IsStraightPair

variable (hT : IsStraightPair (d := d) Tα Tβ)

include hT

/-- A subspace that straightens the first subset is totally real for a tamed path. -/
theorem eq_zero_of_mem_fst (hJ : IsTamedPath Tα Tβ J) {φ : OpenPartialHomeomorph X (Fin d → ℂ)}
    {L : Submodule ℝ (Fin d → ℂ)} (hφ : IsStraightened φ L Tα) {y : Fin d → ℂ}
    (hy : y ∈ φ.target) (hyL : y ∈ L) {v : Fin d → ℂ} (hv : v ∈ L)
    (hm : chartCoeff φ (fun z => J z.1) ((1, 0), y) v ∈ L) : v = 0 := by
  obtain ⟨G, hG⟩ := hT.exists_straightening_fst hJ
    ((hφ.2 _ (φ.map_target hy)).2 (by rwa [φ.right_inv hy]))
  exact TorusChart.IsStraightening.eq_zero_of_chartCoeff_mem (J := fun _ : Unit => J) (i := ())
    hφ hy hG hyL ⟨zero_le_one, le_rfl⟩ hv hm

/-- A subspace that straightens the second subset is totally real for a tamed path. -/
theorem eq_zero_of_mem_snd (hJ : IsTamedPath Tα Tβ J) {φ : OpenPartialHomeomorph X (Fin d → ℂ)}
    {L : Submodule ℝ (Fin d → ℂ)} (hφ : IsStraightened φ L Tβ) {y : Fin d → ℂ}
    (hy : y ∈ φ.target) (hyL : y ∈ L) {v : Fin d → ℂ} (hv : v ∈ L)
    (hm : chartCoeff φ (fun z => J z.1) ((0, 0), y) v ∈ L) : v = 0 := by
  obtain ⟨G, hG⟩ := hT.exists_straightening_snd hJ
    ((hφ.2 _ (φ.map_target hy)).2 (by rwa [φ.right_inv hy]))
  exact TorusChart.IsStraightening.eq_zero_of_chartCoeff_mem (J := fun _ : Unit => J) (i := ())
    hφ hy hG hyL ⟨le_rfl, zero_le_one⟩ hv hm

/-- Tamed paths that converge form, with their limit, a family of structures for compactness. -/
theorem isStructureFamily {J : ℕ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : ∀ n, IsTamedPath Tα Tβ (J n))
    (hJ' : IsTamedPath Tα Tβ J') (hlim : Tendsto J atTop (𝓝 J')) :
    IsStructureFamily Tβ Tα (pathFamily J) := by
  set P : OnePoint ℕ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun i => i.elim J' J
  have hP : ∀ i, IsTamedPath Tα Tβ (P i) := fun i => by
    cases i with
    | infty => exact hJ'
    | coe n => exact hJ n
  have hfam : IsStructureFamily Tβ Tα (pathFamily P) :=
    isStructureFamily_pathFamily ((OnePoint.continuous_iff_from_nat _).2 hlim) (fun i => (hP i).1)
      (fun φ L hφ i y hy hyL v hv hm => hT.eq_zero_of_mem_snd (hP i) hφ hy hyL hv hm)
      fun φ L hφ i y hy hyL v hv hm => hT.eq_zero_of_mem_fst (hP i) hφ hy hyL hv hm
  exact ⟨fun n => hfam.sq_apply (n : OnePoint ℕ),
    fun φ hφ y r hr hsub => ⟨fun n => (hfam.bounded φ hφ y r hr hsub).1 (n : OnePoint ℕ),
      fun k hk => ((hfam.bounded φ hφ y r hr hsub).2 k hk).imp
        fun C hC n => hC (n : OnePoint ℕ)⟩,
    fun φ L hφ M hM hMc => (hfam.totallyReal_zero φ L hφ M hM hMc).imp
      fun c hc n => hc (n : OnePoint ℕ),
    fun φ L hφ M hM hMc => (hfam.totallyReal_one φ L hφ M hM hMc).imp
      fun c hc n => hc (n : OnePoint ℕ)⟩

/-- **The pieces form a compact family** over tamed paths. -/
theorem isSeqCompactFamily_pieceSet {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : X → W} (T : IsStripTarget (E := Fin d → ℂ) Tβ Tα e)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J) {K : ℝ}
    (hK : 0 < K) :
    TR.IsSeqCompactFamily fun J : 𝒥 =>
      pieceSet Tα Tβ e K (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) := by
  intro J J' hlim u hu
  choose x hx y hy hW hhol hsm hp using hu
  have : Finite (↥(Tα ∩ Tβ)) := (inter_comm Tα Tβ ▸ T.finite_inter :).to_subtype
  obtain ⟨⟨a, b⟩, hab⟩ : ∃ q : ↥(Tα ∩ Tβ) × ↥(Tα ∩ Tβ),
      ∃ᶠ n in atTop, x n = q.1 ∧ y n = q.2 := by
    by_contra h
    simp only [not_exists, not_frequently] at h
    obtain ⟨n, hn⟩ := (eventually_all.2 h).exists
    exact hn (⟨x n, hx n⟩, ⟨y n, hy n⟩) ⟨rfl, rfl⟩
  obtain ⟨σ, hσ, hσab⟩ := extraction_of_frequently_atTop hab
  have hlim' : Tendsto (fun n => (J (σ n)).1) atTop (𝓝 J'.1) :=
    (tendsto_subtype_rng.1 hlim).comp hσ.tendsto_atTop
  have hJt : ∀ n, IsTamedPath Tα Tβ (J (σ n)).1 := fun n => h𝒥 _ (J (σ n)).2
  have hW' : ∀ n, IsWhitneyDisk Tα Tβ (a : X) b (u (σ n)) := fun n =>
    (hσab n).1 ▸ (hσab n).2 ▸ hW (σ n)
  have hp' : ∀ n, IsPieceDisk e (a : X) b K (u (σ n)) := fun n =>
    (hσab n).1 ▸ (hσab n).2 ▸ hp (σ n)
  have hsol : ∀ n, IsStripSolution Tβ Tα (pathFamily (fun n => (J (σ n)).1) n) univ
      (stripForm (u (σ n))) := fun n =>
    isStripSolution_stripForm (hJt n).1.1 (hW' n) (hhol _) (hsm _)
  have : ProperSpace W := FiniteDimensional.proper_real W
  have hbd : ∀ k : ℕ, ∃ C, ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖iteratedFDerivWithin ℝ k (e ∘ stripForm (u (σ n))) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C :=
    exists_deriv_bound_of_gradient_bound T
      (hT.isStructureFamily hJt (h𝒥 _ J'.2) hlim') hsol
      (T.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 (K + ‖e a‖ + ‖e b‖)))
      (fun n z hz => mem_closedBall_of_isPieceDisk hK (hp' n) hz)
      (G := K) fun n z hz => ((hp' n).norm_fderiv_le z hz).trans
        (mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (abs_nonneg _)) hK.le)))
  obtain ⟨ψ, v, hψ, hv, hvW, hvh, hvs, hvp, -⟩ := exists_subseq_pieceDisk T a.2 b.2 hK
    (J := fun n => (J (σ n)).1) (fun n => (hJt n).1) (h𝒥 _ J'.2).1 hlim' hW'
    (fun n => hhol (σ n)) (fun n => hsm (σ n)) hp'
    fun z hz => ⟨1, one_pos, fun k => (hbd k).imp fun C hC => Eventually.of_forall
      fun n p hp => hC n p hp.1⟩
  exact ⟨σ ∘ ψ, v, hσ.comp hψ, ⟨a, a.2, b, b.2, hvW, hvh, hvs, hvp⟩, hv⟩

end IsStraightPair

end SeidelSmith
