/-
Pieces of configurations of a closed manifold, each away from a point at infinity of its own.
-/
import Canon.Lemmas.Manifold.StandardFraming.Existence
import Canon.Lemmas.Manifold3.KKT.Stokes.GlobalSum

/-!
# Pieces inside given neighbourhoods

Every configuration of a closed three-manifold has a point outside its places.  With a
parametrisation about such a point as the one at infinity, finitely many small pieces carry
weights adding up to one, none has a place at its point at infinity, and the balls about the
places lie in given neighbourhoods, such as the domains of parallel sections.

## Main results

* `Gauge.AxelrodSinger.exists_endParametrisation_apart`
* `Gauge.AxelrodSinger.exists_pieces_within`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi Jacobi.PointClusters Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger

open Manifold3.KKT (pieceBox pieceMap IsPieceSupported IsSmoothOnTuples isRadius_mono)

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Nonempty M]
  (o : Manifold.Orientation (𝓡 3) M)

omit [T2Space M] in
/-- A parametrisation about a point outside finitely many given ones. -/
theorem exists_endParametrisation_apart {s : Set M} (hs : s.Finite) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → M, IsEndParametrisation o f ∧ f 0 ∉ s := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hinf : ((extChartAt (𝓡 3) x).target).Infinite :=
    infinite_of_mem_nhds _ (extChartAt_target_mem_nhds (I := 𝓡 3) x)
  obtain ⟨y, -, hy⟩ := ((hinf.image (extChartAt (𝓡 3) x).symm.injOn).sdiff hs).nonempty
  obtain ⟨f, hf, hi, hf0, -, hfo⟩ := exists_endChart_subset o isOpen_univ (mem_univ y)
  exact ⟨f, ⟨hf.isLocalDiffeomorphOn _, hi.injOn, fun w _ => hfo w⟩, hf0 ▸ hy⟩

variable [CompactSpace M]

/-- **Small pieces inside given neighbourhoods, apart from their points at infinity.** -/
theorem exists_pieces_within (O : (Fin m → M) → Fin m → Set M)
    (hO : ∀ x v, O x v ∈ 𝓝 (x v)) :
    ∃ (N : ℕ) (f : Fin N → EuclideanSpace ℝ (Fin 3) → M) (z : Fin N → Fin m → M)
      (ε : Fin N → ℝ) (ρ : Fin N → (Fin m → M) → ℝ),
      (∀ k, IsEndParametrisation o (f k) ∧ IsRadius (f k) 1 (z k) (ε k) ∧ ε k ≤ 1 / 2) ∧
      (∀ k v, z k v ≠ f k 0) ∧
      (∀ k v, ∀ u ∈ Metric.closedBall (placeCentre (f k) (z k v)) (ε k),
        placeMap (f k) (z k v) u ∈ O (z k) v) ∧
      (∀ x, ∑ k, ρ k x = 1) ∧ (∀ k, IsSmoothOnTuples (ρ k)) ∧
      ∀ k, IsPieceSupported (f k) (z k) (ε k) (ρ k) := by
  classical
  have hloc : ∀ p : Fin m → M, ∃ (f : EuclideanSpace ℝ (Fin 3) → M) (ε : ℝ)
      (g : ∀ v, SmoothBumpFunction (𝓡 3) (p v)),
      IsEndParametrisation o f ∧ IsRadius f 1 p ε ∧ ε ≤ 1 / 2 ∧ (∀ v, p v ≠ f 0) ∧
      (∀ v, ∀ u ∈ Metric.closedBall (placeCentre f (p v)) ε, placeMap f (p v) u ∈ O p v) ∧
      ∀ v, tsupport (g v) ⊆ placeMap f (p v) '' Metric.ball (placeCentre f (p v)) (ε / 2) := by
    intro p
    obtain ⟨f, hf, hfp⟩ := exists_endParametrisation_apart o (finite_range p)
    obtain ⟨ε, hε, hεh, hεO⟩ := exists_isRadius (z := p) hf one_pos (O p) (hO p)
    choose g hg using fun v => (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) (p v)).mem_iff.1
      ((placeMap_nhds hf (p v)).2.2 _ (Metric.ball_mem_nhds _ (half_pos hε.pos)))
    exact ⟨f, ε, g, hf, hε, hεh, fun v h => hfp ⟨v, h⟩, hεO, fun v => (hg v).2⟩
  choose f ε g hf hε hεh hne hin hg using hloc
  let ψ : (Fin m → M) → (Fin m → M) → ℝ := fun p x => ∏ v, g p v (x v)
  have hψc : ∀ p, Continuous (ψ p) := fun p =>
    continuous_finsetProd _ fun v _ => (g p v).continuous.comp (continuous_apply v)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p => {x | 0 < ψ p x})
    (fun p => isOpen_lt continuous_const (hψc p)) fun x _ => mem_iUnion.2 ⟨x, by
      show 0 < ∏ v, g x v (x v)
      exact Finset.prod_pos fun v _ => by rw [(g x v).eq_one]; exact one_pos⟩
  let p : Fin t.card → Fin m → M := fun k => (t.equivFin.symm k).1
  let S : (Fin m → M) → ℝ := fun x => ∑ k, ψ (p k) x
  have hS : ∀ x, 0 < S x := fun x => by
    obtain ⟨q, hq, hqx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    refine Finset.sum_pos' (fun k _ => Finset.prod_nonneg fun v _ => (g (p k) v).nonneg)
      ⟨t.equivFin ⟨q, hq⟩, Finset.mem_univ _, ?_⟩
    simpa [p] using hqx
  refine ⟨t.card, fun k => f (p k), p, fun k => ε (p k), fun k x => ψ (p k) x / S x,
    fun k => ⟨hf _, hε _, hεh _⟩, fun k => hne _, fun k => hin _, fun x => ?_,
    fun k {Q} _ _ h q hh => ?_, fun k => ?_⟩
  · rw [← Finset.sum_div, div_self (hS x).ne']
  · have hsm : ∀ j, ContDiffAt ℝ ∞ (fun q => ψ (p j) (h q)) q := fun j =>
      contDiffAt_prod fun v _ => contMDiffAt_iff_contDiffAt.1
        ((g (p j) v).contMDiff.contMDiffAt.comp q (hh v))
    exact (hsm k).div (ContDiffAt.sum fun j _ => hsm j) (hS _).ne'
  · refine ⟨univ.pi fun v => Metric.closedBall (placeCentre (f (p k)) (p k v)) (ε (p k) / 2),
      isCompact_univ_pi fun v => isCompact_closedBall _ _,
      Set.pi_mono fun v _ => Metric.closedBall_subset_ball (half_lt_self (hε _).pos),
      fun x hx => ?_⟩
    dsimp only
    rw [show ψ (p k) x = 0 from ?_, zero_div]
    by_contra hne
    have hv : ∀ v, x v ∈ placeMap (f (p k)) (p k v) ''
        Metric.ball (placeCentre (f (p k)) (p k v)) (ε (p k) / 2) := fun v =>
      hg _ v (subset_tsupport _ fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ v) h0))
    choose w hw hwx using hv
    exact hx ⟨w, fun v _ => Metric.ball_subset_closedBall (hw v), funext hwx⟩

end Gauge.AxelrodSinger

end
