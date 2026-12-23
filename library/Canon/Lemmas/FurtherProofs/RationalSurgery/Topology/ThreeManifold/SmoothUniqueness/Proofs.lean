/-
Uniqueness of smooth structures on 3-manifolds: proof.
-/
import Canon.Bridge.Proofs.Heegaard.SideBicollar
import Canon.Lemmas.Topology.SupportedHomotopicId

/-!
# Uniqueness of smooth structures on 3-manifolds: proof

A homeomorphism of smooth three-manifolds is made regular on one compact piece by composing it
with a homeomorphism supported near the piece, the handles being straightened in finitely many
balls.  A second countable manifold is covered by the compact shells of an exhaustion.  Shells
three steps apart have disjoint neighbourhoods, so each of the three classes of shells is treated
at once, and after three steps the homeomorphism is a local diffeomorphism everywhere.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Pointwise

namespace FurtherProofs.RationalSurgery.Manifold3.SmoothUniqueness

open Canon.Smoothing

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- About every point of an open set there is an open embedding of space which is a local
diffeomorphism and carries the closed unit ball into the open set. -/
theorem exists_parametrization_mapsTo {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ ι : E3 → M, IsOpenEmbedding ι ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι ∧ ι 0 = x ∧
      MapsTo ι (closedBall 0 1) U := by
  obtain ⟨ι, hι, hιd, rfl⟩ := exists_isOpenEmbedding_apply_zero x
  obtain ⟨s, hs, hsU⟩ := nhds_basis_closedBall.mem_iff.1
    ((hU.preimage hι.continuous).mem_nhds (show (0 : E3) ∈ ι ⁻¹' U from hx))
  let L : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne')
  refine ⟨ι ∘ L, hι.comp L.toHomeomorph.isOpenEmbedding,
    fun y => (L.toDiffeomorph.isLocalDiffeomorph y).comp (K := 𝓡 3) (P := M) (hιd _),
    by simp, fun y hy => hsU ?_⟩
  have hy' : ‖y‖ ≤ 1 := by simpa using hy
  rw [mem_closedBall, dist_zero_right, show L y = s • y from rfl, norm_smul,
    Real.norm_of_nonneg hs.le]
  exact mul_le_of_le_one_right hs.le hy'

variable [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A homeomorphism that rests outside the closed unit ball of a parametrisation is homotopic to
the identity. -/
theorem homotopic_id_of_eq_id_off_ball {ι : E3 → M} (hι : IsOpenEmbedding ι) (T : M ≃ₜ M)
    (hT : ∀ p ∉ ι '' closedBall 0 1, T p = p) :
    (T : C(M, M)).Homotopic (ContinuousMap.id M) :=
  (hι.toOpenPartialHomeomorph ι).symm.homotopic_id_of_supported (isCompact_closedBall _ _)
    (convex_closedBall 0 1) (by simp) T fun x hx => hT x fun h => hx (by simpa using h)

/-- A homeomorphism regular on a closed set is made regular on a compact set as well by composing
it with a homeomorphism that is homotopic to the identity, fixes the closed set and is supported in
a compact part of a given open neighbourhood of the compact set. -/
theorem exists_regular_on_compact (G : M ≃ₜ N) {P : Set M} (hP : IsClosed P)
    (hPr : P ⊆ regularSet G) {R U : Set M} (hR : IsCompact R) (hU : IsOpen U) (hRU : R ⊆ U) :
    ∃ (T : M ≃ₜ M) (C : Set M), IsCompact C ∧ C ⊆ U ∧ (∀ x ∉ C, T x = x) ∧ EqOn T id P ∧
      P ∪ R ⊆ regularSet (T.trans G) ∧ (T : C(M, M)).Homotopic (ContinuousMap.id M) := by
  classical
  choose ι hι hιd hι0 hιU using fun x : R => exists_parametrization_mapsTo hU (hRU x.2)
  obtain ⟨t, ht⟩ := hR.elim_finite_subcover (fun x : R => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, mem_ball_self (by norm_num), hι0 _⟩
  suffices key : ∀ t : Finset R, ∃ T : M ≃ₜ M,
      (∀ x ∉ ⋃ a ∈ t, ι a '' closedBall 0 1, T x = x) ∧ EqOn T id P ∧
        P ∪ ⋃ a ∈ t, ι a '' closedBall 0 (1 / 2) ⊆ regularSet (T.trans G) ∧
        (T : C(M, M)).Homotopic (ContinuousMap.id M) by
    obtain ⟨T, hT, hTP, hreg, hTh⟩ := key t
    refine ⟨T, _, t.isCompact_biUnion fun a _ => (isCompact_closedBall _ _).image
      (hι a).continuous, iUnion₂_subset fun a _ => (hιU a).image_subset, hT, hTP,
      (union_subset_union_right _ ?_).trans hreg, hTh⟩
    exact ht.trans (iUnion₂_mono fun a _ => image_mono ball_subset_closedBall)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Homeomorph.refl M, fun _ _ => rfl, fun _ _ => rfl, ?_, .refl _⟩
    simpa [show ((Homeomorph.refl M).trans G : M → N) = G from rfl] using hPr
  | @insert a t _ ih =>
    obtain ⟨T, hT, hTP, hreg, hTh⟩ := ih
    obtain ⟨S, -, -, -, hS, hSP, hreg'⟩ := exists_regular_union (hι a) (hιd a) (T.trans G)
      (hP.union (t.finite_toSet.isClosed_biUnion fun x _ =>
        ((isCompact_closedBall _ _).image (hι x).continuous).isClosed)) hreg
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨S.trans T, fun x hx => ?_, fun x hx => ?_, ?_,
      hTh.comp (homotopic_id_of_eq_id_off_ball (hι a) S hS)⟩
    · simp only [Finset.set_biUnion_insert, mem_union, not_or] at hx
      rw [Homeomorph.trans_apply, hS x hx.1, hT x hx.2]
    · rw [Homeomorph.trans_apply, hSP (.inl hx)]
      exact hTP hx
    · rw [Finset.set_biUnion_insert, union_comm (ι a '' _), ← union_assoc]
      exact hreg'

/-- A homeomorphism of compact smooth three-manifolds which is a local diffeomorphism at each
point of a closed set agrees on that set with a diffeomorphism to which it is homotopic. -/
theorem exists_diffeomorph_eqOn_homotopic [CompactSpace M] (F : M ≃ₜ N) {P : Set M}
    (hP : IsClosed P) (hPr : P ⊆ regularSet F) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, EqOn Φ F P ∧
      (Φ.toHomeomorph : C(M, N)).Homotopic (F : C(M, N)) := by
  obtain ⟨T, -, -, -, -, hTP, hreg, hTh⟩ :=
    exists_regular_on_compact F hP hPr isCompact_univ isOpen_univ Subset.rfl
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (T.trans F) :=
    fun x => hreg (.inr (mem_univ x))
  exact ⟨hloc.diffeomorphOfBijective (T.trans F).bijective,
    fun x hx => congrArg F (hTP hx),
    (ContinuousMap.Homotopic.refl (F : C(M, N))).comp hTh⟩

end FurtherProofs.RationalSurgery.Manifold3.SmoothUniqueness
