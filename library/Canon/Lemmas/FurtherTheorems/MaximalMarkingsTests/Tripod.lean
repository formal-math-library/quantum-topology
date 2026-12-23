/-
Markings of a pair of pants without cuts, by a tripod in a chart.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StarLegs
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.WithoutCuts

/-!
# Tripods in a pair of pants

A chart of a pair of pants carries the standard tripod to the graph of a marking without cuts, and
each of its three legs may be the distinguished one.

## Main definitions

* `FurtherTheorems.MaximalMarkings.IsTripod`: the marking is the standard tripod in a chart.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_pantsChart`: one chart covers a pair of pants.
* `FurtherTheorems.MaximalMarkings.exists_isTripod`: any leg may be distinguished.
* `FurtherTheorems.MaximalMarkings.IsTripod.distinguished_eq`: isotopies keep the distinguished leg.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open FurtherNotions.LegoGraph (pantsHoles_spec)
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {φ : ℂ → S} {p q : ℂ} {M N P Q : Marking X}

/-- The marking `M` of a pair of pants has no cuts, its graph is the standard tripod in the chart
`φ`, and the leg to `p` is distinguished. -/
structure IsTripod (M : Marking X) (φ : ℂ → S) (p : ℂ) : Prop where
  curves : M.curves = ∅
  edges : M.edges = (fun s => φ '' s) '' (segment ℝ (-Complex.I) '' vertices 2 pantsHoles)
  distinguished : M.distinguished = {φ '' segment ℝ (-Complex.I) p}

/-- A marking without cuts has no points. -/
theorem points_eq_empty (hc : M.curves = ∅) : M.points = ∅ := by
  have := M.points_subset
  rwa [hc, sUnion_empty, subset_empty_iff] at this

/-- The holes of the standard pair of pants are apart. -/
theorem pairwise_pantsHoles : (pantsHoles : Set ℂ).Pairwise fun z w => 1 < dist z w := by
  rw [pantsHoles, Finset.coe_pair, pairwise_pair]
  norm_num [dist_eq_norm]

/-- One chart covers a pair of pants. -/
theorem exists_pantsChart (X : ESurface I S) (hS : IsOfType S 0 3 0) : ∃ φ : ℂ → S,
    IsPieceChart X ∅ X.markedPoints 2 pantsHoles φ ∧ BijOn φ (holedDisc 2 pantsHoles) univ ∧
      φ '' openHoledDisc 2 pantsHoles = I.interior S := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ X.finrank_eq_two
  refine exists_isPieceChart X two_pos (fun z hz => (pantsHoles_spec z hz).2) (fun z hz w hw h =>
    dist_eq_norm z w ▸ pairwise_pantsHoles hz hw h) (fun z hz => ?_) ?_
  · obtain rfl | rfl : z = -1 ∨ z = 1 := by simpa [pantsHoles] using hz
    all_goals simp [pantsHoles]
  · rwa [pantsHoles, Finset.card_pair (by norm_num)]

/-- A pair of pants has a boundary. -/
theorem nonempty_boundary (X : ESurface I S) (hS : IsOfType S 0 3 0) : (I.boundary S).Nonempty := by
  obtain ⟨φ, hφ, -⟩ := exists_pantsChart X hS
  exact ⟨_, X.markedPoints_subset (hφ.2.2.2.2.2 (mem_insert _ _))⟩

/-- **Any leg of the tripod may be distinguished.** -/
theorem exists_isTripod (hφ : IsPieceChart X ∅ X.markedPoints 2 pantsHoles φ)
    (hint : φ '' openHoledDisc 2 pantsHoles = I.interior S) (hp : p ∈ vertices 2 pantsHoles) :
    ∃ M : Marking X, IsMaximal M ∧ IsTripod M φ p := by
  have hcut : IsCutSystem I (∅ : Set (Set S)) ∅ := by
    refine ⟨finite_empty, ?_, pairwise_empty _, ?_, by simp, ?_⟩ <;> simp
  have hU : ∀ U, IsCutComponent I (∅ : Set (Set S)) U → U = φ '' openHoledDisc 2 pantsHoles := by
    rintro _ ⟨x, hx, rfl⟩
    refine (eq_or_disjoint hφ.2.2.1 ⟨x, hx, rfl⟩).resolve_right fun hd => ?_
    refine disjoint_left.1 hd (mem_connectedComponentIn hx) ?_
    rw [hint, ← ModelWithCorners.compl_boundary]
    exact fun h => hx (Or.inl h)
  obtain ⟨M, hM, hc, -, hs⟩ := exists_marking hcut
    (fun _ => (fun s => φ '' s) '' (segment ℝ (-Complex.I) '' vertices 2 pantsHoles))
    (fun _ => {φ '' segment ℝ (-Complex.I) p}) fun U h => hU U h ▸ isStar_of_leg pantsHoles_spec
      pairwise_pantsHoles (Finset.card_pair (by norm_num)) (by simp) (by norm_num)
      (by rwa [empty_union]) hp
  have hall : ∀ G ⊆ M.edges, seamsIn G (φ '' openHoledDisc 2 pantsHoles) = G := fun G hG => by
    refine subset_antisymm (fun _ h => h.1) fun A hA => ⟨hA, ?_⟩
    refine (M.edge_meets A (hG hA)).mono (inter_subset_inter_right _ ?_)
    rw [hint, ← ModelWithCorners.compl_boundary]
    exact compl_subset_compl.2 subset_union_left
  obtain ⟨h₁, h₂⟩ := hs _ hφ.2.2.1
  exact ⟨M, hM, hc, (hall _ Subset.rfl).symm.trans h₁,
    (hall _ M.distinguished_subset).symm.trans h₂⟩

/-- A boundary point on the image of a leg is the image of its end. -/
theorem mem_image_leg_iff (hφ : IsPieceChart X ∅ X.markedPoints 2 pantsHoles φ)
    (hv : InjOn φ (vertices 2 pantsHoles)) (hp : p ∈ vertices 2 pantsHoles)
    (hq : q ∈ vertices 2 pantsHoles) : φ p ∈ φ '' segment ℝ (-Complex.I) q ↔ p = q := by
  refine ⟨fun ⟨z, hz, e⟩ => ?_, fun h => h ▸ mem_image_of_mem φ (right_mem_segment ℝ _ _)⟩
  by_cases hzq : z = q
  · exact (hv hq hp (hzq ▸ e)).symm
  · have hzo := segment_sdiff_subset pantsHoles_spec (by simp) (by norm_num) hq ⟨hz, hzq⟩
    exact absurd (Or.inl (X.markedPoints_subset (hφ.2.2.2.2.2 hp)))
      (subset_region hφ.2.2.1 (e ▸ mem_image_of_mem φ hzo))

/-- **Isotopies keep the distinguished leg**: isotopic images of a tripod with the same edges have
the same distinguished edge. -/
theorem IsTripod.distinguished_eq (hφ : IsPieceChart X ∅ X.markedPoints 2 pantsHoles φ)
    (hv : InjOn φ (vertices 2 pantsHoles)) (hp : p ∈ vertices 2 pantsHoles) (hM : IsTripod M φ p)
    (hP : M ≈ P) (hQ : M ≈ Q) (he : P.edges = Q.edges) : P.distinguished = Q.distinguished := by
  obtain ⟨h, -, -, -, hPe, hPd⟩ := hP
  obtain ⟨k, -, -, -, hQe, hQd⟩ := hQ
  have hb := X.markedPoints_subset (hφ.2.2.2.2.2 hp)
  rw [hM.distinguished, image_singleton] at hPd hQd
  have hmem := he.symm.subset (hQe ▸ mem_image_of_mem _ (hM.edges ▸
    mem_image_of_mem _ (mem_image_of_mem _ hp)))
  rw [hPe, hM.edges] at hmem
  obtain ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, e⟩ := hmem
  have hpq : φ p ∈ (h : S ≃ₜ S) '' (φ '' segment ℝ (-Complex.I) q) := by
    beta_reduce at e
    rw [e]
    exact ⟨φ p, mem_image_of_mem φ (right_mem_segment ℝ _ _), k.2 _ hb⟩
  rw [← h.2 _ hb, (h : S ≃ₜ S).injective.mem_set_image, mem_image_leg_iff hφ hv hp hq] at hpq
  subst hpq
  rw [hPd, hQd]
  exact congrArg singleton e

end FurtherTheorems.MaximalMarkings
