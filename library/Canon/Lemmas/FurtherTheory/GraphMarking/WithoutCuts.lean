/-
Markings without cuts of the surfaces of genus zero.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.Star
import Canon.Lemmas.BordismPresentation.GenusZero.ImageMarking
import Canon.Lemmas.BordismPresentation.GenusZero.Param
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces
import Canon.Lemmas.Surface.ClosedType

/-!
# Markings without cuts

An e-surface of genus zero with boundary is a disc with holes, and this carries any graph drawn
there to a marking without cuts of the surface.

## Main results

* `FurtherTheory.Marking.exists_of_planarModel`: the marking given by a planar graph.
* `FurtherTheory.Marking.exists_curves_eq_empty`: every surface of genus zero has a marking without
  cuts.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Surface Surface.Planar

noncomputable section

namespace FurtherTheory.Marking

/-- The boundary circles of a disc with disjoint holes lie in it. -/
theorem circle_subset_holedDisc {R : ℝ} {a : Finset ℂ}
    (hin : ∀ z ∈ a, ‖z‖ + 1 / 2 < R) (hdisj : ∀ z ∈ a, ∀ w ∈ a, z ≠ w → 1 < ‖z - w‖) {C : Set ℂ}
    (hC : C ∈ circles R a) : C ⊆ holedDisc R a := by
  intro z hz
  rcases hC with rfl | ⟨w, hw, rfl⟩
  · refine ⟨sphere_subset_closedBall hz, fun h => ?_⟩
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 h
    rw [mem_ball, dist_eq_norm] at hzw
    rw [mem_sphere_zero_iff_norm] at hz
    linarith [hin w hw, norm_le_norm_add_norm_sub' z w]
  · rw [mem_sphere, dist_eq_norm] at hz
    refine ⟨mem_closedBall_zero_iff.2 ?_, fun h => ?_⟩
    · linarith [hin w hw, norm_le_norm_add_norm_sub' z w]
    · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 h
      rw [mem_ball, dist_eq_norm] at hzu
      rcases eq_or_ne w u with rfl | hne
      · linarith
      · have h1 := norm_sub_le_norm_sub_add_norm_sub w z u
        rw [norm_sub_rev w z] at h1
        linarith [hdisj w hw u hu hne]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [FiniteDimensional ℝ E] in
/-- A chart which covers the inside of a surface carries a graph to a marking without cuts. -/
theorem exists_of_isPieceChart {X : ESurface I S} {𝒢 : GraphFamily} {R : ℝ} {a : Finset ℂ}
    {G D : Set (Set ℂ)} {ψ : ℂ → S} (hG : 𝒢 R a G D) (hψ : IsPieceChart X ∅ X.markedPoints R a ψ)
    (hint : ψ '' openHoledDisc R a = I.interior S) (hD : D ⊆ G)
    (hedge : ∀ A ∈ G, (A ∩ openHoledDisc R a).Nonempty) :
    ∃ M : Marking X 𝒢, M.curves = ∅ ∧ M.edges = (fun A => ψ '' A) '' G ∧
      M.distinguished = (fun A => ψ '' A) '' D := by
  have hreg : (I.boundary S ∪ ⋃₀ (∅ : Set (Set S)))ᶜ = ψ '' openHoledDisc R a := by
    rw [hint, sUnion_empty, union_empty, ModelWithCorners.compl_boundary]
  have hmeet : ∀ A ∈ G, (ψ '' A ∩ ψ '' openHoledDisc R a).Nonempty := fun A hA => by
    obtain ⟨z, hzA, hz⟩ := hedge A hA
    exact ⟨ψ z, mem_image_of_mem ψ hzA, mem_image_of_mem ψ hz⟩
  have hin : ∀ G' ⊆ G, seamsIn ((fun A => ψ '' A) '' G') (ψ '' openHoledDisc R a) =
      (fun A => ψ '' A) '' G' := fun G' hG' => by
    refine subset_antisymm (fun _ h => h.1) ?_
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨mem_image_of_mem _ hA, hmeet A (hG' hA)⟩
  refine ⟨{ curves := ∅
            points := ∅
            edges := (fun A => ψ '' A) '' G
            distinguished := (fun A => ψ '' A) '' D
            finite_curves := finite_empty
            isSimpleClosedCurve := fun c hc => absurd hc (notMem_empty c)
            pairwise_disjoint := pairwise_empty _
            disjoint_boundary := fun c hc => absurd hc (notMem_empty c)
            points_subset := empty_subset _
            existsUnique_point := fun c hc => absurd hc (notMem_empty c)
            distinguished_subset := image_mono hD
            edge_meets := ?_
            exists_chart := fun x hx => Or.inl ⟨R, a, G, D, ψ, hG, by rwa [empty_union], hreg ▸ hx,
              hin G Subset.rfl, hin D hD⟩ }, rfl, rfl, rfl⟩
  rintro _ ⟨A, hA, rfl⟩
  exact hreg ▸ hmeet A hA

/-- **Marking without cuts by a planar graph.**  A surface of genus zero with as many boundary
circles as a disc with symmetric holes has is the image of this disc, and a graph in the disc, its
edges entering the inside, is carried to a marking without cuts. -/
theorem exists_of_planarModel (X : ESurface I S) {𝒢 : GraphFamily} {R : ℝ} {a : Finset ℂ}
    {G D : Set (Set ℂ)} (hG : 𝒢 R a G D) (hR : 0 < R) (hin : ∀ z ∈ a, ‖z‖ + 1 / 2 < R)
    (hdisj : ∀ z ∈ a, ∀ w ∈ a, z ≠ w → 1 < ‖z - w‖) (hsymm : ∀ z ∈ a, -conj z ∈ a)
    (hS : IsOfType S 0 (a.card + 1) 0) (hD : D ⊆ G)
    (hedge : ∀ A ∈ G, (A ∩ openHoledDisc R a).Nonempty) :
    ∃ (M : Marking X 𝒢) (ψ : ℂ → S), M.curves = ∅ ∧ BijOn ψ (holedDisc R a) univ ∧
      M.edges = (fun A => ψ '' A) '' G ∧ M.distinguished = (fun A => ψ '' A) '' D := by
  have := X.t2Space
  obtain ⟨ψ, hc, hb, hbd, hC, hv, ho⟩ :=
    BordismPresentation.exists_planarModel X hR hin hdisj hsymm hS
  have hsub := BordismPresentation.openHoledDisc_subset R a
  have hint : ψ '' openHoledDisc R a = I.interior S := by
    rw [← ModelWithCorners.compl_boundary]
    ext x
    obtain ⟨z, hz, rfl⟩ := hb.surjOn (mem_univ x)
    rw [mem_compl_iff, hbd z hz, not_not]
    exact ⟨fun ⟨w, hw, e⟩ => hb.injOn (hsub hw) hz e ▸ hw, mem_image_of_mem ψ⟩
  have : ConnectedSpace (I.interior S) := (hS.interior I X.finrank_eq_two).connectedSpace
  obtain ⟨M, hM, he, hd⟩ := exists_of_isPieceChart hG ⟨hc, hb.injOn.mono hsub,
    hint ▸ BordismPresentation.isCutComponent_interior (isConnected_iff_connectedSpace.2 this), ho,
    fun C h => ⟨hb.injOn.mono (circle_subset_holedDisc hin hdisj h), Or.inr (hC C h)⟩, hv⟩
    hint hD hedge
  exact ⟨M, ψ, hM, hb, he, hd⟩

/-- A row of `k` holes has a standard graph. -/
theorem exists_isStandardGraph (k : ℕ) :
    ∃ G D, IsStandardGraph (k + 1) (BordismPresentation.GenusZero.holeCentres k) G D := by
  refine ⟨_, _, fun z hz => ?_, fun z hz w hw hne => ?_, -(3 / 4 : ℝ) * Complex.I, ?_, ?_, rfl, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := BordismPresentation.GenusZero.mem_holeCentres.1 hz
    have h1 : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    have h2 : |(2 * i + 1 - k : ℝ)| ≤ k - 1 := abs_le.2 ⟨by linarith [i.cast_nonneg (α := ℝ)],
      by linarith⟩
    rw [BordismPresentation.GenusZero.holeCentre, Complex.norm_real, Real.norm_eq_abs]
    exact ⟨Complex.ofReal_im _, by linarith⟩
  · obtain ⟨i, hi, rfl⟩ := BordismPresentation.GenusZero.mem_holeCentres.1 hz
    obtain ⟨j, hj, rfl⟩ := BordismPresentation.GenusZero.mem_holeCentres.1 hw
    rw [dist_eq_norm]
    exact one_lt_two.trans_le
      (BordismPresentation.GenusZero.two_le_norm_holeCentre_sub fun h => hne (congrArg _ h))
  · rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg
      (by norm_num)]
    linarith [k.cast_nonneg (α := ℝ)]
  · simp
    norm_num

/-- **Existence.**  Every e-surface of genus zero with `n` boundary circles has a marking without
cuts; its graph has `n` edges, one of them distinguished if there are any. -/
theorem exists_curves_eq_empty (X : ESurface I S) {n : ℕ} (hS : IsOfType S 0 n 0) :
    ∃ M : Marking X, M.curves = ∅ ∧ M.edges.ncard = n ∧ M.distinguished.ncard = min n 1 := by
  rcases n with _ | k
  · have hb : I.boundary S = ∅ :=
      (boundary_eq_empty_iff I X.finrank_eq_two).2 fun x => hS.isPlanarAt_of_closed x
    have := hS.connectedSpace
    refine ⟨{ curves := ∅
              points := ∅
              edges := ∅
              distinguished := ∅
              finite_curves := finite_empty
              isSimpleClosedCurve := fun c hc => absurd hc (notMem_empty c)
              pairwise_disjoint := pairwise_empty _
              disjoint_boundary := fun c hc => absurd hc (notMem_empty c)
              points_subset := empty_subset _
              existsUnique_point := fun c hc => absurd hc (notMem_empty c)
              distinguished_subset := Subset.rfl
              edge_meets := fun A hA => absurd hA (notMem_empty A)
              exists_chart := fun x _ => Or.inr ⟨?_, by simp [seamsIn]⟩ }, rfl, by simp, by simp⟩
    rw [hb, sUnion_empty, union_empty, compl_empty, isPreconnected_univ.connectedComponentIn
      (mem_univ x)]
    exact hS.of_homeomorph (Homeomorph.Set.univ S).symm
  · obtain ⟨G, D, hG⟩ := exists_isStandardGraph k
    obtain ⟨hcard, hD1, hD⟩ := hG.ncard_eq
    obtain ⟨hin, hdisj, -⟩ := id hG
    obtain ⟨M, ψ, hM, hb, he, hd⟩ := exists_of_planarModel X hG (by positivity)
      (fun z hz => (hin z hz).2) (fun z hz w hw hne => dist_eq_norm z w ▸ hdisj hz hw hne)
      (fun z hz => BordismPresentation.GenusZero.neg_conj_mem_holeCentres hz)
      (by rwa [BordismPresentation.GenusZero.card_holeCentres]) hD fun A hA => (hG.edge hA).2
    have hinj : InjOn (fun A => ψ '' A) G := fun A hA B hB e =>
      (hb.injOn.image_eq_image_iff (hG.edge hA).1 (hG.edge hB).1).1 e
    refine ⟨M, hM, ?_, ?_⟩
    · rw [he, hinj.ncard_image, hcard, BordismPresentation.GenusZero.card_holeCentres]
    · rw [hd, (hinj.mono hD).ncard_image, hD1]
      simp

end FurtherTheory.Marking
