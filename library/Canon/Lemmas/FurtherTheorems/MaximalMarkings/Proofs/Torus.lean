/-
Maximal markings of a torus are joined.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Insertion
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.OneHoled
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TorusCurve
import Canon.Lemmas.Skein.FiniteGeneration.EndCharts
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.ClosedType
import Canon.Surface.GraphMarking.Witnesses.Pieces

/-!
# Maximal markings of a torus

A maximal marking of a torus has one cut.  After a disc is cut off, any other curve which leaves an
annulus is reached by moves in the one-holed torus outside.

## Main results

* `FurtherTheorems.MaximalMarkings.isJoined_of_torus`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory Topology
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {M N : Marking X} {c d : Set S}

/-- A disc is cut off in a surface cut into annuli by one curve. -/
theorem exists_insertion_disc (hM : IsMaximal M) (hMc : M.curves = {c})
    (hMa : ∀ U, IsCutComponent I M.curves U → IsOfType U 0 0 2) (hb : I.boundary S = ∅) {ψ : ℂ → S}
    (hψ : IsOpenEmbedding ψ) (hψc : range ψ ⊆ cᶜ) :
    ∃ N : Marking X, IsMaximal N ∧ N.curves = {ψ '' sphere 0 1, c} ∧ IsJoined M N := by
  have hreg : range ψ ⊆ (I.boundary S ∪ ⋃₀ M.curves)ᶜ := by
    rwa [hb, hMc, sUnion_singleton, empty_union]
  have hP : IsCutComponent I M.curves (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ (ψ 0)) :=
    ⟨_, hreg (mem_range_self 0), rfl⟩
  rw [← hMc]
  refine exists_insertion hM le_rfl ?_ hψ
    ((isPreconnected_range hψ.continuous).subset_connectedComponentIn (mem_range_self 0) hreg)
  rcases hM _ hP with ⟨R, a, G, D, φ, -, hG, hφ, hφU, -⟩ | ⟨hT, -⟩
  · obtain ⟨ha, hd, v, hv, hv', -⟩ := hG
    have := (Marking.isOfType_image ((norm_nonneg v).trans_lt hv) (fun z hz => (ha z hz).2) hd
      hφ).type_unique (hφU ▸ hMa _ hP)
    exact ⟨R, a, φ, half_lt_of_vertex hv hv', ha, hd, by omega, hφ, hφU⟩
  · exact absurd (hT.type_unique (hMa _ hP)).2.2 (by norm_num)

/-- **Maximal markings of a torus are joined.** -/
theorem isJoined_of_torus (hS : IsOfType S 1 0 0) (hM : IsMaximal M) (hN : IsMaximal N)
    (hMc : M.curves = {c}) (hNd : N.curves = {d})
    (hMa : ∀ U, IsCutComponent I M.curves U → IsOfType U 0 0 2)
    (hNa : ∀ U, IsCutComponent I N.curves U → IsOfType U 0 0 2) : IsJoined M N := by
  have hJ := isMoveRelation_isJoined (X := X)
  have := X.compactSpace
  have hp : ∀ x : S, IsPlanarAt x := fun x => hS.isPlanarAt_of_closed x
  have hb : I.boundary S = ∅ := (boundary_eq_empty_iff I X.finrank_eq_two).2 hp
  have hint : ∀ {c : Set S}, IsSimpleClosedCurve c → IsClosed c ∧ interior c = ∅ := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(isCompact_range hγ.continuous).isClosed, eq_empty_of_forall_notMem fun x hx =>
      (hp x).not_subset_range (mem_interior_iff_mem_nhds.1 hx) hγ Subset.rfl⟩
  have hc := M.isSimpleClosedCurve c (hMc ▸ rfl)
  have hd := N.isSimpleClosedCurve d (hNd ▸ rfl)
  -- a disc off both curves
  obtain ⟨x, hx⟩ : (c ∪ d)ᶜ.Nonempty := nonempty_compl.2 fun h => by
    have h' := interior_union_isClosed_of_interior_empty (hint hc).1 (hint hd).2
    have := hS.connectedSpace
    rw [h, interior_univ, (hint hc).2] at h'
    exact univ_nonempty.ne_empty h'
  obtain ⟨ψ, hψ, -, hψx⟩ := (hp x).exists_isOpenEmbedding_complex
    (((hint hc).1.union (hint hd).1).isOpen_compl.mem_nhds hx)
  rw [compl_union, subset_inter_iff] at hψx
  obtain ⟨M', hM', hMc', hMM⟩ := exists_insertion_disc hM hMc hMa hb hψ hψx.1
  obtain ⟨N', hN', hNd', hNN⟩ := exists_insertion_disc hN hNd hNa hb hψ hψx.2
  refine hJ.trans hMM (hJ.trans ?_ (hJ.symm hNN))
  set δ := ψ '' sphere 0 1
  have hδ : M'.curves \ {c} = {δ} := by
    have hne : δ ≠ c := fun e => hψx.1 (mem_range_self 1) (e ▸ mem_image_of_mem ψ (by simp))
    rw [hMc', ← singleton_union, union_sdiff_right]
    exact sdiff_singleton_eq_self (by simpa using hne.symm)
  -- the one-holed torus outside
  set U := (ψ '' closedBall 0 1)ᶜ
  have hUo : IsOpen U := ((isCompact_closedBall _ _).image hψ.continuous).isClosed.isOpen_compl
  have hT : IsOfType U 1 0 1 := isOfType_compl_disc hS hψ
  have hcU : ∀ {c}, range ψ ⊆ cᶜ → c ⊆ U := fun h x hx hxψ => h (image_subset_range _ _ hxψ) hx
  have hUM : IsCutComponent I (M'.curves \ {c}) U := by
    obtain ⟨γ, -, hγ⟩ := id hc
    have hy : γ 1 ∈ U := hcU hψx.1 (hγ ▸ mem_range_self 1)
    have hUδ : U ⊆ δᶜ := compl_subset_compl.2 (image_mono sphere_subset_closedBall)
    rw [hδ]
    refine ⟨γ 1, ?_, ?_⟩ <;> rw [hb, sUnion_singleton, empty_union]
    · exact hUδ hy
    have := hT.connectedSpace
    refine ((isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_connectedComponentIn hy
      hUδ).antisymm (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUo
        ⟨_, mem_connectedComponentIn (hUδ hy), hy⟩ ?_)
    rintro y ⟨hy, hyδ⟩ ⟨z, hz, rfl⟩
    have hz' : z ∈ ball (0 : ℂ) 1 := by
      rw [← closedBall_sdiff_sphere]
      exact ⟨hz, fun h => connectedComponentIn_subset _ _ hyδ (mem_image_of_mem ψ h)⟩
    obtain ⟨w, ⟨v, hv, rfl⟩, hw⟩ := mem_closure_iff.1 hy _ (hψ.isOpenMap _ isOpen_ball)
      (mem_image_of_mem ψ hz')
    exact hw (mem_image_of_mem ψ (ball_subset_closedBall hv))
  have hreg : (I.boundary S ∪ ⋃₀ N.curves)ᶜ = dᶜ := by
    rw [hb, hNd, sUnion_singleton, empty_union]
  obtain ⟨L, hL, hLc, hML⟩ := exists_oneHoled (fun _ _ => isJoined_of_curves_points) hM'
    (hMc' ▸ by simp) hUo hUM hT (hcU hψx.1) (hcU hψx.2)
    (isEssentialCurve_compl_disc hp hd (fun y hy => hNa _ ⟨y, hreg ▸ hy, hreg ▸ rfl⟩) hψ hψx.2)
  exact hJ.trans hML (isJoined_of_curves hL hN' (by rw [hLc, hδ, hNd', pair_comm]))

end FurtherTheorems.MaximalMarkings
