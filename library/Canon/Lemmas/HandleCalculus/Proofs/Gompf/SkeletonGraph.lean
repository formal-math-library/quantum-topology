/-
The 1-skeleton of a triangulated four-manifold is a finite graph.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Graph
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Skeleton

/-!
# The 1-skeleton as a graph

The vertices and the edges of a smooth triangulation of a closed four-manifold form a finite graph.

## Main results

* `HandleCalculus.Gompf.isGraph_skeleton`: the graph.
* `HandleCalculus.Gompf.graph_skeleton`: its points are those of the 1-skeleton.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour)
open EulerVect (coords carrier coords_injective coords_mem_stdSimplex mem_carrier_iff_pos
  mem_simplex_iff_carrier_subset)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- A triangulation has finitely many vertices. -/
theorem finite_skeleton_one {X : Type*} [TopologicalSpace X] (T : TriangulationB X) :
    (skeleton T 1).Finite := by
  have key : ∀ x ∈ skeleton T 1, ∀ i, coords T x i = if i ∈ carrier T x then 1 else 0 :=
    fun x hx i => by
      have h0 : ∀ j ∉ carrier T x, coords T x j = 0 := fun j hj =>
        ((coords_mem_stdSimplex x).1 j).eq_or_lt.elim Eq.symm
          fun h => (hj (mem_carrier_iff_pos.2 h)).elim
      split_ifs with hi
      · rw [← (coords_mem_stdSimplex x).2, Finset.sum_eq_single i (fun j _ hji => h0 j fun hj =>
          hji (Finset.card_le_one.1 hx j hj i hi)) (by simp)]
      · exact h0 i hi
  exact Finite.of_finite_image (f := carrier T) (toFinite _) fun x hx y hy hxy =>
    coords_injective (T := T) (funext fun i => by rw [key x hx, key y hy, hxy])

/-- The end of an open simplex goes to the simplices of smaller dimension. -/
theorem tendsto_simplexDisc {N : ClosedFour} {k : ℕ} {T : TriangulationB N.carrier}
    (s : T.Simplex k) :
    Tendsto (simplexDisc s) (cocompact (EuclideanSpace ℝ (Fin k))) (𝓝ˢ (skeleton T k)) := by
  intro U hU
  obtain ⟨U', hU', hkU', hU'U⟩ := mem_nhdsSet_iff_exists.1 hU
  have hs : ∀ x ∈ T.simplex s.1 \ U', carrier T x = s.1 := fun x hx =>
    (mem_simplex_iff_carrier_subset.1 hx.1).eq_or_ssubset.resolve_right fun h => hx.2 (hkU'
      (Nat.lt_succ_iff.1 ((Finset.card_lt_card h).trans_eq s.2.2)))
  refine mem_cocompact.2 ⟨_, ((isClosed_simplex s.1).isCompact.diff hU').image_of_continuousOn
    (continuousOn_logCoords.mono fun x hx => (hs x hx).ge), fun w hw => hU'U (by_contra fun hc =>
      hw ⟨simplexDisc s w, ⟨mem_simplex_iff_carrier_subset.2 (carrier_simplexDisc w).le, hc⟩,
        logCoords_simplexDisc w⟩)⟩

variable {N : ClosedFour} {T : TriangulationB N.carrier}

/-- **The 1-skeleton of a smooth triangulation is a finite graph.** -/
theorem isGraph_skeleton (hT : T.IsOfClass (𝓡∂ 4) ∞) :
    IsGraph (skeleton T 1) fun s : T.Simplex 1 => simplexDisc s where
  finite := finite_skeleton_one T
  contMDiff _ := contMDiff_simplexDisc hT
  injective_mfderiv _ := injective_mfderiv_simplexDisc hT
  injective := by
    rintro ⟨s, w⟩ ⟨t, w'⟩ h
    obtain rfl : s = t := Subtype.ext
      ((carrier_simplexDisc w).symm.trans ((congrArg (carrier T) h).trans (carrier_simplexDisc w')))
    exact congrArg (Prod.mk s) (injective_simplexDisc h)
  notMem s w h := by
    have h1 : (carrier T (simplexDisc s w)).card ≤ 1 := h
    rw [carrier_simplexDisc, s.2.2] at h1
    omega
  tendsto := tendsto_simplexDisc

/-- The points of the graph are those of the 1-skeleton. -/
theorem graph_skeleton (T : TriangulationB N.carrier) :
    graph (skeleton T 1) (fun s : T.Simplex 1 => simplexDisc s) = skeleton T 2 := by
  refine Subset.antisymm (union_subset (fun x hx => Nat.le_succ_of_le hx) (iUnion_subset
    fun s => ?_)) fun x hx => ?_
  · rintro _ ⟨w, rfl⟩
    exact (congrArg Finset.card (carrier_simplexDisc w)).trans_le s.2.2.le
  · rcases (show (carrier T x).card ≤ 2 from hx).lt_or_eq with h | h
    · exact .inl (Nat.lt_succ_iff.1 h)
    · exact .inr (mem_iUnion.2 ⟨⟨carrier T x, EulerVect.carrier_mem_faces x, h⟩, _,
        simplexDisc_logCoords rfl⟩)

end HandleCalculus.Gompf
