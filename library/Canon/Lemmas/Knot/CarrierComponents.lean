/-
The connected components of the image of a link.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Topology.FinitePieces

/-!
# The connected components of the image of a link

The image of a link with `n` components in a Hausdorff manifold is the union of `n` pairwise
disjoint closed curves, each of them compact and connected, so that it has exactly `n` connected
components.  The image of each component is an infinite set.

* `Knot.Link.isCompact_range`, `Knot.Link.isConnected_range`, `Knot.Link.pairwise_disjoint_range`:
  the pieces.
* `Knot.Link.card_connectedComponents_carrier`: the image has `n` connected components.
* `Knot.Link.infinite_range`, `Knot.Link.infinite_carrier`: a closed curve of a link has
  infinitely many points.
-/

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The image of a component of a link is compact: it is the image of the interval `[0, 2π]`. -/
theorem isCompact_range (L : Link I M n) (i : Fin n) : IsCompact (Set.range (L i)) := by
  rw [← (L.periodic i).image_Icc Real.two_pi_pos 0]
  exact isCompact_Icc.image (L.contMDiff i).continuous

/-- The image of a component of a link is connected. -/
theorem isConnected_range (L : Link I M n) (i : Fin n) : IsConnected (Set.range (L i)) :=
  _root_.isConnected_range (L.contMDiff i).continuous

/-- The images of distinct components of a link are disjoint. -/
theorem pairwise_disjoint_range (L : Link I M n) :
    Pairwise (Function.onFun Disjoint fun i => Set.range (L i)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro x ⟨s, rfl⟩ ⟨t, ht⟩
  exact hij (L.injective ht.symm).1

/-- The image of a link with `n` components in a Hausdorff manifold has exactly `n` connected
components, the images of the components of the link. -/
theorem card_connectedComponents_carrier [T2Space M] (L : Link I M n) :
    Nat.card (ConnectedComponents ↥L.carrier) = n := by
  have h := FinitePieces.card_connectedComponents (C := fun i => Set.range (L i))
    L.isConnected_range (fun i => (L.isCompact_range i).isClosed) L.pairwise_disjoint_range
  rw [Nat.card_fin] at h
  exact h

/-- A component of a link is injective on the half period `[0, π]`. -/
theorem injOn_Icc (L : Link I M n) (i : Fin n) : Set.InjOn (L i) (Set.Icc 0 Real.pi) := by
  intro s hs t ht hst
  obtain ⟨-, k, hk⟩ := L.injective hst
  have hpi := Real.pi_pos
  have h1 : |(k : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
    rw [← abs_of_pos (mul_pos two_pos hpi), ← abs_mul, ← hk, abs_le]
    exact ⟨neg_le_iff_add_nonneg.2 (sub_le_iff_le_add.1 (sub_le_sub hs.1 ht.2)), sub_le_iff_le_add.2
        (le_add_of_le_of_nonneg hs.2 ht.1)⟩
  have h2 : |(k : ℝ)| < 1 := by
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  have h3 : k = 0 := by
    rw [← Int.cast_abs] at h2
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [h3, Int.cast_zero, zero_mul] at hk
  exact sub_eq_zero.1 hk

/-- The image of a component of a link has infinitely many points. -/
theorem infinite_range (L : Link I M n) (i : Fin n) : (Set.range (L i)).Infinite :=
  ((Set.Icc_infinite Real.pi_pos).image (L.injOn_Icc i)).mono (Set.image_subset_range _ _)

/-- The image of a link with at least one component has infinitely many points. -/
theorem infinite_carrier (L : Link I M n) (i : Fin n) : L.carrier.Infinite :=
  (L.infinite_range i).mono (Set.subset_iUnion (fun j => Set.range (L j)) i)

end Link

end Knot
