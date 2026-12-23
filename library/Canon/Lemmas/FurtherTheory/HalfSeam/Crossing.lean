/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.HalfSeam.Loop
import Canon.Teichmuller.TwistCoordinate

/-!
# The two sides of a seam crossing

A seam system crosses each curve of the pants decomposition where it meets it.  The two halves of a
crossing chart lie in the pieces beside the curve, and each of them gives a half seam.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace Teichmuller.FurtherTheory

variable {S : Type*} [TopologicalSpace S] {κ : Type*} {c : κ → C(Circle, S)} {A : Set S} {i : κ}

/-- The chart `φ` shows the seam curves `A` crossing the curve `c i` at its first point, and none of
the other curves. -/
structure IsCrossing (c : κ → C(Circle, S)) (A : Set S) (i : κ) (φ : ℝ × ℝ → S) : Prop where
  isOpenEmbedding : IsOpenEmbedding φ
  zero : φ (0, 0) = c i 1
  preimage_seams : φ ⁻¹' A = {p | p.2 = 0}
  preimage_curves : φ ⁻¹' (⋃ j, range (c j)) = {p | p.1 = 0}

/-- A seam system crosses the curves. -/
theorem exists_isCrossing [T2Space S] [Finite κ]
    (hc : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) (hA : IsSeamSystem c A)
    (hi : c i 1 ∈ A) : ∃ φ, IsCrossing c A i φ := by
  obtain ⟨φ, hφ, h0, hφA, hφC⟩ := hA.2.1 i (c i 1) ⟨hi, mem_range_self 1⟩
  have hK : IsClosed (⋃ j ∈ {j | j ≠ i}, range (c j)) :=
    (toFinite _).isClosed_biUnion fun j _ => (isCompact_range (c j).continuous).isClosed
  obtain ⟨φ', h1, h2, h3, h4⟩ := exists_crossing_avoiding hK hφ (by
    rw [h0]
    simp only [mem_iUnion, not_exists]
    exact fun j hj h => disjoint_left.1 (hc hj) h (mem_range_self 1)) hφA hφC
  refine ⟨φ', h1, h2.trans h0, h3, ?_⟩
  rw [← h4]
  congr 1
  ext x
  simp only [mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨j, hj⟩
    rcases eq_or_ne j i with rfl | e
    exacts [Or.inl hj, Or.inr ⟨j, e, hj⟩]
  · rintro (h | ⟨j, _, h⟩)
    exacts [⟨i, h⟩, ⟨j, h⟩]

variable {φ : ℝ × ℝ → S}

/-- The crossing seen from the other side of the curve. -/
theorem IsCrossing.neg (h : IsCrossing c A i φ) : IsCrossing c A i fun p => φ (-p.1, p.2) where
  isOpenEmbedding := h.isOpenEmbedding.comp
    ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  zero := by simpa using h.zero
  preimage_seams := by
    ext p
    simpa using Set.ext_iff.1 h.preimage_seams (-p.1, p.2)
  preimage_curves := by
    ext p
    simpa using Set.ext_iff.1 h.preimage_curves (-p.1, p.2)

/-- The right half of a crossing lies in one piece. -/
theorem IsCrossing.mem_piece (h : IsCrossing c A i φ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    φ (t, s) ∈ connectedComponentIn (⋃ j, range (c j))ᶜ (φ (1, 0)) := by
  have hconn : IsPreconnected (φ '' (Ioi (0 : ℝ) ×ˢ univ)) :=
    (((convex_Ioi (0 : ℝ)).prod convex_univ).isPreconnected).image _
      h.isOpenEmbedding.continuous.continuousOn
  refine hconn.subset_connectedComponentIn
    (mem_image_of_mem φ (mk_mem_prod (zero_lt_one' ℝ) (mem_univ _))) ?_
    (mem_image_of_mem φ (mk_mem_prod ht (mem_univ s)))
  rintro _ ⟨p, hp, rfl⟩ hmem
  exact hp.1.ne' (h.preimage_curves.subset hmem)

/-- **The normalised chart of the piece** on the right of a crossing. -/
theorem IsCrossing.exists_isSideChart [T2Space S] [LocallyPathConnectedSpace S] [Finite κ]
    (h : IsCrossing c A i φ) (hA : IsSeamSystem c A) :
    ∃ χ, IsSideChart A (connectedComponentIn (⋃ j, range (c j))ᶜ (φ (1, 0))) φ χ := by
  have hC : IsClosed (⋃ j, range (c j)) :=
    isClosed_iUnion_of_finite fun j => (isCompact_range (c j).continuous).isClosed
  have h1 : φ (1, 0) ∈ (⋃ j, range (c j))ᶜ := fun hmem =>
    one_ne_zero (h.preimage_curves.subset hmem)
  obtain ⟨e, he⟩ := hA.2.2 _ h1
  have hO : IsOpen (connectedComponentIn (⋃ j, range (c j))ᶜ (φ (1, 0))) :=
    hC.isOpen_compl.connectedComponentIn
  obtain ⟨χ, hs, ht, hχ⟩ := exists_chart_of_homeomorph hO e
  have hχ' : IsSeamChart A (connectedComponentIn (⋃ j, range (c j))ᶜ (φ (1, 0))) χ := by
    refine ⟨hs, ht, fun x hx => ?_⟩
    have hw := χ.map_source hx
    rw [ht] at hw
    rw [← he ⟨χ x, hw⟩, ← hχ, χ.left_inv hx]
  exact hχ'.exists_isSideChart h.isOpenEmbedding h.preimage_seams (fun t s ht => h.mem_piece ht s)
    fun hmem => connectedComponentIn_subset _ _ hmem (h.preimage_curves.symm.subset rfl)

/-- A crossing lifts to a cover, and one of its halves lies in any given piece beside the lift. -/
theorem IsCrossing.exists_lift {E : Type*} [TopologicalSpace E] {p : E → S} (hp : IsCoveringMap p)
    (h : IsCrossing c A i φ) {R : Set E} (hR : IsOpen R) (hfree : ∀ e ∈ R, p e ∉ ⋃ j, range (c j))
    (hfr : ∀ e ∈ frontier R, p e ∈ ⋃ j, range (c j)) {x : E} (hx : p x = c i 1)
    (hxR : x ∈ closure R) :
    ∃ (φ' : ℝ × ℝ → S) (u : C(ℝ × ℝ, E)), IsCrossing c A i φ' ∧ (∀ y, p (u y) = φ' y) ∧
      u (0, 0) = x ∧ ∀ t s, 0 < t → u (t, s) ∈ R := by
  have key : ∀ φ', IsCrossing c A i φ' → ∃ u : C(ℝ × ℝ, E), (∀ y, p (u y) = φ' y) ∧
      u (0, 0) = x ∧ (range u ∩ R).Nonempty := by
    intro φ' h'
    obtain ⟨u, ⟨hu0, hu⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      ⟨φ', h'.isOpenEmbedding.continuous⟩ (0, 0) x (hx.trans h'.zero.symm)
    have hopen : IsOpenMap u := (IsLocalHomeomorph.of_comp (g := p)
      (by rw [hu]; exact h'.isOpenEmbedding.isLocalHomeomorph) hp.isLocalHomeomorph
      u.continuous).isOpenMap
    exact ⟨u, congrFun hu, hu0, mem_closure_iff.1 hxR _ hopen.isOpen_range ⟨_, hu0⟩⟩
  have hsub : ∀ φ', IsCrossing c A i φ' → ∀ u : C(ℝ × ℝ, E), (∀ y, p (u y) = φ' y) →
      ∀ t₀ s₀, 0 < t₀ → u (t₀, s₀) ∈ R → ∀ t s, 0 < t → u (t, s) ∈ R := by
    intro φ' h' u hu t₀ s₀ ht₀ h₀ t s ht
    have hconn : IsPreconnected (u '' (Ioi (0 : ℝ) ×ˢ univ)) :=
      (((convex_Ioi (0 : ℝ)).prod convex_univ).isPreconnected).image _ u.continuous.continuousOn
    refine hconn.subset_left_of_subset_union hR isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_
      ⟨u (t₀, s₀), mem_image_of_mem u (mk_mem_prod ht₀ (mem_univ s₀)), h₀⟩
      (mem_image_of_mem u (mk_mem_prod ht (mem_univ s)))
    rintro _ ⟨y, hy, rfl⟩
    by_contra hcon
    rw [mem_union, mem_compl_iff, not_or, not_not] at hcon
    have := hfr _ ⟨hcon.2, by rw [hR.interior_eq]; exact hcon.1⟩
    rw [hu] at this
    exact (mem_Ioi.1 hy.1).ne' (h'.preimage_curves.subset this)
  obtain ⟨u, hu, hu0, _, ⟨⟨t, s⟩, rfl⟩, hR'⟩ := key φ h
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine ⟨_, u.comp ⟨fun p => (-p.1, p.2), by fun_prop⟩, h.neg, fun y => hu _, by simpa using hu0,
      hsub _ h.neg _ (fun y => hu _) (-t) s (neg_pos.2 ht) (by simpa using hR')⟩
  · exact absurd (h.preimage_curves.symm.subset rfl) (hu (0, s) ▸ hfree _ hR')
  · exact ⟨φ, u, h, hu, hu0, hsub φ h u hu t s ht hR'⟩

end Teichmuller.FurtherTheory
