/-
The edge of the product of a surface and an interval, cut where a map to the circle is -1.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.ProductPiece

/-!
# The edge of a product, cut by signs

The side of a product context has two copies of the surface as its edge.  The parts of them where
the angle from `-1` has a given sign have the Euler characteristics of annuli and of the surface.

## Main results

* `FurtherProofs.PropertyP.IsProductContext.apply_eq_zero_iff`
* `FurtherProofs.PropertyP.IsProductContext.eulerCharacteristic_edge`
-/

open Set Function Topology
open scoped Manifold ContDiff Real
open Canon (HasEulerChar)
open Complex (exp I)
open AlgebraicTopology (eulerCharacteristic eulerCharacteristic_eq_other)

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

variable {S N : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {u : S × ℝ → N} {q q' : S → ℝ} {h X κ : N → ℝ} {a b E : N → ℂ}

/-- The edge of the side is the two ends of the product. -/
theorem _root_.FurtherProofs.PropertyP.IsProductContext.apply_eq_zero_iff
    (H : IsProductContext u q q' h a b E) (p : S × ℝ) : h (u p) = 0 ↔ p.2 = -1 ∨ p.2 = 1 := by
  have hh := H.isCompactSide
  have h1 : u ⁻¹' {x | 0 ≤ h x} = univ ×ˢ Icc (-1 : ℝ) 1 := by
    ext ⟨s, t⟩
    refine (H.nonneg_iff _).trans ⟨fun ⟨s', t', ht, he⟩ => ?_, fun ht => ⟨s, t, ht.2, rfl⟩⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (H.isOpenEmbedding.injective he)
    exact ⟨trivial, ht⟩
  have h2 : frontier {x | 0 ≤ h x} = {x | h x = 0} := by
    refine Subset.antisymm ((frontier_le_subset_eq continuous_const
      hh.contMDiff.continuous).trans fun x hx => Eq.symm hx) fun x hx => ?_
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure (Eq.ge hx),
      closure_mono (fun y (hy : h y < 0) => not_le.2 hy) (hh.zero_mem_closure_neg hx)⟩
  have h3 := H.isOpenEmbedding.isOpenMap.preimage_frontier_eq_frontier_preimage
    H.isOpenEmbedding.continuous {x | 0 ≤ h x}
  rw [h1, h2, frontier_univ_prod_eq, frontier_Icc (by norm_num)] at h3
  exact (Set.ext_iff.1 h3 p).trans ⟨And.right, And.intro trivial⟩

variable [T2Space N] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]

/-- **The parts of the edge.**  With the signs of the two flips the parts where the angle is not
positive are annuli; with one sign they are a surface with the Euler characteristic of `S`. -/
theorem _root_.FurtherProofs.PropertyP.IsProductContext.eulerCharacteristic_edge
    (oS : Manifold.Orientation (𝓡 2) S)
    (H : IsProductContext u q q' h a b E) (hq : IsFlip q) (hq' : IsFlip q')
    (hX : ∀ x, h x = 0 → |X x| < π / 2 ∧ E x = -exp (X x * I))
    (hκ : ∀ s, κ (u (s, 1)) = 1 ∧ κ (u (s, -1)) = -1) :
    eulerCharacteristic {x | h x = 0 ∧ κ x * X x ≤ 0} = 0 ∧
      eulerCharacteristic {x | h x = 0 ∧ -1 * X x ≤ 0} = eulerCharacteristic S := by
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_hasEulerChar_sides oS hq.contMDiff hq.mfderiv_ne_zero
  obtain ⟨c', -, hc', -, -⟩ := exists_hasEulerChar_sides oS hq'.contMDiff hq'.mfderiv_ne_zero
  obtain rfl : c = 0 := by
    rw [← hc.eulerCharacteristic_eq, ← eulerCharacteristic_eq_other, hq.eulerCharacteristic_eq_zero]
  obtain rfl : c' = 0 := by
    rw [← hc'.eulerCharacteristic_eq, ← eulerCharacteristic_eq_other,
      hq'.eulerCharacteristic_eq_zero]
  have h0 := H.apply_eq_zero_iff
  have hi : ∀ t, IsEmbedding fun s => u (s, t) := fun t =>
    H.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft t)
  have hU : ∀ {A B : Set S} {T : Set N} {m n : ℤ}, IsClosed A → IsClosed B → HasEulerChar A m →
      HasEulerChar B n → (∀ x ∈ T, h x = 0) → (∀ s, u (s, 1) ∈ T ↔ s ∈ A) →
        (∀ s, u (s, -1) ∈ T ↔ s ∈ B) → eulerCharacteristic T = m + n := by
    intro A B T m n hA hB hm hn hT h1 h2
    obtain rfl : T = (fun s => u (s, 1)) '' A ∪ (fun s => u (s, -1)) '' B := by
      refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ ?_)
      · obtain ⟨s, t, -, rfl⟩ := (H.nonneg_iff x).1 (hT x hx).ge
        rcases (h0 _).1 (hT _ hx) with rfl | rfl
        exacts [.inr ⟨s, (h2 s).1 hx, rfl⟩, .inl ⟨s, (h1 s).1 hx, rfl⟩]
      · exact image_subset_iff.2 fun s hs => (h1 s).2 hs
      · exact image_subset_iff.2 fun s hs => (h2 s).2 hs
    rw [eulerCharacteristic_eq_other]
    refine (Canon.Sutured.Piece.hasEulerChar_union_of_isCompact
      (hA.isCompact.image (hi _).continuous) (hB.isCompact.image (hi _).continuous)
      (disjoint_left.2 ?_) (hm.of_homeomorph ((hi 1).homeomorphImage A))
      (hn.of_homeomorph ((hi (-1)).homeomorphImage B))).eulerCharacteristic_eq
    rintro _ ⟨s, -, rfl⟩ ⟨s', -, he⟩
    have := (Prod.mk.inj (H.isOpenEmbedding.injective he)).2
    norm_num at this
  have hs : ∀ x, h x = 0 → ((E x).im ≤ 0 ↔ 0 ≤ X x) ∧ (0 ≤ (E x).im ↔ X x ≤ 0) := fun x hx => by
    obtain ⟨h1, h2⟩ := hX x hx
    have h3 : X x ∈ Icc (-(π / 2)) (π / 2) := abs_le.1 h1.le
    have h4 : (0 : ℝ) ∈ Icc (-(π / 2)) (π / 2) :=
      ⟨neg_nonpos.2 Real.pi_div_two_pos.le, Real.pi_div_two_pos.le⟩
    have h5 := Real.strictMonoOn_sin.le_iff_le h4 h3
    have h6 := Real.strictMonoOn_sin.le_iff_le h3 h4
    rw [Real.sin_zero] at h5 h6
    rw [h2, Complex.neg_im, Complex.exp_ofReal_mul_I_im, neg_nonpos, neg_nonneg]
    exact ⟨h5, h6⟩
  have h1 : ∀ s, (X (u (s, 1)) ≤ 0 ↔ q s ≤ 0) ∧ (0 ≤ X (u (s, 1)) ↔ 0 ≤ q s) := fun s => by
    obtain ⟨h2, h3⟩ := hs _ ((h0 (s, 1)).2 (.inr rfl))
    obtain ⟨h4, h5⟩ := H.sign_right s
    rw [← h3, ← h2, ← not_lt, ← h4, not_lt]
    exact ⟨Iff.rfl, le_iff_lt_or_eq.trans ((or_congr h4 (eq_comm.trans h5)).symm.trans
      le_iff_lt_or_eq.symm)⟩
  have h2 : ∀ s, 0 ≤ X (u (s, -1)) ↔ q' s ≤ 0 := fun s => by
    rw [← (hs _ ((h0 (s, -1)).2 (.inl rfl))).1, ← not_lt, ← (H.sign_left s).1, not_lt]
  have hcl : IsClosed {s | q s ≤ 0} := isClosed_le hq.contMDiff.continuous continuous_const
  have hcl' : IsClosed {s | q' s ≤ 0} := isClosed_le hq'.contMDiff.continuous continuous_const
  have hm : ∀ s, h (u (s, 1)) = 0 ∧ h (u (s, -1)) = 0 := fun s =>
    ⟨(h0 _).2 (.inr rfl), (h0 _).2 (.inl rfl)⟩
  constructor
  · refine (hU hcl hcl' hc hc' (fun x hx => hx.1) (fun s => ?_) fun s => ?_).trans (add_zero 0)
    · rw [mem_ofPred_eq, (hκ s).1, one_mul, and_iff_right (hm s).1, (h1 s).1, mem_ofPred_eq]
    · rw [mem_ofPred_eq, (hκ s).2, neg_one_mul, neg_nonpos, and_iff_right (hm s).2, h2,
        mem_ofPred_eq]
  · rw [eulerCharacteristic_eq_other S, hcd.eulerCharacteristic_eq, add_comm]
    refine hU (isClosed_le continuous_const hq.contMDiff.continuous) hcl' hd hc' (fun x hx => hx.1)
      (fun s => ?_) fun s => ?_
    · rw [mem_ofPred_eq, neg_one_mul, neg_nonpos, and_iff_right (hm s).1, (h1 s).2, mem_ofPred_eq]
    · rw [mem_ofPred_eq, neg_one_mul, neg_nonpos, and_iff_right (hm s).2, h2, mem_ofPred_eq]

end FurtherProofs.MonopoleKnot.Sides
