/-
The closure of a product.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.JoinedClosures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.HandleSeam
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.ProductCopy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.ProductPiece
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SeamContext
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.FlatContext

/-!
# The closure of a product

The product of a surface and an interval, with a flip on each of its two ends as the sign, has a
closure with a handle.  The product is the side of a context there, and the height and the map of
the context are constant in the middle of it.

## Main results

* `MonopoleKnot.Sides.exists_isProductContext`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff
open Sutured (SuturedManifold)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP InstantonKnot

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- **The closure of a product** of a surface and an interval, with a handle and a product context.
The complexity of the context is as large as one likes. -/
theorem exists_isProductContext [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (oS : Manifold.Orientation (𝓡 2) S) {q q' : S → ℝ} (hq : IsFlip q) (hq' : IsFlip q') (m : ℤ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o) (K : BoundaryCollar M) (n : ℕ)
      (d : Discs n γ.numAnnuli) (B : Bulk K γ d) (E : EndSurface γ 1 γ.rPlus d)
      (E' : EndSurface γ (-1) γ.rMinus d) (φ : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S) (C : Seam B E E' φ)
      (Q : Set (Surface.standard n)) (a b : Surface.standard n → ℂ) (c : ℝ → Surface.standard n)
      (k : C.Y → ℝ) (F : C.Y → ℂ) (δ : ℝ) (u : S × ℝ → C.Y) (h : C.Y → ℝ) (G : C.Y → ℂ),
      γ.IsBalanced ∧ IsHandlePair Q a b c ∧ (∀ i w, d.disc i w ∉ Q) ∧
        (∀ x ∈ Q, φ (E.kB x) = E'.kB x) ∧ CompactSpace C.Y ∧ ConnectedSpace C.Y ∧
        IsSide C k F δ ∧ (∀ y, k y ≤ 0 → ∀ᶠ z in 𝓝 y, h z = k z ∧ G z = F z) ∧
        IsProductContext u q q' h (spread C Q a) (spread C Q b) G ∧ m ≤ complexity G := by
  obtain ⟨M, _, _, _, _, _, o, γ, X, _, _, _, _, _, oX, h₀, s₀, e₀, c₀, hγ, he₀, hh₀, r, hr, hs₀⟩ :=
    exists_product oS hq hq'
  have hT := tori_eq_empty_of_meets_annuli hγ.2.2
  obtain ⟨K⟩ := exists_boundaryCollar M
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, AlgebraicTopology.eulerCharacteristic γ.rPlus + m ≤ 2 * n ∧
      AlgebraicTopology.eulerCharacteristic γ.rPlus + 2 ≤ 2 * n :=
    ⟨(AlgebraicTopology.eulerCharacteristic γ.rPlus).toNat + m.toNat + 1, by omega, by omega⟩
  obtain ⟨d, B, E, E', φ, C, Q, a, b, c, hH, hQd, hQ⟩ := exists_seam_isHandle K hγ n
  have := C.compactSpace hT
  have := E.compactSpace γ.isSide_rPlus
  have := connectedSpace_of_isBalanced (C.closure hT) hγ
  obtain ⟨g, hg, hgt⟩ := exists_isOfType_dual hγ (C.closure hT)
  obtain ⟨k, s, e, F, δ, H, he, hs⟩ := exists_isSide C hT
  have h1 : {y | F y = 1} = {y | (C.closure hT).dual y = 1} := ext fun y =>
    (H.eq_one_iff y).trans ((turn_eq_one_iff C).trans C.dual_eq_one_iff.symm)
  rw [← h1] at hgt
  have h2 : m + 2 ≤ 2 * g ∧ 2 ≤ g := by
    have h3 : (C.closure hT).genusT = n + 1 := rfl
    have h4 := (C.closure hT).genus_eq
    omega
  have hC := H.isContext hH hQd hQ hgt h2.2
  obtain ⟨u, hu, hul, hku, hk0, hsu⟩ := exists_isOpenEmbedding_of_isSideCopy c₀ he₀ hh₀ he
  have hmid : ∀ {t : ℝ}, |t| ≤ 1 / 2 → t ∈ Icc (-1 : ℝ) 1 ∧ t ^ 2 ≠ 1 := fun {t} ht => by
    have h3 := abs_le.1 ht
    exact ⟨⟨by linarith, by linarith⟩, by nlinarith⟩
  obtain ⟨h, G, hG, hpos, hout, hflat⟩ := hC.exists_flat
    (C := u '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2)))
    ((isCompact_univ.prod isCompact_Icc).image hu.continuous).isClosed (by
      rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      obtain ⟨h3, h4⟩ := hmid (abs_le.2 ht)
      exact ((hku _).2 ⟨x, t, h3, rfl⟩).lt_of_ne fun h5 => h4 ((hk0 x t h3).1 h5.symm))
  have hsign : ∀ x t, t ^ 2 = 1 → (0 < s₀ (c₀ (x, t)) ↔ (G (u (x, t))).im < 0) ∧
      (s₀ (c₀ (x, t)) = 0 ↔ (G (u (x, t))).im = 0) := fun x t ht => by
    have h3 := (hk0 x t (abs_le.1 (sq_le_one_iff_abs_le_one t |>.1 ht.le))).2 ht
    rw [(hout _ h3.le).self_of_nhds.2]
    exact ⟨(hsu x t ht).1.symm.trans (hs _ h3).1, (hsu x t ht).2.symm.trans (hs _ h3).2⟩
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o, γ, K, _,
    d, B, E, E', φ, C, Q, a, b, c, k, F, δ, u, h, G, hγ, hH, hQd, hQ, inferInstance, inferInstance,
    H, hout, ⟨hG, hu, hul, fun y => ?_, fun x t ht => ?_, fun x => ?_, fun x => ?_⟩, ?_⟩
  · rw [← hku, ← not_lt, ← not_lt]
    refine not_congr ⟨fun h3 => ?_, fun h3 => ?_⟩
    · have h4 := not_lt.1 fun h4 => ((hpos y).2 h4).not_gt h3
      rwa [← (hout y h4).self_of_nhds.1]
    · rwa [(hout y h3.le).self_of_nhds.1]
  · exact (hflat _ ⟨(x, t), ⟨mem_univ x, abs_le.1 ht⟩, rfl⟩).self_of_nhds
  · obtain ⟨h3, h4⟩ := hsign x 1 (one_pow 2)
    rw [(hs₀ x).1] at h3 h4
    exact ⟨(mul_pos_iff_of_pos_left hr).symm.trans h3,
      by rw [← h4, mul_eq_zero, or_iff_right hr.ne']⟩
  · obtain ⟨h3, h4⟩ := hsign x (-1) (by norm_num)
    rw [(hs₀ x).2] at h3 h4
    have h5 : 0 ≤ -(r * q' x) ↔ (G (u (x, -1))).im ≤ 0 := by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h3, eq_comm, h4]
    exact ⟨by rw [← mul_pos_iff_of_pos_left hr, ← not_le, ← not_le, ← h5, neg_nonneg],
      by rw [← h4, neg_eq_zero, mul_eq_zero, or_iff_right hr.ne']⟩
  · have h3 : {y | G y = 1} = {y | F y = 1} := ext fun y => by
      rcases le_or_gt (k y) 0 with h3 | h3
      · exact iff_of_eq (congrArg (· = 1) (hout y h3).self_of_nhds.2)
      · refine iff_of_false (fun h4 => ?_) fun h4 => ?_
        · exact absurd (hG.re_neg y ((hpos y).2 h3).le) (by rw [h4]; norm_num)
        · exact absurd (hC.re_neg y h3.le) (by rw [h4]; norm_num)
    rw [complexity, h3, hgt.eulerCharacteristic_eq_of_compact.2]
    push_cast
    linarith [h2.1]

end FurtherProofs.MonopoleKnot.Sides
