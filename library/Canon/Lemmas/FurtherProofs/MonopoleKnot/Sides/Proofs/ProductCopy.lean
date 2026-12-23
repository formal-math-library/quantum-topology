/-
Copies of a product side in closed manifolds.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Lemmas.BordismPresentation.Generation.Handle.DiscSquash
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.SideEmbedding
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Copies of a product

If a sutured manifold is the product of a surface and an interval, then every copy of it in a closed
manifold is parametrised by the product of the surface and the line.

## Main results

* `MonopoleKnot.Sides.exists_isOpenEmbedding_of_isSideCopy`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

section Signs

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {X N : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oX : Manifold.Orientation (𝓡 3) X} {oN : Manifold.Orientation (𝓡 3) N} {h s : X → ℝ}
  {k r : N → ℝ} {e : M → X} {f : M → N}

/-- The boundary goes to the edge. -/
theorem height_eq_zero_iff (he : γ.IsSideCopy oX h s e) {x : M} :
    h (e x) = 0 ↔ x ∈ (𝓡∂ 3).boundary M := by
  refine ⟨fun h0 => ?_, fun hx => he.image_boundary.le (mem_image_of_mem e hx)⟩
  obtain ⟨y, hy, hxy⟩ := he.image_boundary.ge h0
  exact he.isEmbedding.injective hxy ▸ hy

/-- Two copies of a sutured manifold have the same signs on the edge. -/
theorem sign_iff_of_isSideCopy (he : γ.IsSideCopy oX h s e) (hf : γ.IsSideCopy oN k r f) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M) :
    (0 < r (f x) ↔ 0 < s (e x)) ∧ (r (f x) = 0 ↔ s (e x) = 0) := by
  obtain ⟨δ, hδ, hA, hP, hm⟩ := he.exists_width
  obtain ⟨ε, hε, hA', hP', hm'⟩ := hf.exists_width
  have h1 := hδ.1
  have h2 := hε.1
  have hb := γ.boundary_eq.subset hx
  rw [he.tori_eq, union_empty] at hb
  rcases hb with (hb | hb) | hb
  · have h3 := hP x hb
    have h4 := hP' x hb
    exact ⟨iff_of_true (h2.trans_le h4) (h1.trans_le h3), iff_of_false (by linarith) (by linarith)⟩
  · have h3 := hm x hb
    have h4 := hm' x hb
    exact ⟨iff_of_false ((h4.trans (neg_nonpos.2 h2.le)).not_gt)
        ((h3.trans (neg_nonpos.2 h1.le)).not_gt), iff_of_false
        (by linarith) (by linarith)⟩
  · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hb
    rw [hA i z t ⟨ht.1.le, ht.2.le⟩, hA' i z t ⟨ht.1.le, ht.2.le⟩]
    exact ⟨by rw [mul_pos_iff_of_pos_left h1, mul_pos_iff_of_pos_left h2],
      by simp [h1.ne', h2.ne']⟩

end Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [CompactSpace S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {X N : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [T2Space X]
  [SigmaCompactSpace X] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [Nonempty N]
  {oX : Manifold.Orientation (𝓡 3) X} {oN : Manifold.Orientation (𝓡 3) N} {h s : X → ℝ}
  {k r : N → ℝ} {e : M → X} {f : M → N}

/-- The line is embedded in a neighbourhood of an interval, which stays where it is. -/
theorem exists_shortened {V : Set ℝ} (hV : IsOpen V) (h : Icc (-1) 1 ⊆ V) :
    ∃ a : ℝ → ℝ, IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ a ∧ Injective a ∧ (∀ t, a t ∈ V) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, a t = t := by
  obtain ⟨δ, hδ, h1⟩ := isCompact_Icc.exists_thickening_subset_open hV h
  obtain ⟨a, ha, hai, hab, ha1⟩ := BordismPresentation.Handle.exists_squash ℝ
    (show 1 < (1 + δ) ^ 2 by nlinarith)
  refine ⟨a, ha, hai, fun t => h1 (Metric.mem_thickening_iff.2 ?_), fun t ht => ha1 t (abs_le.2 ht)⟩
  have h2 : |a t| < 1 + δ := abs_lt_of_sq_lt_sq (by simpa using hab t)
      (add_nonneg zero_le_one hδ.le)
  rw [abs_lt] at h2
  rcases le_total (a t) (-1) with h3 | h3
  · exact ⟨-1, by norm_num, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  rcases le_total (a t) 1 with h4 | h4
  · exact ⟨a t, ⟨h3, h4⟩, by rwa [dist_self]⟩
  · exact ⟨1, by norm_num, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩

/-- **A copy of a product side** in a closed manifold is parametrised by the product of the surface
and the line. -/
theorem exists_isOpenEmbedding_of_isSideCopy (c : (S × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ X)
    (he : γ.IsSideCopy oX h s e) (hh : ∀ x t, h (c (x, t)) = 1 - t ^ 2)
    (hf : γ.IsSideCopy oN k r f) :
    ∃ u : S × ℝ → N, IsOpenEmbedding u ∧ IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u ∧
      (∀ y, 0 ≤ k y ↔ ∃ x, ∃ t ∈ Icc (-1 : ℝ) 1, u (x, t) = y) ∧
      (∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, k (u (x, t)) = 0 ↔ t ^ 2 = 1) ∧
      ∀ x t, t ^ 2 = 1 → (0 < r (u (x, t)) ↔ 0 < s (c (x, t))) ∧
        (r (u (x, t)) = 0 ↔ s (c (x, t)) = 0) := by
  obtain ⟨W, j, hW, heW, hj, hjl, hje⟩ := exists_embedding_comp_eq he.contMDiff
    he.isEmbedding.injective he.injective_mfderiv hf.contMDiff hf.isEmbedding.injective
    hf.injective_mfderiv
  have hside : ∀ x t, t ∈ Icc (-1 : ℝ) 1 ↔ ∃ m, e m = c (x, t) := fun x t => by
    rw [← mem_range, he.range_eq, mem_ofPred_eq, hh, sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]
    rfl
  obtain ⟨U, V, -, hV, hU, hIV, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (hW.preimage c.continuous) (by
      rintro ⟨x, t⟩ ⟨-, ht⟩
      obtain ⟨m, hm⟩ := (hside x t).1 ht
      rw [mem_preimage, ← hm]
      exact heW (mem_range_self m))
  obtain ⟨a, ha, hai, haV, ha1⟩ := exists_shortened hV hIV
  have hcW : ∀ x t, c (x, a t) ∈ W := fun x t => hUV ⟨hU (mem_univ x), haV t⟩
  let u : S × ℝ → N := fun p => j (c (p.1, a p.2))
  have hul : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u := fun p =>
    ((((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph p.1).prodMap (ha p.2)).comp _ _
      (c.isLocalDiffeomorph (p.1, a p.2))).comp _ _ (hjl _ (hcW _ _))
  have hui : Injective u := fun p p' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (c.injective (hj (hcW _ _) (hcW _ _) h))
    exact Prod.ext h1 (hai h2)
  have hu : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ m, e m = c (x, t) ∧ f m = u (x, t) := fun x t ht => by
    obtain ⟨m, hm⟩ := (hside x t).1 ht
    refine ⟨m, hm, ?_⟩
    rw [← hje, hm]
    exact congrArg (fun t => j (c (x, t))) (ha1 t ht).symm
  refine ⟨u, hul.isLocalHomeomorph.isOpenEmbedding_of_injective hui, hul, fun y => ?_,
    fun x t ht => ?_, fun x t ht => ?_⟩
  · constructor
    · intro hy
      obtain ⟨m, rfl⟩ := hf.range_eq.ge hy
      obtain ⟨⟨x, t⟩, hx⟩ : ∃ p, c p = e m := ⟨_, c.apply_symm_apply _⟩
      have ht := (hside x t).2 ⟨m, hx.symm⟩
      obtain ⟨m', h1, h2⟩ := hu x t ht
      exact ⟨x, t, ht, by rw [← h2, he.isEmbedding.injective (h1.trans hx)]⟩
    · rintro ⟨x, t, ht, rfl⟩
      obtain ⟨m, -, h2⟩ := hu x t ht
      exact h2 ▸ hf.range_eq.le (mem_range_self m)
  · obtain ⟨m, h1, h2⟩ := hu x t ht
    rw [← h2, height_eq_zero_iff hf, ← height_eq_zero_iff he, h1, hh, sub_eq_zero, eq_comm]
  · obtain ⟨m, h1, h2⟩ := hu x t (abs_le.1 ((sq_le_one_iff_abs_le_one t).1 ht.le))
    rw [← h1, ← h2]
    exact sign_iff_of_isSideCopy he hf ((height_eq_zero_iff he).1 (by rw [h1, hh, ht, sub_self]))

end FurtherProofs.MonopoleKnot.Sides
