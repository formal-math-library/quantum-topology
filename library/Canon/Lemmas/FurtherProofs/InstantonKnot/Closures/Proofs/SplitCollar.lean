/-
Thin collars of the surface of a closure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Copies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueExcision
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Comparison

/-!
# Thin collars of the surface of a closure

The surface of a closure has a smooth collar so thin that the upper half of the pieces lies on one
side of it and the lower half on the other, and that it misses a closed set off the surface.

## Main result

* `InstantonKnot.exists_splitCollar`
-/

open Set Topology Function
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A smooth stretch of the line onto a short interval. -/
theorem exists_short_lt {δ : ℝ} (hδ : 0 < δ) : ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧
    (∀ t, 0 < deriv a t) ∧ a 0 = 0 ∧ ∀ t, |a t| < δ := by
  obtain ⟨a, ha, hd, h0, h1⟩ := exists_short
  refine ⟨fun t => δ * a t, contDiff_const.mul ha, fun t => ?_, by simp [h0], fun t => ?_⟩
  · rw [deriv_const_mul _ (ha.differentiable (by simp) t)]
    exact mul_pos hδ (hd t)
  · rw [abs_mul, abs_of_pos hδ]
    nlinarith [h1 t]

variable {M Y : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {oY : Manifold.Orientation (𝓡 3) Y} {T : Type}
  [TopologicalSpace T] {f : M → ℝ} {g : ℝ → ℝ}

/-- **A thin collar of the surface of a closure.** -/
theorem exists_splitCollar [CompactSpace Y] (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    (h : IsHeight γ f g) (i : Fin γ.numAnnuli) (C : γ.Closure oY) (τ : T ≃ₜ C.T) {K : Set Y}
    (hK : IsClosed K) (hKC : ∀ y ∈ K, C.dual y ≠ 1) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (g' : ℕ) (s : Surface.ClosedOriented S g') (u : S × ℝ → Y), (g' : ℤ) = C.genus ∧
        IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u ∧
          IsSplit (piecesHeight f g) (pieces C τ) u ∧ IsDual C.dual u ∧
            (s.orientation.prod Manifold.lineOrientation).Preserves oY u ∧
              Disjoint (range u) K := by
  obtain ⟨S, _, _, _, _, _, _, g', s, u, hg, hs, hu, hd, ho⟩ := exists_closureCollar hb C
  obtain ⟨hneg, hpos⟩ := eventually_sides h i C τ hu hd
  obtain ⟨δ, hδ, h1⟩ := exists_band fun p => ((hneg p).and (hpos p)).and
    (hu.continuous.continuousAt.eventually (hK.isOpen_compl.mem_nhds fun h =>
      hKC _ h ((hd.eq_one_iff _).2 ⟨p, rfl⟩)))
  obtain ⟨a, ha, ha', ha0, haδ⟩ := exists_short_lt hδ
  have hm := strictMono_of_deriv_pos ha'
  have hs' := isLocalDiffeomorph_comp_stretch hs (.refl (𝓡 2) S ∞) ha ha'
  have hF := isFolding_pieces h C τ
  have hu' : IsOpenEmbedding (u ∘ Prod.map id a) :=
    hs'.isLocalHomeomorph.isOpenEmbedding_of_injective
      (hu.injective.comp (Injective.prodMap injective_id hm.injective))
  have hd' := hd.stretch ha.continuous hm ha0
  have hr : range (fun p => u (p, a 0)) = C.surface := by
    ext y
    rw [← hd'.eq_one_iff, C.dual_eq_one, SuturedManifold.Closure.surface]
  -- off the surface the pieces over a point have one height
  have key : ∀ x x' p t, pieces C τ x = u (p, a t) → pieces C τ x' = u (p, a t) → t ≠ 0 →
      piecesHeight f g x = piecesHeight f g x' := fun x x' p t hx hx' ht => by
    have h2 : pieces C τ x ∉ pieces C τ '' {x | piecesHeight f g x = 1} := fun h2 => by
      rw [image_pieces_top h, ← hr, hx] at h2
      obtain ⟨p', hp⟩ := h2
      exact ht (hm.injective (Prod.mk.inj (hu.injective hp)).2).symm
    obtain ⟨h3, h4⟩ := hF.ne_of_notMem h2
    exact (hF.height x x' (hx.trans hx'.symm)).resolve_right fun h5 =>
      h5.elim (fun h5 => h3 h5.1) fun h5 => h4 h5.1
  have hid : s.orientation.Preserves s.orientation (Diffeomorph.refl (𝓡 2) S ∞) := .id _
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, g', s, u ∘ Prod.map id a, hg, hs', ⟨hu', hr.trans (image_pieces_top h C τ).symm,
      fun x p t hx ht => ?_, fun x p t hx ht => ?_⟩, hd', fun p => ?_,
      disjoint_left.2 ?_⟩
  · obtain ⟨x', h2, h3⟩ := (h1 p (a t) (haδ t)).1.1 (by simpa only [ha0] using hm ht)
    rwa [key x x' p t hx h2 ht.ne]
  · obtain ⟨x', h2, h3⟩ := (h1 p (a t) (haδ t)).1.2 (by simpa only [ha0] using hm ht)
    rwa [key x x' p t hx h2 ht.ne']
  · exact (ho _).comp (preserves_stretch hid ha ha' p) ((hs _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_stretch (.refl _ _ _) ha ha' p).mdifferentiableAt (by simp))
  · rintro _ ⟨⟨p, t⟩, rfl⟩
    exact (h1 p (a t) (haδ t)).2

end FurtherProofs.InstantonKnot
