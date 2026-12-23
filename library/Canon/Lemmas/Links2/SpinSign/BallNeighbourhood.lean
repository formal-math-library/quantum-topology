/-
A coordinate ball with strips has a parallelizable neighbourhood.
-/
import Canon.Lemmas.Links2.SpinSign.Neighbourhood
import Canon.Lemmas.Links2.SpinSign.StripFrames
import Canon.Lemmas.Manifold.FramePush
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Lemmas.Skein.CrossingChange
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.StripSurgery

/-!
# Parallelizable neighbourhoods of a ball with strips

In an oriented 3-manifold let finitely many disjoint embedded strips begin and end on a coordinate
ball, which they do not meet otherwise.  The frames of the coordinates of the ball extend over the
strips, so the ball and the strips lie in a connected open subset with a parallelization.

## Main result

* `Published2.Links.FrameSign.exists_opens_ball_strips`
-/

open Module Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.FrameSign

open Skein.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- The frames of the coordinates of an oriented coordinate ball. -/
theorem exists_frames_ball (h : 3 = finrank ℝ E) (hφ : Skein.IsOrientedBall o φ) :
    ∃ e : C(EuclideanSpace ℝ (Fin 3), OrientedFrameBundle o),
      ∀ x, OrientedFrameBundle.proj (e x) = φ x := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  let c : C(EuclideanSpace ℝ (Fin 3), OrientedFrameBundle (Manifold.Orientation.euclidean 3)) :=
    ⟨fun x => ⟨(x, fun k => ⟨x, b k⟩), b, orientation_basisFun_reindex 3 x, fun _ => rfl⟩,
      Continuous.subtype_mk (continuous_id.prodMk (continuous_pi fun k =>
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
          (continuous_id.prodMk continuous_const))) _⟩
  exact ⟨(OrientedFrameBundle.pushMap hφ.2.1 (hφ.1.of_le (by simp))
    (finrank_euclideanSpace_fin.trans h)).comp c, fun x => rfl⟩

/-- **Parallelizable neighbourhoods of a ball with strips.**  In an oriented 3-manifold let finitely
many strips `Λ k` be disjoint and embedded, begin and end on a coordinate ball `φ` and not meet it
otherwise.  Then the ball and the strips lie in a connected open subset with a parallelization. -/
theorem exists_opens_ball_strips [T2Space M] (h : 3 = finrank ℝ E) (hφ : Skein.IsOrientedBall o φ)
    {κ : Type*} [Finite κ] {Λ : κ → C(unitInterval × unitInterval, M)}
    {a c : κ → C(unitInterval, EuclideanSpace ℝ (Fin 3))} (ha : ∀ k t, a k t ∈ Skein.standardBall)
    (hc : ∀ k t, c k t ∈ Skein.standardBall) (hΛa : ∀ k t, Λ k (0, t) = φ (a k t))
    (hΛc : ∀ k t, Λ k (1, t) = φ (c k t)) (hinj : ∀ k k' z z', Λ k z = Λ k' z' → k = k' ∧ z = z')
    (hball : ∀ k z, Λ k z ∈ φ '' Skein.standardBall → z.1 = 0 ∨ z.1 = 1)
    (hint : ∀ k z, I.IsInteriorPoint (Λ k z)) :
    ∃ (V : Opens M) (τ : TangentBundle I V → Fin 3 → ℝ), φ '' Skein.standardBall ⊆ V ∧
      (∀ k z, Λ k z ∈ V) ∧ ConnectedSpace V ∧ IsParallelization I τ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (h ▸ three_pos)
  obtain ⟨e, he⟩ := exists_frames_ball h hφ
  -- the frames of the ball extend over the strips
  choose S hS hSa hSc using fun k => exists_frames_of_sides (Λ k) (e.comp (a k)) (e.comp (c k))
    (fun t => (he _).trans (hΛa k t).symm) fun t => (he _).trans (hΛc k t).symm
  have hmix : ∀ k z x, x ∈ Skein.standardBall → Λ k z = φ x → S k z = e x := by
    rintro k ⟨s, t⟩ x hx hz
    rcases hball k _ ⟨x, hx, hz.symm⟩ with h0 | h0 <;> obtain rfl : s = _ := h0
    · exact (hSa k t).trans (congrArg e (hφ.2.2 (ha k t) hx ((hΛa k t).symm.trans hz)))
    · exact (hSc k t).trans (congrArg e (hφ.2.2 (hc k t) hx ((hΛc k t).symm.trans hz)))
  have himage : OrientedFrameBundle.proj '' (e '' Skein.standardBall ∪ ⋃ k, range (S k)) =
      φ '' Skein.standardBall ∪ ⋃ k, range (Λ k) := by
    simp only [image_union, image_iUnion, image_image, he, ← range_comp, Function.comp_def, hS]
  have hcomp : IsCompact (e '' Skein.standardBall ∪ ⋃ k, range (S k)) :=
    (Skein.isCompact_standardBall.image e.continuous).union
      (isCompact_iUnion fun k => isCompact_range (S k).continuous)
  have hproj : InjOn OrientedFrameBundle.proj (e '' Skein.standardBall ∪ ⋃ k, range (S k)) := by
    rintro _ (⟨x, hx, rfl⟩ | hp) _ (⟨y, hy, rfl⟩ | hq) hpq
    · exact congrArg e (hφ.2.2 hx hy ((he x).symm.trans (hpq.trans (he y))))
    · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hq
      exact (hmix k z x hx ((hS k z).symm.trans (hpq.symm.trans (he x)))).symm
    · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hp
      exact hmix k z y hy ((hS k z).symm.trans (hpq.trans (he y)))
    · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨k', z', rfl⟩ := mem_iUnion.1 hq
      obtain ⟨rfl, rfl⟩ := hinj k k' z z' ((hS k z).symm.trans (hpq.trans (hS k' z')))
      rfl
  have hballc : IsPreconnected (φ '' Skein.standardBall) :=
    Skein.convex_standardBall.isPreconnected.image φ hφ.1.continuous.continuousOn
  have hconn : IsConnected (φ '' Skein.standardBall ∪ ⋃ k, range (Λ k)) := by
    have h0 : φ 0 ∈ φ '' Skein.standardBall := ⟨0, Skein.zero_mem_standardBall, rfl⟩
    refine ⟨⟨_, Or.inl h0⟩, isPreconnected_of_forall (φ 0) ?_⟩
    rintro x (hx | hx)
    · exact ⟨_, subset_union_left, h0, hx, hballc⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact ⟨φ '' Skein.standardBall ∪ range (Λ k),
        union_subset_union_right _ (subset_iUnion_of_subset k subset_rfl), Or.inl h0, Or.inr hk,
        hballc.union (φ (a k 0)) ⟨_, ha k 0, rfl⟩ ⟨(0, 0), hΛa k 0⟩
          (isPreconnected_range (Λ k).continuous)⟩
  obtain ⟨V, τ, hV, hcon, hτ⟩ := exists_opens_isParallelization h hcomp hproj (himage ▸ hconn) (by
    rw [himage]
    rintro _ (⟨x, -, rfl⟩ | hx)
    · exact Skein.StripSurgery.isInteriorPoint_of_isOrientedBall hφ x
    · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hx
      exact hint k z)
  rw [himage] at hV
  exact ⟨V, τ, subset_union_left.trans hV, fun k z => hV (Or.inr (mem_iUnion.2 ⟨k, z, rfl⟩)), hcon,
    hτ⟩

end Published2.Links.FrameSign
