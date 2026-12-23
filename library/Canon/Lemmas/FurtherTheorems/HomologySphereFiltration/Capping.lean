/-
Punctured manifolds are capped by the manifold.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Capping
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.Puncture

/-!
# Capping a punctured manifold

A map of a cobordism into a closed manifold is positive as soon as it is smooth and positive on an
open part of some oriented piece.  So a punctured manifold, with its ball put back, is the manifold.

## Main results

* `FurtherTheorems.HomologySphereFiltration.isPositiveAlong_of_isOrientedPiece`.
* `FurtherTheorems.HomologySphereFiltration.IsReversedBall.exists_capping_puncture` and
  `IsReversedBall.isCappedBy_puncture`.
-/

open AlgebraicTopology Set Topology TopManifold TopologicalSpace Module Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

open FiniteTypeFoundations FiniteTypeFoundations.LocalDegree

/-- A map which is smooth and positive on a part of an oriented piece is positive. -/
theorem isPositiveAlong_of_isOrientedPiece {M : Cobordism 0 0}
    {P : BordismB.ClosedOrientedManifold 3}
    {ι : C(M.carrier, P.carrier)} {W : Type} [TopologicalSpace W] [ChartedSpace Space W]
    [IsManifold (𝓡 3) ∞ W] {oW : Manifold.Orientation (𝓡 3) W} {j : W → M.carrier}
    (hj : IsOrientedPiece oW M.orientation j) {O : Set W} (hO : IsOpen O) (hne : O.Nonempty)
    (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (ι ∘ j) O)
    (hp : ∀ w ∈ O, oW.PreservesAt P.orientation (ι ∘ j) w) : M.IsPositiveAlong P ι := by
  have := M.isTopologicalManifold.t2Space
  obtain ⟨φ, hφ, hφO⟩ := exists_isReversedBall (-oW) hO hne
  have hφp : (Manifold.Orientation.euclidean 3).Preserves oW φ := by
    have := hφ.reverses
    rwa [Manifold.Orientation.Reverses, Manifold.Orientation.neg_neg] at this
  have hmem : ∀ v, φ v ∈ O := fun v => hφO ⟨v, rfl⟩
  have he : IsOpenEmbedding (j ∘ φ) := hj.1.comp hφ.isOpenEmbedding
  refine ⟨univ, j ∘ φ, he.continuous.continuousOn, isOpen_univ, univ_nonempty,
    he.comp isOpen_univ.isOpenEmbedding_subtypeVal,
    hs.comp hφ.contMDiff.contMDiffOn fun v _ => hmem v, fun v _ => ?_, fun v _ => ?_⟩
  · exact (hp _ (hmem v)).comp (hφp v) ((hs.contMDiffAt (hO.mem_nhds (hmem v))).mdifferentiableAt
      (by simp)) (hφ.contMDiff.mdifferentiableAt (by simp))
  · obtain ⟨-, hint, -⟩ := hj.2 (φ v)
    refine ⟨hint, ?_⟩
    rw [localClass_eq M.orientation ⟨(j ∘ φ) v, hint⟩]
    exact (hasSimplexClass_iff_carries _ he.injective.injOn isOpen_univ Subset.rfl (mem_univ v)
      _).2 (hj.carries_comp isOpen_univ (mem_univ v) hφ.contMDiff.continuous.continuousOn
        hφ.injective.injOn (hφ.contMDiff.mdifferentiableAt (by simp)) (hφp v))

variable {N : Type} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N} {i : Space → N} [T2Space N] [SecondCountableTopology N]
  [CompactSpace N] [ConnectedSpace N]

/-- **The manifold caps the punctured manifold**, with the data: the ball is the image of the
standard cube. -/
theorem IsReversedBall.exists_capping_puncture (h : IsReversedBall oN i) :
    ∃ (ι : C(h.puncture.carrier, N)) (j : C(closedBall (0 : Space) 1, N)),
      IsEmbedding ι ∧ IsEmbedding j ∧ range ι ∪ range j = univ ∧
      range ι ∩ range j = ι '' range h.puncture.param ∧
      range ι ∩ range j = j '' {x | ‖(x : Space)‖ = 1} ∧
      h.puncture.IsPositiveAlong { carrier := N, orientation := oN } ι ∧
      range ι = (i '' openCube)ᶜ ∧ range j = i '' standardCube := by
  obtain ⟨b, hb, ho, hc, hs⟩ := exists_ball_reading h.isOpenEmbedding
  let ι : C(h.puncture.carrier, N) := ⟨fun x => (x : ↥(i '' openCube)ᶜ).1, continuous_subtype_val⟩
  have hι : range ι = (i '' openCube)ᶜ := Subtype.range_coe
  have hj : range (b ∘ (Subtype.val : closedBall (0 : Space) 1 → Space)) = i '' standardCube := by
    rw [range_comp, Subtype.range_coe, hc]
  have hms : (i '' openCube)ᶜ ∩ i '' standardCube = i '' modelSurface 0 0 := by
    ext x
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      exact ⟨p, mem_modelSurface_zero.2 ⟨hp, fun hp' => hx ⟨p, hp', rfl⟩⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hp, hp'⟩ := mem_modelSurface_zero.1 hp
      exact ⟨fun ⟨q, hq, e⟩ => hp' (h.injective e ▸ hq), p, hp, rfl⟩
  refine ⟨ι, ⟨b ∘ Subtype.val, hb.continuous.comp continuous_subtype_val⟩, IsEmbedding.subtypeVal,
    hb.isEmbedding.comp IsEmbedding.subtypeVal, ?_, ?_, ?_, ?_, hι, hj⟩
  · show range ι ∪ range (b ∘ Subtype.val) = univ
    rw [hι, hj, union_comm, ← compl_subset_iff_union, compl_subset_compl]
    exact image_mono fun x hx => (mem_openCube_iff.1 hx).1
  · show range ι ∩ range (b ∘ Subtype.val) = _
    rw [hι, hj, hms, ← range_comp]
    ext x
    exact ⟨fun ⟨p, hp, e⟩ => ⟨⟨p, hp⟩, e⟩, fun ⟨p, e⟩ => ⟨p, p.2, e⟩⟩
  · show range ι ∩ range (b ∘ Subtype.val) = (b ∘ Subtype.val) '' _
    rw [hι, hj, hms, hs]
    ext x
    exact ⟨fun ⟨p, hp, e⟩ => ⟨⟨p, sphere_subset_closedBall hp⟩, mem_sphere_zero_iff_norm.1 hp, e⟩,
      fun ⟨p, hp, e⟩ => ⟨p, mem_sphere_zero_iff_norm.2 hp, e⟩⟩
  · let U : Opens N := ⟨(i '' standardCube)ᶜ, h.isClosed_image_standardCube.isOpen_compl⟩
    have hU : ∀ w ∈ U, w ∈ (i '' openCube)ᶜ := fun w hw ⟨p, hp, e⟩ =>
      hw ⟨p, (mem_openCube_iff.1 hp).1, e⟩
    refine isPositiveAlong_of_isOrientedPiece
      (h.isOrientedPiece_puncture U (fun w hw => hw) (j := fun w => ⟨w, hU w w.2⟩) fun w => rfl)
      isOpen_univ ?_ (contMDiff_subtype_val (U := U)).contMDiffOn
      fun w _ => oN.restrictOpens_preserves U w
    refine ⟨⟨i !₂[2, 0, 0], fun ⟨p, hp, e⟩ => ?_⟩, mem_univ _⟩
    have := hp.1
    rw [h.injective e] at this
    norm_num at this

/-- **A punctured manifold is capped by the manifold.** -/
theorem IsReversedBall.isCappedBy_puncture (h : IsReversedBall oN i) :
    h.puncture.IsCappedBy { carrier := N, orientation := oN } := by
  obtain ⟨ι, j, hι, hj, h1, h2, h3, h4, -⟩ := h.exists_capping_puncture
  exact ⟨ι, j, hι, hj, h1, h2, h3, h4⟩

end FurtherTheorems.HomologySphereFiltration

end
