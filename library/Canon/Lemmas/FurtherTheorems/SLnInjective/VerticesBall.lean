/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.GermMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionRays
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.SLnCounit.WallBox

/-!
# Pictures of webs in other coordinates

A chart of the thickened surface may be composed with other coordinates, and a ball that is embedded
in its domain gives a coordinate ball of the relations between webs.

## Main results

* `FurtherTheorems.SLnInjective.IsOrientedChart.comp`: a change of coordinates.
* `FurtherTheorems.SLnInjective.IsOrientedChart.hasPicture_comp`: pictures in the new coordinates.
* `FurtherTheorems.SLnInjective.IsOrientedChart.exists_ball`: a ball in a chart.
* `FurtherTheorems.SLnInjective.agreeOutside_of_hasPicture`: webs which agree outside a smaller region.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein FramedWeb

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S} {φ : Space → S × ℝ}
  {Q : Set Space}

/-- A chart is differentiable. -/
theorem IsOrientedChart.mdifferentiableAt (hφ : IsOrientedChart o φ Q) {p : Space} (hp : p ∈ Q) :
    MDifferentiableAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ p :=
  (hφ.contMDiffOn.contMDiffAt (hφ.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)

/-- **A change of coordinates.**  An orientation preserving parametrisation of a part of the domain
of a chart gives another chart. -/
theorem IsOrientedChart.comp (hφ : IsOrientedChart o φ Q) {T : Space → Space} {O : Set Space}
    (hT : ContDiff ℝ ∞ T) (hO : IsOpen O) (hTO : InjOn T O) (hTQ : MapsTo T O Q)
    (h : ∀ p ∈ O, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) T p) : IsOrientedChart o (φ ∘ T) O where
  isOpen := hO
  contMDiffOn := hφ.contMDiffOn.comp hT.contMDiff.contMDiffOn hTQ
  preservesAt p hp := (hφ.preservesAt _ (hTQ hp)).comp (h p hp) (hφ.mdifferentiableAt (hTQ hp))
    (hT.contMDiff.mdifferentiable (by simp) p)
  injOn := hφ.injOn.comp hTO hTQ

/-- **Pictures in other coordinates.**  The picture of a web in a part of a chart is seen in other
coordinates there as the picture of which it is the image. -/
theorem IsOrientedChart.hasPicture_comp (hφ : IsOrientedChart o φ Q) {T : Space → Space}
    {O K B : Set Space} (hT : ContDiff ℝ ∞ T) (hTO : InjOn T O) (hKQ : K ⊆ Q) (hBO : B ⊆ O)
    (hB : MapsTo T B K) {W : FramedWeb (𝓡∂ 2) S n} {A : Set (TangentPair (𝓡 3) Space)}
    {V : Set Space} (hA : ∀ x ∈ A, x.1 ∈ O) (hV : V ⊆ O)
    (h : W.HasPicture φ K (tangentPairMap (J' := 𝓡 3) T '' A) (T '' V) fun _ => ∅) :
    W.HasPicture (φ ∘ T) B A V fun _ => ∅ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hpair : ∀ {x : TangentPair (𝓡 3) Space}, x.1 ∈ B →
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (φ ∘ T) x =
        tangentPairMap φ (tangentPairMap (J' := 𝓡 3) T x) := fun hx =>
    tangentPairMap_comp_apply (hφ.mdifferentiableAt (hKQ (hB hx)))
      (hT.contMDiff.mdifferentiable (by simp) _)
  have hinj : ∀ {p q : Space}, p ∈ B → q ∈ O → T q ∈ K → φ (T q) = φ (T p) → q = p :=
    fun hp hq hqK h => hTO hq (hBO hp) (hφ.injOn (hKQ hqK) (hKQ (hB hp)) h)
  refine ⟨?_, ?_, fun k => ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, p, hp, hpx⟩
      obtain ⟨_, ⟨⟨a, ha, rfl⟩, haK⟩, rfl⟩ := h1.subset ⟨hx, T p, hB hp, hpx⟩
      obtain rfl := hinj hp (hA a ha) haK hpx.symm
      exact ⟨a, ⟨ha, hp⟩, hpair hp⟩
    · rintro ⟨a, ⟨ha, haB⟩, rfl⟩
      have := h1.symm.subset ⟨_, ⟨⟨a, ha, rfl⟩, hB haB⟩, rfl⟩
      rw [← hpair haB] at this
      exact ⟨this.1, a.1, haB, rfl⟩
  · ext x
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      obtain ⟨_, ⟨⟨q, hq, rfl⟩, hqK⟩, h⟩ := h2.subset ⟨hx, T p, hB hp, rfl⟩
      obtain rfl := hinj hp (hV hq) hqK h
      exact ⟨q, ⟨hq, hp⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqB⟩, rfl⟩
      exact ⟨(h2.symm.subset ⟨_, ⟨⟨q, hq, rfl⟩, hB hqB⟩, rfl⟩).1, q, hqB, rfl⟩
  · have h4 := h3 k
    rw [empty_inter, image_empty] at h4 ⊢
    exact subset_eq_empty (inter_subset_inter_right _ (by
      rw [image_comp]
      exact image_mono hB.image_subset)) h4

/-- The points of a web in a chart lie on its picture. -/
theorem exists_mem_of_mem_carrier {φ : Space → S × ℝ} {B : Set Space} (hφ : InjOn φ B)
    {W : FramedWeb (𝓡∂ 2) S n} {A : Set (TangentPair (𝓡 3) Space)} {V : Set Space}
    {T : Fin n → Set Space} (h : W.HasPicture φ B A V T) {p : Space} (hp : p ∈ B)
    (hpW : φ p ∈ W.carrier) : ∃ x ∈ A, x.1 = p := by
  obtain ⟨x, hx, hxp⟩ := hpW
  obtain ⟨y, ⟨hy, hyB⟩, rfl⟩ := h.1.subset ⟨hx, p, hp, hxp.symm⟩
  exact ⟨y, hy, hφ hyB hp hxp⟩

/-- Webs which agree outside a region and have the same points in a part of it agree outside the
remaining part. -/
theorem agreeOutside_of_hasPicture {φ : Space → S × ℝ} {K O : Set Space}
    {W W' : FramedWeb (𝓡∂ 2) S n} {A A' : Set (TangentPair (𝓡 3) Space)} {V V' : Set Space}
    (h : W.HasPicture φ K A V fun _ => ∅) (h' : W'.HasPicture φ K A' V' fun _ => ∅)
    (hW : AgreeOutside (φ '' K) W W') (hA : ∀ x : TangentPair (𝓡 3) Space, x.1 ∈ K → x.1 ∉ O →
      (x ∈ A ↔ x ∈ A')) (hV : ∀ p ∈ K, p ∉ O → (p ∈ V ↔ p ∈ V')) :
    AgreeOutside (φ '' O) W W' := by
  have key : ∀ {W W' : FramedWeb (𝓡∂ 2) S n} {A A' : Set (TangentPair (𝓡 3) Space)}
      {V V' : Set Space}, W.HasPicture φ K A V (fun _ => ∅) → W'.HasPicture φ K A' V' (fun _ => ∅) →
      AgreeOutside (φ '' K) W W' → (∀ x : TangentPair (𝓡 3) Space, x.1 ∈ K → x.1 ∉ O →
        (x ∈ A ↔ x ∈ A')) → (∀ p ∈ K, p ∉ O → (p ∈ V ↔ p ∈ V')) →
      W.frames \ pairsOver (φ '' O) ⊆ W'.frames \ pairsOver (φ '' O) ∧
        W.vertices \ φ '' O ⊆ W'.vertices \ φ '' O ∧
        ∀ k, W.states k \ φ '' O ⊆ W'.states k \ φ '' O := by
    intro W W' A A' V V' h h' hW hA hV
    refine ⟨fun x hx => ⟨?_, hx.2⟩, fun x hx => ⟨?_, hx.2⟩, fun k x hx => ⟨?_, hx.2⟩⟩
    · by_cases hK : x.1 ∈ φ '' K
      · obtain ⟨y, ⟨hy, hyK⟩, rfl⟩ := h.1.subset ⟨hx.1, hK⟩
        exact (h'.1.symm.subset ⟨y, ⟨(hA y hyK fun hO => hx.2 ⟨_, hO, rfl⟩).1 hy, hyK⟩, rfl⟩).1
      · exact (hW.1.subset ⟨hx.1, hK⟩).1
    · by_cases hK : x ∈ φ '' K
      · obtain ⟨y, ⟨hy, hyK⟩, rfl⟩ := h.2.1.subset ⟨hx.1, hK⟩
        exact (h'.2.1.symm.subset ⟨y, ⟨(hV y hyK fun hO => hx.2 ⟨_, hO, rfl⟩).1 hy, hyK⟩, rfl⟩).1
      · exact (hW.2.1.subset ⟨hx.1, hK⟩).1
    · by_cases hK : x ∈ φ '' K
      · obtain ⟨y, ⟨hy, -⟩, -⟩ := (h.2.2 k).subset ⟨hx.1, hK⟩
        exact hy.elim
      · exact ((hW.2.2 k).subset ⟨hx.1, hK⟩).1
  obtain ⟨h1, h2, h3⟩ := key h h' hW hA hV
  obtain ⟨h4, h5, h6⟩ := key h' h ⟨hW.1.symm, hW.2.1.symm, fun k => (hW.2.2 k).symm⟩
    (fun x hK hO => (hA x hK hO).symm) fun p hK hO => (hV p hK hO).symm
  exact ⟨h1.antisymm h4, h2.antisymm h5, fun k => (h3 k).antisymm (h6 k)⟩

/-- A map which is the identity on the standard ball is the identity on the tangent vectors
there. -/
theorem tangentPairMap_eq_self_of_eqOn {c : Space → Space} (hc : Differentiable ℝ c)
    (h : ∀ x ∈ standardBall, c x = x) {x : TangentPair (𝓡 3) Space} (hx : x.1 ∈ standardBall) :
    tangentPairMap (J' := 𝓡 3) c x = x := by
  have hd : @Eq (Space →L[ℝ] Space) (mfderiv (𝓡 3) (𝓡 3) c x.1)
      (ContinuousLinearMap.id ℝ Space) := by
    rw [← mfderivWithin_eq_mfderiv (SLnCounit.uniqueMDiffOn_standardBall x.1 hx)
      (hc.mdifferentiable x.1), mfderivWithin_congr (f := id) h (h _ hx), mfderivWithin_id
        (SLnCounit.uniqueMDiffOn_standardBall x.1 hx)]
    rfl
  exact tangentPair_ext (h _ hx) (congrArg (fun L : Space →L[ℝ] Space => L x.2.1) hd)
    (congrArg (fun L : Space →L[ℝ] Space => L x.2.2) hd)

/-- **A ball in a chart.**  An orientation preserving embedding of the standard ball into the domain
of a chart gives a coordinate ball, in which webs have the pictures that are drawn in the chart by
the embedding. -/
theorem IsOrientedChart.exists_ball (hφ : IsOrientedChart o φ Q) {α : Space → Space}
    (hα : ContDiff ℝ ∞ α)
    (hαo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) α)
    (hαi : Injective α) (hαQ : α '' standardBall ⊆ Q) :
    ∃ ψ : Space → S × ℝ, IsOrientedBall (thickenedOrientation o) ψ ∧
      ψ '' standardBall = φ '' (α '' standardBall) ∧
      ∀ (W : FramedWeb (𝓡∂ 2) S n) (A : Set (TangentPair (𝓡 3) Space)) (V : Set Space),
        W.HasPicture φ (α '' standardBall) (tangentPairMap (J' := 𝓡 3) α '' A) (α '' V)
          (fun _ => ∅) → W.HasPicture ψ standardBall A V fun _ => ∅ := by
  obtain ⟨δ, hδ, hδQ⟩ := exists_centredCube_subset (hφ.isOpen.preimage hα.continuous)
    fun x hx => hαQ ⟨x, hx, rfl⟩
  have hc := contDiff_ballCompress δ
  have hcQ : ∀ x, α (ballCompress δ x) ∈ Q := fun x =>
    hδQ fun k => (abs_ballCompress_lt hδ x k).le
  have hcid : ∀ x ∈ standardBall, ballCompress δ x = x := fun x hx =>
    ballCompress_of_mem_standardBall hδ hx
  have hαc : ContDiff ℝ ∞ fun x => α (ballCompress δ x) := hα.comp hc
  have himg : (fun x => φ (α (ballCompress δ x))) '' standardBall = φ '' (α '' standardBall) := by
    rw [← image_comp]
    exact image_congr fun x hx => by rw [comp_apply, hcid x hx]
  refine ⟨fun x => φ (α (ballCompress δ x)), ⟨?_, fun x => ?_, fun x hx y hy h => ?_⟩, himg,
    fun W A V h => ?_⟩
  · exact fun x => (hφ.contMDiffOn.contMDiffAt (hφ.isOpen.mem_nhds (hcQ x))).comp x
      (hαc.contMDiff x)
  · exact (hφ.preservesAt _ (hcQ x)).comp (f := fun x => α (ballCompress δ x))
      ((hαo _).comp (preserves_ballCompress hδ x) (hα.contMDiff.mdifferentiable (by simp) _)
        (hc.contMDiff.mdifferentiable (by simp) _)) (hφ.mdifferentiableAt (hcQ x))
      (hαc.contMDiff.mdifferentiable (by simp) _)
  · have h1 := hαi (hφ.injOn (hcQ x) (hcQ y) h)
    rwa [hcid x hx, hcid y hy] at h1
  · have hpair : ∀ x ∈ (pairsOver standardBall : Set (TangentPair (𝓡 3) Space)),
        tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun x => φ (α (ballCompress δ x))) x =
          tangentPairMap φ (tangentPairMap (J' := 𝓡 3) α x) := fun x hx => by
      have h1 : tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (ballCompress δ) x = x :=
        tangentPairMap_eq_self_of_eqOn (hc.differentiable (by simp)) hcid hx
      have h2 := tangentPairMap_comp_apply (J := 𝓡 3) (J' := 𝓡 3) (J'' := 𝓡 3)
        (φ := ballCompress δ) (ψ := α) (x := x) (hα.contMDiff.mdifferentiable (by simp) _)
        (hc.contMDiff.mdifferentiable (by simp) _)
      have h3 := tangentPairMap_comp_apply (J := 𝓡 3) (J' := 𝓡 3) (J'' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (φ := fun x => α (ballCompress δ x)) (ψ := φ) (x := x) (hφ.mdifferentiableAt (hcQ _))
        (hαc.contMDiff.mdifferentiable (by simp) _)
      rw [h1] at h2
      exact h3.trans (congrArg _ h2)
    have hinter : ∀ X : Set Space, α '' X ∩ α '' standardBall = α '' (X ∩ standardBall) := fun X =>
      (image_inter hαi).symm
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, fun k => ?_⟩
    · rw [himg, h1]
      have e : tangentPairMap (J' := 𝓡 3) α '' A ∩ pairsOver (α '' standardBall) =
          tangentPairMap α '' (A ∩ pairsOver standardBall) := by
        ext x
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, p, hp, hpa⟩
          exact ⟨a, ⟨ha, show a.1 ∈ _ from hαi hpa ▸ hp⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, a.1, hp, rfl⟩
      rw [e, ← image_comp]
      exact image_congr fun x hx => (hpair x hx.2).symm
    · rw [himg, h2, hinter, ← image_comp]
      exact image_congr fun x hx => by rw [comp_apply, hcid x hx.2]
    · rw [himg, h3 k]
      simp

end FurtherTheorems.SLnInjective
