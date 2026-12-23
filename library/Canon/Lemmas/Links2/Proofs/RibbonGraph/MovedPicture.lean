import Canon.Bridge.Proofs.Skein.Ribbon.PictureOf
import Canon.Lemmas.Skein.RibbonSkein.Basic
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion

/-!
# Images of graphs and of their pictures

The image of a closed ribbon graph under a smooth injective immersion that keeps orientations has
the image of its picture.

## Main results

* `Published2.Links.RibbonGraph.isPictureOf_map`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o' : Manifold.Orientation (𝓡 3) N}
  {S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
  {A : RibbonGraphB.InManifold V o} {A' : RibbonGraphB.InManifold V o'}

/-- **The image of a graph has the image of its picture**, for a smooth injective immersion that
keeps orientations. -/
theorem isPictureOf_map {f : M → N} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x)) (ho : o.Preserves o' f)
    (hA : IsPictureOf S A) (h : A.IsImage f A') : IsPictureOf (S.map hf hinj himm) A' := by
  have hdom : ∀ a, (S.map hf hinj himm).1.domain a = S.1.domain a := by rintro (i | i) <;> rfl
  have hcol : ∀ a, (S.map hf hinj himm).1.strandColour a = S.1.strandColour a := by
    rintro (i | i) <;> rfl
  obtain ⟨hs, hc⟩ := id h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← A'.support_eq_carrier, ← h.image_support, A.support_eq_carrier, hA.carrier_eq]
    exact (S.1.image_map hf hinj himm).symm
  · rw [hc, hA.coupons_eq]
    ext w
    constructor
    · rintro ⟨w₀, ⟨c, hc, ρ, hρ, hρ'⟩, rfl⟩
      exact ⟨c, hc, ρ, fun q => congrArg f (hρ q), hρ'⟩
    · rintro ⟨c, hc, ρ, hρ, hρ'⟩
      exact ⟨(fun q => S.1.coupon c (ρ q), w.2), ⟨c, hc, ρ, fun _ => rfl, hρ'⟩,
        Prod.ext (funext fun q => (hρ q).symm) rfl⟩
  · intro z' hz'
    rw [hs] at hz'
    obtain ⟨z, hz, rfl⟩ := hz'
    obtain ⟨a, t, ht, r, hr, hz1, hz2, hz3, hz4⟩ := hA.exists_strand z hz
    refine ⟨a, t, (hdom a).symm ▸ ht, r, hr, ?_, ?_, hz3.trans (hcol a).symm, ?_⟩
    · exact (congrArg f hz1).trans (S.1.curve_map hf hinj himm a t).symm
    · refine Eq.trans ?_ (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => r • v)
        (S.1.velocity_map hf hinj himm a ht).symm)
      refine (congrArg (mfderiv (𝓡 3) (𝓡 3) f z.1) hz2).trans ?_
      rw [hz1]
      exact map_smul _ r _
    · obtain ⟨hdim, hp⟩ := (o.preservesAt_iff_other o' f z.1).1 (ho z.1)
      refine Eq.mp (congrArg (IsPositiveFrame _) (funext fun i => ?_)) ((hp _).1 hz4)
      simp only [Canon.frameMap, frame3]
      rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast hdim i) =
        Fin.cast finrank_euclideanSpace_fin i from Fin.ext rfl]
      generalize Fin.cast finrank_euclideanSpace_fin i = k
      fin_cases k
      · rfl
      · exact (congrArg (fun x : M => (mfderiv (𝓡 3) (𝓡 3) f x :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (S.1.band a t).2) hz1).trans
          (congrArg (fun b : TangentBundle (𝓡 3) N => (b.2 : EuclideanSpace ℝ (Fin 3)))
            (S.1.band_map hf hinj himm a t)).symm
      · rfl
  · intro a t ht r hr
    rw [hdom] at ht
    obtain ⟨n, hn⟩ := hA.strand_mem a t ht r hr
    refine ⟨mfderiv (𝓡 3) (𝓡 3) f (S.1.curve a t) n, ?_⟩
    rw [hs]
    refine ⟨_, hn, RibbonGraphB.sigma_tangent_ext (S.1.curve_map hf hinj himm a t).symm ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl (hcol a).symm)
    exact (map_smul (mfderiv (𝓡 3) (𝓡 3) f (S.1.curve a t)) r _).trans
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => r • v)
        (S.1.velocity_map hf hinj himm a ht).symm)

end Published2.Links.RibbonGraph

end
