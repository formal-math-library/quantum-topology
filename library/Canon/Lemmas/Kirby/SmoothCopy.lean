/-
Closed sets that are smooth copies of a model up to the rounding of corners.
-/
import Canon.Kirby.Dotted
import Canon.Lemmas.Manifold.LeftInverse
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smooth copies up to the rounding of corners

* `Kirby.IsSmoothCopy.of_image`: an embedded copy of the model that a flow carries into its
  interior is a smooth copy.
* `Kirby.IsSmoothCopy.image`: diffeomorphisms carry smooth copies to smooth copies.
-/

open scoped Manifold ContDiff
open Set

namespace Kirby

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {C : Set W} {Y : Set (EuclideanSpace ℝ (Fin 4))}

/-- The image of `Y` under a map that is injective on `Y` and smooth with bijective differential
at its points is a smooth copy of `Y` if a flow carries it into its interior. -/
theorem IsSmoothCopy.of_image {k : EuclideanSpace ℝ (Fin 4) → W} {θ : ℝ → W → W}
    (hk : ∀ p ∈ Y, ContMDiffAt (𝓡 4) I ∞ k p)
    (hkb : ∀ p ∈ Y, Function.Bijective (mfderiv (𝓡 4) I k p)) (hki : InjOn k Y)
    (hθ : ContMDiff (𝓘(ℝ).prod I) I ∞ fun q : ℝ × W => θ q.1 q.2)
    (h0 : ∀ x, θ 0 x = x) (hadd : ∀ s t x, θ (s + t) x = θ s (θ t x))
    (hin : ∀ t, 0 < t → MapsTo (θ t) (k '' Y) (interior (k '' Y))) :
    IsSmoothCopy I (k '' Y) Y :=
  ⟨k, θ, hk, hkb, hki, hθ, h0, hadd, hin, hin, Subset.rfl, 0, fun x hx => by rwa [h0]⟩

/-- A diffeomorphism carries a smooth copy to a smooth copy. -/
theorem IsSmoothCopy.image [IsManifold I ∞ W] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W']
    (h : IsSmoothCopy I C Y) (F : W ≃ₘ^∞⟮I, I'⟯ W') : IsSmoothCopy I' (F '' C) Y := by
  obtain ⟨k, θ, hk, hkb, hki, hθ, h0, hadd, hC, hY, hsub, T, hT⟩ := h
  have hmove : ∀ {A B : Set W} {t : ℝ}, MapsTo (θ t) A B →
      MapsTo (fun x => F (θ t (F.symm x))) (F '' A) (F '' B) := by
    rintro A B t hAB _ ⟨x, hx, rfl⟩
    exact ⟨θ t x, hAB hx, by simp⟩
  have hint : ∀ A : Set W, F '' interior A = interior (F '' A) :=
    fun A => F.toHomeomorph.image_interior A
  refine ⟨F ∘ k, fun t x => F (θ t (F.symm x)), fun p hp => F.contMDiff.contMDiffAt.comp p (hk p hp),
    fun p hp => Manifold.bijective_mfderiv_comp_diffeomorph (by simp) F
      ((hk p hp).mdifferentiableAt (by simp)) (hkb p hp),
    fun p hp q hq e => hki hp hq (F.injective e),
    F.contMDiff.comp (hθ.comp (contMDiff_fst.prodMk (F.symm.contMDiff.comp contMDiff_snd))),
    fun x => by simp [h0], fun s t x => by simp [hadd],
    fun t ht => hint C ▸ hmove (hC t ht), fun t ht => ?_, ?_, T, ?_⟩
  · rw [image_comp, ← hint]
    exact hmove (hY t ht)
  · rw [image_comp]
    exact image_mono hsub
  · rw [image_comp]
    exact hmove hT

end Kirby
