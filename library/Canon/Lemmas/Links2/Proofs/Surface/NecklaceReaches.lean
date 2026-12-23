/-
Curves that an isotopy of the surface relative to marked points carries onto each other.
-/
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Position
import Canon.Published2.CurveIsotopy.Rel

/-!
# Isotopy of curves relative to marked points

In the proofs a simple closed curve reaches another one, `Canon.Necklace.Reaches`, if a smooth
isotopy of the surface that fixes the marked points carries the first parametrised curve to the
second one. The official relation `Published2.CurveIsotopy.IsotopicRel` is that of the point sets of
the curves. Two curves are isotopic relative to the marked points in the official sense exactly when
one of them reaches the other after a change of its parametrisation.

## Main statements

* `Published2.Links.Surface.isSmoothlyIsotopicToId_iff`
* `Published2.Links.Surface.reaches_iff`
* `Published2.Links.Surface.isotopicRel_range_iff`
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.Surface

/-- A map is smoothly isotopic to the identity relative to `P` in the sense of the proofs exactly
when it is the end of an ambient isotopy that fixes `P`. -/
theorem isSmoothlyIsotopicToId_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {P : Set M} {f : M → M} : Canon.IsSmoothlyIsotopicToId I P f ↔
      ∃ F : AmbientIsotopy I M, (∀ t, ∀ p ∈ P, F.stage t p = p) ∧ F.stage 1 = f := by
  constructor
  · rintro ⟨F, G, hF, hG, hGF, hFG, hP, h0, h1⟩
    let Φ : ℝ → M ≃ₘ⟮I, I⟯ M := fun t =>
      { toFun := fun x => F (t, x)
        invFun := fun x => G (t, x)
        left_inv := hGF t
        right_inv := hFG t
        contMDiff_toFun := hF.comp (contMDiff_const.prodMk contMDiff_id)
        contMDiff_invFun := hG.comp (contMDiff_const.prodMk contMDiff_id) }
    obtain ⟨K, hK⟩ := AmbientIsotopy.exists_stage_eq_of_symm Φ hF hG h0
    exact ⟨K, fun t p hp => by rw [hK]; exact hP t p hp, by rw [hK]; exact funext h1⟩
  · rintro ⟨F, hP, rfl⟩
    exact ⟨fun p => (F.track p).2, fun p => (F.track.symm p).2,
      contMDiff_snd.comp F.track.contMDiff, contMDiff_snd.comp F.track.symm.contMDiff,
      fun t => (F.stage t).left_inv, fun t => (F.stage t).right_inv, hP,
      fun x => congrArg Prod.snd (F.track_zero x), fun _ => rfl⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A curve reaches another one in the sense of the proofs exactly when an ambient isotopy that
fixes `P` carries the first parametrised curve to the second one. -/
theorem reaches_iff {P : Set F} {β γ : Canon.SimpleClosedCurve (𝓡 2) F} :
    Canon.Necklace.Reaches P β γ ↔ ∃ K : AmbientIsotopy (𝓡 2) F,
      (∀ t, ∀ p ∈ P, K.stage t p = p) ∧ ∀ t, K.stage 1 (β t) = γ t :=
  ⟨fun ⟨_, hh, hγ⟩ => by
    obtain ⟨K, hP, rfl⟩ := isSmoothlyIsotopicToId_iff.1 hh
    exact ⟨K, hP, fun t => (hγ t).symm⟩,
  fun ⟨K, hP, hK⟩ => ⟨K.stage 1, isSmoothlyIsotopicToId_iff.2 ⟨K, hP, rfl⟩, fun t => (hK t).symm⟩⟩

/-- Two simple closed curves are isotopic relative to `P` in the official sense exactly when a
parametrisation of the first one reaches the second one in the sense of the proofs. -/
theorem isotopicRel_range_iff {P : Set F} {β γ : Canon.SimpleClosedCurve (𝓡 2) F} :
    CurveIsotopy.IsotopicRel (𝓡 2) P β.range γ.range ↔
      ∃ β' : Canon.SimpleClosedCurve (𝓡 2) F, β'.range = β.range ∧
        Canon.Necklace.Reaches P β' γ := by
  constructor
  · rintro ⟨K, hP, hK⟩
    set g := (K.stage 1).symm
    refine ⟨⟨fun t => g (γ t), g.contMDiff.comp γ.contMDiff_toFun,
      fun t => congrArg g (γ.periodic t), fun s t h => γ.injective_mod s t (g.injective h),
      fun t h => γ.immersion t ?_⟩, ?_, K.stage 1, isSmoothlyIsotopicToId_iff.2 ⟨K, hP, rfl⟩,
      fun t => ((K.stage 1).apply_symm_apply (γ t)).symm⟩
    · rw [show (fun t => g (γ t)) = g ∘ γ.toFun from rfl,
        mfderiv_comp t (g.contMDiff.mdifferentiableAt (by simp))
          (γ.contMDiff_toFun.mdifferentiableAt (by simp))] at h
      exact (g.mfderivToContinuousLinearEquiv (by simp) (γ t)).injective (h.trans (map_zero _).symm)
    · change range (g ∘ γ.toFun) = β.range
      rw [range_comp]
      change g '' γ.range = β.range
      rw [← hK, ← image_comp]
      exact (image_congr fun x _ => (K.stage 1).symm_apply_apply x).trans (image_id _)
  · rintro ⟨β', hβ, h, hh, hγ⟩
    obtain ⟨K, hP, hK⟩ := reaches_iff.1 ⟨h, hh, hγ⟩
    refine ⟨K, hP, ?_⟩
    rw [← hβ, Canon.SimpleClosedCurve.range, Canon.SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext hK)

end Published2.Links.Surface
