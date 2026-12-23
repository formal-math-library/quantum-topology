/-
Diffeotopies of a vector space with compact support.
-/
import Canon.Lemmas.Analysis.CompactFamilyBijective
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeotopy
import Canon.Published2.AmbientIsotopy.Supported

/-!
# Supported diffeotopies

In the proofs a map of a vector space is the end of a supported diffeotopy when it ends a smooth
family of injective immersions that starts at the identity and moves points of one compact set only.
Such immersions are diffeomorphisms, so the ends of supported diffeotopies are the maps that are
isotopic to the identity with compact support, `Published2.AmbientIsotopy.IsIsotopicToIdIn`.

## Main statement

* `Published2.Links.Manifold.isSupportedDiffeotopic_iff`: in every normed space.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Published2.Links.Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A map of a normed space is the end of a supported diffeotopy in the sense of the proofs exactly
when it is isotopic to the identity with compact support. -/
theorem isSupportedDiffeotopic_iff {G : V → V} :
    Canon.IsSupportedDiffeotopic G ↔ AmbientIsotopy.IsIsotopicToIdIn 𝓘(ℝ, V) univ G := by
  constructor
  · rintro ⟨g, C, hC, hg, hgC, hg0, rfl, hgi, hgd⟩
    have hgs : ∀ s, ContDiff ℝ ∞ (g s) := fun s => hg.comp (contDiff_const.prodMk contDiff_id)
    -- a compactly supported displacement of an infinite-dimensional space is zero
    obtain h1 | hV : (∀ q, g 1 q = q) ∨ FiniteDimensional ℝ V := by
      have hc : HasCompactSupport fun q => g 1 q - q :=
        HasCompactSupport.intro hC fun q hq => sub_eq_zero.2 (hgC 1 q hq)
      refine (hc.eq_zero_or_finiteDimensional ℝ ((hgs 1).continuous.sub continuous_id)).imp_left
        fun h q => sub_eq_zero.1 (congrFun h q)
    · obtain ⟨F, hF⟩ := AmbientIsotopy.exists_stage_eq_of_symm
        (fun _ => Diffeomorph.refl 𝓘(ℝ, V) V ∞) contMDiff_snd contMDiff_snd fun _ => rfl
      exact ⟨F, ⟨∅, empty_subset _, isCompact_empty, fun t x _ => by rw [hF]; rfl⟩,
        funext fun q => by rw [hF, h1]; rfl⟩
    · have hb : ∀ s q, Bijective (fderiv ℝ (g s) q) := fun s q =>
        ⟨hgd s q, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (g s) q).toLinearMap)).1
          (hgd s q)⟩
      have hl : ∀ s, IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (g s) := fun s q =>
        _root_.Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint
          (Filter.Eventually.of_forall fun q => (hgs s).contMDiff q)
          (by rw [mfderiv_eq_fderiv]; exact hb s q)
      have hs : ∀ s, Bijective (g s) := fun s => ⟨hgi s,
        CompactFamily.surjective_of_eq_self (hgs s) (fun q h =>
          (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' (LinearMap.ker_eq_bot.2 (hgd s q)))
          hC (hgC s)⟩
      obtain ⟨F, hF⟩ := AmbientIsotopy.exists_stage_eq
        (fun s => (hl s).diffeomorphOfBijective (hs s)) (by
          rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact hg.contMDiff) hg0
      exact ⟨F, ⟨C, subset_univ _, hC, fun t x hx => by rw [hF]; exact hgC t x hx⟩,
        funext fun q => by rw [hF]; rfl⟩
  · rintro ⟨F, ⟨K, -, hK, hfix⟩, rfl⟩
    have hF := F.contMDiff_stage
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hF
    refine ⟨fun t => F.stage t, K, hK, hF.contDiff, hfix,
      fun q => DFunLike.congr_fun F.stage_zero q, rfl,
      fun s => (F.stage s).injective, fun s q => ?_⟩
    rw [← mfderiv_eq_fderiv]
    exact ((F.stage s).mfderivToContinuousLinearEquiv (by simp) q).injective

end Published2.Links.Manifold
