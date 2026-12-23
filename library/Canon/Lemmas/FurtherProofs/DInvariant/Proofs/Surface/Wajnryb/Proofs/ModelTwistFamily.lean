import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.Separation.StandardTwists
import Canon.Surface.Wajnryb.Proofs.Push.Complete

/-!
# Twists of the standard configuration

A family of left-handed twists about the curves of the configuration of the standard surface has
a marking by the configuration, so it is complete exactly when the twists of the surface group
modulo inner automorphisms are.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.isComplete_model_iff`
-/

open Function

open scoped Manifold ContDiff

open Canon.HandlebodyProfile Canon.StandardSurface FurtherProofs.DInvariant.Canon.StandardSurface

open Canon.CharacterVariety.HandlebodyDensity

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

noncomputable section

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

variable {g : ℕ}

/-- Completeness of the twists about the configuration is that of the twists of the surface group
modulo inner automorphisms. -/
theorem isComplete_model_iff (hg : 2 ≤ g)
    {T : ℕ → HomeoMod (leftOrientation g) (∅ : Set (Canon.HandlebodyProfile.Surface g))}
    (hT : ∀ i ≤ 2 * g, IsLeftDehnTwist (leftOrientation g) (stdCurve g i) (T i)) :
    Wajnryb.IsComplete g T ↔ Wajnryb.IsComplete g (outerTwist g) := by
  have := (closedOriented g).isOfType.compactSpace
  obtain ⟨Γ, Ψ, hind, hker⟩ := exists_modelMarking (g := g) (by omega)
  obtain ⟨F, hF⟩ := exists_surfaceTwists (g := g) hg
  have hex : ∀ i : Fin (2 * g + 1), ∃ γ : Γ,
      (QuotientGroup.mk (γ : MulAut _) : SurfaceOuter g) = outerTwist g i ∧ Ψ γ = T i := fun i => by
    have hi : (i : ℕ) ≤ 2 * g := by omega
    have hv := configCircle_valid hg hi
    obtain ⟨h, e⟩ := hind (F i) _ (hF i hv hi).2
    exact ⟨⟨_, h⟩, by rw [outerTwist, dif_pos hv],
      e.trans ((hF i hv hi).1.eq (Sg := closedOriented g) (hT i hi))⟩
  choose γ hγ using hex
  have key : ∀ u : FreeGroup (Fin (2 * g + 1)), FreeGroup.lift (fun i : Fin _ => T i) u = 1 ↔
      FreeGroup.lift (fun i : Fin (2 * g + 1) => outerTwist g i) u = 1 := by
    intro u
    have hout : ((QuotientGroup.mk' (MulAut.conj (G := SurfaceGroup g)).range).comp
        Γ.subtype).comp (FreeGroup.lift γ) =
          FreeGroup.lift fun i : Fin (2 * g + 1) => outerTwist g i :=
      FreeGroup.ext_hom _ _ fun i => by simp [(hγ i).1]
    have hmod : Ψ.comp (FreeGroup.lift γ) = FreeGroup.lift fun i : Fin (2 * g + 1) => T i :=
      FreeGroup.ext_hom _ _ fun i => by simp [(hγ i).2]
    rw [← hout, ← hmod, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, hker]
    exact (QuotientGroup.eq_one_iff _).symm
  exact ⟨fun h Q _ y hy u hu => h y hy u ((key u).2 hu),
    fun h Q _ y hy u hu => h y hy u ((key u).1 hu)⟩

end FurtherProofs.DInvariant.Surface.Wajnryb
