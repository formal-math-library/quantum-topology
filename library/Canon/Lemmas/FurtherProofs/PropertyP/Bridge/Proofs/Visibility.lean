/-
Visible fibres obey the laws of a visibility.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.DoubleStep
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.Tube

/-!
# Visible fibres

Odd fibres are visible for a number that splits holes, as soon as the fibres of fibrations over the
circle are visible in the cut three-manifold.  The first label is one of the maps which are odd, or
it is `1`.

## Main results

* `FurtherProofs.PropertyP.isVisibility_isVisible`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Visible fibres obey the laws of a visibility.** -/
theorem isVisibility_isVisible {n : Counting} {α : ℝ} {σ : ℤ → Finset ℂ} (hn : IsInvariant n)
    (hα : 0 < α) (hσ : IsSpectrum n α σ) (hs : SplitsHoles n)
    (h : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      (_ : Manifold.Orientation (𝓡 3) N) {a b E : N → ℂ}, IsOddFibre a b E →
      (∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) → ∀ u ∈ ({1, a} : Set (N → ℂ)),
        IsCutVisible n α N u b E) :
    IsVisibility fun N _ _ a b E => ∀ u ∈ ({1, a} : Set (N → ℂ)), IsVisible n α N u b E where
  congr _ := fun hE _ h1 h2 h' u hu => (h' u hu).congr hn ⟨hE.contMDiff, hE.norm_eq_one⟩ h1 h2
  of_mfderiv_ne_zero o := fun hE hr u hu => (h o hE hr u hu).isVisible hn hα hσ o hE
  of_double o := fun hE _ _ _ _ _ _ _ _ _ hJ _ _ hg hg' _ H hr => by
    obtain ⟨K, hK⟩ := exists_isCutVisible_of_double hn hα hσ hs o hE hJ hg hg' H hr
    refine ⟨K, fun k hk G hG h1 h2 hV u hu => ?_⟩
    have hu1 : IsCircleMap u := by
      rcases hu with rfl | rfl
      exacts [⟨contMDiff_const, fun _ => norm_one⟩, ⟨hE.contMDiff_left, hE.norm_left⟩]
    exact (hK k hk G ⟨hG.contMDiff, hG.norm_eq_one⟩ hG.mfderiv_ne_zero hG.isConnected h1 h2 hu1
      (hV _ (hu.imp (congrArg (· ∘ H.proj)) (congrArg (· ∘ H.proj))))).isVisible hn hα hσ o hE

end FurtherProofs.PropertyP
