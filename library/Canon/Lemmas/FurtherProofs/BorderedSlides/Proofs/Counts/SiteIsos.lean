/-
Sites of slides along isomorphisms of maps.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Isos
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Sites

/-!
# Sites of slides along isomorphisms of maps

An isomorphism of maps that keeps the curves carries a place for a slide to one.

## Main results

* `FurtherProofs.BorderedSlides.KeepsCurves.isTipSite`.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M N : SquareMap} {ι κ : Type} {φ : M.Iso N} {C : Curves M ι κ} {C' : Curves N ι κ}

/-- An isomorphism commutes with the steps along the beta curves. -/
theorem map_turn_zpow (φ : M.Iso N) (i : ℤ) (x : M.Dart) :
    φ.toEquiv ((turn M ^ i) x) = (turn N ^ i) (φ.toEquiv x) := by
  have h : φ.toEquiv.permCongrHom (turn M) = turn N := Equiv.ext fun y => by
    obtain ⟨x, rfl⟩ := φ.toEquiv.surjective y
    simp [turn_apply, φ.map_sB, φ.map_fA]
  rw [← h, ← map_zpow]
  simp

namespace KeepsCurves

variable (h : KeepsCurves φ C C')
include h

/-- Nice maps go to nice maps. -/
theorem isNiceMap (hC : IsNiceMap C) : IsNiceMap C' where
  comm := φ.toEquiv.surjective.forall.2 fun x hx => by
    rw [← φ.map_sB, ← φ.map_sA, ← φ.map_sA, ← φ.map_sB, hC.comm x (mt (φ.map_marked x).2 hx)]
  eq_zero u hu := by
    have := hC.eq_zero (u ∘ φ.toEquiv) (h.isDomain_comp_iff.2 (by simpa using hu))
    exact φ.toEquiv.surjective.injective_comp_right this

/-- **A site goes to a site.** -/
theorem isTipSite {t e : M.Dart} (hs : IsTipSite C t e) :
    IsTipSite C' (φ.toEquiv t) (φ.toEquiv e) where
  nice := h.isNiceMap hs.nice
  eq_sA := by rw [← φ.map_sB, ← φ.map_sA, ← hs.eq_sA]
  not_marked := mt (φ.map_marked t).1 hs.not_marked
  marked_beyond := φ.map_fB t ▸ (φ.map_marked _).2 hs.marked_beyond
  tip := by rw [← φ.map_fB, ← φ.map_sA, ← φ.map_sB, hs.tip]
  not_marked_tip := φ.map_fB e ▸ mt (φ.map_marked _).1 hs.not_marked_tip
  marked_side := hs.marked_side.imp fun i hi => map_turn_zpow φ i e ▸ (φ.map_marked _).2 hi
  marked_side_tip := hs.marked_side_tip.imp fun i hi => by
    rw [← φ.map_fB, ← map_turn_zpow]
    exact (φ.map_marked _).2 hi
  beta_ne := by simpa only [h.beta] using hs.beta_ne
  circle := φ.toEquiv.surjective.forall.2 fun x hx => by
    obtain ⟨i, hi⟩ := hs.circle x (by simpa only [h.beta] using hx)
    exact ⟨i, by rw [← map_turn_zpow]; exact (atCrossing_iff φ).2 hi⟩
  free := φ.toEquiv.surjective.forall.2 fun x hx =>
    (h.free x).2 (hs.free x (by simpa only [h.beta] using hx))
  free_sA := φ.toEquiv.surjective.forall.2 fun x hx hx' =>
    (h.free x).2 (hs.free_sA x (by simpa only [h.beta] using hx)
      (by simpa only [← φ.map_sA, h.beta] using hx'))
  full := by rw [h.beta, h.fullB]; exact hs.full

end KeepsCurves

end FurtherProofs.BorderedSlides
