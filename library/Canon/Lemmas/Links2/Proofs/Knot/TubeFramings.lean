/-
Tubes that realise the framings of a link, in the proofs and officially.
-/
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.FoamCategories.Kirby.FramedTube
import Canon.Lemmas.Links2.Proofs.Knot.OpenTubeFamily
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# Tubes that realise the framings of a link

In the proofs open tubes around the components of a link of `ℝ³` realise a family of integers,
`Canon.Link.HasTubeFramings`, when these are the linking numbers of the components with their
longitudes.  The official relation `Knot.IntFramedLink.IsFramedBy` says the same of a tubular
neighbourhood of a link of the 3-sphere.  Here the link of `ℝ³` and its tubes are seen in the
sphere.

## Main statement

* `Published2.Links.OpenTubeFamily.hasTubeFramings_iff`
-/

open Real
open scoped Manifold

namespace Published2.Links.OpenTubeFamily

variable {n : ℕ} {L : Canon.Link} (e : Fin n ≃ Fin L.numComponents)

/-- In the sphere, the official linking number of a component with its parallel in a tube is the
linking number of the loops of period one in the proofs. -/
theorem sphereLinkingNumber_corePair (T : Knot.Tube (Knot.Link.ofPeriodOne L e)) (i : Fin n)
    {δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hδ : ∀ t, δ t = T i (2 * π * t, 1))
    (h : Canon.AreDisjointLoops (L.curve (e i)) δ) :
    (T.toSphere.corePair i).sphereLinkingNumber 0 1 = Canon.linkingNumber h := by
  have h0 : T.toSphere.corePair i = (T.corePair i).toSphere := Knot.Link.ext fun _ _ => rfl
  have h1 : (fun t => δ ((2 * π)⁻¹ * t)) = T.corePair i 1 := funext fun t => by
    rw [hδ, mul_inv_cancel_left₀ (by positivity)]
    exact congrArg (fun w : ℂ => T i (t, w)) Nat.cast_one.symm
  have h2 : (fun t => L.curve (e i) ((2 * π)⁻¹ * t)) = T.corePair i 0 :=
    funext fun t => (T.corePair_zero i t).symm
  rw [h0, Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.linkingNumber, if_neg (by decide),
    Knot.linkingNumber_eq_curveLinkingNumber, h1, h2]

/-- **Tubes that realise framings.**  For every link of `ℝ³`, with its components numbered by `e`,
all maps `τ i` and all integers `f i`: the maps are open tubes that realise the integers in the
sense of the proofs exactly when they are the maps of an official tubular neighbourhood of the link,
read in period one, that frames the link with the integers `f i` in the 3-sphere. -/
theorem hasTubeFramings_iff {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {f : Fin L.numComponents → ℤ} :
    L.HasTubeFramings τ f ↔ ∃ T : Knot.Tube (Knot.Link.ofPeriodOne L e),
      (∀ i t w, τ (e i) (t, w) = T i (2 * π * t, w)) ∧
        Knot.IntFramedLink.IsFramedBy
          (Knot.IntFramedLink.toSphere ⟨Knot.Link.ofPeriodOne L e, f ∘ e⟩) T.toSphere := by
  constructor
  · rintro ⟨hτ, hf⟩
    have hT : ∀ i t w, τ (e i) (t, w) = (tubeEquiv L e).symm ⟨τ, hτ⟩ i (2 * π * t, w) :=
      fun i t w => by rw [tubeEquiv_symm_apply, inv_mul_cancel_left₀ (by positivity)]
    exact ⟨_, hT, fun i => (sphereLinkingNumber_corePair e _ i (fun t => hT i t 1)
      (hf (e i)).1).trans (hf (e i)).2⟩
  · rintro ⟨T, hT, hf⟩
    have hτ : L.IsOpenTubeFamily τ := by
      convert (tubeEquiv L e T).2 using 1
      funext i p
      obtain ⟨i, rfl⟩ := e.surjective i
      exact (hT i p.1 p.2).trans (tubeEquiv_apply L e T i p.1 p.2).symm
    refine ⟨hτ, fun i => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    have h : Canon.AreDisjointLoops (L.curve (e i)) fun t => τ (e i) (t, 1) := by
      simpa using hτ.areDisjointLoops (e i) one_ne_zero
    exact ⟨h, (sphereLinkingNumber_corePair e T i (fun t => hT i t 1) h).symm.trans (hf i)⟩

end Published2.Links.OpenTubeFamily
