/-
An open book of an overtwisted contact structure has a threaded knot with a null field.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Proofs.InitialKnot
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Proofs.LegFlowExists
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Proofs.LegSystemExists
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.ExplicitPage
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Threaded knots in overtwisted manifolds

If an open book supports an overtwisted contact structure, then a knot with a null field is threaded
through it, away from a given part of a page.

## Main results

* `FurtherProofs.ContactClass.exists_isThreadedKnot`: the knot.
-/

open Set ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The threaded knot of an overtwisted disc.**  If an open book supports an overtwisted contact
structure, then a knot that is threaded through it has a null field, which it may push forward.  The
knot may avoid a closed part of the page of angle `π` with finitely many points of the binding. -/
theorem exists_isThreadedKnot (hot : IsOvertwisted α) (h : IsSupportingOpenBook o α L π) {A : Set M}
    (hA : IsClosed A) (hAP : A ⊆ openPage L π ∪ L.carrier) (hAL : (A ∩ L.carrier).Finite) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (a b : ℝ) (φ : M → ℝ) (ι : Type) (S : Finset ι) (c : ι → ℝ → M)
      (τ : ι → ℝ), Disjoint (range (K 0)) A ∧
      (∃ v, IsTurningField L.carrier π v ∧ IsThreadedKnot L.carrier π v K a b φ S c τ) ∧
      (∀ k ∈ S, τ k ≠ 0) ∧
      ∃ N, IsForward o L.carrier π (range (K 0)) φ N ∧ IsNullField K N := by
  obtain ⟨T, H, P, _, _, _, _, _, _, j, d, e, Y, _, _, _, _, B, lam, ϕ, hP⟩ :=
    exists_isBookPage h.2.1 h.1
  have : Nonempty P := inferInstance
  obtain ⟨V, Φ, N, r, c, hΦ⟩ := exists_isLegFlow hP
  obtain ⟨q, t, m, l, δ, s₀, hδ, -, hL, h0, ht, -, hpush⟩ := exists_isLegSystem hP hΦ h hot
  obtain ⟨K, a, b, φ, S, g, τ, h1⟩ := hL.exists_isThreadedKnot hP hΦ hδ ht h0 hpush hA
    (fun x hx hxL => ((hAP hx).resolve_right hxL).1) hAL
  exact ⟨K, a, b, φ, ℤ, S, g, τ, h1⟩

end FurtherProofs.ContactClass
