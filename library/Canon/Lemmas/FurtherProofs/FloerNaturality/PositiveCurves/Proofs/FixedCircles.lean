/-
Regular paths and diffeomorphisms that fix the circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.PositiveCurves.Proofs.JoinedTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.MarkedThrough

/-!
# Diffeomorphisms that fix the circles of a diagram

A diffeomorphism that fixes the circles of a diagram gives each marked surface another marking with
the same circles.  When a path over the one is joined to itself over the other, the identification
of the complexes of the regular paths near it is the identity of the chains.

## Main results

* `FurtherProofs.FloerNaturality.PositiveDatum.IsJoined.exists_transport_eq`
-/

open CategoryTheory Set Function Filter Metric HeegaardFloer FloerAnalysis
  FurtherTheory.FloerNaturality FloerAnalysis.FlavourLevels FloerAnalysis.SymFamily
open FloerTheory.BorderedUniqueness
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {S : Set D.Generator} [Fact (1 ≤ (3 : ℝ≥0∞))] (m : Fin D.k)
  (f : Flavour) (hk : D.k = 1) (hS : IsClassClosed D S) (hord : HasDomainOrder D S)
  {e : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hor : IsOrientationPreservingOn e univ)
  (hl : ∀ i t, e (D.lower i t) = D.lower i t) (hu : ∀ i t, e (D.upper i t) = D.upper i t)

include hl hu in
/-- **Diffeomorphisms that fix the circles.**  If a path over a marked surface is joined to itself
over the surface that is marked by the diffeomorphism first, there is a regular path with the
identity of the chains as identification of the two. -/
theorem PositiveDatum.IsJoined.exists_transport_eq (hw : ∀ m, e (D.w m) = D.w m)
    {Y : MarkedSurface D.Surface} {A A' : AnalyticData D}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Y.Carrier D.d)} {h₀ h₁ h₂ h₃}
    (h : PositiveDatum.IsJoined (S := S) ⟨Y, A, J, h₀, h₁⟩
      ⟨markedThrough ⟨D.Surface, e, hor⟩ Y, A', J, h₂, h₃⟩) :
    ∃ (r : PathDatum S Y) (q : PathDatum S (markedThrough ⟨D.Surface, e, hor⟩ Y)),
      q.2.1 = r.2.1 ∧ IsIdentityTransport m f hk hS hord q r := by
  have hl' : (range fun i => range (e ∘ D.lower i)) = range (range ∘ D.lower) :=
    congrArg range (funext fun i => congrArg range (funext fun t => hl i t))
  have hu' : (range fun i => range (e ∘ D.upper i)) = range (range ∘ D.upper) :=
    congrArg range (funext fun i => congrArg range (funext fun t => hu i t))
  obtain ⟨B, hB, -⟩ := exists_data_through hor rfl hl' hu' (fun m => ⟨m, (hw m).symm⟩) A
  obtain ⟨O, hO, O', hO', H⟩ := PositiveDatum.IsJoined.isIdentityNear m f hk hS hord
    (h.tail (.data (markedThrough ⟨D.Surface, e, hor⟩ Y) A' B J h₂ (hB Y J h₀) h₃))
  obtain ⟨r, hr, hr'⟩ := exists_lowPath_mem S h₀ (inter_mem hO hO')
  have hlow := isLowRegular_through hor rfl hl' hu' (T := S) (fun x hx => by
    obtain ⟨p, hp, hpx⟩ := x.2.1
    have hep : e ∘ p = p := funext fun k => by
      obtain ⟨t, ht⟩ := hp k
      exact (congrArg e ht.symm).trans ((hl k t).trans ht)
    exact ⟨x, hx, p, .refl _, hpx, (congrArg _ hep).trans hpx⟩) r.2.2
  let q : LowPath B 3 S (markedThrough ⟨D.Surface, e, hor⟩ Y) := ⟨r.1, hB Y r.1 r.2.1, hlow⟩
  exact ⟨⟨A, r⟩, ⟨B, q⟩, rfl, (H r q hr hr').symm⟩

end FurtherProofs.FloerNaturality

end
