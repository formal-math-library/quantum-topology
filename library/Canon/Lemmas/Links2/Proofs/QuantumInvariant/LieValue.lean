/-
The invariant of a simple Lie algebra in the proofs is the official one.
-/
import Canon.Bridge.Proofs.QuantumLie.LieValue
import Canon.Bridge.Proofs.QuantumLie.WRTRootOfLevel
import Canon.Lemmas.Links2.Proofs.QuantumGroup.Datum
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ParityGaussInvariance

/-!
# The invariant of a simple Lie algebra

The proofs define the Witten–Reshetikhin–Turaev invariant of a simple Lie algebra at a complex
root of unity `ζ` with Weyl modules at `ζ` and framed links of `ℝ³`; the official
`WRT.Lie.IsValue` works over the rational functions of a variable, for which `ζ` is substituted,
and with closed braids in the 3-sphere.  The roots of unity at which the invariants are defined are
the same, and so are the invariants of every closed oriented 3-manifold.

## Main statements

* `Published2.Links.LieValue.isSimple_cartanDatum_iff`: the data of simple Lie algebras agree.
* `Published2.Links.LieValue.isWRTRoot_iff`: so do the roots of unity.
* `Published2.Links.LieValue.isLieWRTInvariant_iff`: and the invariants.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published2.Links.LieValue

open Published2.Links.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : Canon.CartanDatum I}

/-- A Cartan datum of the proofs is that of a simple Lie algebra, with short roots of squared
length two, exactly when the official one is. -/
theorem isSimple_cartanDatum_iff : (cartanDatum D).IsSimple ↔ D.IsNormalisedSimple := by
  refine ⟨fun h => (cartanDatum D).isNormalisedSimple_toOther h, fun h => ?_⟩
  refine ⟨fun β hβ => ?_, ⟨h.1.2.1, fun S hS hz => ?_⟩, h.exists_d_eq_one⟩
  · have := h.1.1.2 (Finsupp.equivFunOnFinite.symm β) fun h0 =>
      hβ (Finsupp.equivFunOnFinite.symm.injective (h0.trans (Finsupp.ext fun _ => rfl)))
    rwa [← toOther_cartanDatum D, (cartanDatum D).form_toOther_self] at this
  · by_contra hne
    obtain ⟨i, hi, j, hj, hij⟩ := h.1.2.2 (S : Set I) hS fun hu => hne (by simpa using hu)
    exact hij (hz i hi j hj)

/-- The colour `Ω_𝔤(ζ)` of the proofs is a strong Kirby colour exactly at the official strong Kirby
levels. -/
theorem isWRTRoot_iff {ζ : ℂˣ} :
    D.IsWRTRoot ζ ↔ WRT.Lie.IsStrongKirbyLevel (cartanDatum D) (ζ : ℂ) :=
  ⟨fun h => WRT.Lie.isStrongKirbyLevel_of_isWRTRoot (C := cartanDatum D)
    (isSimple_cartanDatum_iff.2 h.2.2) h, fun h => h.isWRTRoot⟩

/-- The number that the proofs attach to a closed oriented 3-manifold, a simple Lie algebra and a
root of unity is the official invariant, for all manifolds, Cartan data and units `ζ`; each is
defined when the other is. -/
theorem isLieWRTInvariant_iff {M : Canon.ClosedOrientedManifold 3} {ζ : ℂˣ} {z : ℂ} :
    M.IsLieWRTInvariant D ζ z ↔ WRT.Lie.IsValue (cartanDatum D) (ζ : ℂ) M.carrier
      (Manifold.Orientation.ofOther M.orientation) z := by
  have key : ∀ {x : ℂ}, WRT.Lie.IsValue (cartanDatum D) (ζ : ℂ) M.carrier
      (Manifold.Orientation.ofOther M.orientation) x → M.IsLieWRTInvariant D ζ x := by
    intro x h
    exact h.isLieWRTInvariant h.1.isWRTRoot (Φ := Diffeomorph.refl (𝓡 3) M.carrier ∞)
      (Manifold.Orientation.Preserves.id _)
  refine ⟨fun h => ?_, key⟩
  obtain ⟨hζ, -, F, hF, -⟩ := id h
  have := hF.connectedSpace
  have hC : (cartanDatum D).IsSimple := isSimple_cartanDatum_iff.2 hζ.2.2
  obtain ⟨N, ρ, col, w₀, hmod⟩ := WRT.Lie.exists_isColourModule (cartanDatum D) hC.1 (ζ : ℂ)
  obtain ⟨n, w, e, hw, -⟩ := WRT.Lie.exists_isFramedClosure_isLinkColourValue hmod hC.2.2 F
    (Equiv.refl (Fin F.numComponents))
  have hs : Kirby.IsSurgery (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere M.carrier
      (Manifold.Orientation.ofOther M.orientation) :=
    hF.isSurgery ⟨Diffeomorph.refl (𝓡 3) M.carrier ∞, Manifold.Orientation.Preserves.id _⟩ rfl
      fun _ => rfl
  have hv : WRT.Lie.IsValue (cartanDatum D) (ζ : ℂ) M.carrier
      (Manifold.Orientation.ofOther M.orientation) _ :=
    ⟨isWRTRoot_iff.1 hζ, N, ρ, col, w₀, n, w, hmod, ⟨_, _, e, hw, hs⟩, rfl⟩
  rwa [h.unique (key hv)]

end Published2.Links.LieValue

end
