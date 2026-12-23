/-
The Rokhlin invariant of a spin structure agrees with that of the other part of the library.
-/
import Canon.Bridge.Proofs.Spin.Rokhlin
import Canon.Other.Proofs.QuantumInvariant.KirbyMelvin.TauFour.Proofs

/-!
# The Rokhlin invariants of a spin structure agree

Both notions say that a residue modulo sixteen is the signature of a compact oriented smooth
four-manifold with a spin structure whose boundary is a given closed three-manifold with a given
spin structure.  The official notion asks the four-manifold to be connected, the other one does
not.  The two have the same values on a connected three-manifold, since a spin structure there has
a connected spin filling and, by Rokhlin's theorem, all its spin fillings have the same signature
modulo sixteen.

## Main results

* `Published2.Links.Rokhlin.isRokhlinInvariant_iff`: the two invariants agree.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published2.Links.Rokhlin

/-- On a connected closed oriented three-manifold, the official Rokhlin invariants of a spin
structure are those of the corresponding spin structure on the spaces of positive frames of the
other part of the library.  The base frame of the spin structure is arbitrary, and every spin structure of the
other part of the library occurs. -/
theorem isRokhlinInvariant_iff {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {p₀ : Manifold.OrientedFrameBundle (Manifold.Orientation.ofOther M.orientation)}
    (σ : Manifold.SpinStructureB (Manifold.Orientation.ofOther M.orientation) p₀) (m : ZMod 16) :
    Manifold3.IsRokhlinInvariant σ m ↔
      Canon.IsRokhlinSpinInvariant
        (Manifold.SpinStructureB.otherEquiv p₀ Canon.Bordism.finrank_three le_rfl σ) m := by
  refine ⟨fun h => h.isRokhlinSpinInvariant, fun h => ?_⟩
  obtain ⟨S, ν, -, hν, -⟩ := Canon.kirbyMelvin_four_eq_sum_spin_proved M
  obtain ⟨W, _, τ, hτ⟩ := M.exists_spinFilling
    (Manifold.SpinStructureB.otherEquiv p₀ Canon.Bordism.finrank_three le_rfl σ)
  obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle_filling
  obtain ⟨k, hk⟩ := Manifold.exists_isSignature_of_isFundamentalCycle (k := 1)
    (Manifold.IsFundamentalCycle.ofOther
      (o := Manifold.Orientation.ofOther W.orientation) (by simp) hz)
  have hk' := (W.isSignature_one_iff k).1 hk
  have h' := Manifold3.isRokhlinInvariant_of_isSpinExtension p₀ hτ hk'
  rw [Equiv.symm_apply_apply] at h'
  rwa [(hν _ m).1 h, ← (hν _ _).1 ⟨W, τ, k, hτ, hk', rfl⟩]

end Published2.Links.Rokhlin

end
