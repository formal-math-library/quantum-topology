import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Raises
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.FirstHandle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.TwoThree

/-!
# Handles from single knots

Two-handles are attached one at a time, one-handles are cancelled by attaining knots, and a
cobordism of two- and three-handles is one of one- and two-handles upside down.  So along negative
definite cobordisms of such handles the numbers rise, for any kind of correction term, once they do
so for single knots.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.raises_single`: one knot.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.raises_oneTwo`: one- and two-handles.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.raises_twoThree`: two- and three-handles.
-/

open scoped Manifold ContDiff

open AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {δ : CorrectionTermFamily} (ord : BordismB.ClosedOrientedManifold 3 → ℕ)
  (hrev : ∀ M, ord M.reverse = ord M)
  (hdef : ∀ (M : BordismB.ClosedOrientedManifold 3) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ∃ d, δ M t d)
  (hup : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier → Raises δ W.upsideDown → Raises δ W)
  (hrise : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
    IsNegativeDefinite W.orientation → HasTwoHandles W 1 → ord M < ord N → Raises δ W)
  (hkeep : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
    IsNegativeDefinite W.orientation → HasTwoHandles W 1 → ord N = ord M →
    ∃ (M' : BordismB.ClosedOrientedManifold 3) (U : BordismB M N) (U₁ : BordismB M M')
      (U₂ : BordismB M' N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M'.carrier ∧
      (Raises δ U → Raises δ W) ∧ HasSpinCuts U₁ U₂ U ∧
      IsNegativeDefinite U₁.orientation ∧ HasTwoHandles U₁ 1 ∧ ord M' ≠ ord M ∧
      IsNegativeDefinite U₂.orientation ∧ HasTwoHandles U₂ 1 ∧ ord N ≠ ord M')

include hrev hdef hup hrise hkeep

/-- **A single knot.**  Every negative definite two-handle between rational homology spheres
raises the numbers. -/
theorem raises_single {M N : BordismB.ClosedOrientedManifold 3} (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hW : IsNegativeDefinite W.orientation) (h1 : HasTwoHandles W 1) : Raises δ W := by
  have strict : ∀ {M N : BordismB.ClosedOrientedManifold 3} (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasTwoHandles W 1 → ord M ≠ ord N → Raises δ W := by
    intro M N W hM hN hW h1 hne
    rcases hne.lt_or_gt with h | h
    · exact hrise M N W hM hN hW h1 h
    · exact hup M N W hM hN (hrise N.reverse M.reverse W.upsideDown hN hM hW
        (hasTwoHandles_upsideDown h1) (by rwa [hrev, hrev]))
  by_cases he : ord N = ord M
  · obtain ⟨M', U, U₁, U₂, hM', hU, hcut, hn₁, ht₁, ho₁, hn₂, ht₂, ho₂⟩ :=
      hkeep M N W hM hN hW h1 he
    exact hU ((strict U₁ hM hM' hn₁ ht₁ ho₁.symm).trans (strict U₂ hM' hN hn₂ ht₂ ho₂.symm) hcut
      fun t => hdef M' t hM')
  · exact strict W hM hN hW h1 (Ne.symm he)

/-- Negative definite cobordisms of two-handles raise the numbers. -/
theorem raises_twoHandles (k : ℕ) {M N : BordismB.ClosedOrientedManifold 3}
    (W : BordismB M N) (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hW : IsNegativeDefinite W.orientation) (hk : HasTwoHandles W (k + 1)) :
    Raises δ W := by
  induction k generalizing M N with
  | zero => exact raises_single ord hrev hdef hup hrise hkeep W hM hN hW hk
  | succ k ih =>
    obtain ⟨L, W₁, W₂, hL, hn₁, h₁, hn₂, h₂, hcut⟩ := exists_firstHandle k M N W hM hN hW hk
    exact (raises_single ord hrev hdef hup hrise hkeep W₁ hM hL hn₁ h₁).trans
      (ih W₂ hL hN hn₂ h₂) hcut fun t => hdef L t hL

variable
  (honeTwo : (∀ (k : ℕ) (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasTwoHandles W (k + 1) → Raises δ W) →
    ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasHandlesIn W {1, 2} → Raises δ W)

include honeTwo

/-- **One- and two-handles.**  Once the raising of two-handles gives that of one- and two-handles,
as cancelling the one-handles by knots that attain does, negative definite cobordisms of one- and
two-handles raise the numbers. -/
theorem raises_oneTwo (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hW : IsNegativeDefinite W.orientation) (h : HasHandlesIn W {1, 2}) : Raises δ W :=
  honeTwo (fun k _ _ U hA hB hU hk => raises_twoHandles ord hrev hdef hup hrise hkeep k U hA hB hU hk)
    M N W hM hN hW h

/-- Cobordisms of two- and three-handles without second Betti number raise the numbers. -/
theorem raises_twoThree (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hb : Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 0)
    (hW : HasHandlesIn W {2, 3}) : Raises δ W :=
  hup M N W hM hN (raises_oneTwo ord hrev hdef hup hrise hkeep honeTwo
    N.reverse M.reverse W.upsideDown hN hM (isNegativeDefinite_of_finrank_eq_zero W hM hN hb)
    (hasHandlesIn_upsideDown hW))

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
