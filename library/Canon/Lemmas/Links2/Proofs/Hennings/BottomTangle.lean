/-
The Hennings invariant by bottom tangles of the proofs is the official one.
-/
import Canon.Bridge.Proofs.Hennings.KerlerMirror
import Canon.Hennings.BottomTangle.Proofs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ParityGaussInvariance

/-!
# The Hennings invariant by bottom tangles: the two versions agree

For a ribbon Hopf algebra over a field and an ad-invariant left integral that is invertible at the
ribbon element and at its inverse, the Hennings invariant of a closed oriented 3-manifold is
computed from a surgery presentation by the closure of a bottom tangle.  The official definition
draws the bottom tangle by a sliced word and takes the surgery in the sense of `Kirby.IsSurgery`;
the proofs draw it by a bottom tangle diagram and take the surgery in the sense of
`Canon.ClosedOrientedManifold.IsPresentedBy`.  Both are relations between a scalar and a manifold,
and they are the same relation.

## Main results

* `Published2.Links.Hennings.isHenningsIntegral_iff`: the conditions on the integral agree.
* `Published2.Links.Hennings.isHenningsTangleInvariant_iff`: the invariants agree.
-/

open scoped Manifold ContDiff TensorProduct
open Diagram.Sliced

noncomputable section

namespace Published2.Links.Hennings

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The conditions on the linear form agree, for every ribbon element. -/
theorem isHenningsIntegral_iff (hv : Canon.IsRibbonElement R v) (lam : A →ₗ[k] k) :
    Canon.IsHenningsIntegral hv lam ↔ _root_.Hennings.IsSurgeryForm k R v lam := by
  have hv' := Hopf.IsRibbonElement.ofOther hv
  have e := hv'.ringInverse_eq
  constructor
  · rintro ⟨had, hint, hp, hn⟩
    exact ⟨hv', fun x y => had x y, hint, hp, e ▸ hn⟩
  · rintro ⟨-, had, hint, hp, hn⟩
    exact ⟨fun x y => had x y, hint, hp, e ▸ hn⟩

/-- **The Hennings invariants by bottom tangles agree.**  For every ribbon Hopf algebra over a
field, every linear form on it and every closed oriented 3-manifold, a scalar is the Hennings
invariant of the manifold in the sense of the proofs exactly when it is a value of the official
invariant. -/
theorem isHenningsTangleInvariant_iff (hv : Canon.IsRibbonElement R v) (lam : A →ₗ[k] k)
    (M : Canon.ClosedOrientedManifold 3) (z : k) :
    Canon.IsHenningsTangleInvariant hv lam M z ↔
      _root_.Hennings.IsBottomTangleInvariant k R v lam M.carrier
        (Manifold.Orientation.ofOther M.orientation) z := by
  have hv' := Hopf.IsRibbonElement.ofOther hv
  have hM : (Manifold.Orientation.ofOther M.orientation).Diffeomorphic
      (Manifold.Orientation.ofOther M.orientation) :=
    ⟨_, Manifold.Orientation.preserves_diffeomorph_refl _⟩
  constructor
  · rintro ⟨hlam, n, D, f, L, ⟨L₀, hz, hD₀⟩, hD, hL, rfl⟩
    refine ⟨(isHenningsIntegral_iff hv lam).1 hlam, ?_⟩
    have := hL.connectedSpace
    obtain ⟨w, hw, rfl⟩ := D.exists_toDiagram_eq
    obtain ⟨K, hK⟩ := hw.exists_isClosureLink
    -- the word has framing zero
    have hdiag : ∀ i, bottomLinkingMatrix w n i i = 0 := fun i => by
      obtain ⟨-, G, σ, -, -, -, hG, hlk⟩ := hK.exists_framedClosure (0 : Fin n → ℤ)
      obtain ⟨τ, hτ⟩ := (hD₀.isIsotopicUnoriented_of_sliced hG).exists_framingNumber_eq
      have h := congrFun₂ hlk i i
      rw [Matrix.add_apply, Matrix.diagonal_apply_eq, Pi.zero_apply, add_zero,
        Matrix.submatrix_apply, ← Diagram.Sliced.framingNumber_eq_linkingMatrix] at h
      obtain ⟨j, hj⟩ := τ.surjective (σ i)
      rw [← h, ← hj, hτ]
      exact hz j
    obtain ⟨L', F, σ, hiso, hl, hfr, hF, hmat⟩ := hK.exists_framedClosure f
    have hLF := hD.isIsotopicUnoriented_of_sliced hF
    have hS := (hL.of_isIsotopicUnoriented hLF).isSurgery hM hl hfr
    have hK0 : ∀ i, K.framing i = 0 := fun i => by rw [hK.2.1 i, hdiag]
    refine ⟨n, w, f, ⟨hdiag, K, hK, by simpa [hK0] using hS.of_isotopicB hiso.symm⟩, ?_⟩
    refine _root_.Hennings.surgeryValue_eq_other hv' lam hw f L ?_ ?_
    · rw [← hmat]
      exact ((Matrix.posInertia_map_intCast_eq_of_equiv σ (F.linkingMatrix.submatrix σ σ)
        F.linkingMatrix fun _ _ => rfl).trans
        (Canon.IntegralForm.posInertia_map_intCast F.isSymm_linkingMatrix)).trans
        hLF.inertia_eq.1
    · rw [← hmat]
      exact ((Matrix.negInertia_map_intCast_eq_of_equiv σ (F.linkingMatrix.submatrix σ σ)
        F.linkingMatrix fun _ _ => rfl).trans
        (Canon.IntegralForm.negInertia_map_intCast F.isSymm_linkingMatrix)).trans
        hLF.inertia_eq.2
  · rintro ⟨hlam, n, w, f, ⟨hdiag, K, hK, hs⟩, rfl⟩
    exact _root_.Hennings.isHenningsTangleInvariant_surgeryValue hv'
      ((isHenningsIntegral_iff hv lam).2 hlam) hM hdiag hK hs

end Published2.Links.Hennings

end
