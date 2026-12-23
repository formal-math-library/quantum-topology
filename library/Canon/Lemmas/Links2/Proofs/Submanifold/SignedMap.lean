import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SubmanifoldSpace

/-!
# Signed maps of submanifolds

In the proofs a signed map between submanifolds of normed spaces is a map of these spaces whose
restriction is smooth and keeps the signs of the tangent frames.  With signs in `ℤˣ` the
submanifolds are oriented, and this says that the restriction is smooth and preserves the
orientation in the official sense.  With one sign it says that the restriction is a local
diffeomorphism.

## Main results

* `Published2.Links.Submanifold.isSignedMap_iff`
* `Published2.Links.Submanifold.isSignedMap_iff_isLocalDiffeomorph`
-/

open Canon Function
open scoped Manifold ContDiff

namespace Published2.Links.Submanifold

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {d : ℕ} {f : V → V'}

/-- **Signed maps of oriented submanifolds.**  A map between two normed spaces is a signed map from
the oriented submanifold `M` to the oriented submanifold `N` exactly when it restricts to a smooth
map from `M` to `N` that preserves the orientation in the official sense. -/
theorem isSignedMap_iff {M : SignedSubmanifold ℤˣ d V} {N : SignedSubmanifold ℤˣ d V'} :
    SignedSubmanifold.IsSignedMap f M N ↔ ∃ g : M.Space → N.Space,
      (∀ p, f (M.incl p) = N.incl (g p)) ∧ ContMDiff (𝓡 d) (𝓡 d) ∞ g ∧
        (Manifold.Orientation.ofOther M.orientation).Preserves (.ofOther N.orientation) g := by
  constructor
  · intro h
    let g (p : M.Space) : N.Space := N.point _ (h.1 (M.incl_mem p))
    exact ⟨g, fun _ => rfl, N.contMDiff_of_incl (M.contMDiff_comp_incl h.2.1),
      (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (h.isOrientationPreserving fun _ => rfl)⟩
  · rintro ⟨g, hfg, hg, ho⟩
    exact SignedSubmanifold.isSignedMap_of_isOrientationPreserving
      (M.contDiffOn_of_comp_incl ((N.contMDiff_incl.comp hg).congr hfg)) hfg
      ((Manifold.Orientation.preserves_ofOther_iff _ _ _).1 ho)

/-- **Signed maps without orientation.**  With one sign, a map between two normed spaces is a signed
map from the submanifold `M` to the submanifold `N` exactly when it restricts to a local
diffeomorphism from `M` to `N`. -/
theorem isSignedMap_iff_isLocalDiffeomorph {ε : Type*} [InvolutiveNeg ε] [Subsingleton ε]
    {M : SignedSubmanifold ε d V} {N : SignedSubmanifold ε d V'} :
    SignedSubmanifold.IsSignedMap f M N ↔ ∃ g : M.Space → N.Space,
      (∀ p, f (M.incl p) = N.incl (g p)) ∧ IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ g := by
  constructor
  · intro h
    let g (p : M.Space) : N.Space := N.point _ (h.1 (M.incl_mem p))
    have hg : ContMDiff (𝓡 d) (𝓡 d) ∞ g := N.contMDiff_of_incl (M.contMDiff_comp_incl h.2.1)
    refine ⟨g, fun _ => rfl, fun p => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall hg) ?_⟩
    have hi : Injective (differential (𝓡 d) (𝓡 d) g p) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => M.injective_tangentMap p ?_
      rw [map_zero]
      refine h.eq_zero_of_fderivWithin_eq_zero (M.incl_mem p) (M.tangentMap_mem_span p v) ?_
      rw [SignedSubmanifold.fderivWithin_comp_tangentMap h.2.1 (g := g) fun _ => rfl, hv, map_zero]
    exact ⟨hi, LinearMap.injective_iff_surjective
      (f := (differential (𝓡 d) (𝓡 d) g p).toLinearMap).1 hi⟩
  · rintro ⟨g, hfg, hg⟩
    exact SignedSubmanifold.isSignedMap_of_subsingleton
      (M.contDiffOn_of_comp_incl ((N.contMDiff_incl.comp hg.contMDiff).congr hfg)) hfg
      fun p => (bijective_differential (hg p) (by simp)).1

end Published2.Links.Submanifold
