import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SubmanifoldSpace

/-!
# Diffeomorphisms of oriented submanifolds

An oriented submanifold of a normed space is in the proofs a signed submanifold with signs in `ℤˣ`,
and a diffeomorphism is a pair of inverse maps that are smooth within the carriers and keep the
signs of the tangent frames.  Its carrier is an oriented manifold, and these pairs are the
orientation-preserving diffeomorphisms in the official sense.

## Main results

* `Published2.Links.Submanifold.isDiffeomorphicRel_iff`: diffeomorphism relative to a set.
* `Published2.Links.Submanifold.isDiffeomorphicRel_empty_iff`: relative to the empty set it is the
  official relation `Manifold.Orientation.Diffeomorphic`.
-/

open Canon Set
open scoped Manifold ContDiff

namespace Published2.Links.Submanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
  {M N : SignedSubmanifold ℤˣ d V}

open Classical in
/-- An orientation-preserving diffeomorphism of the manifolds is on the carriers a signed map of the
ambient space. -/
theorem exists_isSignedMap (f : M.Space ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ N.Space)
    (hf : IsOrientationPreserving M.orientation N.orientation f) :
    ∃ g : V → V, SignedSubmanifold.IsSignedMap g M N ∧ ∀ p, g (M.incl p) = N.incl (f p) := by
  let g (v : V) : V := if h : v ∈ M.carrier then N.incl (f (M.point v h)) else v
  have h (p : M.Space) : g (M.incl p) = N.incl (f p) := dif_pos (M.incl_mem p)
  exact ⟨g, SignedSubmanifold.isSignedMap_of_isOrientationPreserving
    (M.contDiffOn_of_comp_incl ((N.contMDiff_incl.comp f.contMDiff).congr h)) h hf, h⟩

/-- **Diffeomorphisms relative to a set.**  Two oriented submanifolds are diffeomorphic relative to
`F` if and only if an orientation-preserving diffeomorphism of the manifolds and its inverse fix the
points in `F`. -/
theorem isDiffeomorphicRel_iff {F : Set V} : SignedSubmanifold.IsDiffeomorphicRel F M N ↔
    ∃ f : M.Space ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ N.Space,
      (Manifold.Orientation.ofOther M.orientation).Preserves (.ofOther N.orientation) f ∧
      (∀ p, M.incl p ∈ F → N.incl (f p) = M.incl p) ∧
      ∀ q, N.incl q ∈ F → M.incl (f.symm q) = N.incl q := by
  constructor
  · rintro ⟨f, g, hf, hg, hgf, hfg, hfF, hgF⟩
    let e : M.Space ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ N.Space :=
      { toFun p := N.point _ (hf.1 (M.incl_mem p))
        invFun q := M.point _ (hg.1 (N.incl_mem q))
        left_inv p := M.incl_injective (hgf (M.incl_mem p))
        right_inv q := N.incl_injective (hfg (N.incl_mem q))
        contMDiff_toFun := N.contMDiff_of_incl (M.contMDiff_comp_incl hf.2.1)
        contMDiff_invFun := M.contMDiff_of_incl (N.contMDiff_comp_incl hg.2.1) }
    exact ⟨e, (Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (hf.isOrientationPreserving fun _ => rfl), fun p hp => hfF ⟨M.incl_mem p, hp⟩,
      fun q hq => hgF ⟨N.incl_mem q, hq⟩⟩
  · rintro ⟨e, he, heF, heF'⟩
    rw [Manifold.Orientation.preserves_ofOther_iff] at he
    obtain ⟨f, hf, hfe⟩ := exists_isSignedMap e he
    obtain ⟨g, hg, hge⟩ := exists_isSignedMap e.symm he.symm_diffeomorph
    exact ⟨f, g, hf, hg,
      fun p hp => (congrArg g (hfe (M.point p hp))).trans
        ((hge _).trans (congrArg M.incl (e.symm_apply_apply _))),
      fun q hq => (congrArg f (hge (N.point q hq))).trans
        ((hfe _).trans (congrArg N.incl (e.apply_symm_apply _))),
      fun p hp => (hfe (M.point p hp.1)).trans (heF (M.point p hp.1) hp.2),
      fun q hq => (hge (N.point q hq.1)).trans (heF' (N.point q hq.1) hq.2)⟩

/-- **Oriented submanifolds up to diffeomorphism.**  Two oriented submanifolds of a normed space are
diffeomorphic in the sense of the proofs, relative to the empty set, if and only if they are
diffeomorphic as oriented manifolds in the official sense. -/
theorem isDiffeomorphicRel_empty_iff : SignedSubmanifold.IsDiffeomorphicRel ∅ M N ↔
    (Manifold.Orientation.ofOther M.orientation).Diffeomorphic
      (Manifold.Orientation.ofOther N.orientation) := by
  simp [isDiffeomorphicRel_iff, Manifold.Orientation.Diffeomorphic]

end Published2.Links.Submanifold
