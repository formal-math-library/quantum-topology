/-
The Seifert fibred spaces and fibred solid tori of the proofs are the official ones.
-/
import Canon.Bridge.Proofs.JSJ.Seifert
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Lemmas.Manifold3.SeifertFibred.Regime
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# Seifert fibred spaces

The proofs ask a Seifert fibred space to be an orientable topological 3-manifold, the interior
having charts whose changes have local degree one.  The official notion asks for an atlas of class
`C¹` with an orientation.  Every topological 3-manifold has a smooth structure, so the two kinds of
orientable 3-manifolds are the same, and so are the Seifert fibred spaces.

## Main results

* `Published2.Links.Seifert.fibredSolidTorusFiber_eq`: the fibres of the fibred solid tori.
* `Published2.Links.Seifert.isOrientableManifold_iff`: the orientable 3-manifolds.
* `Published2.Links.Seifert.isSeifertFibred_iff`: the Seifert fibred spaces.
-/

open Set Topology
open scoped Manifold ContDiff BoundedContinuousFunction

namespace Published2.Links.Seifert

/-- The fibre through a point of the fibred solid torus of type `(p, q)` of the proofs is, with the
two factors of the solid torus exchanged, the class of the point in the official fibred solid torus
of type `(-p, q)`, for all `p` and `q`. -/
theorem fibredSolidTorusFiber_eq (p : ℤ) (q : ℕ) (x : Canon.SolidTorus) :
    Canon.fibredSolidTorusFiber p q x =
      Prod.swap ⁻¹' {y | (Manifold3.fibredSolidTorus (-p) q).r x.swap y} :=
  Set.ext fun _ => Canon.mem_fibredSolidTorusFiber_iff

variable {M : Type*} [TopologicalSpace M]

/-- The orientable topological 3-manifolds of the proofs are the official orientable 3-manifolds:
by the smoothing theorem of Moise and Bing every topological 3-manifold has an atlas of class
`C¹`. -/
theorem isOrientableManifold_iff :
    Canon.IsOrientableManifold 3 M ↔ Manifold3.IsOrientableManifold M := by
  constructor
  · intro h
    have := h.1.t2Space
    have := h.1.secondCountable
    have := h.1.locallyCompactSpace
    obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty M
    have h' : Canon.IsOrientableManifold 3 (range f) := h.of_homeomorph hf.toHomeomorph
    have := h'.1.t2Space
    have := h'.1.secondCountable
    obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace
      (TopManifold.IsTopologicalManifold.ofOther h'.1)
    let := cs
    have : IsManifold (𝓡∂ 3) 1 (range f) := .of_le (n := ∞) (by simp)
    exact Manifold3.IsOrientableManifold.of_homeomorph hf.toHomeomorph.symm
      ⟨inferInstance, inferInstance, cs, this,
        Bridge.isOrientableB_halfSpace_of_isOrientableManifold h'⟩
  · rintro ⟨_, _, _, _, h⟩
    exact Bridge.isOrientableManifold_of_isOrientableB_halfSpace h

/-- The Seifert fibred spaces of the proofs are exactly the spaces with an official Seifert
fibration. -/
theorem isSeifertFibred_iff :
    Canon.IsSeifertFibred M ↔ Nonempty (Manifold3.SeifertFibration M) :=
  ⟨fun ⟨hM, _, hF⟩ => hF.nonempty_seifertFibration (isOrientableManifold_iff.1 hM),
    fun ⟨S⟩ => S.isSeifertFibred (isOrientableManifold_iff.2 S.isOrientableManifold)⟩

end Published2.Links.Seifert
