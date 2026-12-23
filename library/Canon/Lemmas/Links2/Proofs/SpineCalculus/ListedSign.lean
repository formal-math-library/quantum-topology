/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.OneTriple

/-!
# The signs of branched tetrahedra

A branching orders the vertices of every tetrahedron of a triangulation of an oriented 3-manifold,
and so it orients the tetrahedron. The proofs about the quantum hyperbolic invariants compare this
order with a numbering of the vertices that is positive in a smooth model of the manifold, and keep
the sign as a residue modulo `N`.

## Main results

* `Published2.Links.ListedComplex.exists_listSign_eq`: the sign is `1` or `-1` as the branching
  orients the tetrahedron positively or not.
-/

noncomputable section

open Set SpineCalculus TuraevViro QuantumHyperbolic
open scoped Classical Manifold

universe u

namespace Published2.Links.ListedComplex

/-- **The sign of a branched tetrahedron.** Let `W` be a closed 3-manifold oriented by `μ`, with a
tame link `L`. On every space of the lowest universe that is homeomorphic to `W` there are a
smooth structure and an orientation for which the signs `SpineCalculus.TetComplex.listSign` tell
whether the branching orients a tetrahedron as `μ`, `QuantumHyperbolic.IsPositive`: for every
D-triangulation, every positive numbering of the vertices, every `N` and every tetrahedron the
sign is `1` if it does and `-1` otherwise. -/
theorem exists_listSign_eq {W : Type u} [TopologicalSpace W] [T2Space W]
    (hW : TopManifold.IsClosedManifold 3 W) (μ : TopManifold.ROrientation ℤ 3 W) {L : Set W}
    (hL : IsTameLink L) {M : Type} [TopologicalSpace M] (e : W ≃ₜ M) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) 1 M)
      (o : Manifold.Orientation (𝓡 3) M),
      ∀ {x₀ : W} {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ)
        {π : T.tri.Tet → Equiv.Perm (Fin 4)}
        (hπ : (modelHTriangulation T hL e).tri.IsPositiveNumbering o π) (N : ℕ) (t : T.tri.Tet),
        (toTetComplex _ hπ).listSign (branchListing T π) N t =
          if IsPositive T μ t then 1 else -1 := by
  obtain ⟨_, _, o, ho⟩ := exists_smoothModel hW μ hL e
  refine ⟨inferInstance, inferInstance, o, fun T π hπ N t => ?_⟩
  let H := modelHTriangulation T hL e
  have hsign := ho T.tri T.isQuasiRegular t (T.rank t).symm (T.simplex t) fun x => rfl
  have h := hasLocalSign_renumber H.quasiRegular ((isPositiveNumbering_iff H.quasiRegular).1 hπ t)
    (branchListing T π t)
  rw [show π t * branchListing T π t = (T.rank t).symm by
    ext x
    simp [branchListing, Equiv.Perm.mul_def], mul_one] at h
  refine (if_congr (Iff.symm (hsign.symm.trans ⟨fun h1 => ?_, fun h1 => ?_⟩)) rfl rfl)
  · exact Units.ext (h.unique isOpen_openSimplex
      ((continuousOn_tetPoint H.quasiRegular t _).mono fun y hy l => (hy l).le)
      ((injOn_tetPoint H.quasiRegular t _).mono fun y hy l => (hy l).le) barycentre_mem h1)
  · rw [h1] at h
    exact h

end Published2.Links.ListedComplex
