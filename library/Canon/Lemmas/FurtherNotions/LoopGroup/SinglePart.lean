import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceModels
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceSum

/-!
# The loop group space over one quasi-Hamiltonian space

A compact quasi-Hamiltonian space is one of the holonomy manifolds of a loop group space with proper
moment map.

## Main results

* `FurtherNotions.LoopGroup.exists_isEmpty_space`: the empty space of each dimension.
* `FurtherNotions.LoopGroup.exists_single_part`: the loop group space over one space.
-/

open Set Function SobolevCircle LieGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The empty space of dimension `d`. -/
theorem exists_isEmpty_space (m : OrthogonalStructure 𝓘(ℝ, E) G) (d : ℕ) :
    ∃ X : QuasiHamiltonianSpace.{0} m d, IsEmpty X.carrier := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⊥
  have hU : IsEmpty U := ⟨fun x => x.2⟩
  let := trivialAction G U
  exact ⟨⟨U, 0, fun _ => 1,
    { contMDiffSMul := ⟨fun x => isEmptyElim x.2⟩
      isSmoothForm := fun x => isEmptyElim x
      contMDiff_momentMap := fun x => isEmptyElim x
      momentMap_smul := fun _ x => isEmptyElim x
      pullback_smul := fun _ => funext fun x => isEmptyElim x
      extDeriv_eq := funext fun x => isEmptyElim x
      apply_generatingVectorField := fun _ x => isEmptyElim x
      kernel_eq := fun x => isEmptyElim x }⟩, hU⟩

variable [CompactSpace G] [T2Space G] [ConnectedSpace G] {s : ℝ} [Fact (1 / 2 < s)]
  {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- **One space.** A compact quasi-Hamiltonian space `M` of dimension `d` belongs to a family of
spaces, one of each dimension, that are the holonomy manifolds of the pieces of one loop group space
with proper moment map. -/
theorem exists_single_part (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (hE : 0 < Module.finrank ℝ E) {d : ℕ}
    (M : QuasiHamiltonianSpace.{0} m d) [CompactSpace M.carrier] :
    ∃ (F : (k : ℕ) → QuasiHamiltonianSpace.{0} m k) (N : HamiltonianLoopSpace.{0} m s)
      (V : ℕ → TopologicalSpace.Opens N.carrier)
      (hV : ∀ (k : ℕ) (γ : SobolevLoop E G s), ∀ x ∈ V k, γ • x ∈ V k)
      (q : ∀ k, (N.restrict (V k) (hV k)).carrier → (F k).carrier),
      F d = M ∧ IsProperMap N.momentMap ∧
        Pairwise (Function.onFun Disjoint V) ∧ (⨆ k, V k) = ⊤ ∧
          ∀ k, (F k).IsHolonomyManifoldOf (N.restrict (V k) (hV k)) (q k) := by
  choose X hX using exists_isEmpty_space m
  let F : (k : ℕ) → QuasiHamiltonianSpace.{0} m k := Function.update X d M
  have hF : F d = M := Function.update_self d M X
  have hne : ∀ k ≠ d, IsEmpty (F k).carrier := fun k hk => by
    rw [show F k = X k from Function.update_of_ne hk M X]
    exact hX k
  have hc : ∀ k, CompactSpace (F k).carrier := fun k => by
    by_cases hk : k = d
    · subst hk; rw [hF]; infer_instance
    · have := hne k hk
      exact Finite.compactSpace
  have hfin : {k | Nonempty (F k).carrier}.Finite :=
    (Set.finite_singleton d).subset fun k ⟨x⟩ => by_contra fun hk => (hne k hk).false x
  obtain ⟨N, V, hV, q, hd, hcov, hp, hH⟩ :=
    QuasiHamiltonianSpace.exists_forall_isHolonomyManifoldOf (s := s) hm hE F hc hfin
  exact ⟨F, N, V, hV, q, hF, hp, hd, hcov, hH⟩

end FurtherNotions.LoopGroup
