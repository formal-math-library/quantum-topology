import Canon.Lemmas.TopologicalTheories.CG.CapModel.FiniteCover
import Canon.Lemmas.Hyperbolic.Orientation.Manifold
import Canon.Manifold3.FibredOverCircle

/-!
# Finite coverings of closed hyperbolic 3-manifolds

A covering with finitely many sheets of a closed hyperbolic 3-manifold is a closed 3-manifold.  If
it is fibred over the circle, its fibre is a closed surface.

## Main results

* `Manifold3.isFibredOverCircle_iff_exists_isClosedManifold`: closed fibred 3-manifolds.
* `Hyperbolic.isClosedManifold_and_isFibredOverCircle_iff`: finite coverings.
-/

universe u

open Bundle Set TopManifold

/-- **The fibre of a closed 3-manifold.**  A closed 3-manifold is fibred over the circle exactly
when it is a locally trivial bundle over the circle whose fibre is a closed connected surface. -/
theorem Manifold3.isFibredOverCircle_iff_exists_isClosedManifold {N : Type u} [TopologicalSpace N]
    (hN : IsClosedManifold 3 N) :
    IsFibredOverCircle N ↔ ∃ (f : C(N, Circle)) (F : Type u) (_ : TopologicalSpace F),
      IsClosedManifold 2 F ∧ ConnectedSpace F ∧
        ∀ b : Circle, ∃ e : Trivialization F f, b ∈ e.baseSet := by
  refine exists_congr fun f => exists_congr fun F => exists_congr fun _ => ?_
  rw [isClosedManifold_iff_isTopologicalManifold]
  refine ⟨fun ⟨hK, hF, hc, hf⟩ => ⟨⟨hF, hK, ?_⟩, hc, hf⟩, fun ⟨⟨hF, hK, _⟩, hc, hf⟩ =>
    ⟨hK, hF, hc, hf⟩⟩
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨e, he⟩ := hf 1
  let t := e.toOpenPartialHomeomorph.symm
  have hy' : ((1 : Circle), y) ∈ t.source := e.mem_target.2 he
  have h := (mem_boundary_prod_iff' (exists_chart_circle 1) (hF.exists_halfSpace_chart y)).2 hy
  have h' := (mem_boundary_iff_of_isOpenEmbedding t.isOpenEmbedding_restrict ⟨_, hy'⟩).2
    ((mem_boundary_iff_of_isOpenEmbedding t.open_source.isOpenEmbedding_subtypeVal ⟨_, hy'⟩).1 h)
  exact (hN.boundary_eq_empty.subset h').elim

/-- **Finite coverings of closed hyperbolic 3-manifolds.**  A covering with finitely many sheets of
a closed hyperbolic 3-manifold is a closed 3-manifold, and it is fibred over the circle exactly when
it is a locally trivial bundle over the circle whose fibre is a closed connected surface. -/
theorem Hyperbolic.isClosedManifold_and_isFibredOverCircle_iff {M M' : Type} [TopologicalSpace M]
    [TopologicalSpace M'] [CompactSpace M] (hM : Nonempty (CompleteStructure M)) {p : M' → M}
    (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) :
    IsClosedManifold 3 M' ∧ (Manifold3.IsFibredOverCircle M' ↔
      ∃ (f : C(M', Circle)) (F : Type) (_ : TopologicalSpace F),
        IsClosedManifold 2 F ∧ ConnectedSpace F ∧
          ∀ b : Circle, ∃ e : Trivialization F f, b ∈ e.baseSet) := by
  obtain ⟨S⟩ := hM
  have := S.t2Space_and_secondCountableTopology.1
  have hX := S.isTopologicalManifold
  let q : C(M', M) := ⟨p, hp.continuous⟩
  have h : IsClosedManifold 3 M' := isClosedManifold_iff_isTopologicalManifold.2
    ⟨FarTopology.CG.isTopologicalManifold_of_isCoveringMap (p := q) hX hp hfin,
      FarTopology.CG.compactSpace_of_finite_fibres (p := q) hp hfin, by
        rw [FarTopology.CG.boundary_eq_preimage_of_isCoveringMap (p := q) hp, S.boundary_eq_empty,
          preimage_empty]⟩
  exact ⟨h, Manifold3.isFibredOverCircle_iff_exists_isClosedManifold h⟩
