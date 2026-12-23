/-
Lifts of partial homeomorphisms of orbifolds from local diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Lift
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Lifts from local diffeomorphisms

A local diffeomorphism of the manifolds over a partial homeomorphism of orbifolds need not carry the
chosen point over `x` to a chosen point.  After a move it does so, and is a lift.

## Main result

* `FurtherProofs.Orbifold.OrbifoldSpace.exists_isLift`
-/

open scoped Manifold ContDiff Topology
open Set

namespace FurtherProofs.Orbifold.OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X} {x : X'}

/-- **Lifts from local diffeomorphisms** of the manifolds which keep the regular points. -/
theorem exists_isLift (hx : x ∈ j.source) {φ : Cover I' X' → Cover I X}
    (hφ : IsLocalDiffeomorphAt I' I ∞ φ (lift x))
    (h : ∀ᶠ y in 𝓝 (lift x : Cover I' X'), proj (φ y) = j (proj y) ∧
      (φ y ∈ regular ↔ y ∈ regular)) : ∃ e, IsLift (I := I) (I' := I') j x e := by
  obtain ⟨Φ, h0, hΦ⟩ := hφ
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 h
  set m := base (φ (lift x))
  have hc : proj (φ (lift x)) = j x := by rw [(hW _ hxW).1, proj_lift]
  have h1 : lift (j x) ∈ (move m).source := hc ▸ lift_mem_source (φ (lift x))
  have h2 : move m (lift (j x)) = φ (lift x) := hc ▸ move_base (φ (lift x))
  have hs : IsOpen (W ∩ proj ⁻¹' j.source) := hWo.inter (j.open_source.preimage continuous_proj)
  set e := (Φ.toOpenPartialHomeomorph.trans (move m).symm).restrOpen _ hs
  have he {y : Cover I' X'} (hy : y ∈ e.source) : e y ∈ (move m).source ∧ move m (e y) = φ y :=
    ⟨(move m).map_target hy.1.2, ((move m).right_inv hy.1.2).trans (hΦ hy.1.1).symm⟩
  refine ⟨e,
    { contMDiffOn := ((contMDiffOn_move_symm m).comp' Φ.contMDiffOn_toFun).mono inter_subset_left
      contMDiffOn_symm := (Φ.contMDiffOn_invFun.comp' (contMDiffOn_move m)).mono fun y hy => hy.1
      lift_mem_source := ⟨⟨h0, ?_⟩, hxW, by rwa [mem_preimage, proj_lift]⟩
      apply_lift := ?_
      proj_mem_source := fun hy => hy.2.2
      proj_apply := fun {y} hy => ?_
      mem_regular_iff := fun {y} hy => ?_ }⟩
  · show Φ (lift x) ∈ (move m).target
    exact hΦ h0 ▸ h2 ▸ (move m).map_source h1
  · show (move m).symm (Φ (lift x)) = _
    rw [← (move m).left_inv h1, h2]
    exact congrArg _ (hΦ h0).symm
  · rw [← (hW y hy.2.1).1, ← (he hy).2, proj_move m (he hy).1]
  · rw [← (hW y hy.2.1).2, ← (he hy).2, move_mem_regular_iff m (he hy).1]

end FurtherProofs.Orbifold.OrbifoldSpace
