/-
Charts with signs and isomorphisms of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Lift
import Canon.Lemmas.FurtherProofs.Orbifold.SignChart

/-!
# Sign charts and isomorphisms

Near some points an orbifold is a quotient of a vector space by changes of signs.  This is also so
near the points which correspond to them on an isomorphic part of another orbifold.

## Main result

* `FurtherProofs.Orbifold.HasSignChart.of_isLift`
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']

/-- **Charts** are carried along lifts. -/
theorem HasSignChart.of_isLift {n : ℕ} {j : OpenPartialHomeomorph X' X} {x : X'}
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (he : IsLift j x e)
    (h : HasSignChart n I (j x)) : HasSignChart n I' x := by
  obtain ⟨φ, T, ⟨v, hv, hvx⟩, h⟩ := h
  let q := move (base (φ v))
  let m := q.symm.trans e.symm
  have h0 : q (lift (j x)) = φ v := hvx ▸ move_base (φ v)
  have h0' : lift (j x) ∈ q.source := hvx ▸ lift_mem_source (φ v)
  have h1 : q.symm (φ v) = e (lift x) := by rw [← h0, q.left_inv h0', he.apply_lift]
  have hvm : φ v ∈ m.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨h0 ▸ q.map_source h0', mem_preimage.2 (h1 ▸ e.map_source he.lift_mem_source)⟩
  have hm {y} (hy : y ∈ m.source) : proj (m y) ∈ j.source ∧ j (proj (m y)) = proj y := by
    rw [OpenPartialHomeomorph.trans_source] at hy
    refine ⟨he.proj_mem_source (e.map_target hy.2),
      (he.proj_apply (e.map_target hy.2)).symm.trans ?_⟩
    rw [e.right_inv hy.2, ← proj_move (base (φ v)) (q.map_target hy.1)]
    exact congrArg proj (q.right_inv hy.1)
  let g : PartialDiffeomorph I I' (Cover I X) (Cover I' X') ∞ :=
    { m.toPartialEquiv with
      open_source := m.open_source
      open_target := m.open_target
      contMDiffOn_toFun := he.contMDiffOn_symm.comp' (contMDiffOn_move_symm _)
      contMDiffOn_invFun := (contMDiffOn_move (base (φ v))).comp' he.contMDiffOn }
  refine ⟨φ.trans g, T, ⟨v, ⟨hv, hvm⟩, ?_⟩, fun v hv w hw => Iff.trans ?_ (h v hv.1 w hw.1)⟩
  · have h2 : m (φ v) = lift x := (congrArg e.symm h1).trans (e.left_inv he.lift_mem_source)
    exact (congrArg proj h2).trans (proj_lift x)
  · obtain ⟨h2, h3⟩ := hm hv.2
    obtain ⟨h4, h5⟩ := hm hw.2
    exact (j.injOn.eq_iff h2 h4).symm.trans (h3 ▸ h5 ▸ .rfl)

end FurtherProofs.Orbifold
