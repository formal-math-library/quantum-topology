/-
The coordinates of a solid torus about a knot and the tubes of the knot.
-/
import Canon.EulerStructure.Charge
import Canon.Lemmas.Knot.CoreGeneralPosition.Core
import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Coordinates of solid tori and tubes of knots

The coordinates `(θ, w)` of a solid torus about a knot in a three-manifold without boundary are a
tube of the knot, and a field twisted in these coordinates is twisted along the knot in the sense of
`Manifold3.IsChargeStructure.IsTwistOn` on the whole manifold.

## Main results

* `FurtherTheory.ChargeChern.exists_tube_of_coordinates`: the coordinates are a tube.
* `FurtherTheory.ChargeChern.isTwistOn_univ_iff`: the twists in the coordinates of a tube.
-/

universe u

open scoped Manifold ContDiff
open Set Metric AlgebraicTopology SmoothEulerStructure Manifold3.IsChargeStructure

noncomputable section

namespace FurtherTheory.ChargeChern

section Tube

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {l : Knot.Link (𝓡 3) M 1} {V : ℝ × ℂ → M}
  {u v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- Coordinates of a solid torus about a knot are a tube of the knot. -/
theorem exists_tube_of_coordinates [T2Space M]
    (hV : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ V)
    (hp : ∀ p q, V p = V q ↔ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)) :
    ∃ (l : Knot.Link (𝓡 3) M 1) (T : Knot.Tube l), T 0 = V := by
  have hper : ∀ t w, V (t + 2 * Real.pi, w) = V (t, w) := fun t w =>
    (hp _ _).2 ⟨rfl, 1, by simp⟩
  have hinj : ∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) V p) := fun p => by
    have h := (hV p).mfderivToContinuousLinearEquiv_coe (by simp)
    have h' : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) V p) :=
      h ▸ ((hV p).mfderivToContinuousLinearEquiv (by simp)).injective
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h'
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ V := by
    have h := hV.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  let l : Knot.Link (𝓡 3) M 1 :=
    { toFun := fun _ t => V (t, 0)
      contMDiff' := fun _ => Knot.Tube.contMDiff_comp_curve hsm contDiff_id contDiff_const
      periodic' := fun _ t => hper t 0
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero hsm (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hinj _)
      injective' := fun _ _ s t h => ⟨Subsingleton.elim _ _, ((hp _ _).1 h).2⟩ }
  exact ⟨l,
    { toFun := fun _ => V
      contMDiff' := fun _ => hsm
      periodic' := fun _ t w => hper t w
      mfderiv_injective' := fun _ => hinj
      injective' := fun _ _ s t w w' h => ⟨Subsingleton.elim _ _, (hp _ _).1 h⟩
      core' := fun _ _ => rfl }, rfl⟩

/-- A tube of a knot gives coordinates of a solid torus about the knot. -/
theorem coordinates_of_tube (T : Knot.Tube l) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) ∧
      ∀ p q, T 0 p = T 0 q ↔ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) :=
  ⟨T.isLocalDiffeomorphAt_self 0, fun p q => by
    rw [show p = (p.1, p.2) from rfl, show q = (q.1, q.2) from rfl, T.apply_eq_iff]
    simp⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A field twisted along a knot, in the coordinates of a tube. -/
theorem isTwistOn_univ_iff (T : Knot.Tube l) :
    IsTwistOn univ T u v ↔
      (∀ (θ : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        u (T 0 (θ, w)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (θ, w) (-1, 0) ∧
        v (T 0 (θ, w)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (θ, w)
          (Real.cos (Real.pi * ‖w‖), ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w)) ∧
      ∀ x, (∀ p, ‖p.2‖ ≤ 1 → T 0 p ≠ x) → v x = u x := by
  have hmem : ∀ x, x ∉ T.closedTube ↔ ∀ p, ‖p.2‖ ≤ 1 → T 0 p ≠ x := fun x => by
    simp [Knot.Tube.closedTube]
  unfold IsTwistOn
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, interior_univ]
  simp only [subset_univ, true_and, mem_univ, forall_const, hmem]

end Tube

end FurtherTheory.ChargeChern
