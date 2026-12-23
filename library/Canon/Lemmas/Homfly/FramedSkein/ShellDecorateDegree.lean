/-
Degrees around the core of curves glued onto the boundary of the solid torus.
-/
import Canon.Homfly.FramedCollarAction
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Skein.LensSpace.ShellCollar
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegreeHom

/-!
# The degree of a curve of the boundary torus around the core

The curve of class `γ (1, 0)`, glued into the collar of the boundary of the solid torus, winds
`γ 0 0` times around the core.

## Main results

* `Homfly.FramedAnnulus.degree_collarAction_decorate_core`: its value under a degree
  homomorphism.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open scoped Manifold ContDiff
open Skein Braid Braid.ClosedBraid

variable {R : Type*} [CommRing R] (a z δ : R)

/-- A homomorphism given by the degrees of the components takes the curve of class `γ (1, 0)`,
glued to the empty link, to the value at `γ 0 0`. -/
theorem degree_collarAction_decorate_core (g : ℤ → R)
    {Φ : FramedSkeinAlgebra Skein.annulusOrientation a z δ →ₐ[R] R}
    (hΦ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (d : Fin n → ℤ),
        (∀ i, HasDegree (fun u => (b i (u, 0)).1.1) (d i)) →
          Φ (FramedSkein.mk _ a z δ b hb) = ∏ i, g (d i))
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Φ (FramedSkein.collarAction a z δ Skein.Lens.isCollarOfEnd_shell
        (TorusAlgebra.decorate a z δ γ
          (closure a z δ ([] : List (Fin (1 - 1) × Bool)))) 1) = g (γ 0 0) := by
  rw [show (1 : FramedSkeinAlgebra annulusOrientation a z δ) =
      FramedSkein.mk _ a z δ Fin.elim0 (IsBandFamily.of_fin_zero _) from rfl,
    closure, TorusAlgebra.decorate, FramedSkein.map_mk,
    FramedSkein.collarAction]
  refine (congrArg Φ (FramedSkein.pushUnion_mk (j := Collar.outer Lens.shell)
    (j' := Collar.shrink Lens.shell) a z δ _ _ _ _ _ _ _ _ _ _ _)).trans ?_
  have hn : numCycles (strandPerm ([] : List (Fin (1 - 1) × Bool))) = 1 := by decide
  refine (hΦ _ _ _ (fun _ => γ 0 0) fun i => ?_).trans (by simp [hn])
  refine ⟨fun u => (γ 0 0 : ℝ) * (2 * Real.pi * u) + (γ 0 1 : ℝ) * Real.arctan (-1),
    by fun_prop, fun u => ?_, fun u => by ring⟩
  induction i using Fin.addCases with
  | left i =>
    have hband : braidBands ([] : List (Fin (1 - 1) × Bool)) i (u, 0) =
        ((Circle.exp (2 * Real.pi * u), -1), 0) := by
      have h : Function.minimalPeriod (strandPerm ([] : List (Fin (1 - 1) × Bool)))
          (cycleMin (strandPerm ([] : List (Fin (1 - 1) × Bool))) i) = 1 :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
      simp [braidBands, ClosedBraidBand.band, ClosedBraidBand.angle, h, strandPos, strand, pagePos]
    simp only [Fin.append_left, hband]
    simp [Skein.Collar.outer, Skein.Lens.shell,
      TorusPlacement.slopeEmbedding, TorusPlacement.thickMatrix, TorusPlacement.axisAnnulus,
      Circle.exp_add, Circle.exp_intCast_mul]
  | right i => exact i.elim0

end Homfly.FramedAnnulus

end
