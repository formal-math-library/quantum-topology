/-
The Möbius transformation with three given values and the joint continuity of the action.
-/
import Canon.Lemmas.Hyperbolic.SphereAction
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Möbius transformations determined by three points

For three points `a`, `b`, `c` of the plane, `Canon.Kleinian.LimitCurve.tripleMap a b c` is the Möbius
transformation which takes `0`, `1`, `∞` to them when they are distinct.  The action of
`GL (Fin 2) ℂ` on the Riemann sphere is continuous in both variables together.

## Main definitions

* `Canon.Kleinian.LimitCurve.tripleMap`: the transformation.

## Main results

* `OnePoint.continuous_gl_smul_prod`: joint continuity of the action.
-/

open Filter Topology OnePoint Matrix
open scoped MatrixGroups

namespace OnePoint

/-- The action of `GL (Fin 2) ℂ` on the Riemann sphere is continuous in both variables. -/
theorem continuous_gl_smul_prod :
    Continuous fun p : GL (Fin 2) ℂ × OnePoint ℂ => p.1 • p.2 := by
  have hfin (g : GL (Fin 2) ℂ) (z : ℂ) :
      ContinuousAt (fun p : GL (Fin 2) ℂ × OnePoint ℂ => p.1 • p.2) (g, (z : OnePoint ℂ)) := by
    have hemb : IsOpenEmbedding
        (Prod.map (id : GL (Fin 2) ℂ → GL (Fin 2) ℂ) ((↑) : ℂ → OnePoint ℂ)) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
    refine (hemb.continuousAt_iff (x := (g, z))).1 ?_
    have hent (i j : Fin 2) : Continuous fun p : GL (Fin 2) ℂ × ℂ => p.1 i j :=
      (Units.continuous_val.matrix_elem i j).comp continuous_fst
    have hdet := g.det_ne_zero
    rw [Matrix.det_fin_two] at hdet
    simp only [ContinuousAt, Function.comp_def, Prod.map, id, gl_smul_coe_eq_ite]
    exact tendsto_ite_div (((hent 0 0).mul continuous_snd).add (hent 0 1)).continuousAt
      (((hent 1 0).mul continuous_snd).add (hent 1 1)).continuousAt
      fun h1 h0 => hdet (by linear_combination g 0 0 * h1 - g 1 0 * h0)
  refine continuous_iff_continuousAt.2 fun ⟨g, x⟩ => ?_
  induction x using OnePoint.rec with
  | coe z => exact hfin g z
  | infty =>
    set J : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp) with hJ
    have h0 : J • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      simp [hJ, smul_infty_eq_ite, GeneralLinearGroup.mkOfDetNeZero]
    have heq : (fun p : GL (Fin 2) ℂ × OnePoint ℂ => p.1 • p.2) =
        (fun p : GL (Fin 2) ℂ × OnePoint ℂ => p.1 • p.2) ∘
          fun p => (p.1 * J⁻¹, J • p.2) := by
      funext p
      simp [← mul_smul, mul_assoc]
    rw [heq]
    refine ContinuousAt.comp ?_ ((continuousAt_fst.mul continuousAt_const).prodMk
      ((continuous_gl_smul J).comp continuous_snd).continuousAt)
    simpa only [Function.comp_apply, h0] using hfin (g * J⁻¹) 0

end OnePoint

namespace Canon.Kleinian.LimitCurve

variable {a b c a' b' c' p : ℂ}

/-- The matrix whose Möbius transformation takes `0`, `1`, `∞` to `a`, `b`, `c`. -/
def tripleMatrix (a b c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![c * (b - a), a * (c - b); b - a, c - b]

/-- The Möbius transformation which takes `0`, `1`, `∞` to three distinct points `a`, `b`, `c`. -/
noncomputable def tripleMap (a b c : ℂ) : GL (Fin 2) ℂ :=
  if h : (tripleMatrix a b c).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1

end Canon.Kleinian.LimitCurve
