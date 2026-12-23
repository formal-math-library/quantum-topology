import Canon.Lemmas.Analysis.UnitaryGroup.WeylInjective
import Canon.Lemmas.Analysis.WeylSystem.Metaplectic
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.PhaseCalculus
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Position and momentum as a representation of a symplectic plane

The operators `exp (i (v 0 y + v 1 c/i d/dy))` on `L²(ℝ)` are an irreducible Weyl system for `c`
times the standard symplectic form of the plane.
-/

noncomputable section

open MeasureTheory

namespace Published2.QuantumCluster

/-- The operator `exp (i (v 0 y + v 1 c/i d/dy))` on `L²(ℝ)`. -/
def lineOperator (c : ℝ) (v : Fin 2 → ℝ) :
    Schrodinger.L2 (Fin 1) →L[ℂ] Schrodinger.L2 (Fin 1) :=
  WeylSystem.schrodinger (fun _ => v 0, fun _ => c * v 1)

/-- The map `v ↦ (v 0, c v 1)`. -/
private def lineMap (c : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) × (Fin 1 → ℝ) where
  toFun v := (fun _ => v 0, fun _ => c * v 1)
  map_add' u v := by ext <;> simp [mul_add]
  map_smul' t v := by ext <;> simp [mul_left_comm]

/-- The operators are a Weyl system. -/
theorem weylSystem_lineOperator (c : ℝ) :
    WeylSystem (Matrix.toBilin' !![0, c; -c, 0]) (lineOperator c) := by
  have hφ : ∀ u v, Matrix.toBilin' !![0, c; -c, 0] u v =
      WeylSystem.stdForm (Fin 1) (lineMap c u) (lineMap c v) := fun u v => by
    simp [WeylSystem.stdForm, lineMap, Matrix.toBilin'_apply, Fin.sum_univ_two, dotProduct]
    ring
  have hS := WeylSystem.weylSystem_schrodinger (ι := Fin 1)
  refine ⟨fun v => (hφ v v).trans (hS.alt _), ?_, fun u v => ?_, fun v => hS.norm_map _,
    fun v x => ?_⟩
  · change WeylSystem.schrodinger (lineMap c 0) = 1
    rw [map_zero, hS.map_zero]
  · change WeylSystem.schrodinger (lineMap c u) * WeylSystem.schrodinger (lineMap c v) =
      _ • WeylSystem.schrodinger (lineMap c (u + v))
    rw [hS.map_mul, hφ, map_add]
  · refine (hS.continuous (lineMap c v) x).congr fun t => ?_
    rw [← map_smul]
    rfl

/-- The system is irreducible. -/
theorem irreducible_lineOperator {c : ℝ} (hc : c ≠ 0) :
    WeylSystem.Irreducible (lineOperator c) := fun K hK h =>
  WeylSystem.irreducible_schrodinger K hK fun w x hx => by
    have hw : lineMap c ![w.1 0, c⁻¹ * w.2 0] = w := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simp [lineMap, Subsingleton.elim i 0]
      · simp [lineMap, Subsingleton.elim i 0, mul_inv_cancel_left₀ hc]
    rw [← hw]
    exact h _ x hx

/-- The functions of the generator `y` are the multiplication operators. -/
theorem coeFn_functionalCalculus_lineOperator {c : ℝ}
    (hU : UnitaryGroup fun t : ℝ => lineOperator c (t • Pi.single 0 1))
    (φ : BoundedContinuousFunction ℝ ℂ) (f : Schrodinger.L2 (Fin 1)) :
    (hU.functionalCalculus φ f : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] fun y => φ (y 0) * f y := by
  refine Schrodinger.coeFn_functionalCalculus_phase hU (a := ⟨fun y => y 0, by fun_prop⟩)
    (fun t => ContinuousLinearMap.ext fun g => Lp.ext ?_) φ f
  filter_upwards [WeylSystem.coeFn_schrodinger (fun _ => (t • Pi.single 0 1 : Fin 2 → ℝ) 0,
    fun _ => c * (t • Pi.single 0 1 : Fin 2 → ℝ) 1) g, Schrodinger.coeFn_phase _ g] with y h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  have h0 : (fun _ => c * (t • Pi.single 0 1 : Fin 2 → ℝ) 1 : Fin 1 → ℝ) = 0 := by
    ext
    simp
  rw [h0]
  simp [dotProduct]

/-- The reflection of the line turns both generators into their negatives. -/
theorem exists_reflection : ∃ R : Schrodinger.L2 (Fin 1) ≃ₗᵢ[ℂ] Schrodinger.L2 (Fin 1),
    (∀ f, (R f : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] fun y => f (-y)) ∧
      ∀ c v f, R (lineOperator c v f) = lineOperator c (-v) (R f) := by
  have hm : MeasurePreserving (fun y : Fin 1 → ℝ => -y) volume volume :=
    Measure.measurePreserving_neg volume
  let T := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ (fun y : Fin 1 → ℝ => -y) hm
  have hT : ∀ f, (T f : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] fun y => f (-y) := fun f =>
    Lp.coeFn_compMeasurePreserving f hm
  have hinv : Function.Involutive T := fun f => by
    refine Lp.ext ?_
    filter_upwards [hT (T f), hm.quasiMeasurePreserving.ae (hT f)] with y h1 h2
    rw [h1, h2, neg_neg]
  refine ⟨⟨LinearEquiv.ofInvolutive T.toLinearMap hinv, T.norm_map⟩, hT, fun c v f => ?_⟩
  have h := WeylSystem.comp_linear_schrodinger T.toContinuousLinearMap (LinearEquiv.neg ℝ)
    (fun a => -a) (fun a x => by simp) hm.quasiMeasurePreserving hT (fun _ => v 0)
    (fun _ => c * v 1) f
  refine h.trans ?_
  congr 2
  ext <;> simp

end Published2.QuantumCluster
