/-
Ground states of the Walker–Wang model absorb strings round the plaquettes.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Bridge
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.LoopAdmissible
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFusion

/-!
# Ground states absorb strings

A string with label `s` along the curve of a plaquette multiplies a ground state of the Walker–Wang
model by the quantum dimension of `s`, the value of a free loop.

## Main results

* `LatticeConjectures.loopOp_apply_groundState`
-/

set_option synthInstance.maxSize 2000

namespace LatticeConjectures

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {T : FusionTheory M}

/-- A string with label `s` along the curve of a plaquette multiplies a ground state by the quantum
dimension of `s`. -/
theorem loopOp_apply_groundState [Fintype P] (L : PlaquetteCurves Γ P) (B : T.Braiding)
    (b : {dir : E → D // Γ.IsBranching dir}) {w : EuclideanSpace ℂ ((z : E ⊕ V) → T.SiteBasis Γ z)}
    (hw : w ∈ L.groundSpace T B b) (p : P) (s : M) :
    L.loopOp T B b p s w = (T.qdim s : ℂ) • w := by
  classical
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, ContinuousLinearMap.coe_coe] at hw
  have hw' := (Modular.admissibleProjection_apply_eq_iff T b w).2 hw.1
  have hfuse (t : M) : L.loopOp T B b p s (L.loopOp T B b p t w) =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • L.loopOp T B b p u w := by
    have h := LinearMap.congr_fun (Modular.loopOp_mul_loopOp_eq_sum L.trivalent
      (fun p s => Modular.loopOp_mul_admissibleProjection_eq (L := L) (b := b) (B := B)
        L.trivalent p s)
      (fun p s t => Modular.netOperator_mul_eq_sum (L := L) (b := b) (s := s) (t := t)
        B (p₀ := p) (act := fun q => decide (q = p)) fun _ => decide_eq_true_iff) p s t) w
    simpa [Module.End.mul_apply, hw'] using h
  conv_lhs => rw [← hw.2 p]
  conv_rhs => rw [← hw.2 p]
  simp only [PlaquetteCurves.plaquetteOp, smul_apply, _root_.sum_apply, map_smul, map_sum, hfuse]
  rw [smul_comm]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_smul]
  have h : ((∑ t, (Fintype.card (T.V s t u) : ℝ) * T.qdim t : ℝ) : ℂ) = T.qdim s * T.qdim u := by
    rw [T.sum_card_V_middle_mul_qdim, Complex.ofReal_mul]
  rw [← Finset.mul_sum, ← h]
  push_cast
  simp only [mul_comm]

end LatticeConjectures
