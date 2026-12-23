/-
The ground space of the Walker–Wang model from the trace of the nets of all curves.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.LoopAdmissible
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Symmetric

/-!
# One ground state from the trace of the nets of all curves

If on admissible configurations the loops are the rescaled nets of their curves, nets multiply as
the selections of curves unite and as the labels fuse, and the traces of the nets of all curves,
weighted by the quantum dimensions, add up to `D^(2P)`, then the ground space has dimension one; if
the plaquette operators do not increase norms they are also commuting orthogonal projections on
admissible vectors.

## Main results

* `LatticeConjectures.Modular.finrank_groundSpace_eq_one_of_nets`
* `LatticeConjectures.Modular.commuting_projections_of_nets`
-/

open FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} [Fintype P] [DecidableEq P]
  {L : PlaquetteCurves Γ P} {B : T.Braiding}

/-- **One ground state.** -/
theorem finrank_groundSpace_eq_one_of_nets
    (hbridge : ∀ p s, (L.loopOp T B b p s).toLinearMap * admissibleProjection T b =
      (fusionScale T b).conjAlgEquiv ℂ
        (netOperator L (fun q => decide (q = p)) (fun _ => s) B b).toLinearMap)
    (hunion : ∀ (lab : P → M) (act₁ act₂ : P → Bool), (∀ p, act₁ p = true → act₂ p = false) →
      netOperator L act₁ lab B b * netOperator L act₂ lab B b =
        netOperator L (fun p => act₁ p || act₂ p) lab B b)
    (hempty : ∀ lab : P → M,
      (netOperator L (fun _ => false) lab B b).toLinearMap = admissibleProjection T b)
    (hfusion : ∀ p s t, netOperator L (fun q => decide (q = p)) (fun _ => s) B b *
        netOperator L (fun q => decide (q = p)) (fun _ => t) B b =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) •
        netOperator L (fun q => decide (q = p)) (fun _ => u) B b)
    (htrace : ∑ σ : P → M, (∏ p, (T.qdim (σ p) : ℂ)) *
        LinearMap.trace ℂ _ (netOperator L (fun _ => true) σ B b).toLinearMap =
      ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ) ^ Fintype.card P) :
    Module.finrank ℂ (L.groundSpace T B b) = 1 := by
  have hD : ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ) ≠ 0 := by
    have hpos : 0 < ∑ s : M, T.qdim s * T.qdim s :=
      Finset.sum_pos (fun s _ => mul_pos (T.qdim_pos s) (T.qdim_pos s)) ⟨T.one, Finset.mem_univ _⟩
    exact_mod_cast hpos.ne'
  have h := finrank_groundSpace_eq_sum_netOperator L.trivalent hbridge hunion hempty hfusion
  rw [htrace, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hD)] at h
  exact_mod_cast h

omit [Fintype P] in
/-- **The commuting projections.** -/
theorem commuting_projections_of_nets
    (hbridge : ∀ p s, (L.loopOp T B b p s).toLinearMap * admissibleProjection T b =
      (fusionScale T b).conjAlgEquiv ℂ
        (netOperator L (fun q => decide (q = p)) (fun _ => s) B b).toLinearMap)
    (hunion : ∀ (lab : P → M) (act₁ act₂ : P → Bool), (∀ p, act₁ p = true → act₂ p = false) →
      netOperator L act₁ lab B b * netOperator L act₂ lab B b =
        netOperator L (fun p => act₁ p || act₂ p) lab B b)
    (hfusion : ∀ p s t, netOperator L (fun q => decide (q = p)) (fun _ => s) B b *
        netOperator L (fun q => decide (q = p)) (fun _ => t) B b =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) •
        netOperator L (fun q => decide (q = p)) (fun _ => u) B b)
    (hnorm : ∀ p x, ‖L.plaquetteOp T B b p x‖ ≤ ‖x‖) :
    (∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
      (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
      (∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p)) ∧
      ∀ x y, (∀ v, T.vertexProj Γ b v x = x) → (∀ v, T.vertexProj Γ b v y = y) → ∀ p,
        inner ℂ (L.plaquetteOp T B b p x) y = inner ℂ x (L.plaquetteOp T B b p y) ∧
        L.plaquetteOp T B b p (L.plaquetteOp T B b p x) = L.plaquetteOp T B b p x ∧
        ∀ q, L.plaquetteOp T B b p (L.plaquetteOp T B b q x) =
          L.plaquetteOp T B b q (L.plaquetteOp T B b p x) := by
  obtain ⟨h₁, h₂, h₃⟩ := L.vertexProj_projections T B b
  refine ⟨h₁, h₂, h₃, fun x y hx hy p => ?_⟩
  exact ⟨L.inner_plaquetteOp_left_eq T B b p
      (fun z hz => plaquetteOp_apply_plaquetteOp_self L.trivalent hbridge hfusion hz p) (hnorm p)
      hx hy,
    plaquetteOp_apply_plaquetteOp_self L.trivalent hbridge hfusion hx p,
    fun q => plaquetteOp_apply_comm L.trivalent hbridge hunion hx p q⟩

end LatticeConjectures.Modular
