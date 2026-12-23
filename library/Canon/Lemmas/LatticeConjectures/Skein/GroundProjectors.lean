import Canon.Lemmas.LatticeConjectures.Skein.GroundQuotient
import Canon.Lemmas.LatticeConjectures.WalkerWang.OperatorForm
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.GroundState
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.LoopNorm
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetSelection

/-!
# The projectors and the ground space of a premodular Walker–Wang model

If on admissible configurations the loops are the rescaled nets of their curves and two nets of one
curve fuse by the fusion rules, then the plaquette operators, after the projection onto admissible
vectors, are commuting orthogonal projections, and the ground space is the quotient of the
configurations by the ground relations. No nondegeneracy of the braiding is needed.

## Main results

* `LatticeConjectures.Skein.projections_and_groundSpace_equiv_of_nets`
-/

namespace LatticeConjectures.Skein

open FusionTheory Modular

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} [Fintype P] [DecidableEq P]
  {L : PlaquetteCurves Γ P} {B : T.Braiding}

/-- **The projector clause and the quotient form of the ground space**, from loops as nets and
the fusion of two nets of one curve. -/
theorem projections_and_groundSpace_equiv_of_nets
    (hbridge : ∀ p s, (L.loopOp T B b p s).toLinearMap * admissibleProjection T b =
      (fusionScale T b).conjAlgEquiv ℂ
        (netOperator L (fun q => decide (q = p)) (fun _ => s) B b).toLinearMap)
    (hfusion : ∀ p s t, netOperator L (fun q => decide (q = p)) (fun _ => s) B b *
        netOperator L (fun q => decide (q = p)) (fun _ => t) B b =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) •
        netOperator L (fun q => decide (q = p)) (fun _ => u) B b) :
    ((∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
        (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
        (∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p)) ∧
        let A := (⨅ v, LinearMap.ker ((T.vertexProj Γ b v).toLinearMap - 1)).starProjection
        (∀ p, IsStarProjection (L.plaquetteOp T B b p * A)) ∧
          (∀ p q, Commute (L.plaquetteOp T B b p * A) (L.plaquetteOp T B b q * A)) ∧
          ∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p * A)) ∧
      Nonempty (L.groundSpace T B b ≃ₗ[ℂ]
        (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b)) := by
  have hunion := fun (lab : P → M) (act₁ act₂ : P → Bool)
    (hd : ∀ p, act₁ p = true → act₂ p = false) =>
      netOperator_mul_netOperator L lab B L.trivalent b hd
  obtain ⟨-, -, -, hxy⟩ := commuting_projections_of_nets hbridge hunion hfusion
    fun p x => L.norm_plaquetteOp_apply_le B b p x
  exact ⟨L.projections_of_forall_admissible T B b hxy,
    nonempty_groundSpace_equiv_quotient L T B b
      (loopOp_mul_loopOp_eq_sum L.trivalent hbridge hfusion)
      fun _ _ hpq => loopOp_mul_loopOp_comm L.trivalent hbridge hunion hpq⟩

end LatticeConjectures.Skein
