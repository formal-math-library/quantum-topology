/-
Quantum Frobenius of a quiver is equivariant for the divided powers of the torus.
-/
import Canon.Lemmas.FurtherNotions.QuantumQuiver.LocalizedWeights
import Canon.Lemmas.QuantumGroup.FullForm.WeightSpace
import Canon.Lemmas.QuantumGroup.LusztigFrobenius
import Canon.Lemmas.ShortProofs.QuiverReduction.Equivariance

/-!
# Equivariance of the quantum Frobenius embeddings of a quiver

A homomorphism that is equivariant for the quantum groups without the divided powers of the torus,
and that multiplies the weights of the coordinate functions by the order of `q`, is equivariant.

## Main results

* `FurtherNotions.QuantumQuiver.isFrobeniusEquivariant_of_isRestrictedEquivariant`: this statement.
* `FurtherNotions.QuantumQuiver.isFrobeniusEquivariant_frobeniusEmbedding`,
  `isFrobeniusEquivariant_quiverPowers`: the two embeddings.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ReductiveDatum
open FurtherProofs.QuiverAzumaya (IsWeighted quiverMatrix quiverMatrix_gauge
  isWeighted_quiverMatrix)

namespace FurtherNotions.QuantumQuiver

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ} {A : Type}
  [Ring A] [Algebra ℂ A] {ι : Type} {r c : ι → Q.I₀} {ρ : QuantumGlModuleAlgebra q d A}
  {M : ∀ n, Matrix (Fin (d (r n))) (Fin (d (c n))) A}

/-- **Equivariance through the divided powers of the torus.** -/
theorem isFrobeniusEquivariant_of_isRestrictedEquivariant {Z : Type} [Ring Z] [Algebra ℂ Z]
    {G : Q.MatrixFamily d Z} {σ : GlModuleAlgebra d Z} (hσ : IsNaturalAction G σ)
    (hZ : ∀ {B : Type} [Ring B] [Algebra ℂ B] (f g : Z →ₐ[ℂ] B),
      (∀ x i j, f (G x i j) = g (G x i j)) → f = g)
    (h : IsWeighted ρ M ⊥) (hM : ∀ v n, IsGaugedBy (fullVertexRep d q v (r n))
      (fullDualVertexRep d q v (c n)) (actionHom (ρ.fullAtVertex v)) (M n))
    {φ : Z →ₐ[ℂ] A} (hφ : IsRestrictedEquivariant σ ρ φ) (hodd : Odd (orderOf q))
    (hFr : ∀ v, (gl (d v)).IsLusztigFrobenius q ((gl (d v)).lusztigFrobenius q))
    (hw : ∀ v x i j, φ (G x i j) ∈ vertexPiece M v (orderOf q • entryWeight v ⟨x, i, j⟩)) :
    IsFrobeniusEquivariant σ ρ φ := by
  refine fun v => (orbit_eq_iff _ _ _ _).1 (hZ _ _ fun x i j =>
    WithConv.ext (LinearMap.ext fun u => ?_))
  refine act_eq_of_adjoin (V := entrySpan G)
    (LusztigUq.adjoin_range_ofRestricted_union (gl (d v)).latticeDatum q)
    (fun u z hz => act_mem_entrySpan hσ v u hz) (fun s hs z hz => ?_) u _
    (Submodule.subset_span ⟨(⟨x, (i, j)⟩ : Q.Entry d), rfl⟩)
  rcases hs with ⟨u, rfl⟩ | ⟨μ, n, rfl⟩
  · exact hφ v u z
  · induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨x, i, j⟩, rfl⟩ := hz
      have e : G x i j ∈ envelopingAlgebra.weightSpace (gl (d v)) ℂ (σ.atVertex v).act
          (entryWeight v ⟨x, i, j⟩) := envelopingAlgebra.mem_weightSpace.2 fun μ => by
        rw [hσ.act_h, vertexWeight_eq, vertexWeight_eq, ← map_sub]
        rfl
      refine ((LusztigUq.mem_weightSpace.1 (vertexPiece_le_weightSpace h (hM v) _ (hw v x i j))
        μ).2 n).trans ?_
      rw [map_nsmul, nsmul_eq_mul]
      exact ((congrArg φ ((hFr v).binom_apply hodd _ e μ n)).trans (map_smul φ _ _)).symm
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]

/-- A standard action gauges the generators. -/
theorem isGaugedBy_gen {G : Q.MatrixFamily d A} (hρ : IsStandardAction G ρ) (v x) :
    IsGaugedBy (fullVertexRep d q v (Q.doubledSource x)) (fullDualVertexRep d q v (Q.doubledTarget x))
      (actionHom (ρ.fullAtVertex v)) (G x) :=
  Matrix.ext fun i j => WithConv.ext (LinearMap.ext fun u => by
    rw [Matrix.map_apply, actionHom_apply, fullAct_gen_eq hρ, coeff_conj_apply])

variable [LinearOrder Q.I₁] {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
  (hFr : ∀ v, (gl (d v)).IsLusztigFrobenius q ((gl (d v)).lusztigFrobenius q))

include hFr

/-- **The quantum Frobenius embedding of a quiver is equivariant.** -/
theorem isFrobeniusEquivariant_frobeniusEmbedding [Fintype Q.I₀] [Fintype Q.I₁] :
    IsFrobeniusEquivariant (FramedCoordinateRing.action Q d)
      (DetLocalizedQuantumQuiverAlgebra.action Q d q) (frobeniusEmbedding Q d hℓ hℓ1 hq) := by
  have hρ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q
  obtain rfl : ℓ = orderOf q := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf
  exact isFrobeniusEquivariant_of_isRestrictedEquivariant isNaturalAction_framedAction
    (fun f g => FurtherTheory.QuiverAzumaya.framed_algHom_ext) (isWeighted_quiverMatrix hρ)
    (fun v => quiverMatrix_gauge (isExchangeFamily_extendRep d q v _ (isExchangePair_full (d v) q))
      (isGaugedBy_gen hρ v))
    (ShortProofs.QuiverReduction.isFrobeniusEquivariant_frobeniusEmbedding hℓ hℓ1 hq
      fun w => (hFr w).isQuantumFrobenius) hℓ hFr (frobeniusEmbedding_gen_mem hρ hℓ hℓ1 hq)

include hℓ hq in
/-- **The embedding into `D_q(Mat(Q, d))` of a quiver without loops is equivariant.** -/
theorem isFrobeniusEquivariant_quiverPowers
    {ρ : QuantumGlModuleAlgebra q d (QuantumQuiverAlgebra q Q d)}
    (hρ : IsStandardAction (QuantumQuiverAlgebra.gen q Q d) ρ) (hne : ∀ e, Q.s e ≠ Q.t e)
    {σ : GlModuleAlgebra d (QuiverCoordinateRing ℂ Q d)}
    (hσ : IsNaturalAction (QuiverCoordinateRing.gen ℂ Q d) σ)
    (φ : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] QuantumQuiverAlgebra q Q d)
    (hφ : ∀ x i j, φ (QuiverCoordinateRing.gen ℂ Q d x i j) = quiverPowers q ℓ Q d x i j) :
    IsFrobeniusEquivariant σ ρ φ := by
  obtain rfl : ℓ = orderOf q := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf
  exact isFrobeniusEquivariant_of_isRestrictedEquivariant hσ
    (fun f g h => MvPolynomial.algHom_ext fun e => h e.1 e.2.1 e.2.2) (isWeighted_gen hρ)
    (isGaugedBy_gen hρ) (isRestrictedEquivariant_quiverPowers hℓ hq hρ (fun w => (hFr w).isQuantumFrobenius) hne hσ φ
      hφ) hℓ hFr fun v x i j => hφ x i j ▸ quiverPowers_mem v x i j

end FurtherNotions.QuantumQuiver

end
