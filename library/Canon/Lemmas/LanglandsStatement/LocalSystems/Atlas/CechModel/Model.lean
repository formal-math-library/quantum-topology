/-
The Čech model of connections on a family of torsors on two charts.
-/
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections

/-!
# The Čech model of connections

For a family of torsors on a two-chart curve with coordinate fields, a finite free module `M` with
a map `ψ` to the adjoint rows of the overlap gives a finite projective kernel `P'` of the completed
scaled Čech map, and adjusted connections with difference `m₀` in `M`. The connections on the
family, pairs of connections on the charts with one restriction to the overlap, are exactly the
points of `P'` over `m₀`.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_cechModel`: the model exists.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections.existsUnique_eq_add` and
  `ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections.exists_isRestriction`: connections
  and points of the kernel.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact adjointComodule antipode)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing R] [Algebra k R] {C : TwoChartCurve k} {F : C.CoordinateFields}
  {T : TwoChartTorsor H C R}

/-- **The model exists.** -/
theorem exists_cechModel [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k (PointDerivation k H)) (d : Fin n → Fin n → H)
      (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
      (_ : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
      (a : ℕ) (ψ : (Fin a → R) →ₗ[R] T.P.rows fun i l ↦ antipode k (d l i)),
      Function.Surjective ((T.scaledCech (fun i l ↦ antipode k (d l i)) F.g).coprod ψ) ∧
        Module.Finite R
          (LinearMap.ker ((T.scaledCech (fun i l ↦ antipode k (d l i)) F.g).coprod ψ)) ∧
        Module.Projective R
          (LinearMap.ker ((T.scaledCech (fun i l ↦ antipode k (d l i)) F.g).coprod ψ)) ∧
        Nonempty (AdjustedConnections F T hb ψ) := by
  let b := Module.finBasis k (adjointComodule k H)
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  obtain ⟨a, ψ, hψ, hf, hp⟩ := T.exists_scaledCech_model F.g hc
  exact ⟨_, b, _, FDComod.coact_basis (adjointComodule k H) b, hc, a, ψ, hψ, hf, hp,
    nonempty_adjustedConnections F hμ hψ⟩

namespace AdjustedConnections

variable {n : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {a : ℕ}
  {ψ : (Fin a → R) →ₗ[R] T.P.rows (fun i l ↦ antipode k (d l i))}
  (A : AdjustedConnections F T hb ψ)

/-- **A connection on the family is exactly one point of the kernel over the shift.** -/
theorem existsUnique_eq_add {δ₀ : Derivation k T.P₀.A T.P₀.A} {δ₁ : Derivation k T.P₁.A T.P₁.A}
    {δ : Derivation k T.P.A T.P.A} (h₀ : T.P₀.IsConnectionOver (baseDerivation R F.D₀) δ₀)
    (h₁ : T.P₁.IsConnectionOver (baseDerivation R F.D₁) δ₁)
    (h : T.P.IsConnectionOver (baseDerivation R F.D) δ)
    (r₀ : T.ι₀.IsRestriction ((1 : R) ⊗ₜ[k] (F.g : C.A)) δ₀ δ)
    (r₁ : T.ι₁.IsRestriction 1 δ₁ δ) :
    ∃! v : T.P₀.rows (fun i l ↦ antipode k (d l i)) × T.P₁.rows (fun i l ↦ antipode k (d l i)),
      (δ₀ = A.conn₀ + T.P₀.rowDerivation hb v.1 ∧ δ₁ = A.conn₁ + T.P₁.rowDerivation hb v.2) ∧
        T.scaledCech (fun i l ↦ antipode k (d l i)) F.g v + ψ A.shift = 0 := by
  obtain ⟨v₀, hv₀, u₀⟩ := A.isConnection₀.existsUnique_row hb h₀
  obtain ⟨v₁, hv₁, u₁⟩ := A.isConnection₁.existsUnique_row hb h₁
  refine ⟨(v₀, v₁), ⟨⟨hv₀, hv₁⟩, ?_⟩, fun v hv ↦ Prod.ext (u₀ _ hv.1.1) (u₁ _ hv.1.2)⟩
  subst hv₀ hv₁
  have s₀ := isRestriction_add₀ hb A.isRestriction₀ v₀
  have s₁ := isRestriction_add₁ hb A.isRestriction₁ v₁
  have c₀ := A.isConnection_res₀.add_row hb (((1 : R) ⊗ₜ[k] (F.g : C.A)) • T.ι₀.mapRows v₀)
  have c₁ := A.isConnection_res₁.add_row hb (T.ι₁.mapRows v₁)
  have e₀ := T.ι₀.derivation_ext (fun x ↦ (r₀ x).trans (s₀ x).symm)
    fun y ↦ (h.apply_algebraMap y).trans (c₀.apply_algebraMap y).symm
  have e₁ := T.ι₁.derivation_ext (fun x ↦ (r₁ x).trans (s₁ x).symm)
    fun y ↦ (h.apply_algebraMap y).trans (c₁.apply_algebraMap y).symm
  rw [A.add_eq_add v₀ v₁, e₁] at e₀
  obtain ⟨w, -, uw⟩ := c₁.existsUnique_row hb c₁
  exact (uw _ e₀).trans (uw 0 (by simp)).symm

/-- **A point of the kernel over the shift is a connection on the family.** -/
theorem exists_isRestriction {v₀ : T.P₀.rows (fun i l ↦ antipode k (d l i))}
    {v₁ : T.P₁.rows (fun i l ↦ antipode k (d l i))}
    (hv : T.scaledCech (fun i l ↦ antipode k (d l i)) F.g (v₀, v₁) + ψ A.shift = 0) :
    ∃ δ : Derivation k T.P.A T.P.A, T.P.IsConnectionOver (baseDerivation R F.D) δ ∧
      T.ι₀.IsRestriction ((1 : R) ⊗ₜ[k] (F.g : C.A)) (A.conn₀ + T.P₀.rowDerivation hb v₀) δ ∧
      T.ι₁.IsRestriction 1 (A.conn₁ + T.P₁.rowDerivation hb v₁) δ := by
  refine ⟨_, A.isConnection_res₁.add_row hb (T.ι₁.mapRows v₁), ?_,
    isRestriction_add₁ hb A.isRestriction₁ v₁⟩
  have h := A.add_eq_add v₀ v₁
  rw [hv, map_zero, add_zero] at h
  exact h ▸ isRestriction_add₀ hb A.isRestriction₀ v₀

end AdjustedConnections

end ClassicalLanglands.BunG.TwoChartTorsor

end
