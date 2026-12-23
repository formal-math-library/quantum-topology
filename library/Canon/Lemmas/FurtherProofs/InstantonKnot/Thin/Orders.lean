/-
Covariant derivatives and the iterates of an operator of Dirac type.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EllipticOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SupBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Basic

/-!
# Iterates of operators of Dirac type

The covariant derivatives of a section bound the iterates of every operator of first order with a
parallel symbol.  Over a closed manifold the iterates of an operator of Dirac type bound the
covariant derivatives.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_iterate_symbolOperator_le`: the first bound.
* `FurtherProofs.InstantonKnot.exists_orderSize_le_of_iterate`: the second one.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- The iterates of an operator on the images of sections of another bundle. -/
private theorem exists_iterate_comp_le {γ : Fin n → V →L[ℝ] V} (h : IsParallelSymbol F F γ) (l : ℕ)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {F' : MetricBundle T W} {L : W →ₗ[ℝ] V} (hL : IsParallel F' F L) : ∃ C : ℝ≥0, ∀ u,
      F'.IsSmooth u → ∀ x, ‖(F.symbolOperator γ)^[l] (fun y => L (u y)) x‖ₑ ≤
        C * F'.orderSize l u x := by
  induction l generalizing W with
  | zero =>
    exact ⟨‖L.toContinuousLinearMap‖₊, fun u _ x => L.toContinuousLinearMap.le_opENorm (u x)⟩
  | succ l ih =>
    obtain ⟨C, hC⟩ := ih ((isParallelSymbol_iff.1 h).comp hL.forms)
    refine ⟨C, fun u hu x => ?_⟩
    have h1 : F.symbolOperator γ (fun y => L (u y)) =
        fun y => symbolMap γ (mapForm n L (F'.gradient u y)) :=
      funext fun y => congrArg (symbolMap γ) (PiLp.ext (hL.deriv (hu.isDiffAt y)))
    rw [Function.iterate_succ_apply, h1]
    exact (hC _ (MetricBundle.isSmooth_gradient hu) x).trans (mul_le_mul' le_rfl le_add_self)

/-- **Covariant derivatives bound the iterates** of an operator with a parallel symbol. -/
theorem MetricBundle.exists_iterate_symbolOperator_le (γ : Fin n → V →L[ℝ] V)
    (h : IsParallelSymbol F F γ) (l : ℕ) : ∃ C : ℝ≥0,
    ∀ u, F.IsSmooth u → ∀ x, ‖(F.symbolOperator γ)^[l] u x‖ₑ ≤ C * F.orderSize l u x :=
  exists_iterate_comp_le h l (L := .id) ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {γ : Fin n → V →L[ℝ] V} (h : IsParallelSymbol F F γ)
  (hs : ∀ i p q, ⟪γ i p, q⟫ = -⟪p, γ i q⟫)
  (hcl : ∀ i j p, γ i (γ j p) + γ j (γ i p) = (if i = j then (-2 : ℝ) else 0) • p)
include h hs hcl

/-- The iterates bound the covariant derivatives in square mean. -/
private theorem exists_eLpNorm_orderSize_le [MeasurableSpace M] [BorelSpace M] (m : ℕ) :
    ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ R : ℝ≥0,
      (∀ l ≤ m, ∀ x, ‖(F.symbolOperator γ)^[l] u x‖ ≤ R) →
        eLpNorm (F.orderSize m u) 2 T.volume ≤ C * R := by
  induction m with
  | zero =>
    refine ⟨(T.volume univ ^ (2 : ℝ≥0∞).toReal⁻¹).toNNReal, fun u _ R hR => ?_⟩
    rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by simp) (measure_ne_top _ _)),
      mul_comm]
    refine (eLpNorm_le_of_ae_enorm_bound (ae_of_all _ fun x => ?_)).trans_eq (smul_eq_mul _ _)
    exact ENNReal.coe_le_coe.2 (hR 0 le_rfl x)
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨D, hD⟩ := h.exists_eLpNorm_orderSize_succ_le (isDiracSymbol_of_skew hs hcl)
      (K := univ) (K' := univ) isCompact_univ isCompact_univ (by simp) m
    refine ⟨D * (C + C), fun u hu R hR => ?_⟩
    have h1 := hD u hu
    rw [Measure.restrict_univ] at h1
    refine h1.trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_add, mul_assoc, add_mul]
    refine mul_le_mul' le_rfl (add_le_add (hC u hu R fun l hl => hR l (by omega)) ?_)
    simp only [← F.symbolOperator_apply]
    exact hC _ ((isParallelSymbol_iff.1 h).isSmooth (MetricBundle.isSmooth_gradient hu)) R
      fun l hl => hR (l + 1) (by omega)

/-- **The iterates bound the covariant derivatives** over a closed manifold. -/
theorem exists_orderSize_le_of_iterate (m : ℕ) : ∃ C : ℝ≥0, ∀ u, F.IsSmooth u → ∀ R : ℝ≥0,
    (∀ l ≤ m + n, ∀ x, ‖(F.symbolOperator γ)^[l] u x‖ ≤ R) → ∀ x, F.orderSize m u x ≤ C * R := by
  borelize M
  obtain ⟨C, hC⟩ := F.exists_orderSize_le_eLpNorm (K := univ) (K' := univ) isCompact_univ
    (by simp) m
  obtain ⟨D, hD⟩ := exists_eLpNorm_orderSize_le h hs hcl (m + n)
  refine ⟨C * D, fun u hu R hR x => ?_⟩
  have hn : finrank ℝ E = n := by
    let b : Basis (Fin n) ℝ E := (T.isLocalFrameOn _).toBasisAt (T.mem_source_index x)
    simpa using finrank_eq_card_basis b
  have h1 := hC u hu x (mem_univ x)
  rw [Measure.restrict_univ, hn] at h1
  rw [ENNReal.coe_mul, mul_assoc]
  exact h1.trans (mul_le_mul' le_rfl (hD u hu R hR))

end FurtherProofs.InstantonKnot
