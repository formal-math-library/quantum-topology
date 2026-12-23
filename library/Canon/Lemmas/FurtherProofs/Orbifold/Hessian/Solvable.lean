/-
The extended Hessian over a closed orbifold is a solvable operator of Dirac type.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.BoundedTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Laplacian
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Dirac
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Operator
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Orders
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.PairOrders
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Perturbed

/-!
# Solvability of the Hessian over an orbifold

Over a closed orbifold the operators with a skew parallel symbol with the Clifford relations, and
among them the extended Hessian of the Chern-Simons function, are of Dirac type in the charts.  The
term of a perturbation is bounded in all orders.  So the perturbed Hessian is solvable.

## Main results

* `FurtherProofs.Orbifold.IsParallelSymbol.exists_isDirac`: operators of Dirac type.
* `FurtherProofs.Orbifold.SliceTerm.isBoundedTerm_hessianTerm`: the term of a perturbation.
* `FurtherProofs.Orbifold.SliceTerm.solvableOperator_hessian`: the perturbed Hessian.
-/

open Module MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (IsBoundedTerm hessianMap hessianMap_hessianMap imaginary inner_hessianMap
  pairsIn valuesIn)
open InstantonKnot.QuaternionBundle (imaginaryBracket turn_imaginaryBracket)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace X]

/-- **Operators of Dirac type.**  The sum of an operator with a skew parallel symbol with the
Clifford relations and of a smooth field of linear maps of the fibres is a system of Dirac type in
the charts, if it is symmetric. -/
theorem IsParallelSymbol.exists_isDirac [T2Space X] {n : ℕ} {T : MetricFrame I X n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {γ : Fin n → V →L[ℝ] V} (h : IsParallelSymbol F F γ) (hs : ∀ i p q, ⟪γ i p, q⟫ = -⟪p, γ i q⟫)
    (hcl : ∀ i j p, γ i (γ j p) + γ j (γ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {D : End ℝ (SmoothSection F)} (hD : D.IsSymmetric) {Y : X → V →ₗ[ℝ] V}
    (hY : ∀ k p, ContMDiffOn I 𝓘(ℝ, V) ∞
      (fun u => F.cover.turn k u (Y (proj u) ((F.cover.turn k u).symm p))) (T.cover.source k))
    (hYD : ∀ u x, D u x = h.operator u x + Y x (u x)) :
    ∃ a b, F.readings.IsDirac (finBasis ℝ E) D a b :=
  MetricBundle.exists_isDirac hs hcl (fun _ _ hk => h.turn hk)
    (Y := fun x => (Y x).toContinuousLinearMap) hY
    (fun u x => (hYD u x).trans (congrArg (· + _) (h.operator_apply u x))) hD

variable {T : MetricFrame I X 3} {F : QuaternionBundle T} {A B : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace QuaternionBundle

/-- **The extended Hessian is of Dirac type.** -/
theorem exists_isDirac_hessian [T2Space X] (hA : F.forms.IsSmooth A) :
    ∃ a b, F.imaginaryPairs.readings.IsDirac (finBasis ℝ E) (F.hessian hA) a b := by
  refine F.isParallelSymbol_imaginaryPairs.exists_isDirac (fun i p q => inner_hessianMap i p.1 q.1)
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1)) (isSymmetric_hessian hA)
    (Y := fun x => imaginaryBracket (A x)) (fun k p => ?_) fun u x => Subtype.ext ?_
  · have h : ContMDiffOn I 𝓘(ℝ, pairsIn imaginary (valuesIn 3 imaginary)) ∞
        (fun v => imaginaryBracket.toContinuousBilinearMap (F.forms.cover.read k (A ∘ proj) v) p)
        (T.cover.source k) :=
      ((ContinuousLinearMap.contMDiff _).comp_contMDiffOn (hA k)).clm_apply contMDiffOn_const
    exact h.congr fun v hv => (turn_imaginaryBracket (F := F.onCover) hv _ _).trans
      (congrArg _ (LinearIsometryEquiv.apply_symm_apply _ _))
  · refine (coe_hessian hA u x).trans (congrArg (· + _) (Eq.symm ?_))
    refine (congrArg Subtype.val (F.isParallelSymbol_imaginaryPairs.operator_apply u x)).trans ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (hessianMap i) (MetricBundle.coe_deriv_restrict _ i u x)

/-- **The extended Hessian is solvable.** -/
theorem solvableOperator_hessian [T2Space X] (hA : F.forms.IsSmooth A) :
    SpectralFlow.SolvableOperator (F.hessian hA) :=
  let ⟨_, _, h⟩ := exists_isDirac_hessian hA
  h.solvableOperator

end QuaternionBundle

namespace SliceTerm

variable [MeasurableSpace X] [BorelSpace X] {S : SliceTerm F} (hA : F.IsConnection A)
  (hB : F.IsConnection B)

/-- The term is bounded in all orders. -/
private theorem exists_eLpNorm_orderSize_le (m : ℕ) : ∃ C : ℝ≥0, ∀ u,
    eLpNorm (F.imaginaryPairs.orderSize m (S.hessianTerm hA u)) 2 T.volume ≤
      C * eLpNorm (F.imaginaryPairs.orderSize m u) 2 T.volume := by
  have h := F.isInvariant_imaginary.prod F.isInvariant_imaginary.forms
  obtain ⟨C, hC⟩ := S.exists_eLpNorm_orderSize_deriv_le hA m
  refine ⟨C, fun u => le_trans (eLpNorm_mono_enorm fun x => ?_) ((hC _ (isConnection_snd u)).trans
    (mul_le_mul_right (eLpNorm_mono_enorm fun x => ?_) _))⟩
  · exact (MetricBundle.orderSize_restrict m x h (S.hessianTerm hA u).isSmooth).trans_le
      (MetricBundle.orderSize_inr_le m x (isConnection_deriv (S := S) hA (isConnection_snd u)).1)
  · exact (MetricBundle.orderSize_snd_le m x ((MetricBundle.isSmooth_restrict h).1
      u.isSmooth)).trans_eq (MetricBundle.orderSize_restrict m x h u.isSmooth).symm

variable [T2Space X]

/-- **The term has order zero.** -/
theorem isBoundedTerm_hessianTerm : IsBoundedTerm (QuaternionBundle.solvableOperator_hessian hB.1)
    (S.hessianTerm hA) := by
  obtain ⟨a, b, h⟩ := QuaternionBundle.exists_isDirac_hessian hB.1
  have h1 (m : ℕ) : h.solvableOperator.IsScaleBounded m m (S.hessianTerm hA) :=
    let ⟨_, hC⟩ := exists_eLpNorm_orderSize_le hA m
    MetricBundle.isScaleBounded_of_orderSize h hC
  exact ⟨h1 0, 0, fun n _ => h1 n⟩

/-- **The perturbed Hessian is solvable.** -/
theorem solvableOperator_hessian : SpectralFlow.SolvableOperator (S.hessian hA) := by
  obtain ⟨a, b, h⟩ := QuaternionBundle.exists_isDirac_hessian hA.1
  exact (isBoundedTerm_hessianTerm hA hA).solvableOperator_add
    (fun _ hx => h.exists_embed_eq_of_mem_range 0 hx) (isSymmetric_hessianTerm hA)

end SliceTerm

end FurtherProofs.Orbifold
