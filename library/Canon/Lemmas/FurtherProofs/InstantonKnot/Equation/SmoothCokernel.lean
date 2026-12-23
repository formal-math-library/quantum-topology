/-
The cokernel of the linearised equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.AdjointSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.WeakJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet

/-!
# The cokernel of the linearised equation

The cokernel of the linearised equation of anti-self-duality with gauge fixing consists of smooth
solutions of the adjoint equation.  These satisfy an equation of second order, the formula of
Weitzenböck.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isSmooth_of_inner_deformationOperator`:
  elements of the cokernel are smooth.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.inner_divergence_gradient`: the equation of second
  order.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **The formula of Weitzenböck** for solutions of an equation of Dirac type. -/
theorem IsParallelSymbol.inner_divergence_gradient {n : ℕ} {T : MetricFrame I M n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W}
    (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) {w : M → V} (hw : F.IsSmooth w)
    (h0 : ∀ x, ∑ i, γ i (F.deriv i w x) = 0) (x : M) (v : V) :
    2 * ⟪v, F.divergence (F.gradient w) x⟫ =
      -∑ j, ∑ i, ⟪γ j v, γ i (F.curvatureMap j i x (w x))⟫ := by
  have hg := MetricBundle.isSmooth_gradient hw
  have h1 (j : Fin n) : ∑ i, γ i (F.forms.deriv j (F.gradient w) x i) = 0 := by
    have h2 := (isParallelSymbol_iff.1 h).deriv (hg.isDiffAt x) j
    have h3 : (fun x => symbolMap γ (F.gradient w x)) = 0 :=
      funext fun x => (symbolMap_apply γ _).trans (h0 x)
    refine (symbolMap_apply γ _).symm.trans (h2.symm.trans ?_)
    exact (congrArg (F'.deriv j · x) h3).trans
      (MetricBundle.deriv_eq_zero_of_notMem_tsupport _ (by simp [tsupport]))
  have h2 := two_smul_sum_adjoint_apply hγ fun j i => F.forms.deriv j (F.gradient w) x i
  simp only [h1, map_zero, Finset.sum_const_zero, smul_zero] at h2
  have h3 := congrArg (⟪v, ·⟫) h2.symm
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right, inner_sum,
    ContinuousLinearMap.adjoint_inner_right] at h3
  refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h3)
  rw [MetricBundle.divergence, inner_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_)
  rw [← MetricBundle.extDeriv_gradient (hw.isSmoothAt x)]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}

namespace QuaternionBundle

/-- **The cokernel of the deformation operator** consists of smooth solutions of the adjoint
equation. -/
theorem exists_isSmooth_of_inner_deformationOperator (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {q : Lp (ImaginaryForm 4) 2 T.volume}
    (hq : ∀ J, ⟪q, F.deformationOperator hA hb J⟫ = 0) : ∃ w : M → FormSpace,
      F.values.IsSmooth w ∧ (∀ x i, (w x i).re = 0) ∧ (∀ᵐ x ∂T.volume, toForm (q x) = w x) ∧
        ∀ x, ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
          ((F.recentre hA.1).values.deriv i w x) = 0 := by
  set F' := F.recentre hA.1
  have h := QuaternionBundle.isParallelSymbol_imaginarySymbol (F := F')
  have hγ := isDiracSymbol_imaginarySymbol
  set D := F.deformationOperator hA hb
  have hD {J : F.imaginaryForms.jets} {ψ : M → ImaginaryForm 4}
      (hJ : F.imaginaryForms.IsJet J.1 ψ) :
      D J =ᵐ[T.volume] fun x => ∑ i, imaginarySymbol i (F'.imaginaryForms.deriv i ψ x) := by
    filter_upwards [F.toForm_deformationOperator hA hb hJ] with x hx
    refine toForm.injective (hx.trans ?_)
    rw [← QuaternionBundle.sum_valueSymbol_recentre hA.1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toForm_imaginarySymbol]
    exact congrArg _ (QuaternionBundle.isParallel_toForm.deriv (F := F'.imaginaryForms)
      (hJ.isSmooth.isDiffAt x) i)
  have hw : F'.imaginaryForms.IsWeakSolution
      (fun i => -ContinuousLinearMap.adjoint (imaginarySymbol i)) q 0 := fun ψ hψ hc => by
    obtain ⟨J, hJ⟩ := MetricBundle.IsSmooth.exists_isJet (F := F.imaginaryForms) hψ hc
    have h1 := hq J
    rw [L2.inner_def] at h1
    simp only [Pi.zero_apply, inner_zero_left, integral_zero, zero_eq_neg]
    refine (integral_congr_ae ?_).trans ((integral_neg _).trans (neg_eq_zero.2 h1))
    filter_upwards [hD hJ] with x hx
    rw [hx, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_apply, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨g, hg, hg0⟩ := hw.exists_isLocalJet h.adjoint hγ.adjoint
    (fun K _ => (Lp.memLp q).restrict K) fun K _ => MemLp.zero
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, MetricBundle.isSmooth_zero, isEmptyElim, ae_of_all _ isEmptyElim, isEmptyElim⟩
  obtain ⟨v, hv, hqv⟩ := hg.exists_isSmooth T.finrank_eq h.adjoint hγ.adjoint (Z := 0) (q := 0)
    (κ := 0) (fun x u hu => MetricBundle.isSmooth_zero.isSmoothAt x)
    ⟨fun _ _ _ => by simp, fun _ _ _ _ => by simp⟩ (hg0.mono fun x hx => by simpa using hx)
    fun m _ => MetricBundle.isSmooth_zero.memLoc _
  have hw := isParallel_toForm_values.isSmooth hv
  have hgv := (hg.congr hqv (ae_eq_refl _)).ae_eq hv.isLocalJet
  refine ⟨fun x => toForm (v x), hw, fun x i => re_toForm _ _,
    hqv.mono fun x hx => congrArg _ hx, fun x => ?_⟩
  have h1 := (isParallelSymbol_iff.1 F'.isParallelSymbol_valueSymbol.adjoint).isSmooth
    (MetricBundle.isSmooth_gradient hw)
  have h2 := MetricBundle.eqOn_of_ae_eq isOpen_univ (fun x _ => h1.isSmoothAt x) (g := 0)
    (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) ?_ (mem_univ x)
  · exact (symbolMap_apply _ _).symm.trans h2
  · filter_upwards [hgv, hg0] with x hx hx0 _
    refine (symbolMap_apply _ _).trans (Eq.trans ?_ ((congrArg toForm hx0).trans (map_zero toForm)))
    rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_apply, neg_apply, map_neg, toForm_adjoint_imaginarySymbol]
    exact congrArg (fun a => -ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i) a)
      (isParallel_toForm_values.deriv (hv.isDiffAt x) i)

end QuaternionBundle

end FurtherProofs.InstantonKnot
