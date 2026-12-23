/-
Complex structures which exchange two copies of functions on a strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalCommutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangeStructure

/-!
# Functions on a strip which are exchanged

At each point of an interval there may be a complex structure which exchanges parts of two copies of
a vector space. Then there is one on the square integrable functions. On the functions on the strip
over this interval it commutes with the inverse of the Cauchy-Riemann equation up to a term.

## Main results

* `FurtherProofs.InstantonKnot.IsExchange.fibreMul`: **exchanges at each point.**
* `FurtherProofs.InstantonKnot.hasCommutator_intervalInverse`: functions on a strip.
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis MeasureTheory Set
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Pointwise

universe u

variable {E E' : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E'] {μ : Measure ℝ}

/-- The adjoint of a multiplication. -/
private theorem coeFn_adjoint_fibreMul (A : ℝ →ᵇ E →L[ℝ] E') (f : Lp E' 2 μ) :
    adjoint (fibreMul μ 2 A) f =ᵐ[μ] fun s => adjoint (A s) (f s) := by
  let A' : ℝ →ᵇ E' →L[ℝ] E := A.comp _ (adjoint (𝕜 := ℝ) (E := E) (F := E')).lipschitz
  have h1 : adjoint (fibreMul μ 2 A) = fibreMul μ 2 A' := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fibreMul A' f, coeFn_fibreMul A g] with s h1 h2
    rw [h1, h2]
    exact ContinuousLinearMap.adjoint_inner_left (A s) (g s) (f s)
  rw [h1]
  exact coeFn_fibreMul A' f

/-- **Exchanges at each point.** -/
theorem IsExchange.fibreMul {K : ℝ →ᵇ E →L[ℝ] E} {K' : ℝ →ᵇ E' →L[ℝ] E'} {A : ℝ →ᵇ E →L[ℝ] E'}
    (h : ∀ s, IsExchange (K s) (K' s) (A s)) :
    IsExchange (FloerAnalysis.fibreMul μ 2 K) (FloerAnalysis.fibreMul μ 2 K')
      (FloerAnalysis.fibreMul μ 2 A) where
  left_comp_self := ContinuousLinearMap.ext fun f => Lp.ext <| by
    filter_upwards [coeFn_fibreMul K (FloerAnalysis.fibreMul μ 2 K f), coeFn_fibreMul K f,
      Lp.coeFn_sub (adjoint (FloerAnalysis.fibreMul μ 2 A) (FloerAnalysis.fibreMul μ 2 A f)) f,
      coeFn_adjoint_fibreMul A (FloerAnalysis.fibreMul μ 2 A f), coeFn_fibreMul A f]
      with s h1 h2 h3 h4 h5
    refine h1.trans ((congrArg (K s) h2).trans (.trans ?_ h3.symm))
    rw [Pi.sub_apply, h4, h5]
    exact DFunLike.congr_fun (h s).left_comp_self (f s)
  right_comp_self := ContinuousLinearMap.ext fun f => Lp.ext <| by
    filter_upwards [coeFn_fibreMul K' (FloerAnalysis.fibreMul μ 2 K' f), coeFn_fibreMul K' f,
      Lp.coeFn_sub (FloerAnalysis.fibreMul μ 2 A (adjoint (FloerAnalysis.fibreMul μ 2 A) f)) f,
      coeFn_adjoint_fibreMul A f, coeFn_fibreMul A (adjoint (FloerAnalysis.fibreMul μ 2 A) f)]
      with s h1 h2 h3 h4 h5
    refine h1.trans ((congrArg (K' s) h2).trans (.trans ?_ h3.symm))
    rw [Pi.sub_apply, h5, h4]
    exact DFunLike.congr_fun (h s).right_comp_self (f s)
  comp_left := ContinuousLinearMap.ext fun f => Lp.ext <| by
    filter_upwards [coeFn_fibreMul A (FloerAnalysis.fibreMul μ 2 K f), coeFn_fibreMul K f,
      Lp.coeFn_neg (FloerAnalysis.fibreMul μ 2 K' (FloerAnalysis.fibreMul μ 2 A f)),
      coeFn_fibreMul K' (FloerAnalysis.fibreMul μ 2 A f), coeFn_fibreMul A f] with s h1 h2 h3 h4 h5
    refine h1.trans ((congrArg (A s) h2).trans (.trans ?_ h3.symm))
    rw [Pi.neg_apply, h4, h5]
    exact DFunLike.congr_fun (h s).comp_left (f s)
  adjoint_left := ContinuousLinearMap.ext fun f => Lp.ext <| by
    filter_upwards [coeFn_adjoint_fibreMul K f, Lp.coeFn_neg (FloerAnalysis.fibreMul μ 2 K f),
      coeFn_fibreMul K f] with s h1 h2 h3
    refine h1.trans (.trans ?_ h2.symm)
    rw [Pi.neg_apply, h3, (h s).adjoint_left]
    rfl
  adjoint_right := ContinuousLinearMap.ext fun f => Lp.ext <| by
    filter_upwards [coeFn_adjoint_fibreMul K' f, Lp.coeFn_neg (FloerAnalysis.fibreMul μ 2 K' f),
      coeFn_fibreMul K' f] with s h1 h2 h3
    refine h1.trans (.trans ?_ h2.symm)
    rw [Pi.neg_apply, h3, (h s).adjoint_right]
    rfl

end Pointwise

/-- **Functions on a strip.** -/
theorem hasCommutator_intervalInverse {d : ℕ} {α β : ℝ} (hαβ : α < β)
    {w w' : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (hw : ∀ s, HasDerivAt w (Complex.I • w' s) s)
    (hI : ∀ s v, w s (Complex.I • v) = Complex.I • w s v)
    (hα : ∀ v, conjVector d v = v → conjVector d (w α v) = w α v)
    (hβ : ∀ v, conjVector d v = v → conjVector d (w β v) = w β v) :
    HasCommutator (timeGreen (intervalInverse α β)) (timeGreen (intervalInverse α β))
      (fibreMul (volume.restrict (Icc α β)) 2 w) (fibreMul (volume.restrict (Icc α β)) 2 w') :=
  hasCommutator_timeGreen (isSymmetric_intervalInverse hαβ subset_rfl)
    (isSymmetric_intervalInverse hαβ subset_rfl) (comp_intervalInverse_sub hαβ hw hI hα hβ)

end FurtherProofs.InstantonKnot
