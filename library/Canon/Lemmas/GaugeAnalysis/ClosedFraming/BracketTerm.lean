/-
The brackets by which the extended Hessian depends on the connection, in every order of the scale.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.OrderZero
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Algebra

/-!
# The brackets of the extended Hessian

The extended Hessian is affine in the connection: it moves by pointwise brackets with the
difference, a bilinear map of fields which is bounded on every order from the second.  So the
perturbed Hessians of two connections differ by an operator of order zero.

## Main results

* `FarTopology.InstantonClosed.Cylinder.extendedHessianEnd_add`: the affine dependence.
* `FarTopology.InstantonClosed.Cylinder.isScaleBounded₂_bracketMap`: the bound of the brackets.
* `FarTopology.InstantonClosed.Cylinder.isJetBounded_hessianEnd_sub`: order zero.
-/

open Set Module MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- The brackets of two vectors of four quaternions by which the extended Hessian depends on the
connection. -/
def bracketValue (f p : PairValue) : PairValue :=
  WithLp.toLp 2 (Fin.cons (-∑ a : Fin 3, ⁅f a.succ, p a.succ⁆) fun a : Fin 3 =>
    ⁅f a.succ, p 0⁆ + ⁅f (a + 1).succ, p (a + 2).succ⁆ - ⁅f (a + 2).succ, p (a + 1).succ⁆)

/-- The brackets are imaginary. -/
theorem bracketValue_mem (f p : PairValue) : bracketValue f p ∈ imaginaryValues := fun k => by
  refine Fin.cases ?_ (fun a => ?_) k
  · simp [bracketValue, Fin.sum_univ_three, Ring.lie_def]
    ring
  · simp [bracketValue, Ring.lie_def]
    ring

/-- The brackets as a bilinear map of the imaginary values. -/
def hessianBracket : imaginaryValues →L[ℝ] imaginaryValues →L[ℝ] imaginaryValues :=
  LinearMap.toContinuousLinearMap <| LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun f p => (⟨bracketValue f.1 p.1, bracketValue_mem _ _⟩ : imaginaryValues))
      (fun f f' p => Subtype.ext <| PiLp.ext <| Fin.cases
        (by simp [bracketValue, Fin.sum_univ_three, Ring.lie_def, add_mul, mul_add]; abel)
        fun a => by simp [bracketValue, Ring.lie_def, add_mul, mul_add]; abel)
      (fun c f p => Subtype.ext <| PiLp.ext <| Fin.cases
        (by simp [bracketValue, Fin.sum_univ_three, Ring.lie_def]; module)
        fun a => by simp [bracketValue, Ring.lie_def]; module)
      (fun f p p' => Subtype.ext <| PiLp.ext <| Fin.cases
        (by simp [bracketValue, Fin.sum_univ_three, Ring.lie_def, add_mul, mul_add]; abel)
        fun a => by simp [bracketValue, Ring.lie_def, add_mul, mul_add]; abel)
      (fun c f p => Subtype.ext <| PiLp.ext <| Fin.cases
        (by simp [bracketValue, Fin.sum_univ_three, Ring.lie_def]; module)
        fun a => by simp [bracketValue, Ring.lie_def]; module)

/-- The value of the bilinear map. -/
@[simp]
theorem coe_hessianBracket (f p : imaginaryValues) :
    (hessianBracket f p : PairValue) = bracketValue f.1 p.1 := rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The extended Hessian moves by the brackets with the difference of the connections.** -/
theorem extendedHessianEnd_add_apply {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (u : PairFields e) (x : M) : extendedHessianEnd (hA.add hb) u x =
      extendedHessianEnd hA u x + hessianBracket (formField e b hb x) (u x) := by
  refine Subtype.ext ?_
  rw [Submodule.coe_add, coe_hessianBracket, ← pairVec_toPair, ← pairVec_toPair,
    toPair_extendedHessianEnd, toPair_extendedHessianEnd, ← pairVec_toPair (formField e b hb),
    show toPair (formField e b hb) = (0, b) from toPair_ofPair _ _, ← pairVec_toPair]
  refine PiLp.ext fun k => Fin.cases ?_ (fun a => ?_) k
  · simp [bracketValue, pairVec, extendedHessian, covAdjoint, Fin.sum_univ_three, Ring.lie_def,
      add_mul, mul_add]
    abel
  · simp only [PiLp.add_apply, bracketValue, Fin.cons_succ]
    fin_cases a <;>
    · simp [pairVec, extendedHessian, covDeriv, starCovCurl, Ring.lie_def, add_mul, mul_add]
      abel

/-- The brackets of two fields. -/
def bracketMap : PairFields e →ₗ[ℝ] PairFields e →ₗ[ℝ] PairFields e :=
  LinearMap.mk₂ ℝ
    (fun f u => FrameFields.mk e.isFrame (fun x => hessianBracket (f x) (u x))
      (Manifold.contMDiff_bilin hessianBracket f.contMDiff u.contMDiff))
    (fun f f' u => FrameFields.ext' <| funext fun x => by simp)
    (fun c f u => FrameFields.ext' <| funext fun x => by simp)
    (fun f u u' => FrameFields.ext' <| funext fun x => by simp)
    (fun c f u => FrameFields.ext' <| funext fun x => by simp)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The brackets of fields are pointwise. -/
@[simp]
theorem bracketMap_apply (f u : PairFields e) (x : M) :
    bracketMap f u x = hessianBracket (f x) (u x) := rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- The extended Hessian moves by the brackets. -/
theorem extendedHessianEnd_add {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (u : PairFields e) : extendedHessianEnd (hA.add hb) u =
      extendedHessianEnd hA u + bracketMap (formField e b hb) u :=
  FrameFields.ext' <| funext fun x => extendedHessianEnd_add_apply hA hb u x

variable [CompactSpace M] [T2Space M] [ConnectedSpace M] {A : Form M} (hA : IsConnection A)

/-- **The brackets are bounded on every order from the second.** -/
theorem isScaleBounded₂_bracketMap {n : ℕ} (hn : 2 ≤ n) :
    (solvableOperator_extendedHessianEnd (e := e) hA).IsScaleBounded₂ n n n bracketMap := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  obtain ⟨a, ha, hle⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD (solvableOperator_extendedHessianEnd hA) n
  obtain ⟨b, hb, hge⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD
    (solvableOperator_extendedHessianEnd hA) n
  obtain ⟨C, hC0, hC⟩ := exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin
    hessianBracket n hn
  refine ⟨b * C * a * a, fun f u => (hge _).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left ((hC _ f.contMDiff _ u.contMDiff).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (hle f) (hle u) (jetNorm_nonneg _ _)
      (by positivity)) hC0)) hb).trans_eq ?_
  ring

omit [ConnectedSpace M] in
/-- **The Hessians of two connections differ by a term of order zero.** -/
theorem isJetBounded_hessianEnd_sub (P : PerturbationFamily e) (π : P.Element) {A' : Form M}
    (hA' : IsConnection A') :
    IsJetBounded (hessianEnd P π hA' - hessianEnd P π hA) := by
  have hb : IsConnection (A' - A) := by simpa [sub_eq_add_neg] using hA'.add (hA.smul (-1))
  have hL : ContMDiff 𝓘(ℝ, imaginaryValues) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      hessianBracket := hessianBracket.contMDiff
  have hext : IsJetBounded (extendedHessianEnd (e := e) hA' - extendedHessianEnd hA) :=
    isJetBounded_of_pointwise (Z := fun x => hessianBracket (formField e _ hb x))
      (hL.comp (formField e _ hb).contMDiff) fun u x => by
        have h := extendedHessianEnd_add_apply hA hb u x
        simp only [add_sub_cancel] at h
        rw [LinearMap.sub_apply, FrameFields.coe_sub, Pi.sub_apply, h, add_sub_cancel_left]
  have h := (hext.add (isJetBounded_gradientDerivEnd P π hA')).sub
    (isJetBounded_gradientDerivEnd P π hA)
  convert h using 1
  simp only [hessianEnd]
  abel

end FarTopology.InstantonClosed.Cylinder
