/-
The complex linear companion of a moving equation.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingSwitchTerms

/-!
# The complex linear companion of a moving equation

Where the linearised operator of a path of operators is a moving equation with a term, its complex
linear companion is one with the deformed term, so it is linear on smooth paths and commutes with
the complex structure.  For each field the value of such an equation is fixed by the derivative of
the fields in time, so these follow from the linearised equation alone.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.isLinearMap`: moving equations are linear.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.deformed`: the equation with a parameter.
* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.complex_pairI`: it commutes with the
  complex structure at the parameter one.
-/

open Set Module UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {F : ℝ → OrientedFrame o}
  {K : ℝ → End ℝ (PairFields e)}

/-- Moving equations are linear on smooth paths. -/
theorem IsMovingOperator.isLinearMap {D : PairPath M → PairPath M}
    (hD : IsMovingOperator e F K D) {U : Submodule ℝ (PairPath M)} (hU : U ≤ smoothPaths M) :
    IsLinearMap ℝ fun u : U => D (u : PairPath M) := by
  constructor
  · intro u v
    funext t
    obtain ⟨z, hz, hd⟩ := hD ⟨u, hU u.2⟩ t
    obtain ⟨z', hz', hd'⟩ := hD ⟨v, hU v.2⟩ t
    obtain ⟨w, hw, hdw⟩ := hD (⟨u, hU u.2⟩ + ⟨v, hU v.2⟩) t
    have h : w = z + z' := (frameFields e (F t)).injective <| by
      refine add_right_cancel (b := frameHessian e (F t) (pathPairFields e F
          (⟨u, hU u.2⟩ + ⟨v, hU v.2⟩) t) - K t (pathPairFields e F
          (⟨u, hU u.2⟩ + ⟨v, hU v.2⟩) t)) (ext_inner_right ℝ fun φ => ?_)
      refine ((hdw φ).unique ((((hd φ).fun_add (hd' φ)).congr_of_eventuallyEq
        (.of_forall fun s => ?_)))).trans ?_
      · simp only [map_add, Pi.add_apply, inner_add_left]
      · rw [← inner_add_left]
        simp only [map_add, Pi.add_apply]
        congr 1
        abel
    show D ((u + v : U) : PairPath M) t = D u t + D v t
    rw [show ((u + v : U) : PairPath M) =
      ((⟨u, hU u.2⟩ + ⟨v, hU v.2⟩ : smoothPaths M) : PairPath M) from rfl, hw, hz, hz', h, map_add]
  · intro c u
    funext t
    obtain ⟨z, hz, hd⟩ := hD ⟨u, hU u.2⟩ t
    obtain ⟨w, hw, hdw⟩ := hD (c • ⟨u, hU u.2⟩) t
    have h : w = c • z := (frameFields e (F t)).injective <| by
      refine add_right_cancel (b := frameHessian e (F t) (pathPairFields e F
          (c • ⟨u, hU u.2⟩) t) - K t (pathPairFields e F
          (c • ⟨u, hU u.2⟩) t)) (ext_inner_right ℝ fun φ => ?_)
      refine ((hdw φ).unique (((hd φ).const_mul c).congr_of_eventuallyEq
        (.of_forall fun s => ?_))).trans ?_
      · simp only [map_smul, Pi.smul_apply, real_inner_smul_left]
      · simp only [map_smul, Pi.smul_apply, inner_add_left, inner_sub_left, real_inner_smul_left]
        ring
    show D ((c • u : U) : PairPath M) t = c • D u t
    rw [show ((c • u : U) : PairPath M) = ((c • ⟨u, hU u.2⟩ : smoothPaths M) : PairPath M) from rfl,
      hw, hz, h, map_smul]

/-- The fields of a path turned by the complex structure are turned. -/
theorem pathPairFields_pairI (u : smoothPaths M) (t : ℝ) :
    pathPairFields e F ⟨fun s => pairI ((u : PairPath M) s), pairI_mem_smoothPaths u.2⟩ t =
      pairIEnd e (pathPairFields e F u t) := by
  show frameFields e (F t) (smoothField (F t) _ t) =
    pairIEnd e (frameFields e (F t) (smoothField (F t) u t))
  rw [← frameFields_pairIEnd]
  exact congrArg _ (toPair_injective (by
    rw [toPair_pairIEnd, toPair_smoothField, toPair_smoothField]))

/-- The derivative of the turned fields is the turned derivative. -/
theorem value_pairI (u : smoothPaths M) (t : ℝ) {z z' : PairFields (F t)}
    (hd : ∀ φ, HasDerivAt (fun s => ⟪pathPairFields e F u s, φ⟫)
      ⟪frameFields e (F t) z + (frameHessian e (F t) (pathPairFields e F u t) -
        K t (pathPairFields e F u t)), φ⟫ t)
    (hd' : ∀ φ, HasDerivAt (fun s => ⟪pathPairFields e F
        ⟨fun r => pairI ((u : PairPath M) r), pairI_mem_smoothPaths u.2⟩ s, φ⟫)
      ⟪frameFields e (F t) z' + (frameHessian e (F t) (pairIEnd e (pathPairFields e F u t)) -
        K t (pairIEnd e (pathPairFields e F u t))), φ⟫ t) :
    frameFields e (F t) z' = pairIEnd e (frameFields e (F t) z +
        (frameHessian e (F t) (pathPairFields e F u t) - K t (pathPairFields e F u t))) -
      (frameHessian e (F t) (pairIEnd e (pathPairFields e F u t)) -
        K t (pairIEnd e (pathPairFields e F u t))) := by
  refine eq_sub_of_add_eq (ext_inner_right ℝ fun φ => ?_)
  refine ((hd' φ).unique ((hd (pairIEnd e φ)).neg.congr_of_eventuallyEq
    (.of_forall fun s => ?_))).trans ?_
  · simp only [Pi.neg_apply, pathPairFields_pairI, inner_pairIEnd]
  · rw [inner_pairIEnd]

/-- **The complex linear companion is the moving equation with the deformed term.** -/
theorem IsMovingOperator.complex {L : ℝ → Pair M → Pair M}
    (h₀ : IsMovingOperator e F K (pathOperator L fun _ => 0)) :
    IsMovingOperator e F (deformedMovingTerm e F K fun _ => 1) (pathOperator L fun _ => 1) :=
  fun u t => by
  obtain ⟨z, hz, hd⟩ := h₀ u t
  obtain ⟨z', hz', hd'⟩ := h₀ ⟨fun s => pairI ((u : PairPath M) s), pairI_mem_smoothPaths u.2⟩ t
  simp only [pathPairFields_pairI (F := F) u t] at hd'
  have hkey := value_pairI u t hd hd'
  refine ⟨(1 / 2 : ℝ) • (z - pairIEnd (F t) z') + pairIEnd (F t) (smoothField (F t) u t), ?_,
    fun φ => (hd φ).congr_deriv (congrArg (⟪·, φ⟫) ?_)⟩
  · set q := smoothField (F t) ⟨timeDeriv (u : PairPath M), timeDeriv_mem_smoothPaths u.2⟩ t
    have hq : toPair q = timeDeriv (u : PairPath M) t := toPair_smoothField _ t
    have hL : L t ((u : PairPath M) t) = toPair q - toPair z := by
      rw [← hz, hq]
      simp [pathOperator, deformedOperator]
    have hL' : L t (pairI ((u : PairPath M) t)) = toPair (pairIEnd (F t) q) - toPair z' := by
      rw [← hz', toPair_pairIEnd, hq, ← timeDeriv_pairI]
      simp [pathOperator, deformedOperator]
    simp only [pathOperator, deformedOperator]
    rw [hL, hL', ← hq, ← map_sub, ← toPair_pairIEnd, map_sub (pairIEnd (F t)),
      pairIEnd_pairIEnd, map_add, map_smul, map_sub, map_sub, map_neg,
      toPair_pairIEnd (smoothField (F t) u t), toPair_smoothField (e := F t) u t]
    module
  · rw [map_add, map_smul, map_sub, frameFields_pairIEnd, frameFields_pairIEnd, hkey]
    rw [show pathPairFields e F u t = frameFields e (F t) (smoothField (F t) u t) from rfl]
    simp only [deformedMovingTerm, deformIncrement, LinearMap.add_apply, LinearMap.sub_apply,
      complexPart_apply, map_add, map_sub, pairIEnd_pairIEnd, one_smul]
    module

/-- **The equation at every parameter** follows from the linearised one. -/
theorem IsMovingOperator.deformed {L : ℝ → Pair M → Pair M}
    (h₀ : IsMovingOperator e F K (pathOperator L fun _ => 0)) (s : ℝ → ℝ) :
    IsMovingOperator e F (deformedMovingTerm e F K s) (pathOperator L s) :=
  isMovingOperator_pathOperator h₀ h₀.complex s

/-- **The complex linear companion commutes with the complex structure.** -/
theorem IsMovingOperator.complex_pairI {L : ℝ → Pair M → Pair M}
    (h₀ : IsMovingOperator e F K (pathOperator L fun _ => 0)) {u : PairPath M}
    (hu : u ∈ smoothPaths M) :
    pathOperator L (fun _ => 1) (fun t => pairI (u t)) =
      fun t => pairI (pathOperator L (fun _ => 1) u t) := funext fun t => by
  obtain ⟨z, hz, hd⟩ := h₀.complex ⟨u, hu⟩ t
  obtain ⟨z', hz', hd'⟩ := h₀.complex ⟨fun s => pairI (u s), pairI_mem_smoothPaths hu⟩ t
  simp only [pathPairFields_pairI (F := F) (⟨u, hu⟩ : smoothPaths M) t] at hd'
  have hkey := value_pairI ⟨u, hu⟩ t hd hd'
  have hzz : z' = pairIEnd (F t) z := (frameFields e (F t)).injective (by
    rw [hkey, frameFields_pairIEnd]
    simp only [deformedMovingTerm, deformIncrement, LinearMap.add_apply, LinearMap.sub_apply,
      complexPart_apply, map_add, map_sub, map_neg, map_smul, pairIEnd_pairIEnd, one_smul]
    module)
  rw [hz', hz, hzz, toPair_pairIEnd]

end FarTopology.InstantonClosed.Cylinder

end
