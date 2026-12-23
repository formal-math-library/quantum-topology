/-
Curves that tend to the cylinder over a nondegenerate chord do so exponentially.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LongNecks

/-!
# Exponential ends

A bounded curve that tends to a translate of the cylinder over a nondegenerate chord, at a point of
the real line or at infinity, is asymptotic to it: it does so exponentially, with all derivatives.

## Main results

* `KnotContact.Compactness.isAsymptoticToCylinder_of_tendsto`: ends at points of the real line.
* `KnotContact.Compactness.isAsymptoticToCylinder_of_tendsto_infinity`: the end at infinity.
-/

open Set Filter Topology Metric Bornology

noncomputable section

namespace KnotContact.Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {R : ℝ} {T : Target}
  {i : Chord L × Bool}

/-- Exponential decay of the difference from a cylinder, with covectors compared relative to either
length. -/
private theorem isAsymptoticToCylinder_of_endDifference {u : ℂ → Phase} {a s σ : ℝ} (hs : 0 < s)
    (h : IsExpDecaying σ (endDifference u a s (stripCylinder i))) :
    IsAsymptoticToCylinder u a σ (stripCylinder i) := by
  refine ⟨s, hs, fun n => ?_⟩
  obtain ⟨δ, hδ, C, r, hC⟩ := h n
  let A : Phase ≃L[ℝ] Phase := (ContinuousLinearEquiv.refl ℝ Space).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne'))
  refine ⟨δ, hδ, ‖(A : Phase →L[ℝ] Phase)‖ * C, r, fun w hw hr => ?_⟩
  have h1 : (fun w => ((u (a + Complex.exp w)).1 - (stripCylinder i w).1,
      ‖(stripCylinder i w).2‖⁻¹ • ((u (a + Complex.exp w)).2 - s • (stripCylinder i w).2))) =
      A ∘ endDifference u a s (stripCylinder i) := by
    funext w
    refine Prod.ext rfl ?_
    change _ = s • ‖s • (stripCylinder i w).2‖⁻¹ •
      ((u (a + Complex.exp w)).2 - s • (stripCylinder i w).2)
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_inv, mul_smul, smul_inv_smul₀ hs.ne']
  rw [h1, A.iteratedFDerivWithin_comp_left _ uniqueDiffOn_endStrip hw n, mul_assoc]
  exact ((A : Phase →L[ℝ] Phase).norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hC w hw hr) (norm_nonneg _))

/-- A bounded curve that tends to a translate of the cylinder over a nondegenerate chord at a point
of the real line does so exponentially, with all derivatives. -/
theorem isAsymptoticToCylinder_of_tendsto (hJ : IsCylindrical J) (hL : IsLagrangianCone L)
    (hi : i.1.IsNondegenerate) (hT : T ∈ cylindricalTargets J) {u : ℂ → Phase} {a r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hu : IsBoundedCurve T L R upperHalf (ball (a : ℂ) r \ {(a : ℂ)}) u)
    (h : Tendsto (fun z => relDist (u z) (scaleFibre s ((chordCylinders L).map i (z - a))))
      (𝓝[upperHalf \ {(a : ℂ)}] a) (𝓝 0)) :
    IsAsymptoticToCylinder u a (-1) (stripCylinder i) := by
  obtain ⟨δ, hδ, H⟩ := exists_endDifference_le hJ hL hi R
  refine isAsymptoticToCylinder_of_endDifference hs fun n => ?_
  obtain ⟨η, hη, H⟩ := H n 1 one_pos
  obtain ⟨ρ, hρ, hρη⟩ := mem_nhdsWithin_iff.1 (h.eventually_le_const hη)
  have ht : Real.exp (Real.log (min ρ r)) = min ρ r := Real.exp_log (lt_min hρ hr)
  refine ⟨δ, hδ, Real.exp (-δ * Real.log (min ρ r)), 1 - Real.log (min ρ r), fun w hw hwt => ?_⟩
  refine ((H T hT u s _ hs).1 a (hu.mono (isOpen_ball.sdiff isClosed_singleton)
    (sdiff_subset_sdiff_left (ball_subset_ball (ht.trans_le (min_le_right _ _)))))
      (fun z hz hza hzt => hρη ⟨mem_ball_iff_norm.2 (hzt.trans_le (ht.trans_le (min_le_left _ _))),
        hz, hza⟩) h n le_rfl w hw (by linarith)).trans_eq ?_
  rw [one_mul, ← Real.exp_add]
  ring_nf

/-- The same at infinity. -/
theorem isAsymptoticToCylinder_of_tendsto_infinity (hJ : IsCylindrical J) (hL : IsLagrangianCone L)
    (hi : i.1.IsNondegenerate) (hT : T ∈ cylindricalTargets J) {u : ℂ → Phase} {r s : ℝ}
    (hs : 0 < s) (hu : IsBoundedCurve T L R upperHalf (closedBall 0 r)ᶜ u)
    (h : Tendsto (fun z => relDist (u z) (scaleFibre s ((chordCylinders L).map i z)))
      (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)) :
    IsAsymptoticToCylinder u 0 1 (stripCylinder i) := by
  obtain ⟨δ, hδ, H⟩ := exists_endDifference_le hJ hL hi R
  refine isAsymptoticToCylinder_of_endDifference hs fun n => ?_
  obtain ⟨η, hη, H⟩ := H n 1 one_pos
  obtain ⟨ρ, -, hρη⟩ := hasBasis_cobounded_norm.eventually_iff.1
    (eventually_inf_principal.1 (h.eventually_le_const hη))
  have ht : Real.exp (Real.log (max 1 (max ρ r))) = max 1 (max ρ r) :=
    Real.exp_log (one_pos.trans_le (le_max_left _ _))
  refine ⟨δ, hδ, Real.exp (δ * Real.log (max 1 (max ρ r))), 1 + Real.log (max 1 (max ρ r)),
    fun w hw hwt => ?_⟩
  refine ((H T hT u s _ hs).2 (hu.mono isClosed_closedBall.isOpen_compl
    (compl_subset_compl.2 (closedBall_subset_closedBall (((le_max_right _ _).trans
      (le_max_right _ _)).trans_eq ht.symm))))
      (fun z hz hzt => hρη ((((le_max_left _ _).trans (le_max_right _ _)).trans_eq
        ht.symm).trans hzt.le) hz) h n le_rfl w hw (by linarith)).trans_eq ?_
  rw [one_mul, ← Real.exp_add]
  ring_nf

end KnotContact.Compactness

end
