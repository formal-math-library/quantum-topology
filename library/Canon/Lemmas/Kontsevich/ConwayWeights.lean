import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.SkeinClass
import Canon.Lemmas.Burau.Conway
import Canon.Lemmas.Jacobi.OneLoop.Conway
import Canon.Lemmas.Kontsevich.ClosedBraid.AnyAssociator
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.Kontsevich.Wheels.Formula
import Canon.Lemmas.KnotsQuivers.PlethysticSeries
import Canon.Lemmas.MelvinMorton.AlexanderConway
import Canon.Lemmas.NumberTheory.ModifiedBernoulli
import Canon.Lemmas.SkeinStructure.LoopExpansion.OneLoop.Wheels
import Canon.Lemmas.StrandChord.LieWeight.ConwaySkein

/-!
# The Alexander–Conway weights of the framed integral of a knot

The Alexander–Conway weights of the framed integral of a knot are the Alexander–Conway series of the
knot.  As functions of the braid that closes to the knot both are values of a class function with
the same skein relation, so it is enough to compare them on the unknot, where the Wheels formula
gives the weights.

## Main definitions

* `Kontsevich.LoopExpansion.conwayWeights`: the series of the weights of a series of chord diagrams.

## Main statements

* `Kontsevich.LoopExpansion.conwayWeights_hump`: the weights of the unknot.
* `Kontsevich.LoopExpansion.conwayWeights_finalFramedIntegral`: the weights of a knot.
-/

noncomputable section

open scoped Manifold
open StrandChord CompletedChordAlgebra Braid BraidGroup ChordDiagram Jacobi

namespace Kontsevich.LoopExpansion

/-- The series of the Alexander–Conway weights of a series of chord diagrams. -/
def conwayWeights (G : ChordDiagram.Space.Completed ℂ 1) : PowerSeries ℂ :=
  PowerSeries.mk fun d => conwayWeight ℂ (Jacobi.ofChordSpace ℂ (G d : ChordDiagram.Space ℂ 1))

/-- The weights of a connected sum are the products of the weights. -/
theorem conwayWeights_mul (G H : ChordDiagram.Space.Completed ℂ 1) :
    conwayWeights (G * H) = conwayWeights G * conwayWeights H := by
  ext d
  rw [conwayWeights, PowerSeries.coeff_mk, ← component_ofCompletedChordSpace,
    ofCompletedChordSpace_mul, GradedCompletion.component_mul, map_sum, PowerSeries.coeff_mul]
  simp only [component_ofCompletedChordSpace, conwayWeight_mul, conwayWeights,
    PowerSeries.coeff_mk]

/-- The weight of the diagram with one chord is zero. -/
theorem conwayWeight_theta : conwayWeight ℂ
    (Jacobi.ofChordSpace ℂ (Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)))) = 0 := by
  rw [Jacobi.ofChordSpace_of, conwayWeight_ofChordDiagram, if_neg]
  intro h
  have h1 : (smoothingPerm [0, 0] (by decide)).SameCycle (0 : Fin 2) (1 : Fin 2) := h _ _
  have h2 : ∀ i : Fin 2, smoothingPerm [0, 0] (by decide) i = i := by decide
  rw [show smoothingPerm [0, 0] (by decide) = 1 from Equiv.ext h2, Equiv.Perm.sameCycle_one] at h1
  exact absurd h1 (by decide)

/-- A change of the framing does not change the weights. -/
theorem conwayWeights_expTheta (z : ℂ) : conwayWeights (framedIntegral.expTheta z) = 1 := by
  have hp : ∀ d : ℕ, conwayWeight ℂ (Jacobi.ofChordSpace ℂ
      (Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d)) = if d = 0 then 1 else 0 := by
    intro d
    cases d with
    | zero =>
      rw [pow_zero, ofChordSpace_one, ClosedSpace.one_def, conwayWeight_of_card_eq_zero ℂ _ rfl,
        if_pos rfl]
    | succ d =>
      rw [pow_succ, ofChordSpace_mul, conwayWeight_mul, conwayWeight_theta, mul_zero,
        if_neg d.succ_ne_zero]
  ext d
  rw [conwayWeights, PowerSeries.coeff_mk, PowerSeries.coeff_one,
    show (framedIntegral.expTheta z d : ChordDiagram.Space ℂ 1) =
      (z ^ d / (d.factorial : ℂ)) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d from rfl,
    map_smul, map_smul, hp]
  split_ifs with h
  · simp [h]
  · rw [smul_zero]

/-- The series of `sinh (x / 2) / (x / 2)` is `(e^{h/2} - e^{-h/2}) / h`. -/
theorem sinhHalfDivHalf_eq : PowerSeries.sinhHalfDivHalf = MelvinMorton.expHalfSubDivX := by
  refine mul_left_cancel₀ PowerSeries.X_ne_zero ?_
  rw [PowerSeries.X_mul_sinhHalfDivHalf, MelvinMorton.X_mul_expHalfSubDivX,
    MelvinMorton.expHalfSub, neg_div]

/-- The weights of the wheels of the unknot. -/
theorem exp_subst_unknotWheels :
    (PowerSeries.exp ℂ).subst (PowerSeries.mk fun d => -2 * ((modifiedBernoulli d : ℚ) : ℂ)) =
      PowerSeries.map (algebraMap ℚ ℂ) MelvinMorton.hDivExpHalfSub := by
  set b : PowerSeries ℂ := PowerSeries.mk fun d => -2 * ((modifiedBernoulli d : ℚ) : ℂ)
  have hb : PowerSeries.constantCoeff b = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      modifiedBernoulli_zero, Rat.cast_zero, mul_zero]
  have hb' : PowerSeries.constantCoeff (-b) = 0 := by rw [map_neg, hb, neg_zero]
  have h1 : (PowerSeries.exp ℂ).subst b * (PowerSeries.exp ℂ).subst (-b) = 1 := by
    rw [← KnotsQuivers.exp_subst_add hb hb', add_neg_cancel]
    exact KnotsQuivers.eq_of_derivative_eq_mul (h := 0)
      (by rw [KnotsQuivers.derivative_exp_subst (map_zero _), map_zero, mul_zero])
      (by rw [PowerSeries.derivative_one, mul_zero])
      (KnotsQuivers.constantCoeff_exp_subst (map_zero _)) (map_one _)
  have hneg : -b = PowerSeries.map (algebraMap ℚ ℂ)
      ((2 : ℚ) • PowerSeries.mk modifiedBernoulli) := by
    ext d
    simp [b, PowerSeries.coeff_map]
  have h2 : (PowerSeries.exp ℂ).subst (-b) =
      PowerSeries.map (algebraMap ℚ ℂ) MelvinMorton.expHalfSubDivX := by
    rw [← sinhHalfDivHalf_eq, ← exp_subst_two_smul_mk_modifiedBernoulli, hneg,
      ← PowerSeries.map_exp (algebraMap ℚ ℂ)]
    refine (PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' ?_)
      (PowerSeries.exp ℚ)).symm
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
      PowerSeries.coeff_mk, modifiedBernoulli_zero, smul_zero]
  rw [h2] at h1
  refine left_inv_eq_right_inv h1 ?_
  rw [← map_mul, MelvinMorton.expHalfSubDivX_mul_hDivExpHalfSub, map_one]

/-- **The weights of the unknot**, by the Wheels formula. -/
theorem conwayWeights_hump : conwayWeights (finalFramedIntegral hump 0) =
    PowerSeries.map (algebraMap ℚ ℂ) MelvinMorton.hDivExpHalfSub := by
  have hcomp := fun d => component_ofCompletedChordSpace (k := ℂ) (finalFramedIntegral hump 0) d
  simp only [ofCompletedChordSpace_finalFramedIntegral_eq_wheels hump Invariance.isMorse_hump
    Invariance.unknot_isotopic_hump.symm] at hcomp
  unfold conwayWeights
  simp only [← hcomp]
  rw [← exp_subst_unknotWheels]
  have hX : ∀ d, GradedCompletion.component
      (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) d
      ⟨PowerSeries.mk fun m => algebraMap ℚ ℂ (modifiedBernoulli m) • wheel ℂ m, fun m => by
        rw [PowerSeries.coeff_mk]
        exact Submodule.smul_mem _ _ (wheel_mem_degreePart ℂ m)⟩ =
      ((modifiedBernoulli d : ℚ) : ℂ) • wheel ℂ d := fun d =>
    PowerSeries.coeff_mk d fun m => algebraMap ℚ ℂ (modifiedBernoulli m) • wheel ℂ m
  refine mk_conwayWeight_completedSymmetrization_exp (fun d => ?_) ?_ ?_ (fun d hd => ?_)
    fun d => ?_
  · rw [hX]
    cases d with
    | zero =>
      rw [modifiedBernoulli_zero, Rat.cast_zero, zero_smul]
      exact Submodule.zero_mem _
    | succ d => exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨wheelDiagram (d + 1), wheelGraph_connected d, wheelDiagram_degree _, rfl⟩)
  · rw [hX, modifiedBernoulli_one, Rat.cast_zero, zero_smul]
  · rw [modifiedBernoulli_zero, Rat.cast_zero]
  · rw [modifiedBernoulli_of_odd hd, Rat.cast_zero]
  · rw [component_loopPart, hX, map_smul]
    cases d with
    | zero => rw [modifiedBernoulli_zero, Rat.cast_zero, zero_smul, zero_smul]
    | succ d => rw [SkeinStructure.LoopExpansion.loopComponent_wheel_succ, if_pos rfl]

/-- A function on braids whose value at a braid that closes to a knot is the series of the weights
of the closure has the weights of the integral of the knot as this value. -/
theorem eq_conwayWeights_of_isClosure {Φ : CompletedChordAlgebra ℂ (Fin 3)} (h : IsAssociator ℂ Φ)
    (hΦ : CompletedChordAlgebra.IsComulSquare ℂ Φ)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0) {n : ℕ}
    {F : BraidGroup n → PowerSeries ℂ}
    (hF : ∀ β x₀, (∀ y, (toPerm n β)⁻¹.SameCycle x₀ y) → ∀ d,
      PowerSeries.coeff d (F β) = conwayWeight ℂ (Jacobi.ofChordSpace ℂ
        (ChordAlgebra.closurePerm ℂ (toPerm n β) x₀
          (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin n)) d
            ((braidRep h n β).left.val *
              pull ℂ (fun _ => some 0) (Ring.inverse (zigzag ℂ Φ)))))))
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse)
    {β : BraidGroup n} (hβ : IsClosure β K) :
    F β = conwayWeights (finalFramedIntegral K 0) := by
  obtain ⟨w, C, rfl, ⟨f, hC⟩, hCK⟩ := hβ
  have hcyc : ∀ y, (toPerm n (BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle (f 0) y := by
    intro y
    rw [← strandPerm_eq_toPerm_inv]
    exact sameCycle_of_isClosedBraidFrom hC y
  have key : F (BraidGroup.mk n (FreeGroup.mk w)) = conwayWeights (finalFramedIntegral K 0 *
      framedIntegral.expTheta ((ReshetikhinTuraev.linkingMatrix w
        (ReshetikhinTuraev.Component.mk w (f 0))
        (ReshetikhinTuraev.Component.mk w (f 0)) : ℂ) / 2)) := by
    ext d
    rw [conwayWeights, PowerSeries.coeff_mk, hF _ _ hcyc d,
      finalFramedIntegral_mul_expTheta_apply h hΦ h1 hC hK hCK.symm (f 0) d]
  rw [key, conwayWeights_mul, conwayWeights_expTheta, mul_one]

/-- **The weights of the integral of a knot** are the Alexander–Conway series of the knot. -/
theorem conwayWeights_finalFramedIntegral {n : ℕ} [NeZero n] {β : BraidGroup n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse)
    (hβ : IsClosure β K) :
    conwayWeights (finalFramedIntegral K 0) =
      PowerSeries.map (algebraMap ℚ ℂ) (MelvinMorton.alexanderConwaySeries β) := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one
  have h := isAssociator_evalChords hφ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨v, hv⟩ := isUnit_zigzag h
  obtain ⟨F, hc, hS, hF⟩ := exists_skein_conwayWeight h v⁻¹ (m + 1)
  have hval := fun {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsMorse) {β : BraidGroup (m + 1)} (hβ : IsClosure β K) =>
    eq_conwayWeights_of_isClosure h
      (CompletedChordAlgebra.isComulSquare_evalChords ℂ 1 hφ.groupLike)
      (CompletedChordAlgebra.component_one_evalChords ℂ 1 hφ.component_one) (F := F)
      (fun β x₀ hx d => by rw [hF β x₀ hx d, ← hv, Ring.inverse_unit]) hK hβ
  obtain ⟨hM, h1, hs⟩ := Burau.conwayPolynomial_spec
  set z := PowerSeries.map (algebraMap ℚ ℂ) MelvinMorton.expHalfSub
  let A := fun β : BraidGroup (m + 1) =>
    PowerSeries.map (algebraMap ℚ ℂ) (MelvinMorton.alexanderConwaySeries β)
  have hz : z ≠ 0 := fun h0 => by
    have := congrArg (PowerSeries.coeff 1) h0
    rw [PowerSeries.coeff_map, ← MelvinMorton.X_mul_expHalfSubDivX, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, MelvinMorton.constantCoeff_expHalfSubDivX,
      map_one, map_zero] at this
    exact one_ne_zero this
  have key := eq_zero_of_skein_of_unknot hz (f := fun β => F β - A β) (fun x y => ?_)
    (fun x y i => ?_) (fun b hb => ?_) β
  · rw [← hval hK hβ]
    exact sub_eq_zero.mp key
  · simp only [A, MelvinMorton.alexanderConwaySeries, hc x y,
      hM _ _ _ _ (MarkovEquiv.of_move (MarkovMove.mul_comm x y))]
  · have hA : A (x * σ (n := m + 1) i * y) - A (x * (σ (n := m + 1) i)⁻¹ * y) = z * A (x * y) := by
      simp only [A, MelvinMorton.alexanderConwaySeries]
      rw [← map_sub, ← mul_sub, ← Polynomial.eval₂_sub, hs, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, mul_left_comm, map_mul]
    linear_combination hS x y i - hA
  · have hu : IsClosure b hump := by
      refine (hb.isClosure_iff (L := hump)).mp ?_
      obtain ⟨w, L, hw, hL, hiso⟩ := ClosedBraid.isClosure_one_unknot
      exact ⟨w, L, hw, hL, hiso.trans Invariance.unknot_isotopic_hump⟩
    simp only [A, MelvinMorton.alexanderConwaySeries, hval Invariance.isMorse_hump hu,
      conwayWeights_hump, ← hM _ _ _ _ hb, h1, Polynomial.eval₂_one, mul_one, sub_self]

end Kontsevich.LoopExpansion

end
