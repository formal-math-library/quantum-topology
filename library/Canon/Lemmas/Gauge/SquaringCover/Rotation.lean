/-
The rotations of three-space about the third axis and their homotopy formula.
-/
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Primitives of forms that change sign under the half turn

* `Gauge.SquaringCover.turn`: the rotation of three-space about the third axis by `π t`.
* `Gauge.SquaringCover.exists_primitive_of_odd`: on an open set that the rotations preserve, a
  closed form of positive degree whose pull-back by the half turn is its negative is exact.
-/

open Set MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace Gauge.SquaringCover

/-- Euclidean three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A coordinate. -/
abbrev coord (i : Fin 3) : R3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- A vector of the standard basis. -/
abbrev axis (i : Fin 3) : R3 := EuclideanSpace.single i 1

/-- The projection to the plane of the first two coordinates. -/
def planeProj : R3 →L[ℝ] R3 := (coord 0).smulRight (axis 0) + (coord 1).smulRight (axis 1)

/-- The quarter turn in that plane, zero on the axis. -/
def quarterTurn : R3 →L[ℝ] R3 := (coord 0).smulRight (axis 1) - (coord 1).smulRight (axis 0)

/-- The projection to the axis. -/
def axisProj : R3 →L[ℝ] R3 := (coord 2).smulRight (axis 2)

/-- The rotation about the axis by the angle `π t`. -/
def turn (t : ℝ) : R3 →L[ℝ] R3 :=
  Real.cos (Real.pi * t) • planeProj + Real.sin (Real.pi * t) • quarterTurn + axisProj

theorem turn_apply_coord (t : ℝ) (x : R3) :
    turn t x 0 = Real.cos (Real.pi * t) * x 0 - Real.sin (Real.pi * t) * x 1 ∧
      turn t x 1 = Real.sin (Real.pi * t) * x 0 + Real.cos (Real.pi * t) * x 1 ∧
        turn t x 2 = x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [turn, planeProj, quarterTurn, axisProj] <;> ring

theorem turn_zero : turn 0 = ContinuousLinearMap.id ℝ R3 := by
  ext x i
  fin_cases i <;> simp [turn, planeProj, quarterTurn, axisProj]

theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)).add
      contDiff_const

/-- The velocity field of the rotation. -/
def velocity : R3 →L[ℝ] R3 := Real.pi • quarterTurn

theorem hasDerivAt_turn (t : ℝ) (x : R3) :
    HasDerivAt (fun s => turn s x) (velocity (turn t x)) t := by
  have hp : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have h := ((hp.cos.smul_const (planeProj x)).add (hp.sin.smul_const (quarterTurn x))).add_const
    (axisProj x)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp [turn]
  · ext i
    fin_cases i <;> simp [velocity, turn, planeProj, quarterTurn, axisProj] <;> ring

theorem hasDerivAt_apply_alternating {n : ℕ} {b : ℝ → R3 [⋀^Fin n]→L[ℝ] ℝ}
    {b' : R3 [⋀^Fin n]→L[ℝ] ℝ} {u : ℝ → Fin n → R3} {u' : Fin n → R3} {t : ℝ}
    (hb : HasDerivAt b b' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => b s (u s))
      (b' (u t) + ∑ i, b t (Function.update (u t) i (u' i))) t := by
  have hb' := ((ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := R3) (F := ℝ)
    (ι := Fin n)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hb).hasFDerivAt
  have h := hb'.continuousMultilinearMap_apply
    (g := fun i s => u s i) (fun i => (hasDerivAt_pi.1 hu i).hasFDerivAt)
  exact h.hasDerivAt.congr_deriv (by simp)

/-- The homotopy formula for the rotation: on an open set that it preserves, a closed form that
the half turn changes into its negative has a primitive. -/
theorem exists_primitive_of_odd {k : ℕ} {U : Set R3} (hU : IsOpen U)
    (hrot : ∀ x ∈ U, ∀ t, turn t x ∈ U)
    {β : R3 → R3 [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hβ : ContDiffOn ℝ ∞ β U)
    (hclosed : ∀ x ∈ U, extDeriv β x = 0)
    (hodd : ∀ x ∈ U, ∀ v : Fin (k + 1) → R3, β (turn 1 x) (turn 1 ∘ v) = -β x v) :
    ∃ θ : R3 → R3 [⋀^Fin k]→L[ℝ] ℝ, ContDiffOn ℝ ∞ θ U ∧ ∀ x ∈ U, extDeriv θ x = β x := by
  set γ : R3 × ℝ → R3 := fun y => turn y.2 y.1 with hγ
  have hγc : ContDiff ℝ ∞ γ := (contDiff_turn.comp contDiff_snd).clm_apply contDiff_fst
  set W : Set (R3 × ℝ) := γ ⁻¹' U with hWdef
  have hW : IsOpen W := hU.preimage hγc.continuous
  have hseg : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ W := fun x hx t _ => hrot x hx t
  set L : (R3 [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] R3 →L[ℝ] R3 [⋀^Fin k]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := R3) (F := ℝ) (n := k)
      |>.toContinuousLinearMap with hL
  set f : R3 × ℝ → R3 [⋀^Fin k]→L[ℝ] ℝ := fun y =>
    (-2 : ℝ)⁻¹ • (L (β (γ y)) (velocity (γ y))).compContinuousLinearMap (turn y.2) with hf
  have hfW : ContDiffOn ℝ ∞ f W := by
    refine ContDiffOn.const_smul _ ?_
    exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      (((L.contDiff.comp_contDiffOn (hβ.comp hγc.contDiffOn fun y hy => hy)).clm_apply
        (velocity.contDiff.comp_contDiffOn hγc.contDiffOn)).prodMk
          (contDiff_turn.comp contDiff_snd).contDiffOn)
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, f (x, t),
    StarConvexPrimitive.contDiffOn_parametric_intervalIntegral hU hW hseg hfW, fun x hx => ?_⟩
  have hK := StarConvexPrimitive.hasFDerivAt_intervalIntegral hW (hfW.of_le (by simp)) (hseg x hx)
  set F' : ℝ → R3 →L[ℝ] R3 [⋀^Fin k]→L[ℝ] ℝ := fun t =>
    (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ R3 ℝ) with hF'
  have hF'c : ContinuousOn F' (Icc 0 1) :=
    (((hfW.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hW le_rfl).comp
      (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn (hseg x hx)).clm_comp
        continuousOn_const
  have hF'v : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (h : R3) (w : Fin k → R3), F' t h w =
      (-2 : ℝ)⁻¹ * (β (turn t x) (Matrix.vecCons (velocity (turn t h)) (turn t ∘ w)) +
        fderiv ℝ β (turn t x) (turn t h)
          (Matrix.vecCons (velocity (turn t x)) (turn t ∘ w))) := by
    intro t ht h w
    have hβ' : HasFDerivAt β (fderiv ℝ β (turn t x)) (turn t x) :=
      ((hβ.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hrot x hx t))).hasFDerivAt
    have h2a : HasFDerivAt (fun y : R3 => β (turn t y)) ((fderiv ℝ β (turn t x)).comp (turn t)) x :=
      HasFDerivAt.comp (g := β) x hβ' (turn t).hasFDerivAt
    have h2 : HasFDerivAt (fun y : R3 => L (β (turn t y)))
        (L.comp ((fderiv ℝ β (turn t x)).comp (turn t))) x :=
      HasFDerivAt.comp (g := fun a => L a) x L.hasFDerivAt h2a
    have h3 := h2.clm_apply ((velocity.comp (turn t)).hasFDerivAt (x := x))
    have h4 := (((ContinuousAlternatingMap.apply ℝ R3 ℝ (turn t ∘ w)).hasFDerivAt.comp x
      h3).const_smul (-2 : ℝ)⁻¹)
    have hd' : HasFDerivAt (fun y : R3 => f (y, t)) (F' t) x :=
      HasFDerivAt.comp (g := f) (f := fun y : R3 => (y, t)) x
        ((hfW.differentiableOn (by simp)).differentiableAt
          (hW.mem_nhds (hseg x hx t ht))).hasFDerivAt (hasFDerivAt_prodMk_left x t)
    have h5 : HasFDerivAt (fun y : R3 => f (y, t) w)
        ((ContinuousAlternatingMap.apply ℝ R3 ℝ w).comp (F' t)) x :=
      (ContinuousAlternatingMap.apply ℝ R3 ℝ w).hasFDerivAt.comp x hd'
    have h6 : (ContinuousAlternatingMap.apply ℝ R3 ℝ w).comp (F' t) = _ :=
      h5.unique h4
    refine (congrArg (fun G : R3 →L[ℝ] ℝ => G h) h6).trans ?_
    simp [hL]
    ring
  ext v
  set u : ℝ → Fin (k + 1) → R3 := fun t i => turn t (v i) with hu
  set Φ : ℝ → ℝ := fun t => (-2 : ℝ)⁻¹ * β (turn t x) (u t) with hΦ
  set Φ' : ℝ → ℝ := fun t => ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • F' t (v i) (Fin.removeNth i v)
    with hΦ'
  have hev : ∀ (h : R3) (w : Fin k → R3) (G : ℝ → R3 →L[ℝ] R3 [⋀^Fin k]→L[ℝ] ℝ),
      IntervalIntegrable G volume 0 1 →
        (∫ t in (0 : ℝ)..1, G t) h w = ∫ t in (0 : ℝ)..1, G t h w := by
    intro h w G hG
    exact (((ContinuousAlternatingMap.apply ℝ R3 ℝ w).comp
      (ContinuousLinearMap.apply ℝ (R3 [⋀^Fin k]→L[ℝ] ℝ) h)).intervalIntegral_comp_comm hG).symm
  have hint : IntervalIntegrable F' volume 0 1 := hF'c.intervalIntegrable_of_Icc zero_le_one
  have hcont : ∀ i : Fin (k + 1), ContinuousOn (fun t => F' t (v i) (Fin.removeNth i v))
      (Icc 0 1) := fun i =>
    (ContinuousAlternatingMap.apply ℝ R3 ℝ (Fin.removeNth i v)).continuous.comp_continuousOn
      (hF'c.clm_apply continuousOn_const)
  have hΦ'c : ContinuousOn Φ' (Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuous_const_smul ((-1 : ℤ) ^ (i : ℕ))).comp_continuousOn (hcont i)
  rw [extDeriv, hK.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [hev _ _ _ hint]
  have hsum : ∑ i : Fin (k + 1),
      (-1 : ℤ) ^ (i : ℕ) • ∫ t in (0 : ℝ)..1, F' t (v i) (Fin.removeNth i v) =
        ∫ t in (0 : ℝ)..1, Φ' t := by
    simp only [hΦ', ← Int.cast_smul_eq_zsmul ℝ, ← intervalIntegral.integral_smul]
    exact (intervalIntegral.integral_finsetSum fun (i : Fin (k + 1)) _ =>
      ((continuous_const_smul (((-1 : ℤ) ^ (i : ℕ) : ℤ) : ℝ)).comp_continuousOn
        (hcont i)).intervalIntegrable_of_Icc
        zero_le_one).symm
  rw [hsum]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t ht
    have hmem := hrot x hx t
    have hdβ := (hβ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hmem)
    have h1 : HasDerivAt (fun s : ℝ => β (turn s x)) (fderiv ℝ β (turn t x) (velocity (turn t x)))
        t := hdβ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_turn t x)
    have h2 : HasDerivAt u (fun i => velocity (u t i)) t :=
      hasDerivAt_pi.2 fun i => hasDerivAt_turn t (v i)
    let T : ((R3 [⋀^Fin (k + 1)]→L[ℝ] ℝ) × (Fin (k + 1) → R3)) → ℝ := fun q => q.1 q.2
    have h3 := hasDerivAt_apply_alternating h1 h2
    refine (h3.const_mul (-2 : ℝ)⁻¹).congr_deriv ?_
    have hc := congrArg (fun η : R3 [⋀^Fin (k + 2)]→L[ℝ] ℝ =>
      η (Matrix.vecCons (velocity (turn t x)) (u t))) (hclosed _ hmem)
    simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      Fin.sum_univ_succ (n := k + 1)] at hc
    simp only [Matrix.cons_val_zero, Fin.val_zero, pow_zero, one_smul,
      Matrix.cons_val_succ, Fin.val_succ] at hc
    have hperm : ∀ (i : Fin (k + 1)) (a : R3), (-1 : ℤ) ^ (i : ℕ) •
        β (turn t x) (Matrix.vecCons a (Fin.removeNth i (u t))) =
          β (turn t x) (Function.update (u t) i a) := by
      intro i a
      have := (β (turn t x)).toAlternatingMap.map_insertNth i a (Fin.removeNth i (u t))
      rw [Fin.insertNth_removeNth] at this
      simpa using this.symm
    have hrem : ∀ i : Fin (k + 1),
        Fin.removeNth i.succ (Matrix.vecCons (velocity (turn t x)) (u t)) =
          Matrix.vecCons (velocity (turn t x)) (Fin.removeNth i (u t)) := fun i => by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j <;> simp [Fin.removeNth]
    have hzero : Fin.removeNth (0 : Fin (k + 2))
        (Matrix.vecCons (velocity (turn t x)) (u t)) = u t := by
      simp [Fin.removeNth_zero]
    rw [hzero] at hc
    simp only [hrem] at hc
    have hneg : ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        fderiv ℝ β (turn t x) (u t i)
          (Matrix.vecCons (velocity (turn t x)) (Fin.removeNth i (u t))) =
          fderiv ℝ β (turn t x) (velocity (turn t x)) (u t) := by
      simp only [pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib] at hc
      exact (add_neg_eq_zero.1 hc).symm
    have hsplit : ∀ i : Fin (k + 1),
        (-1 : ℤ) ^ (i : ℕ) • F' t (v i) (Fin.removeNth i v) =
          (-2 : ℝ)⁻¹ * (β (turn t x) (Function.update (u t) i (velocity (u t i))) +
            (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ β (turn t x) (u t i)
              (Matrix.vecCons (velocity (turn t x)) (Fin.removeNth i (u t)))) := by
      intro i
      rw [hF'v t ht, ← mul_smul_comm, smul_add, ← hperm i]
      rfl
    simp only [hΦ', hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, hneg]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hderiv t (by
    rwa [Set.uIcc_of_le zero_le_one] at ht)) (hΦ'c.intervalIntegrable_of_Icc zero_le_one)]
  simp only [hΦ, hu]
  have h1 := hodd x hx v
  simp only [Function.comp_def] at h1
  rw [h1, turn_zero]
  simp
  ring


end Gauge.SquaringCover
