/-
Sections along a map and motions of the half plane that solve the equation almost everywhere.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family.Linearisation
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Nearby
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SmoothZero
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Operator

/-!
# Weak solutions

The equation for a section along a map, of class `W^{1,4}`, and for a motion of the half plane is a
quasilinear map between Banach spaces, whose derivative at zero is the operator `linearised`.

## Main definitions

* `KnotContact.Gluing.pairEquation`: the equation.

## Main results

* `KnotContact.Gluing.coeFn_op`: the equation as a quasilinear map.
* `KnotContact.Gluing.coeFn_deriv`: its derivative.
-/

open Set Metric Topology Filter MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact.Gluing

open FloerAnalysis
open ScaledHalfPlane (IsMarking IsWeight area scale sections operator)

variable {U : Type*}

/-- The equation of a section of class `W^{1,4}` along the map `u` and of a motion. -/
def pairEquation (N : Phase → Phase) (J : Phase → Phase →L[ℝ] Phase) (X : Finset ℂ) (w : ℂ → ℝ)
    (u : ℂ → Phase) (m : Motion U)
    (x : (sections X w fun s => boundarySpace N J (u s)) × (U → ℝ)) (z : ℂ) : Vec :=
  (x.1.1 z).2.1 + leadTerm N J (u z) (slopeOf (m.part z x.2)) (x.1.1 z).1 (x.1.1 z).2.2 +
    lowTerm N J (u z) (scale X z • fderivWithin ℝ u upperHalf z 1)
      (scale X z • fderivWithin ℝ u upperHalf z Complex.I) (slopeOf (m.part z x.2)) (x.1.1 z).1

variable {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase} {X : Finset ℂ} {w : ℂ → ℝ}
  {u : ℂ → Phase} {m : Motion U} [Fintype U]

theorem part_eq_sum [DecidableEq U] (m : Motion U) (z : ℂ) (q : U → ℝ) :
    m.part z q = ∑ j, q j • m.part z (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single q, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]

/-- The parts of a motion as functions. -/
theorem exists_parts [DecidableEq U] {μ : Measure ℂ} {C : ℝ} (hC : 0 ≤ C) (hm : Continuous m.part)
    (h : ∀ j, eLpNorm (fun z => m.part z (Pi.single j 1)) 4 μ ≤ ENNReal.ofReal C) :
    ∃ T : (U → ℝ) →L[ℝ] Lp (ℂ × ℂ) 4 μ, ‖T‖ ≤ Fintype.card U * (2 * C) ∧
      ∀ q, T q =ᵐ[μ] fun z => (2 : ℝ) • m.part z q := by
  have hL (j : U) : MemLp (fun z => m.part z (Pi.single j 1)) 4 μ :=
    ⟨(hm.clm_apply continuous_const).aestronglyMeasurable, (h j).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨∑ j, (ContinuousLinearMap.proj j).smulRight ((2 : ℝ) • (hL j).toLp _), ?_, fun q => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
    rw [sum_apply, mul_assoc, ← nsmul_eq_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_)
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, norm_smul, norm_smul,
      Lp.norm_toLp, Real.norm_two, mul_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hC (h j))
      two_pos.le) (norm_le_pi_norm q j) (norm_nonneg _) (by positivity)
  · have h1 : ∀ᵐ z ∂μ, ∀ j, (q j • (2 : ℝ) • (hL j).toLp _ : Lp (ℂ × ℂ) 4 μ) z =
        q j • (2 : ℝ) • m.part z (Pi.single j 1) := ae_all_iff.2 fun j => by
      filter_upwards [Lp.coeFn_smul (q j) ((2 : ℝ) • (hL j).toLp _),
        Lp.coeFn_smul (2 : ℝ) ((hL j).toLp _), (hL j).coeFn_toLp] with z h1 h2 h3
      rw [h1, Pi.smul_apply, h2, Pi.smul_apply, h3]
    rw [sum_apply]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => q j • (2 : ℝ) • (hL j).toLp _, h1]
      with z h2 h3
    rw [part_eq_sum, Finset.smul_sum]
    refine h2.trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => (h3 j).trans (smul_comm _ _ _)

/-- The equation as a quasilinear map. -/
theorem coeFn_op {c : GLUB.Coefficients (area X w) 4 (Vec × ℂ × ℂ)}
    (hc : IsEquation N J X u (fun _ q => slopeOf ((1 / 2 : ℝ) • q)) c)
    {A : GLUB.Jets (area X w) 4 Vec (sections X w fun s => boundarySpace N J (u s))}
    (hA : ∀ ξ, (A.val ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).1) ∧
      (A.ds ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).2.1) ∧
      (A.dt ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).2.2))
    {T : (U → ℝ) →L[ℝ] Lp (ℂ × ℂ) 4 (area X w)} {S : ℝ} {hS : 0 ≤ S}
    {hT : ∀ q, ∀ᵐ z ∂area X w, ‖T q z‖ ≤ S * ‖q‖}
    (hTm : ∀ q, T q =ᵐ[area X w] fun z => (2 : ℝ) • m.part z q)
    {x : (sections X w fun s => boundarySpace N J (u s)) × (U → ℝ)}
    (hx : c.InBall (addUnknowns A T S hS hT) x) :
    c.op (addUnknowns A T S hS hT) x =ᵐ[area X w] fun z => (pairEquation N J X w u m x z, 0) := by
  filter_upwards [c.coeFn_op _ hx, hx, coeFn_addUnknowns_val (J := A) (hS := hS) (hT := hT) x,
    coeFn_addUnknowns_ds (J := A) (hS := hS) (hT := hT) x,
    coeFn_addUnknowns_dt (J := A) (hS := hS) (hT := hT) x, (hA x.1).1, (hA x.1).2.1, (hA x.1).2.2,
    hTm x.2, ScaledHalfPlane.ae_mem_area X w] with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have e1 := hc.a_eq z h10 _ h2
  have e2 := hc.b_eq z h10 _ h2
  have e3 : (1 / 2 : ℝ) • T x.2 z = m.part z x.2 := by rw [h9, smul_smul]; norm_num
  rw [h3] at e1 e2
  refine h1.trans ?_
  rw [GLUB.Coefficients.opFun, GLUB.quasilinear, h3, h4, h5, e1, e2, e3]
  simp only [h6, h7, h8]
  exact Prod.ext rfl (by simp)

/-- **The derivative of the equation** at zero. -/
theorem coeFn_deriv [DecidableEq U] {Q : Type*} (f : Q → ℂ →₀ (Vec →L[ℝ] ℝ))
    {c : GLUB.Coefficients (area X w) 4 (Vec × ℂ × ℂ)}
    (hc : IsEquation N J X u (fun _ q => slopeOf ((1 / 2 : ℝ) • q)) c)
    {A : GLUB.Jets (area X w) 4 Vec (sections X w fun s => boundarySpace N J (u s))}
    (hA : ∀ ξ, (A.val ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).1) ∧
      (A.ds ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).2.1) ∧
      (A.dt ξ : ℂ → _) =ᵐ[area X w] (fun z => (ξ.1 z).2.2))
    {T : (U → ℝ) →L[ℝ] Lp (ℂ × ℂ) 4 (area X w)} {S : ℝ} {hS : 0 ≤ S}
    {hT : ∀ q, ∀ᵐ z ∂area X w, ‖T q z‖ ≤ S * ‖q‖}
    (hTm : ∀ q, T q =ᵐ[area X w] fun z => (2 : ℝ) • m.part z q)
    (hX : IsMarking X) (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hu : ∀ z ∈ upperHalf \ X, (u z).2 ≠ 0 ∧ (∀ v, J (u z) (J (u z) v) = -v) ∧
      (complexFrame J (u z)).IsInvertible)
    (hB : GLUA.IsBoundedField (area X w) (ScaledHalfPlane.symbol X (linearTerm N J u)))
    (h0 : c.InBall (addUnknowns A T S hS hT) 0)
    (x : (sections X w fun s => boundarySpace N J (u s)) × (U → ℝ)) :
    firstComponent (area X w) 4 Vec (ℂ × ℂ) (c.deriv (addUnknowns A T S hS hT) h0 x)
      =ᵐ[area X w] fun z =>
        operator X w (fun s => boundarySpace N J (u s)) (linearTerm N J u) x.1 z +
          scale X z • ∑ j, x.2 j • (linearised N J X w u m f).vector j z := by
  filter_upwards [(ContinuousLinearMap.fst ℝ Vec (ℂ × ℂ)).coeFn_compLpL
      (c.deriv (addUnknowns A T S hS hT) h0 x), c.coeFn_deriv _ h0 x,
    Lp.coeFn_zero (Vec × ℂ × ℂ) 4 (area X w), c.ae_hasFDeriv_b,
    coeFn_addUnknowns_val (J := A) (hS := hS) (hT := hT) x,
    coeFn_addUnknowns_ds (J := A) (hS := hS) (hT := hT) x,
    coeFn_addUnknowns_dt (J := A) (hS := hS) (hT := hT) x, (hA x.1).1, (hA x.1).2.1, (hA x.1).2.2,
    hTm x.2, ScaledHalfPlane.ae_mem_area X w, ScaledHalfPlane.coeFn_operator hB x.1]
    with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hz h13
  obtain ⟨hu1, hu2, hu3⟩ := hu z hz
  have hl : (0 : Vec × ℂ × ℂ) ∈ closedBall 0 c.radius := mem_closedBall_self c.radius_pos.le
  have e2 := fderiv_coefficients hc hX hz (h4 0 hl) hN hu1 hu2 hu3 (x.1.1 z).1 (m.part z x.2)
  have e3 : ∑ j, x.2 j • (linearised N J X w u m f).vector j z =
      (Complex.I * (m.part z x.2).1 - (m.part z x.2).2) •
        (complexFrame J (u z)).inverse (fderivWithin ℝ u upperHalf z Complex.I) := by
    rw [part_eq_sum m z x.2, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, ← smul_sub, smul_assoc]
    rfl
  refine h1.trans ?_
  simp only [h2, GLUB.Coefficients.derivFun, GLUB.quasilinearDeriv, map_zero, h3, h5, h6, h7, h8,
    h9, h10, h11, h13, Pi.zero_apply, hc.a_eq z hz 0 hl, e2, e3, ScaledHalfPlane.symbol_apply]
  simp only [ContinuousLinearMap.coe_fst', Prod.fst_add, Prod.fst_zero, Prod.snd_zero, smul_zero,
    slopeOf_zero, ContinuousLinearMap.coe_prodMap', Prod.map_fst, leadTerm_zero hN hu1 hu2 hu3,
    smul_add]
  abel

end KnotContact.Gluing

end
