/-
Solutions for the closing paths of the source.
-/
import Canon.Lemmas.KnotContact.SourceCapping.EvenFraming
import Canon.Lemmas.KnotContact.SourceCapping.PhaseIndex
import Canon.Lemmas.KnotContact.SourceCapping.TurningFunctions
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Bridge
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PointedSpaces

/-!
# Solutions for the closing paths of the source

In the three directions of a closing path the equation `∂ξ/∂x + i ∂ξ/∂y = 0` is one for complex
functions.  Turning functions carry its solutions to holomorphic functions that are real on the
boundary and grow slowly, so a few of their values determine them.  With the index this shows which
boundary conditions are those of operators that are onto.

## Main results

* `KnotContact.ClosingPath.hasIndex`: the index.
* `KnotContact.ClosingPath.exists_sourceCapping`: every closing path has oriented capping operators.
* `KnotContact.ClosingPath.eq_zero_of_re`: uniqueness.
* `KnotContact.ClosingPath.exists_isFramedBy_of_turn`: values on the boundary that frame operators.
-/

open Set Filter Topology
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

/-- A frame whose space contains complex multiples of a complex basis is totally real. -/
theorem linearIndependent_of_mem_range (e : Module.Basis (Fin 3) ℂ Vec) {L : (Fin 3 → ℝ) →L[ℝ] Vec}
    {n : Vec} (hn : ∀ i, n i ≠ 0) (h : ∀ i, n i • e i ∈ range L) :
    LinearIndependent ℂ fun i => L (Pi.single i 1) := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
  rw [← e.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨a, ha⟩ := h i
  have h1 : n i • e i = ∑ k, (a k : ℂ) • L (Pi.single k 1) := by
    rw [← ha]
    conv_lhs => rw [pi_eq_sum_univ' a, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul L (a k) _
  have h2 : e i = (n i)⁻¹ • n i • e i := (inv_smul_smul₀ (hn i) _).symm
  rw [h2, h1]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- The coordinates of the equation in a complex basis. -/
theorem planeDbar_coord (e : Module.Basis (Fin 3) ℂ Vec) {B : ℂ → Vec →L[ℝ] Vec} {ξ : ℂ → Vec}
    (hξ : ContDiffOn ℝ ∞ ξ upperHalf) {z : ℂ} (hz : z ∈ upperHalf) (i : Fin 3) :
    planeDbar (fun w => e.repr (ξ w) i) z + e.repr (B z (ξ z)) i =
      e.repr (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ z) i := by
  set ℓ : Vec →L[ℂ] ℂ := (e.coord i).toContinuousLinearMap
  have h1 := ((hξ z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h2 : fderivWithin ℝ (fun w => e.repr (ξ w) i) upperHalf z =
      (ℓ.restrictScalars ℝ).comp (fderivWithin ℝ ξ upperHalf z) :=
    ((ℓ.restrictScalars ℝ).hasFDerivAt.comp_hasFDerivWithinAt z h1).fderivWithin
      (uniqueDiffOn_upperHalf z hz)
  rw [planeDbar, h2, dbarOperator, if_pos (puncturedHalf_elim0.symm ▸ hz)]
  simp [ℓ]

/-- The equation for products. -/
theorem planeDbar_mul {u v : ℂ → ℂ} {z : ℂ} (hz : z ∈ upperHalf)
    (hu : ContDiffOn ℝ ∞ u upperHalf) (hv : ContDiffOn ℝ ∞ v upperHalf) :
    planeDbar (fun w => u w * v w) z = u z * planeDbar v z + v z * planeDbar u z := by
  have h1 := ((hu z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h2 := ((hv z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  simp only [planeDbar, (h1.fun_mul h2).fderivWithin (uniqueDiffOn_upperHalf z hz), add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- A holomorphic function on the half plane that is real on the boundary, grows more slowly than
`|z| ^ n` and has `n` zeros on the boundary is zero, for `n ≤ 2`. -/
theorem eq_zero_of_planeDbar {w : ℂ → ℂ} (hw : ContDiffOn ℝ ∞ w upperHalf)
    (hd : ∀ z ∈ upperHalf, planeDbar w z = 0) (hr : ∀ s : ℝ, (w s).im = 0) {C γ : ℝ}
    (hb : ∀ z ∈ upperHalf, ‖w z‖ ≤ C * (1 + ‖z‖) ^ γ) {n : ℕ} (hn : n ≤ 2) (hγ : γ < n)
    (h0 : ∀ j < n, w (-(6 + j) : ℝ) = 0) {z : ℂ} (hz : z ∈ upperHalf) : w z = 0 := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0 (by simp [upperHalf]))
  have hd' (z : ℂ) (hz : 0 < z.im) :
      DifferentiableAt ℝ w z ∧ fderiv ℝ w z 1 + I * fderiv ℝ w z I = 0 := by
    have hn := upperHalf_mem_nhds hz
    refine ⟨(hw.contDiffAt hn).differentiableAt (by simp), ?_⟩
    have h1 := hd z hz.le
    rwa [planeDbar, fderivWithin_of_mem_nhds hn] at h1
  have hmono {β : ℝ} (hβ : γ ≤ β) (z : ℂ) (hz : z ∈ upperHalf) : ‖w z‖ ≤ C * (1 + ‖z‖) ^ β :=
    (hb z hz).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by simp) hβ) hC)
  have hreal (s : ℝ) : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hconst (h : γ < 1) {z : ℂ} (hz : z ∈ upperHalf) : w z = w 0 :=
    eq_const_of_equation hw.continuousOn hd' hr (hmono (le_max_left γ 0)) (le_max_right _ _)
      (max_lt h one_pos) hz
  interval_cases n
  · have h1 : Tendsto (fun x : ℝ => C * (1 + x) ^ γ) atTop (𝓝 0) := by
      have h2 := (tendsto_rpow_neg_atTop (neg_pos.2 (by simpa using hγ))).comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
      simpa using h2.const_mul C
    have hγ' : γ < 1 := lt_trans (by simpa using hγ) one_pos
    rw [hconst hγ' hz, ← norm_le_zero_iff]
    refine ge_of_tendsto h1 (eventually_atTop.2 ⟨0, fun x hx => ?_⟩)
    have h3 := hb x (hreal x)
    rwa [hconst hγ' (hreal x), Complex.norm_real, Real.norm_of_nonneg hx] at h3
  · rw [hconst (by simpa using hγ) hz, ← hconst (by simpa using hγ) (hreal _), h0 0 one_pos]
  · have h1 {z : ℂ} (hz : z ∈ upperHalf) : w z = w 0 + z * (w 1 - w 0) :=
      eq_affine_of_equation hw.continuousOn hd' hr (hmono (le_max_left γ 1)) (le_max_right _ _)
        (max_lt (by simpa using hγ) one_lt_two) hz
    have h2 := h0 0 two_pos
    have h3 := h0 1 one_lt_two
    rw [h1 (hreal _)] at h2 h3
    push_cast at h2 h3
    rw [h1 hz]
    linear_combination (z + 7) * h2 - (z + 6) * h3

/-- **Solutions in one direction** that turns on the boundary are zero if they have sufficiently
many zeros there. -/
theorem eq_zero_of_turning {b ν ρ u : ℂ → ℂ} {κ m C C' : ℝ} {n : ℕ}
    (hu : ContDiffOn ℝ ∞ u upperHalf) (huC : ∀ z ∈ upperHalf, ‖u z‖ ≤ C)
    (hd : ∀ z ∈ upperHalf, planeDbar u z + b z * u z = 0)
    (hur : ∀ s : ℝ, ∃ a : ℝ, u s = a * (ν s * Complex.exp (κ * Real.pi * closingTime s * I)))
    (hρ : ContDiffOn ℝ ∞ ρ upperHalf) (hρ0 : ∀ z ∈ upperHalf, ρ z ≠ 0)
    (hρb : ∀ z ∈ upperHalf, planeDbar ρ z = b z * ρ z) (hρν : ∀ s : ℝ, (ρ s * ν s).im = 0)
    (hρC : ∀ z ∈ upperHalf, ‖ρ z‖ ≤ C' * (1 + ‖z‖) ^ m) (hn : n ≤ 2) (hκ : κ + m < n)
    (h0 : ∀ j < n, u (-(6 + j) : ℝ) = 0) {z : ℂ} (hz : z ∈ upperHalf) : u z = 0 := by
  obtain ⟨g, Cg, hg, hg0, hgd, hgr, hgC⟩ := exists_turning κ
  have hCg : 0 ≤ Cg := by simpa using (norm_nonneg _).trans (hgC 0 (by simp [upperHalf]))
  have hC : 0 ≤ C := (norm_nonneg _).trans (huC 0 (by simp [upperHalf]))
  have h1 : g z * (ρ z * u z) = 0 := eq_zero_of_planeDbar (w := fun z => g z * (ρ z * u z))
    (C := Cg * C' * C) (hg.mul (hρ.mul hu)) (fun z hz => ?_) (fun s => ?_) (fun z hz => ?_) hn hκ
    (fun j hj => by simp only [h0 j hj, mul_zero]) hz
  · simpa [hρ0 z hz, hg0 z] using h1
  · rw [planeDbar_mul hz hg (hρ.mul hu), planeDbar_mul hz hρ hu, hgd z hz, hρb z hz]
    linear_combination g z * ρ z * hd z hz
  · obtain ⟨a, ha⟩ := hur s
    have h2 : g s * (ρ s * u s) = a * (ρ s * ν s *
        (g s * Complex.exp (κ * Real.pi * closingTime s * I))) := by
      rw [ha]
      ring
    rw [h2, Complex.im_ofReal_mul, Complex.mul_im, hρν, hgr]
    ring
  · have h2 : 0 < 1 + ‖z‖ := by positivity
    rw [norm_mul, norm_mul, Real.rpow_add h2, show Cg * C' * C * ((1 + ‖z‖) ^ κ *
      (1 + ‖z‖) ^ m) = Cg * (1 + ‖z‖) ^ κ * (C' * (1 + ‖z‖) ^ m * C) by ring]
    exact mul_le_mul (hgC z hz) (mul_le_mul (hρC z hz) (huC z hz) (norm_nonneg _)
      ((norm_nonneg _).trans (hρC z hz))) (by positivity) (by positivity)

/-- The sine vanishes at multiples of `π` alone. -/
theorem sin_ne_zero_of_mem_Ioo {m : ℤ} {t : ℝ} (h : t ∈ Ioo (m * Real.pi) ((m + 1) * Real.pi)) :
    Real.sin t ≠ 0 := fun h0 => by
  obtain ⟨k, rfl⟩ := Real.sin_eq_zero_iff.1 h0
  have h1 : m < k := by exact_mod_cast lt_of_mul_lt_mul_right h.1 Real.pi_pos.le
  have h2 : k < m + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h.2 Real.pi_pos.le
  omega

namespace ClosingPath

variable {E : CappingEnds} (P : ClosingPath E)

/-- The index of a closing path with `k` full turns added by the function `ν` in the direction
`axis 1`. -/
theorem hasIndex_of_turn {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec} {ν : ℂ → ℂ}
    {k : ℤ} {R : ℝ} (hB : ContDiffOn ℝ ∞ B upperHalf) (hB0 : ∀ z ∈ upperHalf, R ≤ ‖z‖ → B z = 0)
    (hν : ContDiffOn ℝ ∞ ν upperHalf) (hν0 : ∀ z ∈ upperHalf, ν z ≠ 0)
    (hνR : ∀ z ∈ upperHalf, R ≤ ‖z‖ → ν z = Complex.exp (-(2 * k * z.arg) * I))
    (hF : ∀ s : ℝ, range (F s) = Submodule.span ℝ (range fun i => ((if i = 1 then ν s else 1) *
      Complex.exp (P.angle i * closingTime s * I)) • P.axis i)) :
    (⟨0, Fin.elim0, F, B, E.radial, 0, Fin.elim0⟩ : DiscProblem).HasIndex
      (E.halfTurns 0 + E.halfTurns 1 + 3 + 2 * k) := by
  have ht : ContDiff ℝ ∞ closingTime := Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _)
  obtain ⟨A, hA, hAs, R', hAR⟩ := exists_extendedAngle (p := 1) (q := 0) (R := 1) ht
    (fun s hs => Real.smoothTransition.one_of_one_le (by linarith))
    fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)
  set e := P.axis.reindex (finRotate 3)
  have he (i : Fin 3) : e (i + 1) = P.axis i := by
    rw [Module.Basis.reindex_apply]
    refine congrArg P.axis ?_
    revert i
    decide
  set N : ℂ → Fin 2 → ℂ := fun z =>
    ![Complex.exp ((P.angle 0 * A z : ℝ) * I), ν z * Complex.exp ((P.angle 1 * A z : ℝ) * I)]
  set b : ℝ → Fin 2 → ℝ := fun θ =>
    ![P.angle 0 * (1 - θ / Real.pi), P.angle 1 * (1 - θ / Real.pi) - 2 * k * θ]
  have hπ := Real.pi_pos
  have hbd (j : Fin 2) : b 0 j - b Real.pi j = ![P.angle 0, P.angle 1 + 2 * k * Real.pi] j := by
    fin_cases j <;> simp [b, hπ.ne']
  have hfl (j : Fin 2) : ⌊P.angle j.castSucc / Real.pi⌋ = E.halfTurns j :=
    Int.floor_eq_iff.2 ⟨(le_div_iff₀ hπ).2 (P.angle_mem j).1.le,
      (div_lt_iff₀ hπ).2 (P.angle_mem j).2⟩
  have h := DiscProblem.hasIndex_of_phases e (N := N) (b := b) (R := max R R') (F := F) hB
    (fun z hz h => hB0 z hz ((le_max_left _ _).trans h)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [show e 0 = E.radial from (he 2).trans P.axis_two] at h
    convert h using 1
    have h1 : ⌊(P.angle 1 + 2 * k * Real.pi) / Real.pi⌋ = E.halfTurns 1 + 2 * k := by
      have h2 : (P.angle 1 + 2 * k * Real.pi) / Real.pi = P.angle 1 / Real.pi + (2 * k : ℤ) := by
        push_cast
        field_simp
      rw [h2, Int.floor_add_intCast]
      exact congrArg (· + 2 * k) (hfl 1)
    simp only [hbd, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h1,
      show ⌊P.angle 0 / Real.pi⌋ = E.halfTurns 0 from hfl 0]
    ring
  · refine contDiffOn_pi.2 fun j => ?_
    have h1 (a : ℝ) : ContDiffOn ℝ ∞ (fun z => Complex.exp ((a * A z : ℝ) * I)) upperHalf :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hA)).mul
        contDiffOn_const).cexp
    fin_cases j
    · exact h1 _
    · exact hν.mul (h1 _)
  · intro z hz j
    fin_cases j
    · exact Complex.exp_ne_zero _
    · exact mul_ne_zero (hν0 z hz) (Complex.exp_ne_zero _)
  · refine contDiff_pi.2 fun j => ?_
    have h1 : ContDiff ℝ ∞ fun θ : ℝ => 1 - θ / Real.pi :=
      contDiff_const.sub (contDiff_id.div_const _)
    fin_cases j
    · exact contDiff_const.mul h1
    · exact (contDiff_const.mul h1).sub (contDiff_const.mul contDiff_id)
  · intro z hz h
    have h1 : A z = 1 - z.arg / Real.pi := by
      rw [hAR z hz ((le_max_right _ _).trans h)]
      ring
    refine funext fun j => ?_
    fin_cases j
    · simp [N, b, h1]
    · simp only [N, b, h1, hνR z hz ((le_max_left _ _).trans h), Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  · intro s
    rw [hF]
    refine congrArg (fun X : Set Vec => (Submodule.span ℝ X : Set Vec)) ?_
    refine (congrArg range (funext fun i => ?_)).trans
      ((Equiv.addRight (1 : Fin 3)).surjective.range_comp _)
    simp only [Function.comp_apply, Equiv.coe_addRight, he]
    refine congrArg (· • P.axis i) ?_
    fin_cases i
    · simp [N, hAs]
    · simp [N, hAs]
    · simp [P.angle_two]
  · intro j
    rw [hbd]
    fin_cases j
    · exact sin_ne_zero_of_mem_Ioo (P.angle_mem 0)
    · change Real.sin (P.angle 1 + 2 * k * Real.pi) ≠ 0
      rw [show (2 * k * Real.pi : ℝ) = k * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
      exact sin_ne_zero_of_mem_Ioo (P.angle_mem 1)

/-- **The index of a closing path** of the source. -/
theorem hasIndex : (⟨0, Fin.elim0, P.frame, 0, E.radial, 0, Fin.elim0⟩ :
    DiscProblem).HasIndex (E.halfTurns 0 + E.halfTurns 1 + 3) := by
  simpa using P.hasIndex_of_turn (B := 0) (ν := fun _ => 1) (k := 0) (R := 0) contDiffOn_const
    (fun _ _ _ => rfl) contDiffOn_const (fun _ _ => one_ne_zero) (fun _ _ _ => by simp)
    fun s => by simpa using P.range_frame s

/-- **The operator of a closing path can be oriented.** -/
theorem exists_sourceCapping : ∃ S : SourceCapping E, S.toClosingPath = P :=
  P.exists_sourceCapping_of_hasIndex P.hasIndex

/-- **Uniqueness** of sections of a boundary condition that turns `k` times more in the direction
`axis 1`, by their values far out. -/
theorem eq_zero_of_re {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec} {b ν ρ : ℂ → ℂ}
    {k : ℤ} {C : ℝ} {r : Vec} {N : Fin 3 → ℕ} (hN : ∀ i, N i ≤ 2)
    (hk : ∀ i, P.angle i / Real.pi + (if i = 1 then 2 * k else 0) < N i)
    (hF : ∀ s : ℝ, range (F s) = Submodule.span ℝ (range fun i => ((if i = 1 then ν s else 1) *
      Complex.exp (P.angle i * closingTime s * I)) • P.axis i))
    (hBb : ∀ z ∈ upperHalf, ∀ v, B z v = (b z * P.axis.repr v 1) • P.axis 1)
    (hνR : ∀ z ∈ upperHalf, 6 ≤ ‖z‖ → ν z = Complex.exp (-(2 * k * z.arg) * I))
    (hρ : ContDiffOn ℝ ∞ ρ upperHalf) (hρ0 : ∀ z ∈ upperHalf, ρ z ≠ 0)
    (hρb : ∀ z ∈ upperHalf, planeDbar ρ z = b z * ρ z) (hρν : ∀ s : ℝ, (ρ s * ν s).im = 0)
    (hρC : ∀ z ∈ upperHalf, ‖ρ z‖ ≤ C * (1 + ‖z‖) ^ (2 * k : ℝ)) {v : ℂ → Vec}
    (hv : v ∈ discSections (Fin.elim0 : Fin 0 → ℝ) F r)
    (hd : dbarOperator (Fin.elim0 : Fin 0 → ℝ) B v = 0)
    (h0 : ∀ i, ∀ j < N i, (P.axis.repr (v (-(6 + j) : ℝ)) i).re = 0) : v = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨C', hC'⟩ := exists_norm_le_of_mem_sections hv
  obtain ⟨hv0, hvs, hvr, -, -⟩ := hv
  rw [puncturedHalf_elim0] at hv0 hvs
  set ℓ : Fin 3 → Vec →L[ℝ] ℂ := fun i => (P.axis.coord i).toContinuousLinearMap.restrictScalars ℝ
  have hu (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => P.axis.repr (v z) i) upperHalf :=
    (ℓ i).contDiff.comp_contDiffOn hvs
  have huC (i : Fin 3) (z : ℂ) (hz : z ∈ upperHalf) : ‖P.axis.repr (v z) i‖ ≤ ‖ℓ i‖ * C' :=
    ((ℓ i).le_opNorm (v z)).trans (mul_le_mul_of_nonneg_left (hC' z hz) (norm_nonneg _))
  have hud (i : Fin 3) (z : ℂ) (hz : z ∈ upperHalf) : planeDbar (fun z => P.axis.repr (v z) i) z +
      (if i = 1 then b z else 0) * P.axis.repr (v z) i = 0 := by
    have h1 := planeDbar_coord P.axis (B := B) hvs hz i
    rw [hd, hBb z hz] at h1
    convert h1 using 2
    · by_cases h : i = 1
      · simp [h]
      · simp [h]
    · simp
  have hur (i : Fin 3) (s : ℝ) : ∃ a : ℝ, P.axis.repr (v s) i = a * ((if i = 1 then ν s else 1) *
      Complex.exp ((P.angle i / Real.pi : ℝ) * Real.pi * closingTime s * I)) := by
    have h1 := hvr s fun i => i.elim0
    rw [hF, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨a, ha⟩ := h1
    refine ⟨a i, ?_⟩
    have h2 : (P.angle i / Real.pi : ℝ) * Real.pi = (P.angle i : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hπ.ne']
    have h3 : v s = ∑ j, (a j * ((if j = 1 then ν s else 1) *
        Complex.exp (P.angle j * closingTime s * I))) • P.axis j := by
      rw [← ha]
      exact Finset.sum_congr rfl fun j _ => (smul_smul (a j : ℂ) _ _)
    rw [h3, P.axis.repr_sum_self, h2]
  have hu0 (i : Fin 3) (j : ℕ) (h : (P.axis.repr (v (-(6 + j) : ℝ)) i).re = 0) :
      P.axis.repr (v (-(6 + j) : ℝ)) i = 0 := by
    obtain ⟨a, ha⟩ := hur i (-(6 + j))
    have h0 : (6 : ℝ) ≤ 6 + j := le_add_of_nonneg_right j.cast_nonneg
    have h1 : closingTime (-(6 + j)) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have h2 : ν (-(6 + j) : ℝ) = 1 := by
      rw [hνR _ (by simp [upperHalf]) (by rwa [Complex.norm_real, norm_neg,
        Real.norm_of_nonneg (by linarith)]), Complex.arg_ofReal_of_neg (by linarith),
        ← Complex.exp_int_mul_two_pi_mul_I (-k)]
      congr 1
      push_cast
      ring
    have h3 : P.axis.repr (v (-(6 + j) : ℝ)) i = a := by
      rw [ha, h1, h2]
      simp
    rw [h3, Complex.ofReal_re] at h
    rw [h3, h, Complex.ofReal_zero]
  refine funext fun z => ?_
  by_cases hz : z ∈ upperHalf
  swap
  · exact hv0 z hz
  refine P.axis.ext_elem fun i => ?_
  rw [Pi.zero_apply, map_zero, Finsupp.zero_apply]
  have hki := hk i
  by_cases h1 : i = 1
  · subst h1
    exact eq_zero_of_turning (b := b) (ν := ν) (ρ := ρ) (κ := P.angle 1 / Real.pi) (m := 2 * k)
      (hu 1) (huC 1) (hud 1) (hur 1) hρ hρ0 hρb hρν hρC (hN 1) (by simpa using hki)
        (fun j hj => hu0 1 j (h0 1 j hj)) hz
  · refine eq_zero_of_turning (b := fun _ => 0) (ν := fun _ => 1) (ρ := fun _ => 1)
      (κ := P.angle i / Real.pi) (m := 0) (C' := 1) (hu i)
      (huC i) (fun z hz => ?_) (fun s => ?_) contDiffOn_const
      (fun _ _ => one_ne_zero) (fun z hz => ?_) (fun _ => ?_) (fun z hz => ?_) (hN i)
      (by simpa [h1] using hki) (fun j hj => hu0 i j (h0 i j hj)) hz
    · simpa [h1] using hud i z hz
    · simpa [h1] using hur i s
    · simp [planeDbar]
    · simp
    · simp

/-- **Explicit solutions.**  Values on the boundary frame an operator whose boundary condition turns
`k` times more than a closing path, if neither of its two rotations then has an index less than
zero. -/
theorem exists_isFramedBy_of_turn {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    {b ν ρ : ℂ → ℂ} {k : ℤ} {C : ℝ} {N : Fin 2 → ℕ} (hN : ∀ i, N i ≤ 2)
    (hk : ∀ i, (N i : ℤ) = E.halfTurns i + 1 + if i = 1 then 2 * k else 0)
    (hF : ∀ s : ℝ, range (F s) = Submodule.span ℝ (range fun i => ((if i = 1 then ν s else 1) *
      Complex.exp (P.angle i * closingTime s * I)) • P.axis i))
    (hB : ContDiffOn ℝ ∞ B upperHalf) (hB0 : ∀ z ∈ upperHalf, 6 ≤ ‖z‖ → B z = 0)
    (hBb : ∀ z ∈ upperHalf, ∀ v, B z v = (b z * P.axis.repr v 1) • P.axis 1)
    (hν : ContDiffOn ℝ ∞ ν upperHalf) (hν0 : ∀ z ∈ upperHalf, ν z ≠ 0)
    (hνR : ∀ z ∈ upperHalf, 6 ≤ ‖z‖ → ν z = Complex.exp (-(2 * k * z.arg) * I))
    (hρ : ContDiffOn ℝ ∞ ρ upperHalf) (hρ0 : ∀ z ∈ upperHalf, ρ z ≠ 0)
    (hρb : ∀ z ∈ upperHalf, planeDbar ρ z = b z * ρ z) (hρν : ∀ s : ℝ, (ρ s * ν s).im = 0)
    (hρC : ∀ z ∈ upperHalf, ‖ρ z‖ ≤ C * (1 + ‖z‖) ^ (2 * k : ℝ)) {n : ℕ}
    (hn : N 0 + N 1 + 1 = n) :
    ∃ f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ), (∀ i, ∀ z ∈ (f i).support, z ∈ upperHalf ∧ z ≠ 0) ∧
      (⟨0, Fin.elim0, F, B, E.radial, 0, Fin.elim0⟩ : DiscProblem).IsFramedBy
        fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z) := by
  set M : Fin 3 → ℕ := ![N 0, N 1, 1]
  set ℓ : Fin 3 → Vec →L[ℝ] ℝ := fun i =>
    Complex.reCLM.comp ((P.axis.coord i).toContinuousLinearMap.restrictScalars ℝ)
  have hi : (⟨0, Fin.elim0, F, B, E.radial, 0, Fin.elim0⟩ : DiscProblem).HasIndex n := by
    convert P.hasIndex_of_turn hB hB0 hν hν0 hνR hF using 1
    have h0 := hk 0
    have h1 := hk 1
    simp only [Fin.isValue, zero_ne_one, if_false, if_true] at h0 h1
    omega
  obtain ⟨e⟩ : Nonempty (Fin n ≃ Σ i, Fin (M i)) := Fintype.card_eq.1 (by
    simp [Fin.sum_univ_three, M, hn])
  let g (x : Σ i, Fin (M i)) : ℂ →₀ (Vec →L[ℝ] ℝ) := .single (-(6 + (x.2 : ℕ)) : ℝ) (ℓ x.1)
  set f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ) := fun j => g (e j)
  have hf (j : Fin n) (z : ℂ) (hz : z ∈ (f j).support) : z ∈ upperHalf ∧ z ≠ 0 := by
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)]
    refine ⟨by simp [upperHalf], Complex.ofReal_ne_zero.2 ?_⟩
    have : (0 : ℝ) ≤ ((e j).2 : ℕ) := Nat.cast_nonneg _
    linarith
  refine ⟨f, hf, hi.isFramedBy (fun i z hz => puncturedHalf_elim0 ▸ (hf i z hz).1)
    fun v hv p h0 hfv => ?_⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h0
  refine ⟨P.eq_zero_of_re (N := M) (fun i => ?_) (fun i => ?_) hF hBb hνR hρ hρ0 hρb hρν hρC hv h0
    fun i j hj => ?_, funext fun j => j.elim0⟩
  · fin_cases i
    exacts [hN 0, hN 1, one_le_two]
  · have h1 (j : Fin 2) : P.angle j.castSucc / Real.pi < E.halfTurns j + 1 :=
      (div_lt_iff₀ Real.pi_pos).2 (P.angle_mem j).2
    have h2 (j : Fin 2) : (N j : ℝ) = E.halfTurns j + 1 + if j = 1 then 2 * k else 0 := by
      exact_mod_cast hk j
    fin_cases i
    · have h3 := h2 0
      simp only [Fin.isValue, zero_ne_one, if_false] at h3
      simpa [M, h3] using h1 0
    · have h3 := h2 1
      simp only [Fin.isValue, if_true] at h3
      simpa [M, h3] using h1 1
    · simp [M, P.angle_two]
  · have h1 := hfv (e.symm ⟨i, j, hj⟩)
    rw [show f (e.symm ⟨i, j, hj⟩) = g ⟨i, j, hj⟩ from congrArg g (e.apply_symm_apply _)] at h1
    exact (Finsupp.sum_single_index rfl).symm.trans h1

end ClosingPath

end KnotContact

end
