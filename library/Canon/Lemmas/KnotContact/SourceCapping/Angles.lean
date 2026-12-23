/-
Closing paths between the boundary planes at a puncture.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.RealFrames
import Canon.Lemmas.KnotContact.SourceCapping.CommonAxes
import Canon.Lemmas.KnotContact.SourceCapping.Ends

/-!
# Closing paths exist

Two Lagrangian planes that meet in one line have common axes, in which the one is turned into the
other by two angles between `0` and `π`.  Multiples of `π` can be added to these.  The frames of the
two planes are joined along the rotation if their determinants have the same sign, and the parity of
the index says for which multiples they do.

## Main result

* `KnotContact.CappingEnds.nonempty_closingPath`: closing paths exist.
-/

open Complex (I)
open scoped ContDiff Matrix

noncomputable section

namespace KnotContact

/-- Two invertible matrices whose determinants have the same sign are joined by a smooth path that
is constant behind `-1` and beyond `1`. -/
theorem exists_matrixPath_of_det_mul_pos {A A' : Matrix (Fin 3) (Fin 3) ℝ}
    (h : 0 < A.det * A'.det) :
    ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, ContDiff ℝ ∞ fun s => γ s i j) ∧
      (∀ s, IsUnit (γ s)) ∧ (∀ s ≤ -1, γ s = A) ∧ ∀ s ≥ 1, γ s = A' := by
  have hA : IsUnit A.det := (left_ne_zero_of_mul h.ne').isUnit
  obtain ⟨g, hg, h0, h1, hd⟩ := FloerAnalysis.Orientation.exists_smoothPath_of_det_pos
    (A := A⁻¹ * A') (by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← div_eq_inv_mul]
      exact div_pos_iff.2 ((mul_pos_iff.1 h).imp And.symm And.symm))
  have hc : ContDiff ℝ ∞ closingTime := Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _)
  refine ⟨fun s => A * g (closingTime s), FloerAnalysis.Orientation.contDiff_mul_entries
    (fun i j => contDiff_const) fun i j => (hg i j).comp hc, fun s => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul]
    exact hA.mul (hd _).isUnit
  · have h2 : closingTime s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [h2, h0, mul_one]
  · have h2 : closingTime s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [h2, h1, Matrix.mul_nonsing_inv_cancel_left _ _ hA]

/-- A map of `ℝ³` to the real span of three vectors is given by a matrix. -/
theorem exists_matrix {L : (Fin 3 → ℝ) →L[ℝ] Vec} {u : Fin 3 → Vec}
    (h : Set.range L ⊆ Submodule.span ℝ (Set.range u)) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∀ v, L v = ∑ j, (A *ᵥ v) j • u j := by
  have h1 (k : Fin 3) := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (h (Set.mem_range_self (Pi.single k 1)))
  choose a ha using h1
  have h2 (v : Fin 3 → ℝ) : L v = ∑ k, v k • L (Pi.single k 1) := by
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul L (v i) _
  refine ⟨.of fun j k => a k j, fun v => ?_⟩
  rw [h2]
  simp only [← ha, Finset.smul_sum, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_smul,
    smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

/-- The combinations with the coefficients `M v` are the real span, if `M` is invertible. -/
theorem range_sum_mulVec {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsUnit M) (u : Fin 3 → Vec) :
    (Set.range fun v => ∑ j, (M *ᵥ v) j • u j) = Submodule.span ℝ (Set.range u) := by
  ext x
  rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨v, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hM c
    exact ⟨v, rfl⟩

/-- A map to the real span of complex independent vectors is injective when its matrix is
invertible. -/
theorem det_ne_zero_of_injective {L : (Fin 3 → ℝ) →L[ℝ] Vec} (hL : Function.Injective L)
    {u : Fin 3 → Vec} {A : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ v, L v = ∑ j, (A *ᵥ v) j • u j) :
    A.det ≠ 0 := fun h0 => by
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv (hL (by simp [h, hv0]))

/-- An operator with one end whose boundary condition is that of a cap far out has, for its numbers
of unknowns and equations, the parity of the cap. -/
theorem EndOperator.IsCap.even_equations {top : EndOperator} {r : Vec} (h : top.IsCap r)
    {E : EndProblem} (hE : E.IsOver top) (hf : E.IsFramed r) :
    Even ((E.equations : ℤ) - E.unknowns - top.index) := by
  obtain ⟨hr, -, Φ, T, n, hΦ, hn, hk⟩ := h.hasIndex
  obtain ⟨k, -, Φ', hΦ'⟩ := hE.exists_headTurn h.isFramed hΦ
  have hk' : n none = top.index := by
    change n none - ∑ i : Fin 0, n (some i) + ((0 : ℕ) : ℤ) = _ at hk
    simpa using hk
  have h1 : (E.problem r).HasIndex (n none + 2 * k + E.unknowns) :=
    ⟨hE.hasRadial hr, hf.1, Φ', _, fun _ => n none + 2 * k, hΦ', fun _ => (hn none).headTurn k, by
      change n none + 2 * k - ∑ i : Fin 0, (n none + 2 * k) + (E.unknowns : ℤ) = _
      simp⟩
  have h2 : (E.equations : ℤ) = _ := h1.eq_of_isFramedBy (Q := E.form) hf
  exact ⟨k, by rw [h2, hk']; ring⟩

/-- **Closing paths exist** between Lagrangian planes with one line in common, if an operator with
these ends has the index of the source. -/
theorem CappingEnds.nonempty_closingPath {E : CappingEnds} {Ω : Vec →L[ℝ] Vec →L[ℝ] ℝ}
    (hΩ : FurtherNotions.ConormalCaps.IsCompatible Ω) (h0 : ∀ v w, Ω (E.left v) (E.left w) = 0)
    (h0' : ∀ v w, Ω (E.right v) (E.right w) = 0) (hr0 : E.radial ≠ 0)
    (hr : E.radial ∈ Set.range E.left) (hr' : E.radial ∈ Set.range E.right)
    (ht : ∀ v w, E.left v = E.right w → ∃ a : ℝ, E.left v = a • E.radial) {C : EndOperator}
    (hC : C.IsCap E.radial) (hE : E.AreEndsOf C.frame C.potential) (hi : (C.index : ℤ) = E.index) :
    Nonempty (ClosingPath E) := by
  have hinj (s : ℝ) : Function.Injective (C.frame s) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      have h1 := Fintype.linearIndependent_iff.1 (hC.isFramed.2.1 s) (fun i => (v i : ℂ)) (by
        rw [← hv]
        conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
        exact Finset.sum_congr rfl fun i _ => (map_smul (C.frame s) (v i) _).symm)
      exact funext fun i => by exact_mod_cast h1 i
  obtain ⟨hL, hL'⟩ : Function.Injective E.left ∧ Function.Injective E.right := by
    obtain ⟨R, h1, h2, -⟩ := hE
    exact ⟨h2 (-R) le_rfl ▸ hinj _, h1 R le_rfl ▸ hinj _⟩
  obtain ⟨e, t, he, ht0, ht1, ht2, heL, heL'⟩ := exists_common_axes hΩ hL hL' h0 h0' hr0 hr hr' ht
  obtain ⟨A, hA⟩ := exists_matrix heL.le
  obtain ⟨A', hA'⟩ := exists_matrix heL'.le
  -- closing paths for all angles for which the trivialisations fit
  have key (m : Fin 2 → ℤ) (hm : 0 < A.det * (((-1) ^ m 0 * (-1) ^ m 1 : ℝ) * A'.det)) :
      Nonempty (ClosingPath { E with halfTurns := m, hasFullTurn := false }) := by
    set ε : Fin 3 → ℝ := ![(-1) ^ m 0, (-1) ^ m 1, 1]
    set θ : Fin 3 → ℝ := ![t 0 + m 0 * Real.pi, t 1 + m 1 * Real.pi, 0]
    have hm' (s : ℝ) (k : ℤ) : (((-1) ^ k : ℝ) : ℂ) * Complex.exp ((s + k * Real.pi : ℝ) * I) =
        Complex.exp (s * I) := by
      have h1 : Complex.exp (k * (Real.pi * I)) = (-1) ^ k := by
        rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
      push_cast
      rw [add_mul, mul_assoc, Complex.exp_add, h1, mul_left_comm, ← mul_zpow]
      simp
    have hθ (j : Fin 3) : (ε j : ℂ) * Complex.exp (θ j * I) = Complex.exp (t j * I) := by
      fin_cases j
      · exact hm' (t 0) (m 0)
      · exact hm' (t 1) (m 1)
      · simp [θ, ε, ht2]
    have hdet : 0 < A.det * (Matrix.diagonal ε * A').det := by
      rwa [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three, show ε 2 = 1 from rfl, mul_one]
    obtain ⟨γ, hγ, hγu, hγ0, hγ1⟩ := exists_matrixPath_of_det_mul_pos hdet
    set F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec := fun s => ∑ j, ∑ k, γ s j k •
      (ContinuousLinearMap.proj k : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight
        (Complex.exp (θ j * closingTime s * I) • e j)
    have hF (s : ℝ) (v : Fin 3 → ℝ) :
        F s v = ∑ j, (γ s *ᵥ v) j • Complex.exp (θ j * closingTime s * I) • e j := by
      simp [F, Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
    refine ⟨⟨e, θ, F, he, fun i => ?_, rfl, ?_, fun s hs => ?_, fun s hs => ?_, fun s => ?_⟩⟩
    · fin_cases i
      · exact ⟨by simpa [θ] using ht0.1, by simp [θ, add_mul]; linarith [ht0.2]⟩
      · exact ⟨by simpa [θ] using ht1.1, by simp [θ, add_mul]; linarith [ht1.2]⟩
    · have hc : ContDiff ℝ ∞ closingTime := Real.smoothTransition.contDiff.comp
        ((contDiff_id.add contDiff_const).div_const _)
      refine ContDiff.sum fun j _ => ContDiff.sum fun k _ => (hγ j k).smul
        (contDiff_const.smulRight (ContDiff.fun_smul ?_ contDiff_const))
      exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hc)).mul contDiff_const).cexp
    · have h1 : closingTime s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      ext1 v
      rw [hF, hγ0 s hs, hA]
      simp [h1]
    · have h1 : closingTime s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      ext1 v
      rw [hF, hγ1 s hs, hA']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h1, Complex.ofReal_one, mul_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, mul_comm,
        mul_smul, ← hθ j, mul_smul, Complex.coe_smul]
    · rw [← range_sum_mulVec (hγu s)]
      exact congrArg Set.range (funext (hF s))
  -- the index tells for which
  have h1 : A.det * (((-1) ^ E.halfTurns 0 * (-1) ^ E.halfTurns 1 : ℝ) * A'.det) ≠ 0 :=
    mul_ne_zero (det_ne_zero_of_injective hL hA) (mul_ne_zero (mul_ne_zero
      (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)))
        (det_ne_zero_of_injective hL' hA'))
  rcases h1.lt_or_gt with h2 | h2
  · obtain ⟨P⟩ := key ![E.halfTurns 0, E.halfTurns 1 + 1] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zpow_add_one₀ (show (-1 : ℝ) ≠ 0 by norm_num)]
      linarith)
    obtain ⟨S, -⟩ := P.exists_sourceCapping
    obtain ⟨k, hk⟩ := hC.even_equations (S.isOver_completed hE) S.isFramed_completed
    rw [S.equations_completed, hi, CappingEnds.index, CappingEnds.index] at hk
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hk
    cases h : E.hasFullTurn <;> rw [h] at hk <;> simp only [cond_true, cond_false] at hk <;> omega
  · obtain ⟨P⟩ := key E.halfTurns h2
    exact ⟨⟨P.axis, P.angle, P.frame, P.axis_two, P.angle_mem, P.angle_two, P.contDiff_frame,
      P.frame_left, P.frame_right, P.range_frame⟩⟩

end KnotContact

end
