/-
Bundles over a turn about the marked point.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.SurfaceGroup
import Canon.QuantumRep.SUn.Vacua

/-!
# Bundles over a turn about the marked point

The turn `γ` of the upper half-plane by a third about `i` has the derivative `ω` at `i`, a cube root
of unity.  A frame `A` off `i` with `A (γ z) = P * A z`, for a matrix `P`, is glued to a frame on a
disc round `i` by the loop `diag(s, s, s⁻²)`, up to a holomorphic factor, exactly for `P = ω⁻¹`.

## Main definitions

* `FurtherNotions.ThetaIdentification.thirdTurn`: the turn.
* `FurtherNotions.ThetaIdentification.turnMarking`: the marking with this turn at every generator.
* `FurtherNotions.ThetaIdentification.turnLoop`: the loop.
-/

open scoped MatrixGroups Topology
open Filter FlatConnection UpperHalfPlane QuantumRep.SUn

noncomputable section

namespace FurtherNotions.ThetaIdentification

/-- The turn of the upper half-plane by a third about `i`. -/
def thirdTurn : SL(2, ℝ) :=
  ⟨!![1 / 2, √3 / 2; -(√3 / 2), 1 / 2], by
    rw [Matrix.det_fin_two_of]
    linear_combination (1 / 4 : ℝ) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)⟩

/-- The derivative of the turn at `i`, a cube root of unity. -/
def turnRoot : ℂ :=
  -(1 / 2) + √3 / 2 * Complex.I

/-- The square of the root of three. -/
theorem sqrt_three_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The derivative is a cube root of unity. -/
theorem turnRoot_pow : turnRoot ^ 3 = 1 := by
  rw [turnRoot]
  linear_combination (-(3 / 8) * (√3 : ℝ) ^ 2 + (√3 : ℝ) ^ 3 / 8 * Complex.I) * Complex.I_sq +
    (3 / 8 - (√3 : ℝ) / 8 * Complex.I) * sqrt_three_sq

/-- The inverse of the derivative. -/
theorem turnRoot_inv : turnRoot⁻¹ = -(1 / 2) - √3 / 2 * Complex.I :=
  inv_eq_of_mul_eq_one_right (by
    rw [turnRoot]
    linear_combination -(√3 : ℝ) ^ 2 / 4 * Complex.I_sq + 1 / 4 * sqrt_three_sq)

/-- The derivative is not its own inverse. -/
theorem turnRoot_ne : turnRoot⁻¹ ≠ turnRoot := fun h => by
  have h0 : turnRoot ≠ 0 := fun h0 => by simpa [h0] using turnRoot_pow
  have h2 : turnRoot ^ 2 = 1 := by
    rw [sq]
    nth_rw 1 [← h]
    exact inv_mul_cancel₀ h0
  have h1 : turnRoot = 1 := by
    have := turnRoot_pow
    rwa [pow_succ, h2, one_mul] at this
  have := congrArg Complex.re h1
  norm_num [turnRoot] at this

/-- The translate by the turn. -/
theorem coe_thirdTurn_smul (z : ℍ) :
    ((thirdTurn • z : ℍ) : ℂ) = (z / 2 + √3 / 2) / (-(√3 / 2) * z + 1 / 2) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp [thirdTurn]
  ring_nf

/-- The two factors by which the turn multiplies the distances from `i` and from `-i`. -/
theorem exists_factor (z : ℍ) : ∃ c : ℂ, c ≠ 0 ∧
    ((thirdTurn • z : ℍ) : ℂ) - Complex.I = c * (turnRoot * (z - Complex.I)) ∧
      ((thirdTurn • z : ℍ) : ℂ) + Complex.I = c * (z + Complex.I) := by
  have hd : -(√3 / 2) * (z : ℂ) + 1 / 2 ≠ 0 := fun h => by
    have h1 : ((-(√3 / 2) : ℝ) * (z : ℂ) + (1 / 2 : ℝ)).im = 0 := by
      rw [← Complex.zero_im, ← h]
      push_cast
      rfl
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im] at h1
    simp [z.im_ne_zero] at h1
  refine ⟨(1 / 2 - √3 / 2 * Complex.I) / (-(√3 / 2) * z + 1 / 2), div_ne_zero (fun h => ?_) hd, ?_,
    ?_⟩
  · have := congrArg Complex.re h
    norm_num at this
  · rw [coe_thirdTurn_smul, turnRoot, div_mul_eq_mul_div, eq_div_iff hd, sub_mul,
      div_mul_cancel₀ _ hd]
    linear_combination ((√3 : ℝ) ^ 2 / 4 * (z - Complex.I) + (√3 : ℝ) / 2) * Complex.I_sq -
      1 / 4 * (z - Complex.I) * sqrt_three_sq
  · rw [coe_thirdTurn_smul, div_mul_eq_mul_div, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]
    linear_combination (√3 : ℝ) / 2 * Complex.I_sq

/-- The loop `diag(s, s, s⁻²)`, times a holomorphic matrix of determinant one. -/
def turnLoop (s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, s; s, 0, 0; -s⁻¹, (s ^ 2)⁻¹, 0]

/-- The loop has determinant one. -/
theorem det_turnLoop {s : ℂ} (hs : s ≠ 0) : (turnLoop s).det = 1 := by
  rw [turnLoop, Matrix.det_fin_three]
  simp
  field_simp

/-- A frame off `i` which the turn multiplies by `ω⁻¹`. -/
def turnFrame (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(z + Complex.I) / (z - Complex.I), (z + Complex.I) / (z - Complex.I),
    ((z - Complex.I) / (z + Complex.I)) ^ 2]

/-- The frame on a disc round `i`. -/
def turnDisc (s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, s + 2 * Complex.I; s + 2 * Complex.I, 0, 0;
    -s / (s + 2 * Complex.I) ^ 2, ((s + 2 * Complex.I) ^ 2)⁻¹, 0]

/-- The loop glues the two frames. -/
theorem turnDisc_eq {s : ℂ} (hs : s ≠ 0) :
    turnDisc s = turnFrame (Complex.I + s) * turnLoop s := by
  rw [turnDisc, turnFrame, turnLoop]
  ext i j
  have h : Complex.I + s + Complex.I = s + 2 * Complex.I := by ring
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_mul, h, hs, div_pow] <;> field_simp

/-- The turn multiplies the frame by `ω⁻¹`. -/
theorem turnFrame_smul {z : ℍ} (hz : (z : ℂ) ≠ Complex.I) :
    turnFrame ((thirdTurn • z : ℍ) : ℂ) = turnRoot⁻¹ • turnFrame z := by
  obtain ⟨c, hc, h1, h2⟩ := exists_factor z
  have h0 : turnRoot ≠ 0 := fun h0 => by simpa [h0] using turnRoot_pow
  have h3 : (turnRoot ^ 2) = turnRoot⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← pow_succ, turnRoot_pow])
  have hz' : (z : ℂ) - Complex.I ≠ 0 := sub_ne_zero.2 hz
  rw [turnFrame, turnFrame, h1, h2, ← Matrix.diagonal_smul]
  congr 1
  ext i
  fin_cases i
  · simp [mul_div_mul_left _ _ hc]
    field_simp
  · simp [mul_div_mul_left _ _ hc]
    field_simp
  · simp [mul_div_mul_left _ _ hc, mul_div_assoc, mul_pow, h3]

/-- The frame has determinant one. -/
theorem det_turnFrame {z : ℍ} (hz : (z : ℂ) ≠ Complex.I) : (turnFrame z).det = 1 := by
  have hz' : (z : ℂ) - Complex.I ≠ 0 := sub_ne_zero.2 hz
  have hz'' : (z : ℂ) + Complex.I ≠ 0 := fun h => by
    have h1 := congrArg Complex.im h
    have h2 := z.im_pos
    simp at h1
    linarith
  rw [turnFrame, Matrix.det_diagonal, Fin.prod_univ_three]
  simp
  field_simp

/-- The determinant of the frame on the disc. -/
theorem det_turnDisc_zero : (turnDisc 0).det = 1 := by
  rw [turnDisc, Matrix.det_fin_three]
  simp [← sq]

/-- The frame on the disc is holomorphic. -/
theorem analyticAt_turnDisc (i j : Fin 3) : AnalyticAt ℂ (fun s => turnDisc s i j) 0 := by
  have h1 : AnalyticAt ℂ (fun s : ℂ => s + 2 * Complex.I) 0 := analyticAt_id.add analyticAt_const
  have h2 : ((0 : ℂ) + 2 * Complex.I) ^ 2 ≠ 0 := by simp
  fin_cases i <;> fin_cases j <;> simp only [turnDisc] <;>
    first
      | exact analyticAt_const
      | exact h1
      | exact (analyticAt_id.neg.div (h1.pow 2) h2)
      | exact (h1.pow 2).inv h2

variable {g : ℕ}

/-- **The frames over the turn**: the frame off the orbit of `i`, which the turn multiplies by
`ω⁻¹`, and that on the disc. -/
theorem exists_frames {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : ∀ x, markedGenerator h x = thirdTurn) :
    ∃ A B : ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i j, IsHolomorphicOffOrbit h fun z => A z i j) ∧
      (∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (A z).det = 1) ∧
      (∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit h →
        A ((markedGenerator h x • z : ℍ) : ℂ) = turnRoot⁻¹ • A z) ∧
      (∀ i j, AnalyticAt ℂ (fun s => B s i j) 0) ∧ (B 0).det = 1 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s = A (Complex.I + s) * turnLoop s := by
  have hI : Complex.I ∈ markedOrbit h := ⟨1, by simp⟩
  have hne : ∀ {z : ℂ}, z ∉ markedOrbit h → z ≠ Complex.I := fun hz h0 => hz (h0 ▸ hI)
  refine ⟨turnFrame, turnDisc, fun i j z hz => ?_, fun z hz => det_turnFrame (hne hz),
    fun x z hz => by rw [hh, turnFrame_smul (hne hz)], analyticAt_turnDisc, det_turnDisc_zero,
    eventually_mem_nhdsWithin.mono fun s hs => turnDisc_eq hs⟩
  have h1 : z - Complex.I ≠ 0 := sub_ne_zero.2 (hne hz.2)
  have h2 : z + Complex.I ≠ 0 := fun h => by
    have h1 := congrArg Complex.im h
    have h2 : 0 < z.im := hz.1
    simp at h1
    linarith
  refine DifferentiableAt.differentiableWithinAt ?_
  fin_cases i <;> fin_cases j <;> simp [turnFrame] <;> fun_prop (disch := assumption)

/-- **Only one matrix is possible**: a frame off `i` which the turn multiplies by `P`, glued by the
loop to a frame on a disc round `i`, has `P = ω⁻¹`. -/
theorem eq_smul_one {A B : ℂ → Matrix (Fin 3) (Fin 3) ℂ} {P : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ z : ℍ, (z : ℂ) ≠ Complex.I → A ((thirdTurn • z : ℍ) : ℂ) = P * A z)
    (hB : ContinuousAt B 0) (hB0 : (B 0).det = 1)
    (hBA : ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s = A (Complex.I + s) * turnLoop s) :
    P = turnRoot⁻¹ • 1 := by
  have h0 : turnRoot ≠ 0 := fun h0 => by simpa [h0] using turnRoot_pow
  have h2 : turnRoot⁻¹ ^ 2 = turnRoot := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ, turnRoot_pow])
  -- the turn in the coordinate at `i`
  let φ : ℂ → ℂ := fun s =>
    ((Complex.I + s) / 2 + √3 / 2) / (-(√3 / 2) * (Complex.I + s) + 1 / 2) - Complex.I
  have hφ : ∀ s (hs : 0 < (Complex.I + s).im),
      ((thirdTurn • (⟨Complex.I + s, hs⟩ : ℍ) : ℍ) : ℂ) = Complex.I + φ s := fun s hs => by
    rw [coe_thirdTurn_smul, add_sub_cancel]
  have hd : -(√3 / 2) * (Complex.I + 0) + 1 / 2 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    norm_num at this
  have hφ0 : φ 0 = 0 := by
    rw [sub_eq_zero, div_eq_iff hd]
    linear_combination (√3 : ℝ) / 2 * Complex.I_sq
  have hφc : ContinuousAt φ 0 := by
    refine ContinuousAt.sub (ContinuousAt.div ?_ ?_ hd) continuousAt_const <;> fun_prop
  have him : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 < (Complex.I + s).im := by
    refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := fun _ => (0 : ℝ))
      (g := fun s : ℂ => (Complex.I + s).im) continuousAt_const ?_ (by simp))
    exact (Complex.continuous_im.comp (continuous_const.add continuous_id)).continuousAt
  have hφt : Tendsto φ (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hφc.tendsto
      rw [hφ0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [him, eventually_mem_nhdsWithin] with s hs hs0 h
      obtain ⟨c, hc, h1, -⟩ := exists_factor ⟨Complex.I + s, hs⟩
      rw [hφ, show φ s = 0 from h, add_zero, sub_self] at h1
      exact mul_ne_zero hc (mul_ne_zero h0 (by simpa using hs0)) h1.symm
  -- the quotient of the two frames
  let F : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun s => B s * (turnDisc s).adjugate
  have hF : ContinuousAt F 0 :=
    hB.mul ((continuous_id.matrix_adjugate).continuousAt.comp (continuousAt_pi.2 fun i =>
      continuousAt_pi.2 fun j => (analyticAt_turnDisc i j).continuousAt))
  have hFA : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      F s = A (Complex.I + s) * (turnFrame (Complex.I + s)).adjugate := by
    filter_upwards [hBA, eventually_mem_nhdsWithin] with s hs hs0
    change B s * (turnDisc s).adjugate = _
    rw [hs, turnDisc_eq hs0, Matrix.adjugate_mul_distrib, Matrix.mul_assoc,
      ← Matrix.mul_assoc (turnLoop s), Matrix.mul_adjugate, det_turnLoop hs0, one_smul,
      Matrix.one_mul]
  have hFφ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F (φ s) = turnRoot • P * F s := by
    filter_upwards [hFA, hφt.eventually hFA, him, eventually_mem_nhdsWithin] with s h1 h3 hs hs0
    have hz : ((⟨Complex.I + s, hs⟩ : ℍ) : ℂ) ≠ Complex.I := fun h => hs0 (by simpa using h)
    rw [h1, h3, ← hφ s hs, hA _ hz, turnFrame_smul hz, Matrix.adjugate_smul]
    simp [h2, Matrix.mul_assoc]
  have hlim : F 0 = turnRoot • P * F 0 := by
    refine tendsto_nhds_unique (f := fun s => F (φ s)) (l := 𝓝[≠] (0 : ℂ)) ?_
      (Tendsto.congr' (EventuallyEq.symm hFφ) ?_)
    · exact (hF.tendsto.mono_left nhdsWithin_le_nhds).comp hφt
    · exact tendsto_const_nhds.mul (hF.tendsto.mono_left nhdsWithin_le_nhds)
  have hdet : IsUnit (F 0) := (Matrix.isUnit_iff_isUnit_det _).2 (by
    change IsUnit (B 0 * (turnDisc 0).adjugate).det
    rw [Matrix.det_mul, hB0, Matrix.det_adjugate, det_turnDisc_zero]
    simp)
  have h1 : turnRoot • P = 1 := hdet.mul_right_cancel (by rw [one_mul, ← hlim])
  rw [← h1, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- The marking with the same value `T` at every generator. -/
def constantMarking (g : ℕ) (T : SL(2, ℝ)) : SurfaceGroupExtension g →* SL(2, ℝ) :=
  (zpowersHom _ T).comp (PresentedGroup.toGroup
    (f := fun o => o.elim 1 fun _ => Multiplicative.ofAdd (1 : ℤ)) <| by
      rintro r (rfl | ⟨x, rfl⟩)
      · have h := FurtherTheory.Faithful.Marking.lift_surfaceWord_eq_one g
          fun _ => Multiplicative.ofAdd (1 : ℤ)
        rw [FreeGroup.lift_mk] at h
        rw [map_mul, FreeGroup.map.mk, FreeGroup.lift_mk, List.map_map]
        refine (congrArg (· * _) h).trans ?_
        simp
      · simp)

/-- The values at the generators. -/
theorem markedGenerator_constantMarking (T : SL(2, ℝ)) (x : Fin g × Fin 2) :
    markedGenerator (constantMarking g T) x = T := by
  simp [markedGenerator, constantMarking]

/-- The orbit of the marked point, when it is fixed. -/
theorem markedOrbit_constantMarking (g : ℕ) {T : SL(2, ℝ)}
    (hT : T • UpperHalfPlane.I = UpperHalfPlane.I) :
    markedOrbit (constantMarking g T) = {Complex.I} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨1, by simp⟩)
  rintro _ ⟨y, rfl⟩
  have h : constantMarking g T y ∈ MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I :=
    Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 hT) _
  exact congrArg UpperHalfPlane.coe (MulAction.mem_stabilizer_iff.1 h)

/-- The marking that has the turn at every generator. -/
def turnMarking (g : ℕ) : SurfaceGroupExtension g →* SL(2, ℝ) :=
  constantMarking g thirdTurn

/-- The values at the generators. -/
theorem markedGenerator_turnMarking (x : Fin g × Fin 2) :
    markedGenerator (turnMarking g) x = thirdTurn :=
  markedGenerator_constantMarking _ x

/-- The turn fixes the marked point. -/
theorem thirdTurn_smul_I : thirdTurn • UpperHalfPlane.I = UpperHalfPlane.I := by
  obtain ⟨c, -, h, -⟩ := exists_factor UpperHalfPlane.I
  exact UpperHalfPlane.ext (by simpa [sub_eq_zero] using h)

/-- The orbit of the marked point. -/
theorem markedOrbit_turnMarking (g : ℕ) : markedOrbit (turnMarking g) = {Complex.I} :=
  markedOrbit_constantMarking g thirdTurn_smul_I

end FurtherNotions.ThetaIdentification
