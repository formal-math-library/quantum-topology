/-
Changes of frame of the half plane that make a boundary condition real near infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CapIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedOperator

/-!
# Changes of frame near infinity

A totally real boundary condition of the half plane is constant and real near infinity in a frame
that extends to the point at infinity and is the standard one up to a given radius, because the
invertible complex matrices are connected.

## Main results

* `KnotContact.exists_matrixPath`: smooth paths of invertible matrices.
* `KnotContact.EndOperator.exists_isFarFrame`: the changes of frame.
-/

open Set Filter Topology Polynomial
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- An invertible complex matrix is joined to the identity by a smooth path of such matrices. -/
theorem exists_matrixPath {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0) :
    ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℂ, (∀ i j, ContDiff ℝ ∞ fun t => γ t i j) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (γ t).det ≠ 0) ∧ γ 0 = A ∧ γ 1 = 1 := by
  let P : ℂ[X] := (A.map C + (X : ℂ[X]) • (1 - A).map C).det
  have hP (z : ℂ) : P.eval z = (A + z • (1 - A)).det := by
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp
  have h0 : P.eval 0 ≠ 0 := by simpa [hP] using hA
  have h1 : P.eval 1 ≠ 0 := by simp [hP]
  let ζ (c : ℕ) (t : ℝ) : ℂ := t + (c * (t * (1 - t)) : ℝ) * Complex.I
  have hζ0 (c : ℕ) : ζ c 0 = 0 := by simp [ζ]
  have hζ1 (c : ℕ) : ζ c 1 = 1 := by simp [ζ]
  -- the paths `ζ c` meet in their ends only, so one of them misses the zeros
  obtain ⟨c, hc⟩ : ∃ c, ∀ t ∈ Icc (0 : ℝ) 1, P.eval (ζ c t) ≠ 0 := by
    by_contra! h
    choose t ht h using h
    have := (finite_setOfPred_isRoot (p := P) (by rintro e; simp [e] at h0)).to_subtype
    obtain ⟨c, c', hcc, e⟩ := Finite.exists_ne_map_eq_of_infinite
      fun c : ℕ => (⟨ζ c (t c), h c⟩ : {z | P.IsRoot z})
    have e := congrArg Subtype.val e
    have h2 : t c = t c' := by simpa [ζ] using congrArg Complex.re e
    have h3 : (c : ℝ) * (t c * (1 - t c)) = c' * (t c * (1 - t c)) := by
      simpa [ζ, ← h2] using congrArg Complex.im e
    have h4 := h c
    rcases mul_eq_zero.1 (by_contra fun h5 => hcc (Nat.cast_injective (mul_right_cancel₀ h5 h3)))
      with h5 | h5
    · exact h0 (by rwa [h5, hζ0] at h4)
    · exact h1 (by rwa [← sub_eq_zero.1 h5, hζ1] at h4)
  refine ⟨fun t => A + ζ c t • (1 - A), fun i j => ?_, fun t ht => hP (ζ c t) ▸ hc t ht, ?_, ?_⟩
  · have h2 : ContDiff ℝ ∞ (ζ c) := contDiff_point contDiff_id (by fun_prop)
    simpa using contDiff_const.add (h2.mul contDiff_const)
  · simp [hζ0]
  · simp [hζ1]

namespace EndOperator

variable {C' : EndOperator}

/-- **Changes of frame near infinity** exist. -/
theorem exists_isFarFrame (hF : ContDiff ℝ ∞ C'.frame)
    (hr : ∀ s, LinearIndependent ℂ fun i => C'.frame s (Pi.single i 1)) {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    ∃ ρ ≥ ρ₀, ∃ Θ, C'.IsFarFrame ρ Θ := by
  obtain ⟨M, hM, hMb, hMF, -⟩ := exists_frameMap
    (F := fun _ => .pi fun i => Complex.ofRealCLM.comp (.proj i)) contDiff_const hF
    (fun _ => by
      convert (Pi.basisFun ℂ (Fin 3)).linearIndependent using 1
      ext i j
      simp [Pi.single_apply, apply_ite]) hr
  obtain ⟨γ, hγ, hγd, hγ0, hγ1⟩ := exists_matrixPath (det_mapMatrix_ne_zero (hMb 0))
  have hM0 := isInvertible_of_bijective (hMb 0)
  -- the change of frame in the coordinate `-1 / z`
  let u (z : ℂ) : ℝ := ρ₀ ^ 2 * ‖z‖ ^ 2
  let Ψ (z : ℂ) : Vec →L[ℂ] Vec := (M (Real.smoothTransition (2 - 4 * u z) * z.re)).comp
    ((M 0).inverse.comp (matrixMap (γ (Real.smoothTransition (2 * u z - 1)))))
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hΨ : ContDiff ℝ ∞ Ψ := by
    have h1 : ContDiff ℝ ∞ fun z : ℂ => Real.smoothTransition (2 - 4 * u z) * z.re :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).mul Complex.reCLM.contDiff
    have h2 : ContDiff ℝ ∞ fun z : ℂ => Real.smoothTransition (2 * u z - 1) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact contDiffOn_univ.1 (contDiffOn_comp (hM.comp h1).contDiffOn (contDiffOn_comp
      contDiffOn_const (contDiff_matrixMap fun i j => (hγ i j).comp h2).contDiffOn))
  have hΨb (z : ℂ) : Function.Bijective (Ψ z) :=
    (hMb _).comp (hM0.inverse.bijective.comp (bijective_matrixMap (hγd _
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)))
  have hΨ1 {z : ℂ} (hz : 1 ≤ ρ₀ * ‖z‖) : Ψ z = .id ℂ Vec := by
    have h1 : 1 ≤ u z := by
      simpa [u, mul_pow] using pow_le_pow_left₀ zero_le_one hz 2
    simp only [Ψ]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul,
      Real.smoothTransition.one_of_one_le (by linarith), hγ1, matrixMap_one]
    exact ContinuousLinearMap.ext fun v => hM0.self_apply_inverse v
  have hΨ0 {s : ℝ} (hs : 2 * ρ₀ * |s| ≤ 1) : Ψ s = M s := by
    have h1 : 4 * u s ≤ 1 := by
      have := pow_le_pow_left₀ (by positivity) hs 2
      simp only [mul_pow, one_pow] at this
      simp only [u, Complex.norm_real, Real.norm_eq_abs]
      linarith
    simp only [Ψ]
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul,
      Real.smoothTransition.zero_of_nonpos (by linarith), hγ0, matrixMap_mapMatrix,
      Complex.ofReal_re]
    exact ContinuousLinearMap.ext fun v => congrArg (M s) (hM0.inverse_apply_self v)
  have hin (z : ℂ) : ‖invert z‖ = ‖z‖⁻¹ := by simp [invert]
  classical
  let Θ (z : ℂ) : Vec →L[ℂ] Vec := if z = 0 then .id ℂ Vec else Ψ (invert z)
  have hΘ {z : ℂ} (hz : z ≠ 0) : Θ z = Ψ (invert z) := if_neg hz
  have hΘ1 {z : ℂ} (hz : ‖z‖ ≤ ρ₀) : Θ z = .id ℂ Vec := by
    rcases eq_or_ne z 0 with rfl | h0
    · exact if_pos rfl
    · rw [hΘ h0, hΨ1]
      rwa [hin, ← div_eq_mul_inv, one_le_div (norm_pos_iff.2 h0)]
  refine ⟨ρ₀, le_rfl, Θ, (contDiff_iff_contDiffAt.2 fun z => ?_).contDiffOn, fun z _ => ?_,
    fun z _ hz => hΘ1 hz, ⟨Ψ, hΨ.contDiffOn, fun z _ => hΨb z, fun z _ hz => ?_⟩, fun s hs v => ?_⟩
  · rcases eq_or_ne z 0 with rfl | h0
    · refine (contDiffAt_const (c := .id ℂ Vec)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds 0 hρ] with z hz
      exact hΘ1 (by simpa using hz)
    · have h1 : ContDiffAt ℝ ∞ invert z := by
        have h2 : invert = fun w => -w⁻¹ := funext fun w => by simp [invert, neg_div]
        exact h2 ▸ ((contDiffAt_inv ℂ h0).restrict_scalars ℝ).neg
      exact (hΨ.contDiffAt.comp z h1).congr_of_eventuallyEq
        ((eventually_ne_nhds h0).mono fun w => hΘ)
  · rcases eq_or_ne z 0 with rfl | h0
    · rw [hΘ1 (by simpa using hρ.le)]
      exact Function.bijective_id
    · exact hΘ h0 ▸ hΨb _
  · rw [hΘ (by simpa [invert] using hz)]
    simp [invert]
  · have hs0 : 0 < |s| := by linarith
    have h1 : invert (s : ℂ) = ((-1 / s : ℝ) : ℂ) := by simp [invert]
    rw [hΘ (Complex.ofReal_ne_zero.2 (abs_pos.1 hs0)), h1, hΨ0, hMF]
    · rfl
    · rwa [abs_div, abs_neg, abs_one, mul_one_div, div_le_one hs0]

end EndOperator

end KnotContact

end
