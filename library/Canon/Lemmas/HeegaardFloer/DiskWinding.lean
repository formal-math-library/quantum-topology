/-
A function without zeros on the closed unit disc has no winding along the unit circle.
-/
import Canon.Lemmas.HeegaardFloer.ModelDisk

/-!
# The argument of a function without zeros on the disc

Let `ψ` be a continuous complex function without zeros on the closed unit disc and let `k` be a
natural number.  If the unit circle is cut into two arcs and, along each of them, a continuous
real function `ϑ` satisfies `exp (i ϑ t) = (ψ (exp (i t)) / |ψ (exp (i t))|) ^ k`, then the
increases of the two functions along their arcs add up to zero
(`HeegaardFloer.ModelDisk.sub_add_sub_eq_zero_of_exp_eq`): the loop `t ↦ ψ (exp (i t))` is
contracted in the punctured plane by the restrictions of `ψ` to the smaller circles.

This is what makes the Maslov index of a disk independent of the trivialisation of the tangent
bundle along the disk.
-/

noncomputable section

namespace HeegaardFloer

namespace ModelDisk

open Set Metric Complex

open scoped Real

/-- Let `ψ` be continuous and without zeros on the closed unit disc.  Cut the circle
`t ↦ exp (i t)`, `t₀ ≤ t ≤ t₀ + 2π`, at `t₁`, and let `ϑ₁`, `ϑ₂` be continuous real functions on
the two pieces with `exp (i ϑ t) = (ψ (exp (i t)) / |ψ (exp (i t))|) ^ k` there.  Then the
increase of `ϑ₁` along the first piece and the increase of `ϑ₂` along the second add up to
zero. -/
theorem sub_add_sub_eq_zero_of_exp_eq {ψ : ℂ → ℂ} (hψ : ContinuousOn ψ (closedBall 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, ψ z ≠ 0) (k : ℕ) {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁)
    (h12 : t₁ ≤ t₀ + 2 * π) {ϑ₁ ϑ₂ : ℝ → ℝ} (hϑ₁ : ContinuousOn ϑ₁ (Icc t₀ t₁))
    (hϑ₂ : ContinuousOn ϑ₂ (Icc t₁ (t₀ + 2 * π)))
    (h₁ : ∀ t ∈ Icc t₀ t₁,
      Complex.exp (ϑ₁ t * I) = (ψ (Complex.exp (t * I)) / ‖ψ (Complex.exp (t * I))‖) ^ k)
    (h₂ : ∀ t ∈ Icc t₁ (t₀ + 2 * π),
      Complex.exp (ϑ₂ t * I) = (ψ (Complex.exp (t * I)) / ‖ψ (Complex.exp (t * I))‖) ^ k) :
    (ϑ₁ t₁ - ϑ₁ t₀) + (ϑ₂ (t₀ + 2 * π) - ϑ₂ t₁) = 0 := by
  -- the normalised power of `ψ`
  set n : ℂ → ℂ := fun z => (ψ z / ‖ψ z‖) ^ k with hn
  have hn1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖n z‖ = 1 := by
    intro z hz
    have : ‖ψ z‖ ≠ 0 := norm_ne_zero_iff.2 (h0 z hz)
    simp [hn, norm_pow, div_self this]
  have hnc : ContinuousOn n (closedBall 0 1) := by
    refine ContinuousOn.pow (ContinuousOn.div hψ ?_ fun z hz => ?_) k
    · exact (continuous_ofReal.comp_continuousOn hψ.norm)
    · exact_mod_cast norm_ne_zero_iff.2 (h0 z hz)
  -- the two functions glued along the circle
  set Γ : ℝ → ℝ := fun t => if t ≤ t₁ then ϑ₁ t else ϑ₂ t - ϑ₂ t₁ + ϑ₁ t₁ with hΓ
  have hΓ1 : ∀ t ∈ Icc t₀ t₁, Γ t = ϑ₁ t := fun t ht => by simp [hΓ, ht.2]
  have hΓ2 : ∀ t ∈ Icc t₁ (t₀ + 2 * π), Γ t = ϑ₂ t - ϑ₂ t₁ + ϑ₁ t₁ := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [hΓ]
    · simp [hΓ, not_le.2 hlt]
  have hΓc : ContinuousOn Γ (Icc t₀ (t₀ + 2 * π)) := by
    rw [← Icc_union_Icc_eq_Icc h01 h12]
    exact ContinuousOn.union_of_isClosed (hϑ₁.congr hΓ1)
      (((hϑ₂.sub continuousOn_const).add continuousOn_const).congr hΓ2) isClosed_Icc isClosed_Icc
  have hΓe : ∀ t ∈ Icc t₀ (t₀ + 2 * π), Complex.exp (Γ t * I) = n (Complex.exp (t * I)) := by
    intro t ht
    rcases le_total t t₁ with hle | hle
    · rw [hΓ1 t ⟨ht.1, hle⟩]
      exact h₁ t ⟨ht.1, hle⟩
    · rw [hΓ2 t ⟨hle, ht.2⟩]
      have e1 := h₁ t₁ ⟨h01, le_rfl⟩
      have e2 := h₂ t₁ ⟨le_rfl, h12⟩
      have e3 := h₂ t ⟨hle, ht.2⟩
      have hne1 : (ψ (Complex.exp (t₁ * I)) / ‖ψ (Complex.exp (t₁ * I))‖) ^ k ≠ 0 := by
        intro h
        have := hn1 (Complex.exp (t₁ * I)) (by simp [Complex.norm_exp_ofReal_mul_I])
        simp only [hn] at this
        rw [h, norm_zero] at this
        exact zero_ne_one this
      push_cast
      rw [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub, e3, e2, e1]
      exact div_mul_cancel₀ _ hne1
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, n z ≠ 0 := by
    intro z hz h
    have := hn1 z hz
    rw [h, norm_zero] at this
    exact zero_ne_one this
  -- the circle, and the points of the disc swept by the circles of radius `r`
  set c : ℝ → ℂ := fun s => Complex.exp (((t₀ + 2 * π * s : ℝ) : ℂ) * I) with hc
  have hcc : Continuous c := by
    simp only [hc]
    fun_prop
  have hc0 : c 0 = Complex.exp ((t₀ : ℂ) * I) := by simp [hc]
  have hc1 : c 1 = c 0 := by
    simp only [hc]
    push_cast
    rw [mul_one, mul_zero, add_zero, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hz : ∀ (r : unitInterval) (s : ℝ), (r : ℂ) * c s ∈ closedBall (0 : ℂ) 1 := by
    intro r s
    rw [mem_closedBall_zero_iff, norm_mul, hc, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_nonneg r.2.1]
    exact r.2.2
  -- the contraction, normalised at the starting point of each circle
  let G : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun p => n ((p.1 : ℂ) * c p.2) / n ((p.1 : ℂ) * c 0), by
      refine Continuous.div ?_ ?_ fun p => hne _ (hz p.1 0)
      · exact hnc.comp_continuous (by fun_prop) fun p => hz p.1 p.2
      · exact hnc.comp_continuous (by fun_prop) fun p => hz p.1 0⟩
  have hG : ∀ p, G p = n ((p.1 : ℂ) * c p.2) / n ((p.1 : ℂ) * c 0) := fun _ => rfl
  have hG1 : ∀ p, ‖G p‖ = 1 := by
    intro p
    rw [hG, norm_div, hn1 _ (hz p.1 p.2), hn1 _ (hz p.1 0), div_one]
  let F : C(unitInterval × unitInterval, Circle) :=
    ⟨fun p => ⟨G p, mem_sphere_zero_iff_norm.2 (hG1 p)⟩, Continuous.subtype_mk G.continuous _⟩
  have hF : ∀ p, (F p : ℂ) = G p := fun _ => rfl
  have hmem : ∀ s : unitInterval, t₀ + 2 * π * s ∈ Icc t₀ (t₀ + 2 * π) := by
    intro s
    have := s.2.1
    have := s.2.2
    constructor <;> nlinarith [Real.pi_pos]
  have hGr0 : ∀ r : unitInterval, G (r, 0) = 1 := by
    intro r
    rw [hG]
    exact div_self (hne _ (hz r 0))
  have hGr1 : ∀ r : unitInterval, G (r, 1) = 1 := by
    intro r
    rw [hG]
    simp only [Icc.coe_one]
    rw [hc1]
    exact div_self (hne _ (hz r 0))
  have key := apply_one_eq_of_homotopy_exp ⟨fun _ : unitInterval => 0, by fun_prop⟩
    ⟨fun s : unitInterval => Γ (t₀ + 2 * π * s) - Γ t₀,
      (hΓc.comp_continuous (by fun_prop) hmem).sub continuous_const⟩ (by simp) F
    (fun t t' => Circle.ext (by rw [hF, hF, hGr0, hGr0]))
    (fun t t' => Circle.ext (by rw [hF, hF, hGr1, hGr1]))
    (fun s => Circle.ext (by
      rw [hF, hG, Circle.coe_exp]
      simp [div_self (hne 0 (by simp))]))
    (fun s => Circle.ext (by
      rw [hF, hG, Circle.coe_exp]
      simp only [Icc.coe_one, ofReal_one, one_mul, ContinuousMap.coe_mk]
      rw [hc0]
      have e1 := hΓe _ (hmem s)
      have e0 := hΓe t₀ ⟨le_rfl, by linarith [Real.pi_pos]⟩
      rw [← e0, show c (s : ℝ) = Complex.exp (((t₀ + 2 * π * (s : ℝ) : ℝ) : ℂ) * I) from rfl, ← e1,
        ← Complex.exp_sub]
      push_cast
      ring_nf))
  simp only [ContinuousMap.coe_mk, Icc.coe_one, mul_one] at key
  have e1 := hΓ1 t₀ ⟨le_rfl, h01⟩
  have e2 := hΓ2 (t₀ + 2 * π) ⟨h12, le_rfl⟩
  linarith

/-- A continuous map of an interval into the unit circle has a continuous argument. -/
theorem exists_continuousOn_exp_eq {f : ℝ → ℂ} {t₀ t₁ : ℝ} (hf : ContinuousOn f (Icc t₀ t₁))
    (hn : ∀ t ∈ Icc t₀ t₁, ‖f t‖ = 1) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc t₀ t₁) ∧ ∀ t ∈ Icc t₀ t₁, f t = Complex.exp (θ t * I) := by
  rcases lt_or_ge t₁ t₀ with hlt | hle
  · exact ⟨fun _ => 0, by simp [Icc_eq_empty_of_lt hlt], fun t ht => by simp [Icc_eq_empty_of_lt hlt] at ht⟩
  have hmem : ∀ s : unitInterval, t₀ + s * (t₁ - t₀) ∈ Icc t₀ t₁ := by
    intro s
    have h0 := s.2.1
    have h1 := s.2.2
    constructor <;> nlinarith
  let γ : C(unitInterval, Circle) :=
    ⟨fun s => ⟨f (t₀ + s * (t₁ - t₀)), mem_sphere_zero_iff_norm.2 (hn _ (hmem s))⟩,
      Continuous.subtype_mk (hf.comp_continuous (by fun_prop) hmem) _⟩
  obtain ⟨e, he⟩ := Circle.exp_surjective (γ 0)
  let Γ := Circle.isCoveringMap_exp.liftPath γ e he.symm
  have hΓ : ∀ s, Circle.exp (Γ s) = γ s :=
    fun s => congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ e he.symm) s
  refine ⟨fun t => Γ (projIcc 0 1 zero_le_one ((t - t₀) / (t₁ - t₀))), ?_, fun t ht => ?_⟩
  · exact (Γ.continuous.comp (continuous_projIcc.comp (by fun_prop))).continuousOn
  · change f t = Complex.exp ((Γ (projIcc 0 1 zero_le_one ((t - t₀) / (t₁ - t₀))) : ℝ) * I)
    have h := congrArg Subtype.val (hΓ (projIcc 0 1 zero_le_one ((t - t₀) / (t₁ - t₀))))
    rw [Circle.coe_exp] at h
    rw [h]
    change f t = f (t₀ + (projIcc 0 1 zero_le_one ((t - t₀) / (t₁ - t₀)) : ℝ) * (t₁ - t₀))
    congr 1
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have : t = t₀ := le_antisymm ht.2 ht.1
      simp [this]
    · have hpos : 0 < t₁ - t₀ := sub_pos.2 hlt
      have hs : (t - t₀) / (t₁ - t₀) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 ht.1) hpos.le, (div_le_one hpos).2 (by linarith [ht.2])⟩
      rw [projIcc_of_mem zero_le_one hs]
      change t = t₀ + (t - t₀) / (t₁ - t₀) * (t₁ - t₀)
      field_simp
      ring

end ModelDisk

end HeegaardFloer
