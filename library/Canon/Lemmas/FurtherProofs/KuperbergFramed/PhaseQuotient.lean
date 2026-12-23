/-
The phases of a quotient of two changes of a framing.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhaseJumps
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhasePath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedZeros

/-!
# Quotients of changes of a framing

Let a framing be changed by the unit quaternions `T`, and by the unit quaternions `f`. From the
first of the new framings to the second one leads the quotient of `f` by `T`. The angles of its
phases at the normal, in the coordinates of the first new framing, are the differences of the angles
of the phases of `f` and `T`. So the jumps of these angles are subtracted as well.

## Main results

* `FurtherProofs.KuperbergFramed.unitNormal_of_rotor`: the unit normal in a turned frame.
* `FurtherProofs.KuperbergFramed.isAngle_phase_quotient`: the angle of a phase of the quotient.
* `FurtherProofs.KuperbergFramed.HasJumps.quotient`: the jumps of the quotient.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion ComplexConjugate

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : VecThree → M}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {a b : Fin g → M → ℝ} {f T : M → ℍ[ℝ]} {s r l u s' r' l' u' : Fin g → ℤ} {J : Set ℝ} {p : M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The unit normal in a turned frame.** -/
theorem unitNormal_of_rotor {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1)
    (hG : ∀ v, G p v = F p (rotor q v)) :
    unitNormal G h p = rotor (star q) (unitNormal F h p) := by
  rw [unitNormal, unitNormal, gradVec_of_rotor hq hG, norm_rotor (by rwa [Quaternion.normSq_star]),
    map_smul]

/-- **The angle of a phase of the quotient** of two unit quaternions. -/
theorem isAngle_phase_quotient {t q : ℍ[ℝ]} {m : VecThree} (ht : Quaternion.normSq t = 1)
    (hm : ‖m‖ = 1) (h1 : m 0 ≠ -1) (h2 : rotor (star t) m 0 ≠ -1) {x y : ℝ}
    (hx : IsAngle (phase q m).re (phase q m).im x) (hy : IsAngle (phase t m).re (phase t m).im y) :
    IsAngle (phase (star t * q) (rotor (star t) m)).re (phase (star t * q) (rotor (star t) m)).im
      (x - y) := by
  have hm' : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := by rw [← norm_sq_three, hm, one_pow]
  have ht' : Quaternion.normSq (star t) = 1 := by rwa [Quaternion.normSq_star]
  have hn' : ‖rotor (star t) m‖ = 1 := by rw [norm_rotor ht', hm]
  have hn2 := norm_sq_three (rotor (star t) m)
  rw [hn', one_pow] at hn2
  rw [← norm_sq_three] at hm'
  have hm0 : 0 < 1 + m 0 := by
    have h3 := norm_sq_three m
    rw [hm, one_pow] at h3
    refine lt_of_le_of_ne ?_ fun h4 => h1 (by linarith)
    nlinarith [sq_nonneg (m 1), sq_nonneg (m 2)]
  have hn0 : 0 < 1 + rotor (star t) m 0 := by
    refine lt_of_le_of_ne ?_ fun h4 => h2 (by linarith)
    nlinarith [sq_nonneg (rotor (star t) m 1), sq_nonneg (rotor (star t) m 2)]
  rw [norm_sq_three] at hm'
  have e1 := phase_rotor_mul ht' hm' q
  have e2 := phase_rotor_mul ht' hm' t
  rw [Quaternion.star_mul_self, ht, Quaternion.coe_one, phase_one] at e2
  have hmc : (1 + m 0 : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.2 hm0.ne'
  have hne : phase t m ≠ 0 := fun h3 => by
    rw [h3, mul_zero] at e2
    exact mul_ne_zero hmc (Complex.ofReal_ne_zero.2 hn0.ne') e2.symm
  have e3 : phase (star t * q) (rotor (star t) m) =
      ((1 + rotor (star t) m 0) / Complex.normSq (phase t m) : ℝ) *
        (phase q m * conj (phase t m)) := by
    have hc : (Complex.normSq (phase t m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Complex.normSq_pos.2 hne).ne'
    have e4 := Complex.mul_conj (phase t m)
    push_cast at e2 ⊢
    rw [div_mul_eq_mul_div, eq_div_iff hc, ← e4]
    refine mul_left_cancel₀ hmc ?_
    linear_combination conj (phase t m) * phase q m * e2 - phase t m * conj (phase t m) * e1
  rw [e3, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact isAngle_pos_mul (isAngle_sub hy hx) (div_pos hn0 (Complex.normSq_pos.2 hne))

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The angles of the phases of the quotient**, seen from the framing which `T` gives. -/
theorem HasPhaseAngles.quotient {θ₁ θ₂ A B θ₁' θ₂' A' B' : M → ℝ}
    (hf : HasPhaseAngles F h f θ₁ θ₂ A B) (hT : HasPhaseAngles F h T θ₁' θ₂' A' B')
    (hT1 : ∀ p, Quaternion.normSq (T p) = 1) (hG : ∀ p v, G p v = F p (rotor (T p) v))
    (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0)
    (hN : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ p, h p = 0 →
      (unitNormal F h p 0 = σ ↔ unitNormal G h p 0 = σ)) :
    HasPhaseAngles G h (fun p => star (T p) * f p) (fun p => θ₁ p - θ₁' p) (fun p => θ₂ p - θ₂' p)
      (fun p => A p - A' p) (fun p => B p - B' p) := by
  have hset : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      {p | h p = 0 ∧ unitNormal G h p 0 ≠ σ} = {p | h p = 0 ∧ unitNormal F h p 0 ≠ σ} :=
    fun σ hσ => Set.ext fun p => and_congr_right fun hp => (hN σ hσ p hp).not.symm
  have hNG : ∀ p, unitNormal G h p = rotor (star (T p)) (unitNormal F h p) := fun p =>
    unitNormal_of_rotor (hT1 p) (hG p)
  refine ⟨?_, ?_, fun p hp h1 => ?_, fun p hp h1 => ?_⟩
  · rw [hset _ (.inr rfl)]
    exact hf.continuousOn_left.sub hT.continuousOn_left
  · rw [hset _ (.inl rfl)]
    exact hf.continuousOn_right.sub hT.continuousOn_right
  · have h2 := (hN _ (.inr rfl) p hp).not.2 h1
    have e := isAngle_phase_quotient (hT1 p) (norm_unitNormal (hreg p hp)) h2 (hNG p ▸ h1)
      (hf.isAngle_left p hp h2) (hT.isAngle_left p hp h2)
    rw [← hNG] at e
    convert e using 1
    ring
  · have h2 := (hN _ (.inl rfl) p hp).not.2 h1
    have h3 : (-unitNormal F h p) 0 ≠ -1 := fun h3 => h2 (neg_injective h3)
    have h4 : rotor (star (T p)) (-unitNormal F h p) 0 ≠ -1 := fun h4 => h1 (by
      rw [map_neg, ← hNG] at h4
      exact neg_injective h4)
    have e := isAngle_phase_quotient (hT1 p) (by rw [norm_neg, norm_unitNormal (hreg p hp)]) h3 h4
      (hf.isAngle_right p hp h2) (hT.isAngle_right p hp h2)
    rw [map_neg, ← hNG] at e
    convert e using 1
    ring

/-- **The jumps of the quotient.** -/
theorem HasJumps.quotient (hf : HasJumps F h α β χ a b f s' r' l' u' J)
    (hT : HasJumps F h α β χ a b T s r l u {0}) (hT1 : ∀ p, Quaternion.normSq (T p) = 1)
    (hG : ∀ p v, G p v = F p (rotor (T p) v)) (hF : IsLooselyPresented o F h α β χ)
    (hGp : IsLooselyPresented o G h α β χ) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0) :
    HasJumps G h α β χ a b (fun p => star (T p) * f p) (s' - s) (r' - r) (l' - l) (u' - u) J := by
  obtain ⟨θ₁, θ₂, hθ, h0, hl, hu⟩ := hf
  obtain ⟨η₁, η₂, hη, h0', hl', hu'⟩ := hT
  refine ⟨fun p => θ₁ p - η₁ p, fun p => θ₂ p - η₂ p, ?_, fun p hp hp0 => ?_, fun i => ?_,
    fun j => ?_⟩
  · convert hθ.quotient hη hT1 hG hreg fun σ hσ p hp => hF.unitNormal_eq_iff hGp hσ hh hp using 2
    · simp [sub_mul, Finset.sum_sub_distrib]
    · simp [sub_mul, Finset.sum_sub_distrib]
  · simp [h0 p hp hp0, h0' p hp hp0]
  · filter_upwards [hl i, hl' i] with τ h1 h2
    have h3 : η₁ (α i (Circle.exp τ)) - η₂ (α i (Circle.exp τ)) - l i = 0 := h2
    convert h1 using 1
    push_cast [Pi.sub_apply]
    linarith
  · filter_upwards [hu j, hu' j] with τ h1 h2
    have h3 : η₁ (β j (Circle.exp τ)) - η₂ (β j (Circle.exp τ)) - u j = 0 := h2
    convert h1 using 1
    push_cast [Pi.sub_apply]
    linarith

end FurtherProofs.KuperbergFramed
