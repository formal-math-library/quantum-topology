/-
Half twists at a later time in a twist box.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Box

/-!
# Half twists at a later time

After half twists in a twist box the times at which the twists are complete still make a twist box.
Half twists in this smaller box add their angle to that of the old ones.

## Main results

* `HalfTwist.IsTwistBox.later`: the smaller box.
* `HalfTwist.IsTwistBox.twist_later`: half twists in the smaller box.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {m : ℕ} {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M}
  {ε ε' τ : ℝ} {χ a b : ℝ → ℝ}

section BookFunction

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

omit [IsManifold (𝓡 3) ∞ M]

/-- The angle of a book function. -/
theorem IsBookFunction.div_norm (hs : IsBookFunction L π s) {x : M} (hx : x ∉ L.carrier) :
    s x / (‖s x‖ : ℂ) = π x := by
  nth_rw 1 [hs.eq_mul x hx]
  exact mul_div_cancel_left₀ _ (by simpa using mt (hs.eq_zero_iff x).1 hx)

/-- A constant factor of modulus one turns the angle. -/
theorem IsBookFunction.const_mul (hs : IsBookFunction L π s) {c : ℂ} (hc : ‖c‖ = 1) :
    IsBookFunction L (fun x => c * π x) fun x => c * s x := by
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hc ▸ one_pos)
  refine ⟨(ContinuousLinearMap.mul ℝ ℂ c).contMDiff.comp hs.contMDiff, fun x => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [mul_eq_zero, or_iff_right hc0, hs.eq_zero_iff]
  · have h1 := mfderiv_comp x
      (ContinuousLinearMap.mul ℝ ℂ c).differentiableAt.mdifferentiableAt
      (hs.contMDiff.mdifferentiable (by simp) x)
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
    show Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (ContinuousLinearMap.mul ℝ ℂ c ∘ s) x)
    rw [h1]
    exact Surjective.comp (g := fun y : ℂ => c * y) (fun y => ⟨c⁻¹ * y, mul_inv_cancel_left₀ hc0 y⟩)
      (hs.surjective x ((mul_eq_zero.1 hx).resolve_left hc0))
  · rw [norm_mul, hc, one_mul, mul_left_comm, ← hs.eq_mul x hx]

end BookFunction

/-- Without half twists the function does not change. -/
theorem IsTwistBox.twist_zero (hΦ : IsTwistBox o s Φ ε) (χ : ℝ → ℝ) :
    twist χ (fun _ => 0) s Φ ε = s := by
  funext x
  by_cases hx : ∃ p ∈ box ε, Φ p = x
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [hΦ.twist_apply _ _ hp, hΦ.apply_eq p hp]
    simp [twistModel]
  · rw [twist, dif_neg hx]

/-- The shift of the time. -/
def addTime (τ : ℝ) : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) where
  toEquiv := Equiv.addLeft (τ, 0)
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff

/-- The shift of the time adds to the first coordinate. -/
theorem addTime_apply (τ : ℝ) (p : ℝ × ℂ) : addTime τ p = (τ + p.1, p.2) :=
  Prod.ext rfl (zero_add _)

/-- The times near `τ` lie in the large box. -/
theorem addTime_mem_box (hτ : |τ| + ε' ≤ ε) {p : ℝ × ℂ} (hp : p ∈ box ε') :
    addTime τ p ∈ box ε := by
  rw [addTime_apply]
  exact ⟨⟨by linarith [hp.1.1, neg_abs_le τ], by linarith [hp.1.2, le_abs_self τ]⟩, hp.2⟩

/-- Where the old half twists are complete the new ones add their angle. -/
theorem twistModel_later {p : ℝ × ℂ} (hb : Complex.exp (b (τ + p.1) * Complex.I) = 1) :
    twistModel χ a p = Complex.exp ((-τ : ℝ) * Complex.I) *
      twistModel χ (fun t => b t + a (t - τ)) (addTime τ p) := by
  have h1 : Complex.exp (p.1 * Complex.I) =
      Complex.exp ((-τ : ℝ) * Complex.I) * Complex.exp ((τ + p.1 : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [twistModel, h1, addTime_apply]
  simp only [twistModel, add_sub_cancel_left, Complex.ofReal_add (b _), add_mul (b _ : ℂ),
    Complex.exp_add (b _ * Complex.I), hb, one_mul, mul_assoc]

/-- **A twist box after half twists**, at times at which the twists are complete. -/
theorem IsTwistBox.later (hΦ : IsTwistBox o s Φ ε) (hε' : 0 < ε') (hτ : |τ| + ε' ≤ ε)
    (hb : ∀ t, |t - τ| < ε' → Complex.exp (b t * Complex.I) = 1) :
    IsTwistBox o (fun x => Complex.exp ((-τ : ℝ) * Complex.I) * twist χ b s Φ ε x)
      (Φ ∘ addTime τ) ε' where
  pos := hε'
  isLocalDiffeomorphAt p hp := ((addTime τ).isLocalDiffeomorph p).comp _ _
    (hΦ.isLocalDiffeomorphAt _ (addTime_mem_box hτ hp))
  injOn p hp q hq h :=
    (addTime τ).injective (hΦ.injOn (addTime_mem_box hτ hp) (addTime_mem_box hτ hq) h)
  preservesAt p hp := by
    have h1 : (fderiv ℝ (addTime τ) p).det = 1 := by
      rw [show (addTime τ : ℝ × ℂ → ℝ × ℂ) = fun q => (τ, 0) + q from rfl, fderiv_const_add,
        fderiv_fun_id]
      exact LinearMap.det_id
    exact Manifold.Orientation.PreservesAt.comp (g := Φ) (f := addTime τ)
      (hΦ.preservesAt _ (addTime_mem_box hτ hp))
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (h1 ▸ one_pos))
      ((hΦ.isLocalDiffeomorphAt _ (addTime_mem_box hτ hp)).mdifferentiableAt (by simp))
      ((addTime τ).contMDiff.mdifferentiableAt (by simp))
  apply_eq p hp := by
    have h1 := twistModel_later (χ := χ) (a := 0) (hb (τ + p.1)
      (by rw [add_sub_cancel_left]; exact abs_lt.2 hp.1))
    rw [comp_apply, hΦ.twist_apply χ b (addTime_mem_box hτ hp)]
    simpa [twistModel] using h1.symm

/-- **Later half twists** add their angle to that of the old ones. -/
theorem IsTwistBox.twist_later (hΦ : IsTwistBox o s Φ ε) (h : IsTwist m ε' χ a) (hε' : 0 < ε')
    (hτ : |τ| + ε' ≤ ε) (hb : ∀ t, |t - τ| < ε' → Complex.exp (b t * Complex.I) = 1) :
    twist χ a (fun x => Complex.exp ((-τ : ℝ) * Complex.I) * twist χ b s Φ ε x)
        (Φ ∘ addTime τ) ε' =
      fun x => Complex.exp ((-τ : ℝ) * Complex.I) *
        twist χ (fun t => b t + a (t - τ)) s Φ ε x := by
  have hΦ' := hΦ.later (χ := χ) hε' hτ hb
  funext x
  by_cases hx : ∃ p ∈ box ε', (Φ ∘ addTime τ) p = x
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [hΦ'.twist_apply χ a hp, comp_apply, hΦ.twist_apply χ _ (addTime_mem_box hτ hp)]
    exact twistModel_later (hb _ (by rw [add_sub_cancel_left]; exact abs_lt.2 hp.1))
  · rw [twist, dif_neg hx]
    congr 1
    by_cases hx' : ∃ p ∈ box ε, Φ p = x
    · obtain ⟨p, hp, rfl⟩ := hx'
      have h1 : ε' ≤ |p.1 - τ| := by
        by_contra! h1
        exact hx ⟨(p.1 - τ, p.2), ⟨abs_lt.1 h1, hp.2⟩, by simp [addTime_apply]⟩
      have h2 : Complex.exp (a (p.1 - τ) * Complex.I) = 1 := by
        rcases le_abs.1 h1 with h2 | h2
        · rw [h.angle_eq _ (by linarith), Complex.exp_eq_one_iff]
          exact ⟨m, by push_cast; ring⟩
        · simp [h.angle_eq_zero (p.1 - τ) (by linarith)]
      rw [hΦ.twist_apply χ _ hp, hΦ.twist_apply χ _ hp, twistModel, twistModel,
        Complex.ofReal_add, add_mul, Complex.exp_add, h2, mul_one]
    · rw [twist, twist, dif_neg hx', dif_neg hx']

end FurtherProofs.ContactClass.HalfTwist
