/-
The covectors of a cylinder grow if and only if its action is positive.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderExponent
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FarBelow

/-!
# Growing cylinders

The covectors of a cylinder are multiplied by a power of the radius.  The weights of a family of
targets are not negative, so the exponent has the sign of the action.

## Main results

* `KnotContact.Compactness.IsFamily.weight_nonneg`: weights are not negative.
* `KnotContact.Compactness.IsSetting.exists_exponent_pos`: the sign of the exponents.
* `KnotContact.Compactness.StarLimit.tendsto_lowerFactor`: lower discs are far below.
-/

open Set Filter
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}

/-- **Weights are not negative**, because areas are not. -/
theorem IsFamily.weight_nonneg (h : IsFamily 𝒯) {T : Target} (hT : T ∈ 𝒯) {x : Phase}
    (hx : x ∈ punctured) : 0 ≤ T.weight x := by
  let φ : Phase →ₗ[ℝ] ℝ := (innerₛₗ ℝ x.2).comp (LinearMap.fst ℝ Space Space)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := φ.prod (φ.comp (T.acs x : Phase →ₗ[ℝ] Phase)))
      (by simp [Phase, Space]))
  obtain ⟨h1, h2⟩ := Prod.mk.inj (LinearMap.mem_ker.1 hv)
  have h1 : ⟪x.2, v.1⟫ = 0 := h1
  have h2 : ⟪x.2, (T.acs x v).1⟫ = 0 := h2
  have h3 := h.area_nonneg T hT x hx v
  rw [Target.area, h1, h2, mul_zero, mul_zero, sub_zero, zero_add] at h3
  exact nonneg_of_mul_nonneg_left h3 (h.liouvillePairing_pos T hT x hx v hv0)

/-- **The covectors of a cylinder grow if and only if its action is positive.** -/
theorem IsSetting.exists_exponent_pos (h : IsSetting 𝒯 L R V) (i : ι) :
    ∃ κ : ℝ, 0 < κ * V.action i ∧ ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map i (a * z) = scaleFibre (a ^ κ) (V.map i z) := by
  obtain ⟨κ, hκ0, hκ⟩ := h.exists_exponent i
  refine ⟨κ, lt_of_le_of_ne ?_ (mul_ne_zero hκ0 (h.action_ne_zero i)).symm, hκ⟩
  obtain ⟨T, hT, hu, hact⟩ := h.isBoundedCurve i
  rw [← hact 1 one_pos, Target.halfAction, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_nonneg Real.pi_pos.le fun t ht => ?_
  have hz := halfCircle_mem zero_le_one ht 0
  have hz0 : ((0 : ℝ) : ℂ) + (1 : ℝ) * Complex.exp (t * Complex.I) ≠ 0 := by simp
  have h1 := hu.fderivWithin_mul_I (h.isFamily.apply_apply T hT) ⟨hz0, hz⟩
    (((0 : ℝ) : ℂ) + (1 : ℝ) * Complex.exp (t * Complex.I))
  have hd := hu.contDiffOn.differentiableOn (by simp) _ ⟨hz0, hz⟩
  rw [inter_comm, differentiableWithinAt_inter (hu.isOpen.mem_nhds hz0)] at hd
  rw [fderivWithin_self (fun a ha => hκ a ha _ hz hz0) hd hz] at h1
  simp only [Complex.ofReal_zero, zero_add] at h1 hz hz0 ⊢
  set y := V.map i ((1 : ℝ) * Complex.exp (t * Complex.I)) with hy
  have hy0 : y ∈ punctured := hu.mapsTo ⟨hz0, hz⟩
  have h2 : ((0, κ • y.2) : Phase) = κ • (0, y.2) := by simp
  have h3 := h.isFamily.liouvillePairing_pos T hT y hy0 (0, y.2) fun h0 =>
    hy0 (congrArg Prod.snd h0)
  rw [liouvillePairing, inner_zero_right, sub_zero] at h3
  rw [Target.form, h1, h2, map_smul, Prod.smul_fst, real_inner_smul_right]
  have h4 := h.isFamily.weight_nonneg hT hy0
  have h5 : κ * (T.weight y * (κ * ⟪y.2, (T.acs y (0, y.2)).1⟫)) =
      κ ^ 2 * (T.weight y * ⟪y.2, (T.acs y (0, y.2)).1⟫) := by ring
  rw [h5]
  positivity

/-- **Lower discs are far below**: the factors of their covectors tend to infinity. -/
theorem StarLimit.tendsto_lowerFactor (h : IsSetting 𝒯 L R V) {k : ℕ} {T : ℕ → Target}
    {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι}
    (s : StarLimit 𝒯 L R V T a u c e) {i : Fin s.arity} (hi : i ∈ s.broken)
    (hc : 0 < V.action (s.chord i)) : Tendsto (fun n => s.lowerFactor n i) atTop atTop := by
  obtain ⟨κ, hκ, hV⟩ := h.exists_exponent_pos (s.chord i)
  exact s.tendstoStar.tendsto_factor s.isEndDisc hi (s.isEndDisc_lower i hi).2
    (pos_of_mul_pos_left hκ hc.le) hV
    (h.map_snd_ne_zero _ (by simp [upperHalf]) Complex.I_ne_zero)

end KnotContact.Compactness
