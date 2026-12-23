/-
Quadratic differentials of a surface of genus two as traces of products of twisted forms.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Rotation
import Canon.Lemmas.FurtherNotions.HitchinOperator.SignForms
import Canon.Lemmas.FurtherNotions.HitchinOperator.WronskianQuotient

/-!
# Traces of products of twisted forms

On a closed surface of genus two every non-trivial character with values `±1` of the surface group
has one holomorphic one-form, up to a factor.  The squares of these forms are quadratic
differentials, and traces of products of forms twisted by representations onto the quaternion group.
Three of them are linearly independent: let the signs of `φ₂` be the products of those of `φ₀` and
`φ₁`; if the squares of `φ₂`, `φ₃` and `φ₄` were combinations of those of `φ₀` and `φ₁`, then the
Wronskian of `φ₀` and `φ₁` would be a multiple of `φ₂ φ₃²` and one of `φ₂ φ₄²`.

## Main results

* `FurtherNotions.HitchinOperator.exists_forall_eq_zero`: three squares are independent.
* `FurtherNotions.HitchinOperator.exists_linearIndependent_trace`
-/

open FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open FurtherNotions.HitchinFormula Set
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {Γ : Type*} [Group Γ] {a b : ℂ}

/-- A holomorphic one-form on the half-plane that is not zero and that the group multiplies by the
signs `ε`. -/
structure IsSignForm (ι : Γ →* SL(2, ℝ)) (ε : Γ →* ℤˣ) (φ : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ φ upperHalfPlaneSet
  apply_moebius : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
    φ (moebius (ι γ) z) = (ε γ : ℤ) * automorphyFactor (ι γ) z ^ 2 * φ z
  exists_ne_zero : ∃ z ∈ upperHalfPlaneSet, φ z ≠ 0

namespace IsSignForm

variable {ι : Γ →* SL(2, ℝ)} {ε δ : Γ →* ℤˣ} {φ ψ : ℂ → ℂ}

/-- **The squares of forms with different signs are independent.** -/
theorem eq_zero_of_sq (hφ : IsSignForm ι ε φ) (hψ : IsSignForm ι δ ψ) (hne : ε ≠ δ)
    (h : ∀ z ∈ upperHalfPlaneSet, a * φ z ^ 2 + b * ψ z ^ 2 = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨w, hw, hψw⟩ := hψ.exists_ne_zero
  have ha : a = 0 := by
    by_contra ha
    obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (-b / a) two_pos
    have h1 : ∀ z ∈ upperHalfPlaneSet, (φ z - k * ψ z) * (φ z + k * ψ z) = 0 := fun z hz => by
      have e : a * k ^ 2 = -b := by rw [hk, mul_div_cancel₀ _ ha]
      refine (mul_eq_zero.1 (?_ : a * _ = 0)).resolve_left ha
      linear_combination h z hz - ψ z ^ 2 * e
    obtain ⟨l, hl⟩ : ∃ l : ℂ, ∀ z ∈ upperHalfPlaneSet, φ z = l * ψ z := by
      rcases Szego.eq_zero_or_of_mul (hφ.differentiableOn.sub (hψ.differentiableOn.const_mul k))
        (hφ.differentiableOn.add (hψ.differentiableOn.const_mul k)) h1 with h2 | h2
      · exact ⟨k, fun z hz => sub_eq_zero.1 (h2 z hz)⟩
      · exact ⟨-k, fun z hz => by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left (h2 z hz)⟩
    obtain ⟨z, hz, hφz⟩ := hφ.exists_ne_zero
    refine hne (MonoidHom.ext fun γ => Units.ext ?_)
    have h2 := hl _ (moebius_mem (ι γ) hz)
    rw [hφ.apply_moebius γ z hz, hψ.apply_moebius γ z hz, mul_left_comm, ← hl z hz] at h2
    have h3 := mul_right_cancel₀ (pow_ne_zero 2 (automorphyFactor_ne_zero (ι γ) hz))
      (mul_right_cancel₀ hφz h2)
    exact_mod_cast h3
  refine ⟨ha, (mul_eq_zero.1 (?_ : b * ψ w ^ 2 = 0)).resolve_right (pow_ne_zero 2 hψw)⟩
  simpa [ha] using h w hw

/-- The derivative of a form under the group. -/
theorem deriv_moebius (hφ : IsSignForm ι ε φ) (γ : Γ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    deriv φ (moebius (ι γ) z) = (ε γ : ℤ) * automorphyFactor (ι γ) z ^ 3 *
      (2 * (ι γ).1 1 0 * φ z + automorphyFactor (ι γ) z * deriv φ z) := by
  have hU := isOpen_upperHalfPlaneSet
  have h0 := automorphyFactor_ne_zero (ι γ) hz
  have hd : ∀ z ∈ upperHalfPlaneSet, HasDerivAt φ (deriv φ z) z := fun z hz =>
    (hφ.differentiableOn.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have h1 : HasDerivAt (φ ∘ moebius (ι γ)) (deriv φ (moebius (ι γ) z) *
      (automorphyFactor (ι γ) z ^ 2)⁻¹) z :=
    (hd _ (moebius_mem (ι γ) hz)).comp z (hasDerivAt_moebius (ι γ) hz)
  have h2 : HasDerivAt (automorphyFactor (ι γ)) ((ι γ).1 1 0) z :=
    (((hasDerivAt_id z).const_mul ((ι γ).1 1 0 : ℂ)).add_const _).congr_deriv (mul_one _)
  have h3 := ((h2.pow 2).const_mul ((ε γ : ℤ) : ℂ)).mul (hd z hz)
  have h4 := (h1.congr_of_eventuallyEq ((hU.eventually_mem hz).mono fun w hw =>
    (hφ.apply_moebius γ w hw).symm)).unique h3
  rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 2 h0)] at h4
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply] at h4
  rw [h4]
  ring

end IsSignForm

variable {ι : Γ →* SL(2, ℝ)} {ε : Fin 5 → Γ →* ℤˣ} {φ : Fin 5 → ℂ → ℂ}

/-- **Three squares are independent.** -/
theorem exists_forall_eq_zero (h : IsProperCocompact ι) {J : Type*} [Fintype J]
    (hJ : Fintype.card J ≤ 4) {X : J → Γ} (hX : Subgroup.closure (range X) = ⊤)
    (hφ : ∀ k, IsSignForm ι (ε k) (φ k)) (hε : Function.Injective ε) (h2 : ε 2 = ε 0 * ε 1)
    (h3 : ε 3 ≠ 1) (h4 : ε 4 ≠ 1) :
    ∃ k, ∀ a b c : ℂ, (∀ z ∈ upperHalfPlaneSet,
      a * φ 0 z ^ 2 + b * φ 1 z ^ 2 + c * φ k z ^ 2 = 0) → a = 0 ∧ b = 0 ∧ c = 0 := by
  by_contra! hn
  have hsq : ∀ {k l}, k ≠ l → ∀ {a b : ℂ}, (∀ z ∈ upperHalfPlaneSet,
      a * φ k z ^ 2 + b * φ l z ^ 2 = 0) → a = 0 ∧ b = 0 := fun hkl _ _ h =>
    (hφ _).eq_zero_of_sq (hφ _) (hε.ne hkl) h
  have hrel : ∀ k, k ≠ 0 → k ≠ 1 → ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ z ∈ upperHalfPlaneSet,
      φ k z ^ 2 = a * φ 0 z ^ 2 + b * φ 1 z ^ 2 := fun k hk0 hk1 => by
    obtain ⟨a, b, c, hz, hne⟩ := hn k
    have hc : c ≠ 0 := fun hc => by
      obtain ⟨ha, hb⟩ := hsq (k := 0) (l := 1) (by decide) (a := a) (b := b) fun z hz' => by
        simpa [hc] using hz z hz'
      exact hne ha hb hc
    refine ⟨-a / c, -b / c, fun ha => ?_, fun hb => ?_, fun z hz' => ?_⟩
    · rw [div_eq_zero_iff, neg_eq_zero, or_iff_left hc] at ha
      exact hc (hsq hk1.symm (a := b) (b := c) fun z hz' => by simpa [ha] using hz z hz').2
    · rw [div_eq_zero_iff, neg_eq_zero, or_iff_left hc] at hb
      exact hc (hsq hk0.symm (a := a) (b := c) fun z hz' => by simpa [hb] using hz z hz').2
    · field_simp
      linear_combination hz z hz'
  have hd := fun k => (hφ k).differentiableOn
  have hne : ∀ k, ¬∀ z ∈ upperHalfPlaneSet, φ k z = 0 := fun k h0 => by
    obtain ⟨z, hz, hne⟩ := (hφ k).exists_ne_zero
    exact hne (h0 z hz)
  obtain ⟨a, b, ha, hb, hab⟩ := hrel 2 (by decide) (by decide)
  have key : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → ε k ≠ 1 → ∃ c : ℂ, ∀ z ∈ upperHalfPlaneSet,
      φ 0 z * deriv (φ 1) z - deriv (φ 0) z * φ 1 z = φ 2 z * (c * φ k z ^ 2) :=
    fun k hk0 hk1 hk2 hk => by
      obtain ⟨c, d, hc, hd', hcd⟩ := hrel k hk0 hk1
      have hD : a * d ≠ b * c := fun hD => hb (neg_eq_zero.1 (hsq hk2.symm (a := d) (b := -b)
        fun z hz => by rw [hab z hz, hcd z hz]; linear_combination φ 0 z ^ 2 * hD).2)
      obtain ⟨F, hF, hF'⟩ := exists_wronskian_eq_mul (hd 0) (hd 1) (hd 2) (hd k)
        (hφ 0).exists_ne_zero (hφ 1).exists_ne_zero (hφ 2).exists_ne_zero (hφ k).exists_ne_zero
        ha hb hc hd' hD hab hcd
      have hFε : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
          F (moebius (ι γ) z) = (ε k γ : ℤ) * automorphyFactor (ι γ) z ^ 2 * F z := fun γ => by
        have hj : Differentiable ℂ (automorphyFactor (ι γ)) := by
          unfold automorphyFactor
          fun_prop
        have h5 := Szego.eq_zero_or_of_mul ((hd 2).mul (hd k)) ((hF.comp
          (differentiableOn_halfPlane_moebius (ι γ)) fun z hz => moebius_mem _ hz).sub
            (((hj.differentiableOn.pow 2).const_mul ((ε k γ : ℤ) : ℂ)).mul hF)) fun z hz => ?_
        · refine fun z hz => sub_eq_zero.1 ((h5.resolve_left fun h6 => ?_) z hz)
          exact (Szego.eq_zero_or_of_mul (hd 2) (hd k) h6).elim (hne 2) (hne k)
        have h6 := hF' _ (moebius_mem (ι γ) hz)
        rw [(hφ 0).deriv_moebius γ hz, (hφ 1).deriv_moebius γ hz, (hφ 0).apply_moebius γ z hz,
          (hφ 1).apply_moebius γ z hz, (hφ 2).apply_moebius γ z hz, (hφ k).apply_moebius γ z hz,
          h2, MonoidHom.mul_apply] at h6
        have hsq' : ∀ u : ℤˣ, ((u : ℤ) : ℂ) ^ 2 = 1 := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl <;> simp
        have e0 := hsq' (ε 0 γ)
        have e1 := hsq' (ε 1 γ)
        have ek := hsq' (ε k γ)
        have e := hF' z hz
        have hj0 := pow_ne_zero 4 (automorphyFactor_ne_zero (ι γ) hz)
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Function.comp_apply]
        push_cast at h6
        generalize automorphyFactor (ι γ) z = j at *
        generalize ((ε 0 γ : ℤ) : ℂ) = s₀ at *
        generalize ((ε 1 γ : ℤ) : ℂ) = s₁ at *
        generalize ((ε k γ : ℤ) : ℂ) = s at *
        refine (mul_eq_zero.1 (?_ : j ^ 4 * _ = 0)).resolve_left hj0
        linear_combination -(s₀ * s₁ * s) * h6 + s * j ^ 6 * e -
          j ^ 4 * φ 2 z * φ k z * F (moebius (ι γ) z) * (s₁ ^ 2 * s ^ 2 * e0 + s ^ 2 * e1 + ek) +
          s * j ^ 6 * (φ 0 z * deriv (φ 1) z - deriv (φ 0) z * φ 1 z) * (s₁ ^ 2 * e0 + e1)
      obtain ⟨x, y, hxy, h0⟩ := Szego.exists_add_eq_zero h hJ hX hk (hd k) (hφ k).apply_moebius hF
        hFε
      have hy : y ≠ 0 := fun hy => by
        have hx : x ≠ 0 := fun hx => hxy (by rw [hx, hy]; rfl)
        exact hne k fun z hz => by simpa [hx, hy] using h0 z hz
      refine ⟨-x / y, fun z hz => ?_⟩
      rw [hF' z hz]
      field_simp
      linear_combination φ 2 z * φ k z * h0 z hz
  obtain ⟨c, hc⟩ := key 3 (by decide) (by decide) (by decide) h3
  obtain ⟨d, hd'⟩ := key 4 (by decide) (by decide) (by decide) h4
  have h5 := (Szego.eq_zero_or_of_mul (hd 2) ((((hd 3).pow 2).const_mul c).sub
    (((hd 4).pow 2).const_mul d)) fun z hz => by
      simp only [Pi.sub_apply, Pi.pow_apply]
      linear_combination hd' z hz - hc z hz).resolve_left (hne 2)
  have hc0 : c = 0 := (hsq (k := 3) (l := 4) (by decide) (a := c) (b := -d) fun z hz => by
    have h6 := h5 z hz
    simp only [Pi.sub_apply, Pi.pow_apply] at h6
    linear_combination h6).1
  obtain ⟨k, hk⟩ := exists_eq_mul_of_wronskian (hd 0) (hd 1) (hφ 0).exists_ne_zero fun z hz => by
    rw [hc z hz, hc0, zero_mul, mul_zero]
  exact one_ne_zero (hsq (k := 1) (l := 0) (by decide) (a := 1) (b := -k ^ 2) fun z hz => by
    rw [hk z hz]
    ring).1

/-- **Three independent quadratic differentials** of a surface of genus two are traces of products
of twisted forms. -/
theorem exists_linearIndependent_trace {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) : ∃ p : Fin 3 → quadraticDifferentials (markingHom h),
      LinearIndependent ℂ p ∧ ∀ k, ∃ (ρ : IrreducibleRep 2 2 0)
        (f f' : ℂ → Matrix (Fin 2) (Fin 2) ℂ), IsAdjointDifferential h ρ f ∧
          IsAdjointDifferential h ρ f' ∧
            ∀ z ∈ upperHalfPlaneSet, (p k).1 z = (f z * f' z).trace := by
  let J : Fin 5 → Fin 2 → Fin 2 := ![0, 0, 0, ![0, 1], ![0, 1]]
  let a : Fin 5 → Fin 3 := ![0, 1, 2, 0, 2]
  let s (k : Fin 5) (x : Fin 2 × Fin 2) : ℤˣ :=
    if x.2 = J k x.1 ∧ a k ≠ x.1.castSucc then -1 else 1
  choose ε φ ρ hε hd hm hne hφ using fun k => exists_signForm hh (J k) (a k)
  have hε' : ∀ k x, ε k (PresentedGroup.of x) = s k x := hε
  have h1 : Function.Injective ε := fun k l hkl => by
    have h1 : ∀ k l, s k = s l → k = l := by decide
    exact h1 k l (funext fun x => by rw [← hε', ← hε', hkl])
  have h2 : ε 2 = ε 0 * ε 1 := by
    have h2 : ∀ x, s 2 x = s 0 x * s 1 x := by decide
    exact PresentedGroup.ext fun x => by rw [MonoidHom.mul_apply, hε', hε', hε', h2]
  have h3 : ∀ k, s k (1, 1) ≠ 1 → ε k ≠ 1 := fun k hk h0 =>
    hk (by rw [← hε', h0, MonoidHom.one_apply])
  obtain ⟨k, hk⟩ := exists_forall_eq_zero (isProperCocompact_markingHom le_rfl hh) (by simp)
    (PresentedGroup.closure_range_of _) (fun k => ⟨hd k, hm k, hne k⟩) h1 h2 (h3 3 (by decide))
    (h3 4 (by decide))
  have hp : ∀ l, ∃ q : quadraticDifferentials (markingHom h), ∀ z ∈ upperHalfPlaneSet,
      q.1 z = (φ l z • quaternionUnit (a l) * φ l z • quaternionUnit (a l)).trace := fun l =>
    ⟨⟨_, indicator_mem_quadraticDifferentials le_rfl hh (hφ l) (hφ l)⟩, fun z hz =>
      indicator_of_mem hz fun z =>
        (φ l z • quaternionUnit (a l) * φ l z • quaternionUnit (a l)).trace⟩
  choose q hq using hp
  have hq' : ∀ l, ∀ z ∈ upperHalfPlaneSet, (q l).1 z = -2 * φ l z ^ 2 := fun l z hz => by
    rw [hq l z hz, smul_mul_smul_comm, quaternionUnit_mul_self, Matrix.trace_smul]
    simp
    ring
  refine ⟨![q 0, q 1, q k], Fintype.linearIndependent_iff.2 fun c hc => ?_, fun i => ?_⟩
  · obtain ⟨c0, c1, c2⟩ := hk (c 0) (c 1) (c 2) fun z hz => by
      have h4 : c 0 * (q 0).1 z + c 1 * (q 1).1 z + c 2 * (q k).1 z = 0 := by
        simpa [Fin.sum_univ_three] using congrFun (congrArg Subtype.val hc) z
      rw [hq' 0 z hz, hq' 1 z hz, hq' k z hz] at h4
      linear_combination -2⁻¹ * h4
    intro i
    fin_cases i <;> assumption
  · fin_cases i
    exacts [⟨_, _, _, hφ 0, hφ 0, hq 0⟩, ⟨_, _, _, hφ 1, hφ 1, hq 1⟩, ⟨_, _, _, hφ k, hφ k, hq k⟩]

end FurtherNotions.HitchinOperator
