/-
Crossing numbers with left translates of a curve, and with the curve itself after a push.
-/
import Canon.Lemmas.FloerAnalysis.IND.Push
import Canon.Lemmas.FurtherNotions.TriangleChern.CrossingNumber
import Canon.Lemmas.FurtherNotions.TriangleChern.FlowCrossing
import Canon.Lemmas.SymmetricProduct.Count

/-!
# Left translates and pushes

Let a push of the surface follow a field that points to the left of a curve.  A short translate of
the curve to its left does not meet the points that a short backward push brings to its right.  So a
path of tuples, which may end on the curve, passes through the translate as often as the path pushed
backwards passes through the curve.

## Main results

* `FurtherNotions.TriangleChern.IsLeftTranslation.eventually_ne`: translates and backward pushes.
* `FurtherNotions.TriangleChern.IsLeftTranslation.exists_passNumber_eq`: the pass numbers agree.
-/

noncomputable section

open Set Filter Complex HeegaardFloer FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  SymmetricProductSpace
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherNotions.TriangleChern

/-- A function of `s`, `τ` and `t` whose derivatives in `s` and in `t` are to the left of the one in
`τ` has no zeros close by with `s` and `t` not negative and not both zero. -/
theorem eventually_eq_zero_of_hasFDerivAt {D : ℝ × ℝ × ℝ → ℂ} {L : ℝ × ℝ × ℝ →L[ℝ] ℂ} {θ : ℝ}
    (hD : HasFDerivAt D L (0, θ, 0)) (h0 : D (0, θ, 0) = 0)
    (h₁ : 0 < (conj (L (0, 1, 0)) * L (1, 0, 0)).im)
    (h₂ : 0 < (conj (L (0, 1, 0)) * L (0, 0, 1)).im) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), θ, (0 : ℝ)), 0 ≤ z.1 → 0 ≤ z.2.2 → D z = 0 → z.1 = 0 ∧ z.2.2 = 0 := by
  set v := L (0, 1, 0) with hv
  set w := L (1, 0, 0) with hw
  set w' := L (0, 0, 1) with hw'
  set κ := (conj v * w).im
  set κ' := (conj v * w').im
  set ρ := (conj v * w).re
  set ρ' := (conj v * w').re
  have hn : 0 < ‖v‖ := norm_pos_iff.2 fun h => h₁.ne' (by simp [κ, h])
  set R := 1 + |ρ| / κ + |ρ'| / κ' with hR
  have hR0 : 0 < R := by positivity
  set δ := min (κ / 2) (min (κ' / 2) (‖v‖ ^ 2 / (2 * R))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ₁ : δ ≤ κ / 2 := min_le_left _ _
  have hδ₂ : δ ≤ κ' / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ * R ≤ ‖v‖ ^ 2 / 2 := by
    have : δ ≤ ‖v‖ ^ 2 / (2 * R) := (min_le_right _ _).trans (min_le_right _ _)
    calc δ * R ≤ ‖v‖ ^ 2 / (2 * R) * R := mul_le_mul_of_nonneg_right this hR0.le
      _ = ‖v‖ ^ 2 / 2 := by field_simp
  filter_upwards [hD.isLittleO.def (c := δ / ‖v‖) (by positivity)] with z hz hs ht hDz
  set m := ‖z - (0, θ, 0)‖ with hm
  rw [hDz, h0, sub_zero, zero_sub, norm_neg] at hz
  have hL : conj v * L (z - (0, θ, 0)) =
      z.1 * (conj v * w) + ((z.2.1 - θ) * ‖v‖ ^ 2 : ℝ) + z.2.2 * (conj v * w') := by
    have e : z - (0, θ, 0) = z.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + (z.2.1 - θ) • (0, 1, 0) +
        z.2.2 • (0, 0, 1) := by ext <;> simp
    rw [e, map_add, map_add, map_smul, map_smul, map_smul, ← hv, ← hw, ← hw']
    simp only [real_smul, ofReal_mul, ofReal_pow, ← conj_mul']
    ring
  have hvL : ‖conj v * L (z - (0, θ, 0))‖ ≤ δ * m := by
    rw [norm_mul, norm_conj]
    calc ‖v‖ * ‖L (z - (0, θ, 0))‖ ≤ ‖v‖ * (δ / ‖v‖ * m) := by gcongr
      _ = δ * m := by field_simp
  have him := (le_abs_self _).trans ((abs_im_le_norm _).trans hvL)
  have hre := (abs_re_le_norm _).trans hvL
  rw [hL] at him hre
  simp only [add_im, add_re, im_ofReal_mul, re_ofReal_mul, ofReal_im, ofReal_re, add_zero]
    at him hre
  have hm0 : 0 ≤ m := norm_nonneg _
  have h₃ : κ * z.1 ≤ δ * m := by nlinarith [mul_nonneg ht h₂.le]
  have h₄ : κ' * z.2.2 ≤ δ * m := by nlinarith [mul_nonneg hs h₁.le]
  have h₅ : z.1 ≤ m / 2 := le_of_mul_le_mul_left (by nlinarith : κ * z.1 ≤ κ * (m / 2)) h₁
  have h₆ : z.2.2 ≤ m / 2 := le_of_mul_le_mul_left (by nlinarith : κ' * z.2.2 ≤ κ' * (m / 2)) h₂
  have h₇ : |z.2.1 - θ| ≤ m / 2 := by
    have e₁ : z.1 * |ρ| ≤ δ * m * (|ρ| / κ) := by
      rw [mul_div_assoc', le_div_iff₀ h₁]
      nlinarith [abs_nonneg ρ]
    have e₂ : z.2.2 * |ρ'| ≤ δ * m * (|ρ'| / κ') := by
      rw [mul_div_assoc', le_div_iff₀ h₂]
      nlinarith [abs_nonneg ρ']
    have e₃ : |(z.2.1 - θ) * ‖v‖ ^ 2| ≤ δ * m + z.1 * |ρ| + z.2.2 * |ρ'| := by
      have a₁ := abs_le.1 hre
      have a₂ : |z.1 * ρ| ≤ z.1 * |ρ| := by rw [abs_mul, abs_of_nonneg hs]
      have a₃ : |z.2.2 * ρ'| ≤ z.2.2 * |ρ'| := by rw [abs_mul, abs_of_nonneg ht]
      have a₄ := abs_le.1 a₂
      have a₅ := abs_le.1 a₃
      exact abs_le.2 ⟨by linarith [a₁.1, a₄.2, a₅.2], by linarith [a₁.2, a₄.1, a₅.1]⟩
    rw [abs_mul, abs_of_pos (pow_pos hn 2)] at e₃
    have e₄ : δ * m * R = δ * m + δ * m * (|ρ| / κ) + δ * m * (|ρ'| / κ') := by rw [hR]; ring
    refine le_of_mul_le_mul_right (?_ : _ ≤ m / 2 * ‖v‖ ^ 2) (pow_pos hn 2)
    nlinarith
  have hmm : m ≤ m / 2 := by
    refine hm.le.trans (norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩)
    · simpa [abs_of_nonneg hs] using h₅
    · simpa using h₇
    · simpa [abs_of_nonneg ht] using h₆
  exact ⟨by linarith, by linarith⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {γ : Circle → S}
  {Γ : ℝ → Circle → S} {Φ : ℝ → S → S} {V : S → ℂ}

/-- The derivative of a translation along the curve is the velocity of the curve. -/
theorem IsLeftTranslation.apply_eq_velocity (hΓ : IsLeftTranslation γ Γ) {θ : ℝ}
    {L : ℝ × ℝ →L[ℝ] ℂ} (hL : HasFDerivAt (fun z : ℝ × ℝ => chartAt ℂ (γ (Circle.exp θ))
      (Γ z.1 (Circle.exp z.2))) L (0, θ)) : L (0, 1) = velocity γ (Circle.exp θ) := by
  have h₁ : HasDerivAt (fun φ : ℝ => ((0 : ℝ), θ + φ)) (0, 1) 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_id (0 : ℝ)).const_add θ)
  have h₂ := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hL) h₁
  rw [velocity]
  refine (h₂.congr_of_eventuallyEq (.of_forall fun φ => ?_)).deriv.symm
  simp [hΓ.apply_zero, Circle.exp_add]

variable [RiemannSurface S]

/-- **Translates and backward pushes** of a point do not meet at small times. -/
theorem IsLeftTranslation.eventually_ne (hΓ : IsLeftTranslation γ Γ) (hΦ : IsPush Φ V)
    (hV : ∀ u, 0 < (conj (velocity γ u) * V (γ u)).im) (p : S) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, 0 ≤ z.1 → 0 ≤ z.2 → (z.1 ≠ 0 ∨ z.2 ≠ 0) → ∀ u, Γ z.1 u ≠ Φ (-z.2) p := by
  have hloc : ∀ u ∈ (univ : Set Circle), ∀ᶠ q : (ℝ × ℝ) × Circle in 𝓝 (0, u), 0 ≤ q.1.1 →
      0 ≤ q.1.2 → (q.1.1 ≠ 0 ∨ q.1.2 ≠ 0) → Γ q.1.1 q.2 ≠ Φ (-q.1.2) p := by
    rintro u -
    by_cases hu : γ u = p
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      subst hu
      obtain ⟨L, hL, hpos⟩ := hΓ.exists_left θ
      have hvel := hΓ.apply_eq_velocity hL
      set p := γ (Circle.exp θ)
      have h₁ : HasFDerivAt (fun z : ℝ × ℝ × ℝ => chartAt ℂ p (Γ z.1 (Circle.exp z.2.1)))
          (L.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) (0, θ, 0) :=
        HasFDerivAt.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (0, θ, 0) hL
          ((hasFDerivAt_fst).prodMk (hasFDerivAt_fst.comp _ hasFDerivAt_snd))
      have h₂ : HasFDerivAt (fun z : ℝ × ℝ × ℝ => chartAt ℂ p (Φ (-z.2.2) p))
          (-(((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (V p))) (0, θ, 0) := by
        have h₃ : HasFDerivAt (fun z : ℝ × ℝ × ℝ => -z.2.2) (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (0, θ, 0) :=
          (hasFDerivAt_snd.comp _ hasFDerivAt_snd).neg
        refine (HasFDerivAt.comp (g := fun t => chartAt ℂ p (Φ t p)) (0, θ, 0)
          (by simpa using (hasDerivAt_push hΦ p).hasFDerivAt) h₃).congr_fderiv ?_
        ext <;> simp
      have key := eventually_eq_zero_of_hasFDerivAt (h₁.sub h₂)
        (by simp [hΓ.apply_zero, hΦ.apply_zero, p]) (by simpa using hpos)
        (by simpa [hvel, Prod.mk_zero_zero] using hV (Circle.exp θ))
      have hev : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 (0, θ), 0 ≤ q.1.1 → 0 ≤ q.1.2 →
          (q.1.1 ≠ 0 ∨ q.1.2 ≠ 0) → Γ q.1.1 (Circle.exp q.2) ≠ Φ (-q.1.2) p := by
        have hc : Tendsto (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2, q.1.2)) (𝓝 (0, θ)) (𝓝 (0, θ, 0)) :=
          (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2, q.1.2)).tendsto _
        filter_upwards [hc.eventually key] with q hq h₁ h₂ h₃ e
        obtain ⟨e₁, e₂⟩ := hq h₁ h₂ (by simp [e])
        exact h₃.elim (fun h => h e₁) fun h => h e₂
      rw [nhds_prod_eq, ← isLocalHomeomorph_circleExp.map_nhds_eq θ, ← map_id (f := 𝓝 (0 : ℝ × ℝ)),
        prod_map_map_eq, eventually_map, ← nhds_prod_eq]
      exact hev
    · have h₁ : Continuous fun q : (ℝ × ℝ) × Circle => Γ q.1.1 q.2 :=
        hΓ.continuous.comp (f := fun q : (ℝ × ℝ) × Circle => (q.1.1, q.2)) (by fun_prop)
      have h₂ : Continuous fun q : (ℝ × ℝ) × Circle => Φ (-q.1.2) p :=
        hΦ.continuous.comp (f := fun q : (ℝ × ℝ) × Circle => (-q.1.2, p)) (by fun_prop)
      filter_upwards [(isOpen_ne_fun h₁ h₂).mem_nhds (x := ((0 : ℝ × ℝ), u)) (by
        simpa [hΓ.apply_zero, hΦ.apply_zero] using hu)] with q hq _ _ _ using hq
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun (z : ℝ × ℝ) (u : Circle) => 0 ≤ z.1 → 0 ≤ z.2 → (z.1 ≠ 0 ∨ z.2 ≠ 0) →
      Γ z.1 u ≠ Φ (-z.2) p) hloc] with z hz h₁ h₂ h₃ u using hz u trivial h₁ h₂ h₃

omit [RiemannSurface S] in
/-- A push moves tuples continuously. -/
theorem continuous_map_push (hΦ : IsPush Φ V) {d : ℕ} :
    Continuous fun z : ℝ × SymmetricProductSpace S d => map (Φ z.1) z.2 :=
  continuous_iff_continuousAt.2 fun z => by
    rw [ContinuousAt, nhds_prod_eq]
    exact tendsto_map (f := Φ) fun x _ => nhds_prod_eq (x := z.1) (y := x) ▸
      hΦ.continuous.tendsto (z.1, x)

variable [Nonempty S] {d : ℕ}

/-- **Translates and pushes**: a path of tuples passes through short left translates of a curve as
often as the path, pushed shortly to the right, passes through the curve. -/
theorem IsLeftTranslation.exists_passNumber_eq (hΓ : IsLeftTranslation γ Γ) (hΦ : IsPush Φ V)
    (hV : ∀ u, 0 < (conj (velocity γ u) * V (γ u)).im) {T : ℝ → SymmetricProductSpace S d}
    (hT : Continuous T) : ∃ ε > 0, ∀ s ∈ Ioo 0 ε, ∀ t ∈ Ioo 0 ε,
      passNumber T (fun _ => loopAt (Γ s) 0) =
        passNumber (fun x => map (Φ (-t)) (T x)) fun _ => loopAt γ 0 := by
  have hoff : ∀ A : SymmetricProductSpace S d, ∀ᶠ z : ℝ × ℝ in 𝓝 0, 0 ≤ z.1 → 0 ≤ z.2 →
      (z.1 ≠ 0 ∨ z.2 ≠ 0) → ∀ u, Γ z.1 u ∉ points (map (Φ (-z.2)) A) := fun A => by
    have h := (eventually_all_finite (points A).finite_toSet).2
      fun p _ => hΓ.eventually_ne hΦ hV p
    filter_upwards [h] with z hz h₁ h₂ h₃ u hu
    rw [points_map, Multiset.mem_map] at hu
    obtain ⟨p, hp, e⟩ := hu
    exact hz p hp h₁ h₂ h₃ u e.symm
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 ((hoff (T 0)).and (hoff (T 1)))
  refine ⟨ε, hε, fun s hs t ht => ?_⟩
  have hz : ∀ r ∈ Icc (0 : ℝ) 1, (∀ u, Γ ((1 - r) * s) u ∉ points (map (Φ (-(r * t))) (T 0))) ∧
      ∀ u, Γ ((1 - r) * s) u ∉ points (map (Φ (-(r * t))) (T 1)) := fun r hr => by
    have h₁ : 0 ≤ (1 - r) * s := mul_nonneg (sub_nonneg.2 hr.2) hs.1.le
    have h₂ : 0 ≤ r * t := mul_nonneg hr.1 ht.1.le
    have h₃ : (1 - r) * s ≠ 0 ∨ r * t ≠ 0 := by
      by_contra! h'
      have e₁ := (mul_eq_zero.1 h'.1).resolve_right hs.1.ne'
      have e₂ := (mul_eq_zero.1 h'.2).resolve_right ht.1.ne'
      linarith
    have hd : dist ((1 - r) * s, r * t) (0 : ℝ × ℝ) < ε := by
      rw [dist_zero_right, Prod.norm_def, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂]
      exact max_lt (by nlinarith [hs.2, hs.1, hr.1, hr.2]) (by nlinarith [ht.1, ht.2, hr.1, hr.2])
    exact ⟨(h hd).1 h₁ h₂ h₃, (h hd).2 h₁ h₂ h₃⟩
  have hfam : IsClosedFamily (Icc 0 1 ×ˢ Icc 0 1) (fun z : ℝ × ℝ => map (Φ (-(z.2 * t))) (T z.1))
      fun z => loopAt (Γ ((1 - z.2) * s)) 0 :=
    ⟨((continuous_map_push hΦ).comp (f := fun z : ℝ × ℝ => (-(z.2 * t), T z.1))
        (by fun_prop)).continuousOn,
      (hΓ.continuous.comp (f := fun a : (ℝ × ℝ) × ℝ => ((1 - a.1.2) * s,
        Circle.exp (0 + a.2 * (2 * π)))) (by fun_prop)).continuousOn, fun _ _ => loopAt_zero_eq _ 0⟩
  have key := passNumber_eq_of_homotopy hfam (fun r hr t _ => (hz r hr).1 _)
    fun r hr t _ => (hz r hr).2 _
  have h0 : ∀ A : SymmetricProductSpace S d, map (Φ 0) A = A := fun A =>
    (map_congr fun p _ => hΦ.apply_zero p).trans (map_id' A)
  simpa [hΓ.apply_zero, h0] using key

end FurtherNotions.TriangleChern

end
