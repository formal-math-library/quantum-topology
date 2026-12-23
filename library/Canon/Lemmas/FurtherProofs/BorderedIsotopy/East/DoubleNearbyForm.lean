/-
Double sheets of twisted curves near a join or shuffle in normal form.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNearbyForm
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleSequence

/-!
# Double sheets of twisted curves near a merged pair

Late double sheets whose values on a semicircle tend to those of a merged pair have its exponents
and the form of a function of pairs.

## Main results

* `BorderedFloer.Isotopy.East.exists_pair_form`: the normal form.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Metric HeegaardFloer SectorPuncture FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East

open Strips Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (X n)] {J : H.StructureFamily}
  {x y : ℕ → H.Generator} {ρs : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : ∀ n, Set (X n)} {u : ∀ n, X n → H.Surface} {v : ∀ n, X n → ℂ}

/-- **The normal form of late double sheets**: if on both sheets the values on a semicircle tend
to exponentials with the arguments of `A`, `L`, `Rt`, `Lo` at the ends, late sheets have these
exponents and are functions of pairs. -/
theorem exists_pair_form
    (hc : ∀ n, IsSimpleCurve H J (x n) (y n) (ρs n) (Pm n) (Pp n) (E n) (u n) (v n))
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    {tn p q : ℕ → ℝ} {R r ρ ρ₀ : ℝ} {τ : ∀ n, ℂ → X n}
    (hτ : ∀ᶠ n in atTop, IsDoubleSheet (Pm n) (Pp n) (v n) (tn n) R (p n) (q n) (τ n))
    (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ < ρ) (hρr : ρ < r) (hrR : 3 * r ≤ R) (hR : R ≤ 1)
    (hnear : ∀ᶠ n in atTop, ∀ z ∈ annulus (p n * q n / r) r ∩ {z : ℂ | 0 ≤ z.im},
      u n (τ n z) ∈ V ∩ H.endChart.source)
    (hheight : ∀ᶠ n in atTop, ∀ s : ℝ, p n * q n / r < |s| → |s| < r → τ n s ∈ E n →
      s = p n ∨ s = -q n)
    {A L Rt Lo : ℝ} (hL : 0 < L ∧ L < 2) {W : Bool → ℂ → ℂ}
    (hW : ∀ k, ContinuousOn (W k) (sphere (0 : ℂ) ρ₀ ∩ {z | 0 ≤ z.im}))
    (hout : (W true ρ₀).im = A ∧ (W true ((-ρ₀ : ℝ) : ℂ)).im = A + (L + Rt - Lo) * π)
    (hin : (W false ρ₀).im = A + (L - Lo) * π ∧ (W false ((-ρ₀ : ℝ) : ℂ)).im = A + L * π)
    (hlim : ∀ k, ∀ z ∈ sphere (0 : ℂ) ρ₀ ∩ {z : ℂ | 0 ≤ z.im},
      Tendsto (fun a : ℕ × ℂ =>
          H.endChart (u a.1 (τ a.1 (sheetRoot (p a.1) (q a.1) k a.2))))
        (atTop ×ˢ 𝓝[sphere (0 : ℂ) ρ₀ ∩ {z | 0 ≤ z.im}] z) (𝓝 (Complex.exp (W k z)))) :
    ∀ᶠ n in atTop, τ n (p n) ∈ E n ∧ (τ n (-q n : ℝ) ∈ E n ↔ Rt ≠ 0) ∧
      ∃ η₁ η₂ : ℂ → ℂ, DifferentiableOn ℂ η₁ (ball 0 ρ) ∧ DifferentiableOn ℂ η₂ (ball 0 ρ) ∧
        η₁ 0 = η₂ 0 ∧
        (∀ w ∈ ball (0 : ℂ) ρ, η₁ (conj w) = conj (η₁ w) ∧ η₂ (conj w) = conj (η₂ w)) ∧
        ∀ z : ℂ, 0 ≤ z.im → z ≠ 0 → z ≠ p n → z ≠ ((-q n : ℝ) : ℂ) →
          ‖doubleCover (p n) (q n) z‖ < ρ →
          H.endChart (u n (τ n z)) = Complex.exp ((A : ℂ) * Complex.I +
            doubleLog (p n) (q n) L Rt Lo z + pairFunction η₁ η₂ (p n) (q n) z) := by
  classical
  have hr : 0 < r := by linarith
  set S : Set ℂ := sphere (0 : ℂ) ρ₀ ∩ {z | 0 ≤ z.im} with hSdef
  obtain ⟨hSc, hSp⟩ := isCompact_isPreconnected_semicircle hρ₀.le
  have hreal : ∀ s : ℝ, |s| = ρ₀ → (s : ℂ) ∈ S := fun s hs =>
    ⟨by simpa using hs, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
  have hxS := hreal ρ₀ (abs_of_pos hρ₀)
  have hyS := hreal (-ρ₀) (by rw [abs_neg, abs_of_pos hρ₀])
  -- late indices
  have hlate : ∀ᶠ n in atTop, (0 < p n ∧ 0 < q n) ∧ p n < ρ₀ / 8 ∧ q n < ρ₀ / 8 ∧
      2 * r + |q n - p n| ≤ R ∧ p n + q n + p n * q n / r ≤ r - ρ := by
    have h1 : Tendsto (fun n => |q n - p n|) atTop (𝓝 0) := by simpa using (hq.sub hp).abs
    have h2 : Tendsto (fun n => p n + q n + p n * q n / r) atTop (𝓝 0) := by
      simpa using (hp.add hq).add ((hp.mul hq).div_const r)
    filter_upwards [hτ, hp.eventually (gt_mem_nhds (show 0 < ρ₀ / 8 by linarith)),
      hq.eventually (gt_mem_nhds (show 0 < ρ₀ / 8 by linarith)),
      h1.eventually (gt_mem_nhds hr), h2.eventually (gt_mem_nhds (show 0 < r - ρ by linarith))]
      with n h3 h4 h5 h6 h7
    exact ⟨h3.pos, h4, h5, by linarith, h7.le⟩
  -- the normal form of each
  have hex : ∀ n, ∃ (o₁ o₂ : Option (Fin (4 * k) × Fin (4 * k))) (θ γ : ℝ) (G : ℂ → ℂ),
      IsDoubleSheet (Pm n) (Pp n) (v n) (tn n) R (p n) (q n) (τ n) →
      ((p n < r ∧ q n < r) ∧ 2 * r + |q n - p n| ≤ R) →
      (∀ z ∈ annulus (p n * q n / r) r ∩ {z : ℂ | 0 ≤ z.im},
        u n (τ n z) ∈ V ∩ H.endChart.source) →
      (∀ s : ℝ, p n * q n / r < |s| → |s| < r → τ n s ∈ E n → s = p n ∨ s = -q n) →
      ((τ n (p n) ∈ E n ↔ o₁.isSome) ∧ ∀ e ∈ o₁, e.1 < e.2) ∧
      ((τ n (-q n : ℝ) ∈ E n ↔ o₂.isSome) ∧ ∀ e ∈ o₂, e.1 < e.2) ∧
      (DifferentiableOn ℂ G (annulus (p n * q n / r) r) ∧
        ∀ z ∈ annulus (p n * q n / r) r, G (conj z) = conj (G z)) ∧
      (∀ z ∈ annulus (p n * q n / r) r ∩ {z : ℂ | 0 ≤ z.im}, τ n z ∉ E n →
        H.endChart (u n (τ n z)) = Complex.exp ((θ : ℂ) * Complex.I +
          doubleLog (p n) (q n) (optExponent H.1 o₁) (optExponent H.1 o₂) γ z + G z)) ∧
      Complex.exp ((θ : ℂ) * Complex.I) ∈
        range (fun c => Complex.exp ((H.angle c : ℂ) * Complex.I)) ∧
      Complex.exp (((θ + π * (optExponent H.1 o₁ + optExponent H.1 o₂ - γ) : ℝ) : ℂ) * Complex.I) ∈
        range (fun c => Complex.exp ((H.angle c : ℂ) * Complex.I)) := by
    intro n
    by_cases h : IsDoubleSheet (Pm n) (Pp n) (v n) (tn n) R (p n) (q n) (τ n) ∧
        ((p n < r ∧ q n < r) ∧ 2 * r + |q n - p n| ≤ R) ∧
        (∀ z ∈ annulus (p n * q n / r) r ∩ {z : ℂ | 0 ≤ z.im},
          u n (τ n z) ∈ V ∩ H.endChart.source) ∧
        ∀ s : ℝ, p n * q n / r < |s| → |s| < r → τ n s ∈ E n → s = p n ∨ s = -q n
    · obtain ⟨h1, ⟨⟨hp', hq'⟩, h3⟩, h4, h5⟩ := h
      obtain ⟨o₁, o₂, θ, γ, G, c, c', ho₁, ho₂, hG, hform, -, -, hc₁, hc₂⟩ :=
        IsDoubleSheet.exists_form h1 (hc n) hR hV hJ hp' hq' h3 h4 h5
      exact ⟨o₁, o₂, θ, γ, G, fun _ _ _ _ => ⟨⟨ho₁.1, fun e he => (ho₁.2 e he).1⟩,
        ⟨ho₂.1, fun e he => (ho₂.2 e he).1⟩, hG, hform, ⟨c, hc₁.symm⟩, ⟨c', hc₂.symm⟩⟩⟩
    · exact ⟨none, none, 0, 0, 0, fun h1 h2 h3 h5 => absurd ⟨h1, h2, h3, h5⟩ h⟩
  choose O₁ O₂ θ γ G hall using hex
  have hdata : ∀ᶠ n in atTop, IsDoubleSheet (Pm n) (Pp n) (v n) (tn n) R (p n) (q n) (τ n) ∧
      ((τ n (p n) ∈ E n ↔ (O₁ n).isSome) ∧ ∀ e ∈ O₁ n, e.1 < e.2) ∧
      ((τ n (-q n : ℝ) ∈ E n ↔ (O₂ n).isSome) ∧ ∀ e ∈ O₂ n, e.1 < e.2) ∧
      (DifferentiableOn ℂ (G n) (annulus (p n * q n / r) r) ∧
        ∀ z ∈ annulus (p n * q n / r) r, G n (conj z) = conj (G n z)) ∧
      (∀ z : ℂ, 0 ≤ z.im → z ≠ 0 → z ≠ p n → z ≠ ((-q n : ℝ) : ℂ) →
        ‖doubleCover (p n) (q n) z‖ < ρ →
        z ∈ annulus (p n * q n / r) r ∧ H.endChart (u n (τ n z)) =
          Complex.exp ((θ n : ℂ) * Complex.I + doubleLog (p n) (q n) (optExponent H.1 (O₁ n))
            (optExponent H.1 (O₂ n)) (γ n) z + G n z)) ∧
      Complex.exp ((θ n : ℂ) * Complex.I) ∈
        range (fun c => Complex.exp ((H.angle c : ℂ) * Complex.I)) ∧
      Complex.exp (((θ n + π * (optExponent H.1 (O₁ n) + optExponent H.1 (O₂ n) - γ n) : ℝ) : ℂ) *
        Complex.I) ∈ range (fun c => Complex.exp ((H.angle c : ℂ) * Complex.I)) := by
    filter_upwards [hτ, hlate, hnear, hheight] with n h1 ⟨_, hp', hq', h3, h4⟩ h5 h6
    have hpr : p n < r := by linarith
    have hqr : q n < r := by linarith
    obtain ⟨ho₁, ho₂, hG, hform, hc₁, hc₂⟩ := hall n h1 ⟨⟨hpr, hqr⟩, h3⟩ h5 h6
    refine ⟨h1, ho₁, ho₂, hG, fun z hz h0 hzp hzq hzρ => ?_, hc₁, hc₂⟩
    have hm := norm_bounds_of_doubleCover h1.pos.1 h1.pos.2 hr h4 h0 hzρ
    exact ⟨hm, hform z ⟨hm, hz⟩ fun he =>
      (IsDoubleSheet.eq_of_mem_puncture h1 (hc n) hR hpr h3 h6 ⟨hm, hz⟩ he).elim hzp hzq⟩
  set a : ℕ → ℝ := fun n => optExponent H.1 (O₁ n)
  set b : ℕ → ℝ := fun n => optExponent H.1 (O₂ n)
  set F : Bool → ℕ → ℂ → ℂ := fun i n w => (θ n : ℂ) * Complex.I +
    doubleLog (p n) (q n) (a n) (b n) (γ n) (sheetRoot (p n) (q n) i w) +
    G n (sheetRoot (p n) (q n) i w)
  -- the sheets over the semicircle
  have hroot : ∀ᶠ n in atTop, ∀ i, ∀ w ∈ S,
      sheetRoot (p n) (q n) i w ∈ annulus (p n * q n / r) r ∧
      H.endChart (u n (τ n (sheetRoot (p n) (q n) i w))) = Complex.exp (F i n w) := by
    filter_upwards [hdata, hlate] with n ⟨h1, _, _, _, h, _, _⟩ ⟨_, hp', hq', _, _⟩ i w hw
    have hn := mem_sphere_zero_iff_norm.1 hw.1
    obtain ⟨him, h0, hcov, -⟩ :=
      sheetRoot_spec h1.pos.1 h1.pos.2 (hn ▸ hp') (hn ▸ hq') hw.2 i
    have hne : ∀ x : ℂ, (x = p n ∨ x = -(q n : ℂ)) → sheetRoot (p n) (q n) i w ≠ x := by
      intro x hx e
      have := (doubleCover_eq_zero_iff h0).2 (e ▸ hx)
      rw [hcov] at this
      rw [this, norm_zero] at hn
      linarith
    exact h _ him h0 (hne _ (Or.inl rfl)) (hne _ (Or.inr (by simp))) (by rw [hcov, hn]; exact hρ)
  have hU : ∀ i, TendstoUniformlyOn (fun n w => Complex.exp (F i n w))
      (fun w => Complex.exp (W i w)) atTop S := fun i =>
    (tendstoUniformlyOn_of_joint hSc
      (F := fun n w => H.endChart (u n (τ n (sheetRoot (p n) (q n) i w))))
      (Complex.continuous_exp.comp_continuousOn (hW i)) (hlim i)).congr
      (hroot.mono fun n hn w hw => (hn i w hw).2)
  have hFc : ∀ i, ∀ᶠ n in atTop, ContinuousOn (F i n) S := fun i => by
    filter_upwards [hdata, hlate, hroot] with n ⟨h1, _, _, hG, _, _, _⟩ ⟨_, hp', hq', _, _⟩ hn
    refine (continuousOn_const.add (continuousOn_doubleLog_sheetRoot h1.pos.1 h1.pos.2 _ _ _ i
      hρ₀ hp' hq')).add (hG.1.continuousOn.comp ?_ fun w hw => (hn i w hw).1)
    intro w hw
    have hw' := mem_sphere_zero_iff_norm.1 hw.1
    have hp'' : |p n| < ‖w‖ / 8 := by rw [hw', abs_of_pos h1.pos.1]; exact hp'
    have hq'' : |q n| < ‖w‖ / 8 := by rw [hw', abs_of_pos h1.pos.2]; exact hq'
    have hout : ContinuousAt (fun w => outerRoot (p n) (q n) w) w :=
      (contDiffAt_outerRoot hp'' hq'' (n := 1)).2.continuousAt.comp
        (f := fun w : ℂ => ((p n, q n), w)) (by fun_prop)
    cases i
    · exact (continuousAt_const.div hout (outerRoot_ne_zero hp'' hq'')).continuousWithinAt
    · exact hout.continuousWithinAt
  -- the arguments at the ends
  have hend : ∀ᶠ n in atTop, (F true n ρ₀).im = θ n ∧
      (F true n (-ρ₀ : ℝ)).im = θ n + (a n + b n - γ n) * π ∧
      (F false n ρ₀).im = θ n + (a n - γ n) * π ∧ (F false n (-ρ₀ : ℝ)).im = θ n + a n * π := by
    filter_upwards [hdata, hlate, hroot] with n ⟨h1, _, _, hG, _, _, _⟩ ⟨_, hp', hq', _, _⟩ hn
    have key : ∀ i, ∀ s : ℝ, |s| = ρ₀ → (F i n s).im = θ n +
        (doubleLog (p n) (q n) (a n) (b n) (γ n) (sheetRoot (p n) (q n) i s)).im := fun i s hs => by
      have hs' : ‖(s : ℂ)‖ = ρ₀ := by simpa using hs
      have hi := sheetRoot_im_eq_zero h1.pos.1 h1.pos.2 (hs'.symm ▸ hp') (hs'.symm ▸ hq')
        (Complex.ofReal_im s) i
      have := hG.2 _ (hn i s (hreal s hs)).1
      rw [Complex.conj_eq_iff_im.2 hi] at this
      simp [F, Complex.conj_eq_iff_im.1 this.symm]
    have val := fun s : ℝ => fun hs : |s| = ρ₀ => doubleLog_sheetRoot_im h1.pos.1 h1.pos.2 (a n)
      (b n) (γ n) (Complex.ofReal_im s) (by simpa [hs] using hp') (by simpa [hs] using hq')
    have hl₁ : (upperLog (ρ₀ : ℂ)).im = 0 :=
      upperLog_im_of_pos (Complex.ofReal_im _) (by simpa using hρ₀)
    have hl₂ : (upperLog ((-ρ₀ : ℝ) : ℂ)).im = π :=
      upperLog_im_of_neg (Complex.ofReal_im _) (by simpa using hρ₀)
    have e₁ := abs_of_pos hρ₀
    have e₂ : |-ρ₀| = ρ₀ := by rw [abs_neg, e₁]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [key _ _ e₁, (val _ e₁).1, hl₁]; ring
    · rw [key _ _ e₂, (val _ e₂).1, hl₂]
    · rw [key _ _ e₁, (val _ e₁).2, hl₁]; ring
    · rw [key _ _ e₂, (val _ e₂).2, hl₂]; ring
  have hdir : ∀ i, ∀ z ∈ S, Tendsto (fun n => Complex.exp (((F i n z).im : ℂ) * Complex.I)) atTop
      (𝓝 (Complex.exp (((W i z).im : ℂ) * Complex.I))) := fun i z hz =>
    tendsto_exp_im_mul_I ((hU i).tendsto_at hz)
  -- directions on the first sheet
  have hA : ∀ᶠ n in atTop, Complex.exp ((θ n : ℂ) * Complex.I) =
      Complex.exp ((A : ℂ) * Complex.I) := by
    refine eventually_eq_of_tendsto_of_finite
      (finite_range fun c => Complex.exp ((H.angle c : ℂ) * Complex.I))
      (hdata.mono fun n hn => hn.2.2.2.2.2.1) ?_
    refine ((hout.1 ▸ hdir true _ hxS)).congr' (hend.mono fun n hn => ?_)
    simp only [hn.1]
  have hA' : ∀ᶠ n in atTop, Complex.exp (((θ n + (a n + b n - γ n) * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((A + (L + Rt - Lo) * π : ℝ) : ℂ) * Complex.I) := by
    refine eventually_eq_of_tendsto_of_finite
      (finite_range fun c => Complex.exp ((H.angle c : ℂ) * Complex.I))
      (hdata.mono fun n hn => by
        have := hn.2.2.2.2.2.2
        rwa [mul_comm π] at this) ?_
    refine ((hout.2 ▸ hdir true _ hyS)).congr' (hend.mono fun n hn => ?_)
    simp only [hn.2.1]
  have hturn : ∀ T T' : ℝ, Complex.exp ((T : ℂ) * Complex.I) = Complex.exp ((T' : ℂ) * Complex.I) ↔
      Complex.exp (((T - T' : ℝ) : ℂ) * Complex.I) = 1 := fun T T' => by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
  -- the exponent of the first sheet
  have hκ : ∀ᶠ n in atTop, a n + b n - γ n = L + Rt - Lo := by
    filter_upwards [eventually_eq_of_tendsto_exp hSp hSc (hW true) (hFc true) (hU true) hxS hyS,
      hend, hA, hA'] with n h hn h1 h2
    rw [hn.1, hn.2.1, hout.1, hout.2] at h
    have := h ((hturn _ _).1 h1) ((hturn _ _).1 h2)
    exact mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
  -- directions on the second sheet
  have hin' : ∀ (T : ℕ → ℝ) (φ : ℝ → ℝ → ℝ) (T₀ : ℝ),
      (∀ᶠ n in atTop, T n - T₀ = θ n - A + φ (a n) (b n)) →
      Tendsto (fun n => Complex.exp ((T n : ℂ) * Complex.I)) atTop
        (𝓝 (Complex.exp ((T₀ : ℂ) * Complex.I))) →
      ∀ᶠ n in atTop, Complex.exp (((T n - T₀ : ℝ) : ℂ) * Complex.I) = 1 := by
    intro T φ T₀ hT hlim'
    refine eventually_eq_of_tendsto_of_finite
      (finite_range fun o : Option (Fin (4 * k) × Fin (4 * k)) ×
        Option (Fin (4 * k) × Fin (4 * k)) =>
        Complex.exp ((φ (optExponent H.1 o.1) (optExponent H.1 o.2) : ℂ) * Complex.I))
      ((hT.and hA).mono fun n hn => ⟨(O₁ n, O₂ n), ?_⟩) ?_
    · rw [hn.1, Complex.ofReal_add, add_mul, Complex.exp_add, (hturn _ _).1 hn.2, one_mul]
    · have := hlim'.div_const (Complex.exp ((T₀ : ℂ) * Complex.I))
      rw [div_self (Complex.exp_ne_zero _)] at this
      refine this.congr fun n => ?_
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  have hexp : ∀ᶠ n in atTop, a n = L ∧ b n = Rt ∧ γ n = Lo := by
    have h₁ := hin' _ (fun a b => (a - (a + b - (L + Rt - Lo)) - (L - Lo)) * π) _
      ((hend.and hκ).mono fun n hn => by rw [hn.1.2.2.1, hin.1, show γ n = a n + b n -
        (L + Rt - Lo) by linarith [hn.2]]; ring) (hdir false _ hxS)
    have h₂ := hin' _ (fun a _ => (a - L) * π) _
      (hend.mono fun n hn => by rw [hn.2.2.2, hin.2]; ring) (hdir false _ hyS)
    filter_upwards [eventually_eq_of_tendsto_exp hSp hSc (hW false) (hFc false) (hU false) hxS hyS,
      hend, h₁, h₂, hκ, hA, hdata] with n h hn e1 e2 hsum hθ ⟨_, ⟨_, ho⟩, _⟩
    have e := h e1 e2
    rw [hn.2.2.1, hn.2.2.2, hin.1, hin.2] at e
    have hγ : γ n = Lo := mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
    rw [hn.2.2.2, hin.2, show θ n + a n * π - (A + L * π) = θ n - A + (a n - L) * π by ring,
      Complex.ofReal_add, add_mul, Complex.exp_add, (hturn _ _).1 hθ, one_mul] at e2
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 e2
    have hm' : (a n - L) * π = m * (2 * π) := by simpa using congrArg Complex.im hm
    have hm2 : a n - L = 2 * m := mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
    obtain ⟨h0, h2, -⟩ := optExponent_bounds (H := H.1) ho
    have hm0 : m = 0 := by
      have l1 : ((-1 : ℤ) : ℝ) < m := by
        push_cast; linarith [show a n = optExponent H.1 (O₁ n) from rfl]
      have l2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast; linarith [show a n = optExponent H.1 (O₁ n) from rfl]
      have := Int.cast_lt.1 l1
      have := Int.cast_lt.1 l2
      omega
    rw [hm0, Int.cast_zero, mul_zero, sub_eq_zero] at hm2
    exact ⟨hm2, by linarith, hγ⟩
  -- the pair
  filter_upwards [hdata, hlate, hexp, hA] with n ⟨h1, ⟨hE₁, ho₁⟩, ⟨hE₂, ho₂⟩, hG, hform, _, _⟩
    ⟨_, _, _, _, h4⟩ ⟨ha, hb, hγ⟩ hθ
  obtain ⟨hp0, hq0⟩ := h1.pos
  refine ⟨hE₁.2 ((optExponent_bounds ho₁).2.2.1 (ha ▸ hL.1.ne')),
    hE₂.trans ((optExponent_bounds ho₂).2.2.symm.trans (by rw [← hb])), ?_⟩
  have hsub : {z : ℂ | z ≠ 0 ∧ ‖doubleCover (p n) (q n) z‖ < ρ} ⊆
      annulus (p n * q n / r) r :=
    fun z hz => norm_bounds_of_doubleCover hp0 hq0 hr h4 hz.1 hz.2
  obtain ⟨η₁, η₂, d₁, d₂, e₀, hconj, heq⟩ := exists_pairFunction hp0 hq0 (hρ₀.trans hρ)
    (hG.1.mono hsub) fun z h0 hz => hG.2 z (hsub ⟨h0, hz⟩)
  refine ⟨η₁, η₂, d₁, d₂, e₀, hconj, fun z hz h0 hzp hzq hzρ => ?_⟩
  rw [(hform z hz h0 hzp hzq hzρ).2, show optExponent H.1 (O₁ n) = L from ha,
    show optExponent H.1 (O₂ n) = Rt from hb, hγ, heq z h0 hzρ]
  simp only [add_assoc]
  rw [Complex.exp_add, Complex.exp_add ((A : ℂ) * Complex.I), hθ]

end BorderedFloer.Isotopy.East

end

