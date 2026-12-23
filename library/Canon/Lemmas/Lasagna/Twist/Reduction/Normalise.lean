/-
Fields along a link made constant on a window by steps along segments.
-/
import Canon.Lemmas.Analysis.PeriodicBump
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Lasagna.Twist.Reduction.Framed
import Canon.Lemmas.Tangle.FramingClass

/-!
# Fields made constant on a window

A field which is nowhere tangent to a link of space is changed by finitely many steps along
segments of such fields to one which is on a given window equal to a given vector, nowhere tangent
there, and is unchanged outside a larger window: on the window the logarithm of the complex
coordinate of the normal part is moved linearly to that of the vector.

## Main results

* `Lasagna.IsFramingField.exists_eq_on_window`: the changed field.
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Set Filter Topology Diagram

noncomputable section

namespace Lasagna

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A function on a window placed periodically on the line. -/
private theorem exists_periodic_placed {D : ℝ → E3} (hD : ContDiff ℝ ∞ D) {r l : ℝ} (hl : 0 < l)
    (hlπ : l < Real.pi) (hr : r < l) (h0 : ∀ p, r ≤ |p| → D p = 0) (s : ℝ) :
    ∃ b : ℝ → E3, ContDiff ℝ ∞ b ∧ Function.Periodic b (2 * Real.pi) ∧
      (∀ p, |p| ≤ l → b (s + p) = D p) ∧
      ∀ θ, (∀ k : ℤ, l ≤ |θ - s - k * (2 * Real.pi)|) → b θ = 0 := by
  have h : ∀ k : Fin 3, ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ Function.Periodic b (2 * Real.pi) ∧
      (∀ p, |p| ≤ l → b (s + p) = D (l * (p / l)) k) ∧
      ∀ θ, (∀ j : ℤ, l ≤ |θ - s - j * (2 * Real.pi)|) → b θ = 0 := fun k =>
    PeriodicBump.exists_contDiff_periodic_bump (ζ := fun y => D (l * y) k)
      ((contDiff_euclidean.1 hD k).comp (contDiff_const.mul contDiff_id))
      ((div_lt_one hl).2 hr) (fun y hy => by
        rw [h0 _ ?_]
        · rfl
        · rw [abs_mul, abs_of_pos hl, mul_comm]
          exact (div_le_iff₀ hl).1 hy) s hl hlπ
  choose b hbc hbp hbv hbz using h
  refine ⟨fun θ => WithLp.toLp 2 fun k => b k θ, contDiff_euclidean.2 hbc,
    fun θ => congrArg (WithLp.toLp 2) (funext fun k => hbp k θ), fun p hp => ?_, fun θ hθ => ?_⟩
  · ext k
    show b k (s + p) = D p k
    rw [hbv k p hp, mul_div_cancel₀ _ hl.ne']
  · ext k
    exact hbz k θ hθ

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {V : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **A field made constant on a window.**  A property of fields which passes along segments of
fields passes to a field which is `a` on the window and the old one outside the doubled window,
if `a` is nowhere tangent on the doubled window. -/
theorem IsFramingField.exists_eq_on_window
    {P : (Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) → Prop}
    (hP : ∀ W W', IsFramingField L W → IsFramingField L W' →
      (∀ k u, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ m : ℝ,
        m • deriv (L k) u ≠ (1 - σ) • W k u + σ • W' k u) → P W → P W')
    (hV : IsFramingField L V) (hPV : P V) (i : Fin n) (s : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hεπ : 2 * ε < Real.pi) {a : EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ p, |p| ≤ 2 * ε → ∀ m : ℝ, m • deriv (L i) (s + p) ≠ a) :
    ∃ V', IsFramingField L V' ∧ P V' ∧ (∀ p, |p| ≤ ε → V' i (s + p) = a) ∧
      ∀ k u, (¬ ∃ p, |p| < 2 * ε ∧ SameParam k i u (s + p)) → V' k u = V k u := by
  classical
  -- the clamped parameter and the cutoff
  let η : ℝ → ℝ := fun p => Real.smoothTransition ((4 * ε ^ 2 - p ^ 2) / ε ^ 2)
  let ψ : ℝ → ℝ := fun p => p * η p
  let χ : ℝ → ℝ := fun p => Real.smoothTransition ((9 / 4 * ε ^ 2 - p ^ 2) / ε ^ 2)
  have hηc : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hχc : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hψc : ContDiff ℝ ∞ ψ := contDiff_id.mul hηc
  have hψI : ∀ p, |ψ p| ≤ 2 * ε := fun p => by
    rcases le_or_gt |p| (2 * ε) with h | h
    · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg p) (Real.smoothTransition.le_one _)).trans h
    · have : η p = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs p]) (sq_nonneg ε))
      simp [ψ, this, hε.le]
  have hψid : ∀ p, |p| ≤ 3 / 2 * ε → ψ p = p := fun p hp => by
    have : η p = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by positivity)).2 (by nlinarith [sq_abs p, abs_nonneg p]))
    simp [ψ, this]
  have hχ0 : ∀ p, 3 / 2 * ε ≤ |p| → χ p = 0 := fun p hp =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs p]) (sq_nonneg ε))
  have hχ1 : ∀ p, |p| ≤ ε → χ p = 1 := fun p hp => Real.smoothTransition.one_of_one_le
    ((one_le_div (by positivity)).2 (by nlinarith [sq_abs p, abs_nonneg p]))
  -- the velocity, the field and the frame of the normal planes
  have hLc := contDiff_link L i
  let T : ℝ → E3 := fun p => deriv (L i) (s + ψ p)
  let U : ℝ → E3 := fun p => V i (s + ψ p)
  have hTc : ContDiff ℝ ∞ T :=
    (contDiff_infty_iff_deriv.1 hLc).2.comp (contDiff_const.add hψc)
  have hUc : ContDiff ℝ ∞ U := (hV.contDiff i).comp (contDiff_const.add hψc)
  have hT : ∀ p, T p ≠ 0 := fun p h => L.mfderiv_ne_zero' i (s + ψ p) (by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv]; exact h))
  let e₁ : ℝ → E3 := fun p => Knot.normalPart (T p) a
  let e₂ : ℝ → E3 := fun p => Knot.normalQuarter (T p) (e₁ p)
  let ν : ℝ → ℝ := fun p => ⟪e₁ p, e₁ p⟫
  have he₁c : ContDiff ℝ ∞ e₁ := Knot.contDiff_normalPart hTc contDiff_const hT
  have he₂c : ContDiff ℝ ∞ e₂ := Knot.contDiff_normalQuarter hTc he₁c hT
  have hνc : ContDiff ℝ ∞ ν := he₁c.inner ℝ he₁c
  have he₁T : ∀ p, ⟪e₁ p, T p⟫ = 0 := fun p => Knot.inner_normalPart (hT p) a
  have he₂T : ∀ p, ⟪e₂ p, T p⟫ = 0 := fun p => Knot.inner_normalQuarter_left _ _
  have he₂₁ : ∀ p, ⟪e₂ p, e₁ p⟫ = 0 := fun p => Knot.inner_normalQuarter_right _ _
  have he₂₂ : ∀ p, ⟪e₂ p, e₂ p⟫ = ν p := fun p =>
    Knot.inner_normalQuarter_self (hT p) (he₁T p)
  have hν : ∀ p, 0 < ν p := fun p => real_inner_self_pos.2
    (Knot.normalPart_ne_zero fun m h => ha (ψ p) (hψI p) m h.symm)
  let code : ℝ → E3 → ℂ := fun p w => ⟨⟪w, e₁ p⟫, ⟪w, e₂ p⟫⟩
  have hcode : ∀ p w (m : ℝ), code p w ≠ 0 → m • T p ≠ w := fun p w m hw h => hw (by
    rw [← h]
    exact Complex.ext
      (by simp [code, inner_smul_left, real_inner_comm (e₁ p) (T p), he₁T])
      (by simp [code, inner_smul_left, real_inner_comm (e₂ p) (T p), he₂T]))
  have hU0 : ∀ p, code p (U p) ≠ 0 := fun p h => by
    have hne : Knot.normalPart (T p) (U p) ≠ 0 :=
      Knot.normalPart_ne_zero fun m e => hV.smul_deriv_ne i (s + ψ p) m e.symm
    have key := Knot.inner_sq_add_inner_normalQuarter_sq (hT p)
      (Knot.inner_normalPart (hT p) (U p)) (he₁T p)
    rw [Knot.inner_normalPart_of_inner_eq_zero ((real_inner_comm _ _).trans (he₁T p)),
      Knot.inner_normalPart_of_inner_eq_zero ((real_inner_comm _ _).trans (he₂T p)),
      show ⟪U p, e₁ p⟫ = 0 from congrArg Complex.re h,
      show ⟪U p, e₂ p⟫ = 0 from congrArg Complex.im h] at key
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at key
    exact mul_ne_zero (inner_self_ne_zero.2 hne) (hν p).ne' key.symm
  have hUcode : ContDiff ℝ ∞ fun p => code p (U p) := by
    have e : (fun p => code p (U p)) =
        fun p => (⟪U p, e₁ p⟫ : ℂ) + (⟪U p, e₂ p⟫ : ℂ) * Complex.I :=
      funext fun p => Complex.ext (by simp [code]) (by simp [code])
    rw [e]
    exact (Complex.ofRealCLM.contDiff.comp (hUc.inner ℝ he₁c)).add
      ((Complex.ofRealCLM.contDiff.comp (hUc.inner ℝ he₂c)).mul contDiff_const)
  obtain ⟨Λ, hΛc, -, hΛ⟩ := TangleB.Curve.exists_contDiff_log hUcode hU0
  -- the homotopy on the window
  let Z : ℝ × ℝ → ℂ := fun q => Complex.exp ((1 - (q.1 : ℂ)) *
    (Λ q.2 + Complex.log (code 0 (U 0))) + (q.1 : ℂ) * (Real.log (ν q.2) : ℂ))
  let rest : ℝ → E3 := fun p =>
    U p - (ν p)⁻¹ • (⟪U p, e₁ p⟫ • e₁ p + ⟪U p, e₂ p⟫ • e₂ p)
  let H : ℝ × ℝ → E3 := fun q => (1 - q.1) • rest q.2 + q.1 • (a - e₁ q.2) +
    (ν q.2)⁻¹ • ((Z q).re • e₁ q.2 + (Z q).im • e₂ q.2)
  have hHc : ContDiff ℝ ∞ H := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hZ : ContDiff ℝ ∞ Z := Complex.contDiff_exp.comp
      (((contDiff_const.sub h1).mul ((hΛc.comp contDiff_snd).add contDiff_const)).add
        (h1.mul (Complex.ofRealCLM.contDiff.comp
          ((hνc.comp contDiff_snd).log fun q => (hν q.2).ne'))))
    have hrest : ContDiff ℝ ∞ rest := hUc.sub ((hνc.inv fun p => (hν p).ne').smul
      (((hUc.inner ℝ he₁c).smul he₁c).add ((hUc.inner ℝ he₂c).smul he₂c)))
    exact (((contDiff_const.sub contDiff_fst).smul (hrest.comp contDiff_snd)).add
      (contDiff_fst.smul (contDiff_const.sub (he₁c.comp contDiff_snd)))).add
      (((hνc.comp contDiff_snd).inv fun q => (hν q.2).ne').smul
        (((Complex.reCLM.contDiff.comp hZ).smul (he₁c.comp contDiff_snd)).add
          ((Complex.imCLM.contDiff.comp hZ).smul (he₂c.comp contDiff_snd))))
  have hHcode : ∀ q, code q.2 (H q) = Z q := fun q => by
    have h11 : ⟪e₁ q.2, e₁ q.2⟫ = ν q.2 := rfl
    have h12 : ⟪e₁ q.2, e₂ q.2⟫ = 0 := (real_inner_comm _ _).trans (he₂₁ q.2)
    have ha1 : ⟪a, e₁ q.2⟫ = ν q.2 :=
      (Knot.inner_normalPart_of_inner_eq_zero ((real_inner_comm _ _).trans (he₁T q.2)) a).symm
    have ha2 : ⟪a, e₂ q.2⟫ = 0 :=
      (Knot.inner_normalPart_of_inner_eq_zero ((real_inner_comm _ _).trans (he₂T q.2)) a).symm.trans
        h12
    have hn := (hν q.2).ne'
    refine Complex.ext ?_ ?_ <;>
      simp only [code, H, rest, inner_add_left, inner_sub_left, real_inner_smul_left, h11, h12,
        he₂₁, he₂₂, ha1, ha2] <;> field_simp <;> ring
  have hH0 : ∀ p, H (0, p) = U p := fun p => by
    have e : Z (0, p) = code p (U p) := by
      simp only [Z]
      rw [Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero, Complex.exp_add,
        Complex.exp_log (hU0 0), mul_comm]
      exact (hΛ p).symm
    simp only [H, rest, e, code]
    simp
  have hH1 : ∀ p, H (1, p) = a := fun p => by
    have e : Z (1, p) = (ν p : ℂ) := by
      simp only [Z]
      rw [Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add, ← Complex.ofReal_exp,
        Real.exp_log (hν p)]
    simp only [H, e]
    simp [(hν p).ne']
  -- segments between nearby values are never tangent
  have hnear : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ
      Icc (-(2 * ε)) (2 * ε),
      code q.2 ((1 - q.1.2) • H (q.1.1, q.2) + q.1.2 • H (q.1.1 + δ, q.2)) ≠ 0 := by
    refine (((isCompact_Icc).prod isCompact_Icc).prod
      isCompact_Icc).eventually_forall_of_forall_eventually fun q _ => ?_
    have hc : Continuous fun z : ℝ × (ℝ × ℝ) × ℝ =>
        code z.2.2 ((1 - z.2.1.2) • H (z.2.1.1, z.2.2) + z.2.1.2 • H (z.2.1.1 + z.1, z.2.2)) := by
      have hH := hHc.continuous
      have h₁ := he₁c.continuous
      have h₂ := he₂c.continuous
      have e : ∀ p w, code p w = (⟪w, e₁ p⟫ : ℂ) + (⟪w, e₂ p⟫ : ℂ) * Complex.I := fun p w =>
        Complex.ext (by simp [code]) (by simp [code])
      simp only [e]
      fun_prop
    refine hc.continuousAt.eventually_ne ?_
    rw [add_zero, ← add_smul, sub_add_cancel, one_smul]
    exact (hHcode _).symm ▸ Complex.exp_ne_zero _
  obtain ⟨δ, hδ, hδq⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  -- the fields of the homotopy
  have hfield : ∀ μ : ℝ, ∃ b : ℝ → E3, ContDiff ℝ ∞ b ∧ Function.Periodic b (2 * Real.pi) ∧
      (∀ p, |p| ≤ 2 * ε → b (s + p) = H (μ * χ p, p) - U p) ∧
      ∀ θ, (∀ k : ℤ, 2 * ε ≤ |θ - s - k * (2 * Real.pi)|) → b θ = 0 := fun μ =>
    exists_periodic_placed
      ((hHc.comp ((contDiff_const.mul hχc).prodMk contDiff_id)).sub hUc) (by linarith) hεπ
      (by linarith : 3 / 2 * ε < 2 * ε) (fun p hp => by simp [hχ0 p hp, hH0]) s
  choose b hbc hbp hbv hbz using hfield
  let W : ℝ → Fin n → ℝ → E3 := fun μ => Function.update V i fun u => V i u + b μ u
  have hWwin : ∀ μ p, |p| ≤ 2 * ε → ∀ u, SameParam i i u (s + p) →
      (|p| ≤ 3 / 2 * ε → W μ i u = H (μ * χ p, p)) ∧
        (3 / 2 * ε ≤ |p| → W μ i u = V i u) := by
    intro μ p hp u ⟨_, m, hm⟩
    obtain rfl : u = s + p + m * (2 * Real.pi) := by linarith
    have eb : b μ (s + p + m * (2 * Real.pi)) = H (μ * χ p, p) - U p := by
      rw [(hbp μ).int_mul m (s + p), hbv μ p hp]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [W, Function.update_self, eb, U]
      rw [(hV.periodic i).int_mul m (s + p), hψid p h, add_sub_cancel]
    · simp [W, eb, hχ0 p h, hH0]
  have hWout : ∀ μ k u, (¬ ∃ p, |p| < 2 * ε ∧ SameParam k i u (s + p)) → W μ k u = V k u := by
    intro μ k u h
    rcases eq_or_ne k i with rfl | hk
    · simp only [W, Function.update_self, add_eq_left]
      refine hbz μ u fun m => not_lt.1 fun hm => h ⟨u - s - m * (2 * Real.pi), hm, rfl, m, ?_⟩
      ring
    · simp [W, hk]
  have hTw : ∀ p, |p| ≤ 3 / 2 * ε → ∀ u, SameParam i i u (s + p) → deriv (L i) u = T p := by
    intro p hp u ⟨_, m, hm⟩
    obtain rfl : u = s + p + m * (2 * Real.pi) := by linarith
    have hper : Function.Periodic (deriv (L i)) (2 * Real.pi) := fun x => by
      rw [← deriv_comp_add_const (L i) (2 * Real.pi) x]
      exact congrArg (deriv · x) (funext (L.periodic i))
    rw [hper.int_mul m (s + p)]
    simp [T, hψid p hp]
  -- the segments between nearby fields
  have hstep : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ δ' : ℝ, |δ'| < δ → ∀ k u, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ m : ℝ,
      m • deriv (L k) u ≠ (1 - σ) • W μ k u + σ • W (μ + δ') k u := by
    intro μ hμ δ' hδ' k u σ hσ m
    by_cases h : ∃ p, |p| < 2 * ε ∧ SameParam k i u (s + p)
    · obtain ⟨p, hp, hS⟩ := h
      obtain rfl := hS.1
      rcases le_total |p| (3 / 2 * ε) with h' | h'
      · rw [(hWwin μ p hp.le u hS).1 h', (hWwin (μ + δ') p hp.le u hS).1 h',
          hTw p h' u hS, add_mul]
        have hχI : χ p ∈ Icc (0 : ℝ) 1 :=
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        refine hcode p _ m (hδq (y := δ' * χ p) ?_ ((μ * χ p, σ), p)
          ⟨⟨⟨mul_nonneg hμ.1 hχI.1, mul_le_one₀ hμ.2 hχI.1 hχI.2⟩, hσ⟩, abs_le.1 hp.le⟩)
        rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg hχI.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) hχI.2).trans_lt hδ'
      · rw [(hWwin μ p hp.le u hS).2 h', (hWwin (μ + δ') p hp.le u hS).2 h', ← add_smul,
          sub_add_cancel, one_smul]
        exact hV.smul_deriv_ne k u m
    · rw [hWout μ k u h, hWout (μ + δ') k u h, ← add_smul, sub_add_cancel, one_smul]
      exact hV.smul_deriv_ne k u m
  have hWf : ∀ μ ∈ Icc (0 : ℝ) 1, IsFramingField L (W μ) := fun μ hμ => by
    refine ⟨fun k => ?_, fun k => ?_, fun k u m => ?_⟩
    · rcases eq_or_ne k i with rfl | hk
      · simpa [W] using (hV.contDiff k).add (hbc μ)
      · simpa [W, hk] using hV.contDiff k
    · rcases eq_or_ne k i with rfl | hk
      · simpa [W] using (hV.periodic k).add (hbp μ)
      · simpa [W, hk] using hV.periodic k
    · simpa using hstep μ hμ 0 (by simpa using hδ) k u 0 ⟨le_rfl, zero_le_one⟩ m
  have hW0 : W 0 = V := funext fun k => funext fun u => by
    by_cases h : ∃ p, |p| < 2 * ε ∧ SameParam k i u (s + p)
    · obtain ⟨p, hp, hS⟩ := h
      obtain rfl := hS.1
      rcases le_total |p| (3 / 2 * ε) with h' | h'
      · rw [(hWwin 0 p hp.le u hS).1 h', zero_mul, hH0]
        obtain ⟨_, m, hm⟩ := hS
        obtain rfl : u = s + p + m * (2 * Real.pi) := by linarith
        rw [(hV.periodic k).int_mul m (s + p)]
        simp [U, hψid p h']
      · exact (hWwin 0 p hp.le u hS).2 h'
    · exact hWout 0 k u h
  have hmain : ∀ j : ℕ, j ≤ N + 1 → P (W ((j : ℝ) / (N + 1))) := by
    intro j
    induction j with
    | zero => intro _; simpa [hW0] using hPV
    | succ j ih =>
      intro hj
      have hI : ∀ l : ℕ, l ≤ N + 1 → (l : ℝ) / (N + 1) ∈ Icc (0 : ℝ) 1 := fun l hl =>
        ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hl)⟩
      have e : ((j + 1 : ℕ) : ℝ) / (N + 1) = (j : ℝ) / (N + 1) + 1 / (N + 1) := by
        push_cast
        ring
      refine hP _ _ (hWf _ (hI j (by omega))) (hWf _ (hI _ hj)) ?_ (ih (by omega))
      rw [e]
      exact hstep _ (hI j (by omega)) _ (by rwa [abs_of_pos (by positivity)])
  refine ⟨W 1, hWf 1 ⟨zero_le_one, le_rfl⟩, ?_, fun p hp => ?_, hWout 1⟩
  · have := hmain (N + 1) le_rfl
    push_cast at this
    rwa [div_self (by positivity)] at this
  · rw [(hWwin 1 p (by linarith) (s + p) ⟨rfl, 0, by simp⟩).1 (by linarith), hχ1 p hp, one_mul, hH1]

end Lasagna

end
