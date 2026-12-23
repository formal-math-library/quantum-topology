/-
Winding numbers along a circle which is slid over another one.
-/
import Canon.Lemmas.Hennings.SignOrder.Moves
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SlidePlace

/-!
# The class of a slid circle

In the chart of a ring a circle runs along a line at one side of the disc in the middle, and it is
pushed over this disc. Every circle-valued function then winds once more along the circle around the
disc.

## Main results

* `AdditionalLemmas.SignOrder.hasWinding_slide`: the winding numbers along the slid circle.
* `AdditionalLemmas.SignOrder.pairSign_slide`: the sign of the diagram stays.
-/

open Set Kuperberg FurtherProofs.KuperbergFramed AdditionalLemmas.Hennings
open scoped Manifold ContDiff Real

namespace AdditionalLemmas.SignOrder

variable {M : Type*} [TopologicalSpace M] {R : Set M} {f : M → Circle} {κ : ℂ → M}
  {a b c : Circle → M} {y : ℝ → ℝ} {τ₀ τ₁ : ℝ} {w w' : ℤ}

/-- A circle-valued function on a ring in polar coordinates. -/
theorem exists_ringLift (hf : ContinuousOn f R) (hκ : ContinuousOn κ slideRing)
    (hκR : MapsTo κ slideRing R) (hb : ∀ t : ℝ, b (Circle.exp t) = κ (Circle.exp t))
    (hw : HasWinding f b w) : ∃ Φ : ℝ × ℝ → ℝ, Continuous Φ ∧
      (∀ θ r, Φ (θ + 2 * π, r) = Φ (θ, r) + 2 * π * w) ∧
      ∀ θ, ∀ r ∈ Icc (1 : ℝ) 9, Circle.exp (Φ (θ, r)) = f (κ (r * Circle.exp θ)) := by
  have hmem : ∀ p : ℝ × ℝ, ((max 1 (min p.2 9) : ℝ) * Circle.exp p.1 : ℂ) ∈ slideRing := fun p => by
    have h1 : ‖((max 1 (min p.2 9) : ℝ) * Circle.exp p.1 : ℂ)‖ = max 1 (min p.2 9) := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
    rw [slideRing, mem_ofPred_eq, h1]
    exact ⟨(by norm_num : (1 / 2 : ℝ) < 1).trans_le (le_max_left _ _),
      (max_le (by norm_num) (min_le_right _ _)).trans_lt (by norm_num : (9 : ℝ) < 10)⟩
  let G : C(ℝ × ℝ, Circle) := ⟨fun p => f (κ ((max 1 (min p.2 9) : ℝ) * Circle.exp p.1)),
    hf.comp_continuous (hκ.comp_continuous (by fun_prop) hmem) fun p => hκR (hmem p)⟩
  obtain ⟨e, he⟩ := Circle.exp_surjective (G 0)
  obtain ⟨Φ, ⟨-, hΦ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G 0 e he
  have hΦ : ∀ p, Circle.exp (Φ p) = G p := fun p => congrFun hΦ p
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := ℝ × ℝ) (F := fun p => Φ (p.1 + 2 * π, p.2))
    (G := Φ) (by fun_prop) Φ.continuous fun p => by
      rw [hΦ, hΦ]
      simp only [G, ContinuousMap.coe_mk, Circle.periodic_exp p.1]
  have hmw : m = w := by
    refine eq_of_hasWinding (f := f) (c := b) ⟨fun θ => Φ (θ, 1), by fun_prop, fun s => ?_, ?_⟩ hw
    · rw [hΦ, hb]
      simp [G]
    · have := hm (0, 1)
      simp only [zero_add] at this
      linarith
  refine ⟨Φ, Φ.continuous, fun θ r => ?_, fun θ r hr => ?_⟩
  · rw [← hmw, hm (θ, r)]
    ring
  · rw [hΦ]
    simp [G, min_eq_left hr.2, max_eq_right hr.1]

/-- **The class of a slid circle.** The circle `c` arises from `a` when the line in the ring is
pushed over the disc in the middle, and `b` is the circle around this disc. -/
theorem hasWinding_slide (hf : ContinuousOn f R) (hκ : ContinuousOn κ slideRing)
    (hκR : MapsTo κ slideRing R) (hb : ∀ t : ℝ, b (Circle.exp t) = κ (Circle.exp t))
    (hc : Continuous c) (hcR : ∀ z, c z ∈ R) (h₀ : 0 ≤ τ₀) (h₀₁ : τ₀ ≤ τ₁) (h₁ : τ₁ ≤ 2 * π)
    (hy : ContinuousOn y (Icc τ₀ τ₁)) (hy₀ : y τ₀ = -4) (hy₁ : y τ₁ = 4)
    (hy4 : ∀ τ ∈ Icc τ₀ τ₁, |y τ| ≤ 4) (ha : ∀ τ ∈ Icc τ₀ τ₁, a (Circle.exp τ) = κ ⟨2, -y τ⟩)
    (hac : ∀ τ ∈ Icc τ₀ τ₁, c (Circle.exp τ) = κ ⟨slideProfile (y τ), -y τ⟩)
    (hout : ∀ τ ∈ Icc 0 (2 * π), τ ∉ Ioo τ₀ τ₁ → c (Circle.exp τ) = a (Circle.exp τ))
    (hwa : HasWinding f a w) (hwb : HasWinding f b w') : HasWinding f c (w + w') := by
  obtain ⟨Φ, hΦ, hper, hexp⟩ := exists_ringLift hf hκ hκR hb hwb
  obtain ⟨A, hA, hAf, hAw⟩ := hwa
  obtain ⟨-, C, hC, hCf, -⟩ := exists_hasWinding hf hc hcR
  refine ⟨C, hC, hCf, ?_⟩
  -- the two lines in polar coordinates
  have hmem : ∀ {x t : ℝ}, |x| ≤ 2 → |t| ≤ 4 → 2 ≤ ‖(⟨x, -t⟩ : ℂ)‖ → ‖(⟨x, -t⟩ : ℂ)‖ ∈ Icc 1 9 :=
    fun {x t} hx ht h2 => by
      have := Complex.norm_le_abs_re_add_abs_im ⟨x, -t⟩
      rw [abs_neg] at this
      exact ⟨by linarith, by linarith⟩
  have hpolar : ∀ v : ℂ, (‖v‖ * Circle.exp v.arg : ℂ) = v := fun v => by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hpolar' : ∀ v : ℂ, (‖v‖ * Circle.exp ((-v).arg + π) : ℂ) = v := fun v => by
    have h1 := hpolar (-v)
    rw [norm_neg] at h1
    rw [Circle.exp_add, Circle.coe_mul, ← mul_assoc, h1, Circle.coe_exp, Complex.exp_pi_mul_I,
      mul_neg_one, neg_neg]
  have hcomplex : ∀ {x : ℝ → ℝ}, ContinuousOn x (Icc τ₀ τ₁) →
      ContinuousOn (fun τ => (⟨x τ, -y τ⟩ : ℂ)) (Icc τ₀ τ₁) := fun hx =>
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hx.prodMk hy.neg)
  have hline := hcomplex continuousOn_const (x := fun _ => 2)
  have hslid := hcomplex (contDiff_slideProfile.continuous.comp_continuousOn hy)
  have e₁ : A τ₁ - A τ₀ = Φ (Complex.arg ⟨2, -y τ₁⟩, ‖(⟨2, -y τ₁⟩ : ℂ)‖) -
      Φ (Complex.arg ⟨2, -y τ₀⟩, ‖(⟨2, -y τ₀⟩ : ℂ)‖) := by
    refine sub_eq_sub_of_exp_eq h₀₁ hA.continuousOn
      (G := fun τ => Φ (Complex.arg ⟨2, -y τ⟩, ‖(⟨2, -y τ⟩ : ℂ)‖))
      (hΦ.comp_continuousOn (.prodMk (fun τ hτ => ?_) hline.norm)) fun τ hτ => ?_
    · exact (Complex.continuousAt_arg (.inl (by norm_num))).comp_continuousWithinAt (hline τ hτ)
    · rw [← hAf, ha τ hτ, hexp _ _ (hmem (by norm_num) (hy4 τ hτ) ?_), hpolar]
      simpa using Complex.abs_re_le_norm ⟨2, -y τ⟩
  have e₂ : C τ₁ - C τ₀ = Φ (Complex.arg (-⟨slideProfile (y τ₁), -y τ₁⟩) + π,
      ‖(⟨slideProfile (y τ₁), -y τ₁⟩ : ℂ)‖) - Φ (Complex.arg (-⟨slideProfile (y τ₀), -y τ₀⟩) + π,
        ‖(⟨slideProfile (y τ₀), -y τ₀⟩ : ℂ)‖) := by
    refine sub_eq_sub_of_exp_eq h₀₁ hC.continuousOn (G := fun τ =>
      Φ (Complex.arg (-⟨slideProfile (y τ), -y τ⟩) + π, ‖(⟨slideProfile (y τ), -y τ⟩ : ℂ)‖))
      (hΦ.comp_continuousOn (.prodMk (.add (fun τ hτ => ?_) continuousOn_const) hslid.norm))
      fun τ hτ => ?_
    · refine (Complex.continuousAt_arg ?_).comp_continuousWithinAt (hslid.neg τ hτ)
      rcases eq_or_ne (y τ) 0 with h | h
      · exact .inl (by simp [h, slideProfile_of_le])
      · exact .inr (by simpa using h)
    · rw [← hCf, hac τ hτ, hexp _ _ (hmem (abs_le.2 (slideProfile_mem _)) (hy4 τ hτ) ?_), hpolar']
      rw [← slideProfile_neg]
      exact two_le_norm_slideProfile _
  have e₃ : C τ₀ - C 0 = A τ₀ - A 0 := sub_eq_sub_of_exp_eq h₀ hC.continuousOn hA.continuousOn
    fun τ hτ => by rw [← hCf, ← hAf, hout τ ⟨hτ.1, by linarith [hτ.2]⟩ fun h => h.1.not_ge hτ.2]
  have e₄ : C (2 * π) - C τ₁ = A (2 * π) - A τ₁ :=
    sub_eq_sub_of_exp_eq h₁ hC.continuousOn hA.continuousOn fun τ hτ => by
      rw [← hCf, ← hAf, hout τ ⟨by linarith [hτ.1], hτ.2⟩ fun h => h.2.not_ge hτ.1]
  rw [hy₀, hy₁] at e₁ e₂
  rw [slideProfile_of_ge (by norm_num), slideProfile_of_ge (by norm_num),
    Complex.arg_neg_eq_arg_add_pi_of_im_neg (by norm_num),
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by norm_num), sub_add_cancel, add_assoc, ← two_mul,
    hper] at e₂
  push_cast
  linarith

/-- **The sign of a diagram after a slide** of the upper circle `β j` over `β m`. -/
theorem pairSign_slide {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {o : Manifold.Orientation 𝓘(ℝ, E) M} {g n n' : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    {γ : Circle → M} {lower upper : Fin g → List (Fin n)} {ε : Fin n → ℤˣ}
    {lower' upper' : Fin g → List (Fin n')} {ε' : Fin n' → ℤˣ} {j m : Fin g} (hjm : j ≠ m)
    {κ : ℂ → M} (h : HasSmoothCode o H₁ H₂ α β lower upper ε)
    (h' : HasSmoothCode o H₁ H₂ α (Function.update β j γ) lower' upper' ε')
    (hκ : ContinuousOn κ slideRing) (hκR : MapsTo κ slideRing (H₁ ∩ H₂))
    (hb : ∀ t : ℝ, β m (Circle.exp t) = κ (Circle.exp t)) (hγ : Continuous γ)
    (hγR : ∀ z, γ z ∈ H₁ ∩ H₂) (h₀ : 0 ≤ τ₀) (h₀₁ : τ₀ ≤ τ₁) (h₁ : τ₁ ≤ 2 * π)
    (hy : ContinuousOn y (Icc τ₀ τ₁)) (hy₀ : y τ₀ = -4) (hy₁ : y τ₁ = 4)
    (hy4 : ∀ τ ∈ Icc τ₀ τ₁, |y τ| ≤ 4) (hβ : ∀ τ ∈ Icc τ₀ τ₁, β j (Circle.exp τ) = κ ⟨2, -y τ⟩)
    (hβγ : ∀ τ ∈ Icc τ₀ τ₁, γ (Circle.exp τ) = κ ⟨slideProfile (y τ), -y τ⟩)
    (hout : ∀ τ ∈ Icc 0 (2 * π), τ ∉ Ioo τ₀ τ₁ → γ (Circle.exp τ) = β j (Circle.exp τ)) :
    pairSign o H₁ H₂ α (Function.update β j γ) = pairSign o H₁ H₂ α β :=
  pairSign_update hjm 1 h h' fun f w w' hf hw hw' => by
    rw [one_mul]
    exact hasWinding_slide hf hκ hκR hb hγ hγR h₀ h₀₁ h₁ hy hy₀ hy₁ hy4 hβ hβγ hout hw hw'

end AdditionalLemmas.SignOrder
