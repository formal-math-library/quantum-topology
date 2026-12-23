/-
The linearised equations of discs that converge at all points.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Equation
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NearJets
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SameTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SmallMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Building
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearTerms
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Scale
import Mathlib.Algebra.Order.Field.Pi

/-!
# Near linear problems

Discs that converge at all points also converge with their derivatives, at the scale of the marked
points.  So their linearised equations are near that of the limit: away from the punctures, and near
these after the translations that carry them to their places.

## Main result

* `KnotContact.Compactness.TendstoDisc.eventually_isNearOn`
-/

open Set Filter Topology Metric
open scoped Pointwise

noncomputable section

namespace KnotContact

open Compactness
open ScaledHalfPlane (scale)

variable {T : FramedTarget} {L : Set Phase} {𝒯 : Set Target} {T' : Target} {R C : ℝ}

theorem fderivWithin_comp_add_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℂ → E) (a : ℝ) (z : ℂ) : fderivWithin ℝ (fun w => u (w + a)) upperHalf z =
      fderivWithin ℝ u upperHalf (z + a) := by
  rw [fderivWithin_comp_add_right]
  congr 1
  ext w
  rw [mem_vadd_set_iff_neg_vadd_mem]
  simp [upperHalf]

theorem FramedTarget.potential_comp_add (T : FramedTarget) (u : ℂ → Phase) (a : ℝ) (z : ℂ) :
    T.potential (fun w => u (w + a)) z = T.potential u (z + a) := by
  simp only [FramedTarget.potential, fderivWithin_comp_add_ofReal (fun w => T.frame (u w)),
    fderivWithin_comp_add_ofReal u]

/-- Curves that are near each other on half discs have near linear problems at the centres. -/
theorem FramedTarget.IsTame.exists_near (hT : T.IsTame L) (h𝒯 : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hT' : T' ∈ 𝒯) (hJ : EqOn T'.acs T.acs punctured) (R C : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ (u w : ℂ → Phase) (p q r : ℝ), 0 < r → ∀ z ∈ upperHalf,
      IsBoundedCurve T' L R upperHalf (ball (z + q) r) w →
      IsBoundedCurve T' L R upperHalf (ball (z + p) r) u →
      (∀ y ∈ ball z r ∩ upperHalf, r * gradientSize upperHalf w (y + q) ≤ C ∧
        relDist (u (y + p)) (w (y + q)) ≤ δ) →
      r * ‖T.potential u (z + p) - T.potential w (z + q)‖ ≤ η ∧
        r * ‖(T.frame (u (z + p))).inverse (fderivWithin ℝ u upperHalf (z + p) 1) -
          (T.frame (w (z + q))).inverse (fderivWithin ℝ w upperHalf (z + q) 1)‖ ≤ η ∧
        ∀ s : ℝ, z = s → ‖T.boundaryFrame u (s + p) - T.boundaryFrame w (s + q)‖ ≤ η ∧
          r * ‖deriv (fun s => T.boundaryFrame u (s + p)) s -
            deriv (fun s => T.boundaryFrame w (s + q)) s‖ ≤ η := by
  obtain ⟨ε₁, hε₁, h1⟩ := hT.exists_potential_sub_le R C hη
  obtain ⟨ε₂, hε₂, h1'⟩ := hT.exists_inverse_sub_le R C hη
  obtain ⟨δ, hδ, h2⟩ := h𝒯.exists_jetDist_le hL R C (lt_min hε₁ hε₂)
  refine ⟨δ, hδ, fun u w p q r hr z hz hw hu h => ?_⟩
  have hmove : ∀ {v : ℂ → Phase} {a : ℝ}, IsBoundedCurve T' L R upperHalf (ball (z + a) r) v →
      IsBoundedCurve T' L R upperHalf (ball z r) fun y => v (y + a) := fun {v a} hv => by
    have hb : ∀ y ∈ ball z r, y + a ∈ ball (z + a) r := fun y hy => by simpa using hy
    refine hv.comp (h := fun y => y + a) (h𝒯.apply_apply T' hT') uniqueDiffOn_upperHalf isOpen_ball
      (by fun_prop) (fun y hy => ⟨hb y hy.1, ?_⟩) fun y hy => ⟨hb y hy.1, ?_⟩
    · simpa [upperHalf] using hy.2
    · simpa [frontier_upperHalf] using hy.2
  have hw' := hmove hw
  have hu' := hmove hu
  have hg : ∀ y, gradientSize upperHalf (fun y => w (y + q)) y = gradientSize upperHalf w (y + q) :=
    fun y => by simp only [gradientSize, fderivWithin_comp_add_ofReal w]
  have hz' : z ∈ ball z r ∩ upperHalf := ⟨mem_ball_self hr, hz⟩
  have h3 := h2 T' hT' T' hT' _ _ r hr z hz hw' hu' fun y hy => by
    rw [hg]
    exact h y hy
  have hw'' := hw'.toIsCurve.congr hJ
  have hu'' := hu'.toIsCurve.congr hJ
  have hC := (congrArg (r * ·) (hg z)).trans_le (h z hz').1
  have hR := hw'.norm_le z hz'
  have h4 := h1 r _ _ _ hr hw'' hu'' z hz' hR hC (h3.trans (min_le_left _ _))
  have h4' := (h1' r _ _ _ hr hw'' hu'' z hz' hR hC (h3.trans (min_le_right _ _))).2
  simp only [T.potential_comp_add] at h4
  rw [fderivWithin_comp_add_ofReal u, fderivWithin_comp_add_ofReal w] at h4'
  refine ⟨h4.1, h4', fun s hs => ?_⟩
  have h5 : ∀ (v : ℂ → Phase) (a : ℝ), T.boundaryFrame (fun y => v (y + a)) =
      fun s => T.boundaryFrame v (s + a) := fun v a => by
    ext1 s
    simp only [FramedTarget.boundaryFrame, Complex.ofReal_add]
  have h6 := h4.2 s hs
  rwa [h5, h5] at h6

/-- Boundary conditions and terms of order zero are near at the scale, if they are near at a smaller
scale `r` about each point. -/
theorem isClose_of_forall {X : Finset ℂ} {O : Set ℂ} {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
    {B B' : ℂ → Vec →L[ℝ] Vec} {θ η : ℝ} (hθ : 0 < θ)
    (h : ∀ z ∈ (O ∩ upperHalf) \ X, ∃ r, θ * scale X z ≤ r ∧ r * ‖B' z - B z‖ ≤ θ * η ∧
      ∀ s : ℝ, z = s → ‖F' s - F s‖ ≤ η ∧ r * ‖deriv F' s - deriv F s‖ ≤ θ * η) :
    IsClose X O η F F' B B' := by
  have h1 : ∀ {r s x : ℝ}, θ * s ≤ r → 0 ≤ x → r * x ≤ θ * η → s * x ≤ η := fun hr hx h => by
    refine le_of_mul_le_mul_left ?_ hθ
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hr hx).trans h
  have h2 : ∀ s : ℝ, (s : ℂ) ∈ O \ X → (s : ℂ) ∈ (O ∩ upperHalf) \ X := fun s hs =>
    ⟨⟨hs.1, by simp [upperHalf]⟩, hs.2⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩
  · obtain ⟨r, -, -, h3⟩ := h s (h2 s hs)
    exact (h3 s rfl).1
  · obtain ⟨r, hr, -, h3⟩ := h s (h2 s hs)
    exact h1 hr (norm_nonneg _) (h3 s rfl).2
  · obtain ⟨r, hr, h3, -⟩ := h z hz
    exact h1 hr (norm_nonneg _) h3

/-- **Near discs have near linear problems.**  On the parts `O n` of the half plane, about whose
points the maps `u n` are curves on half discs as large as the punctures allow up to a factor,
their linearised equations converge to that of the limit; and away from the punctures the velocities
of translation do. -/
theorem _root_.KnotContact.Compactness.TendstoDisc.eventually_isNearOn (hT : T.IsTame L)
    (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hT' : T' ∈ 𝒯) (hJ : EqOn T'.acs T.acs punctured)
    {k : ℕ} {b : Fin k → ℝ} {w : ℂ → Phase} {r : Vec} {X : Finset ℂ}
    (hX : (T.problem b w r).IsMarkedBy X) (hb : Function.Injective b)
    (hw : IsBoundedCurve T' L R upperHalf {z | ∀ i, z ≠ b i} w)
    (hwX : IsBoundedMap L X C w) {D O : ℕ → Set ℂ} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase}
    (h : TendstoDisc D a u b w) {c : ℝ} (hc : 0 < c)
    (hD : ∀ᶠ n in atTop, ∀ z ∈ O n ∩ upperHalf, ∀ ρ, 0 < ρ → ρ ≤ 1 + ‖z‖ → (∀ i, ρ ≤ ‖z - a n i‖) →
      ball z (c * ρ) ∩ upperHalf ⊆ D n ∧ IsBoundedCurve T' L R upperHalf (ball z (c * ρ)) (u n)) :
    ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, ∀ η > 0, ∀ᶠ n in atTop,
      (T.problem b w r).IsNearOn X (O n) t η (a n) (T.boundaryFrame (u n)) (T.potential (u n)) ∧
        ∀ z ∈ O n ∩ upperHalf, (∀ i, t ≤ ‖z - b i‖) →
          scale X z * ‖(T.frame (u n z)).inverse (fderivWithin ℝ (u n) upperHalf z 1) -
            (T.frame (w z)).inverse (fderivWithin ℝ w upperHalf z 1)‖ ≤ η := by
  obtain ⟨⟨hne, him⟩, hXb⟩ := hX
  obtain ⟨x₀, hx₀⟩ := hne
  have hbX : ∀ i, (b i : ℂ) ∈ X := fun i => (hXb _).2 ⟨i, rfl⟩
  obtain ⟨m, hm, hmX⟩ := Gluing.exists_mul_le_scale ⟨x₀, hx₀⟩ one_pos
  obtain ⟨d, hd, hdX⟩ := Pi.exists_forall_pos_add_lt
    (x := fun _ : {p : X × Fin k // (p.1 : ℂ) ≠ b p.2} => (0 : ℝ))
    (y := fun p => ‖(p.1.1 : ℂ) - b p.1.2‖) fun p => norm_pos_iff.2 (sub_ne_zero.2 p.2)
  obtain ⟨t₁, ht₁, hpoint⟩ := h.near_point
  obtain ⟨θ, hθ, hθ1, hθc, hθx, hθm⟩ : ∃ θ > 0, θ ≤ 1 / 2 ∧ 2 * θ ≤ c ∧ θ * (1 + ‖x₀‖) ≤ c ∧
      2 * θ ≤ m := by
    refine ⟨min (1 / 2) (min (c / 2 / (1 + ‖x₀‖)) (m / 2)), by positivity, min_le_left _ _, ?_, ?_,
      ?_⟩
    · have h1 : c / 2 / (1 + ‖x₀‖) ≤ c / 2 := div_le_self (by positivity) (by simp)
      linarith [(min_le_right (1 / 2) (min (c / 2 / (1 + ‖x₀‖)) (m / 2))).trans (min_le_left _ _)]
    · rw [← le_div_iff₀ (by positivity)]
      refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      gcongr
      linarith
    · linarith [(min_le_right (1 / 2) (min (c / 2 / (1 + ‖x₀‖)) (m / 2))).trans (min_le_right _ _)]
  refine ⟨min (t₁ / 3) (min (d / 8) (1 / 2)), by positivity, fun t ht η hη => ?_⟩
  have ht1 := ht.2.trans_le (min_le_left _ _)
  have ht2 := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δ, hδ, hnear⟩ := hT.exists_near h𝒯 hL hT' hJ R C (mul_pos hθ hη)
  have hη' : θ * η ≤ η := mul_le_of_le_one_left hη.le (by linarith)
  have hpt : ∀ᶠ n in atTop, ∀ i, |a n i - b i| < min η (min (t / 2) (d / 4)) :=
    eventually_all.2 fun i => Metric.tendsto_nhds.1 (h.tendsto_point i) _
      (lt_min hη (lt_min (half_pos ht.1) (by linarith)))
  have hg : ∀ z, 0 ≤ gradientSize upperHalf w z := fun z => by
    unfold gradientSize
    positivity
  filter_upwards [hD, h.near (t / 2) (half_pos ht.1) δ hδ, hpoint δ hδ, hpt] with n hn h1 h2 h3
  have haway : ∀ z ∈ O n ∩ upperHalf, (∀ i, t ≤ ‖z - b i‖) → z ∉ X ∧
      θ * scale X z * ‖T.potential (u n) z - T.potential w z‖ ≤ θ * η ∧
        θ * scale X z * ‖(T.frame (u n z)).inverse (fderivWithin ℝ (u n) upperHalf z 1) -
          (T.frame (w z)).inverse (fderivWithin ℝ w upperHalf z 1)‖ ≤ θ * η ∧ ∀ s : ℝ, z = s →
          ‖T.boundaryFrame (u n) s - T.boundaryFrame w s‖ ≤ θ * η ∧
            θ * scale X z * ‖deriv (T.boundaryFrame (u n)) s - deriv (T.boundaryFrame w) s‖ ≤
              θ * η := by
    rintro z ⟨hzO, hz⟩ hzt
    have hzX : z ∉ X := fun hzX => by
      have h4 : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl ((him z hzX).antisymm hz).symm
      obtain ⟨(i : Fin k), (hi : z.re = b i)⟩ := (hXb z.re).1 (h4 ▸ hzX)
      have h5 := hzt i
      rw [← h4, hi, sub_self, norm_zero] at h5
      linarith [ht.1]
    have hs := ScaledHalfPlane.scale_pos ⟨x₀, hx₀⟩ hzX
    have hsx : ∀ x ∈ X, scale X z ≤ ‖z - x‖ := fun x hx =>
      ScaledHalfPlane.scale_le hx fun h => hzX (h ▸ hx)
    have hr := mul_pos hθ hs
    have hcr : c * (θ * scale X z / c) = θ * scale X z := mul_div_cancel₀ _ hc.ne'
    obtain ⟨h4, h5⟩ := hn z ⟨hzO, hz⟩ (θ * scale X z / c) (div_pos hr hc) (by
      rw [div_le_iff₀ hc]
      have h6 := (hsx x₀ hx₀).trans (norm_sub_le z x₀)
      nlinarith [norm_nonneg z, norm_nonneg x₀]) fun i => by
        rw [div_le_iff₀ hc]
        have h6 := hsx _ (hbX i)
        have h7 := norm_sub_le_norm_sub_add_norm_sub z (a n i) (b i)
        have h8 : ‖(a n i : ℂ) - b i‖ < t / 2 := by
          rw [← Complex.ofReal_sub, Complex.norm_real]
          exact (h3 i).trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have h9 := hzt i
        nlinarith
    rw [hcr] at h4 h5
    have hy : ∀ y ∈ ball z (θ * scale X z), ∀ x ∈ X, ‖z - x‖ / 2 ≤ ‖y - x‖ := fun y hy x hx => by
      have h6 := norm_sub_le_norm_sub_add_norm_sub z y x
      have h7 := mem_ball_iff_norm'.1 hy
      nlinarith [hsx x hx]
    refine ⟨hzX, ?_⟩
    have h6 := hnear (u n) w 0 0 _ hr z hz (by
      simp only [Complex.ofReal_zero, add_zero]
      refine hw.mono isOpen_ball fun y hy' i hyi => ?_
      have h6 := hy y hy' _ (hbX i)
      rw [hyi, sub_self, norm_zero] at h6
      linarith [hsx _ (hbX i)]) (by simpa using h5) fun y hy' => by
        have hyX : y ∉ X := fun h => by
          have h6 := hy y hy'.1 y h
          rw [sub_self, norm_zero] at h6
          linarith [hsx y h]
        have h7 := (abs_sub_le_iff.1 (ScaledHalfPlane.abs_scale_sub_le ⟨x₀, hx₀⟩ hzX hyX)).1
        have h8 := mem_ball_iff_norm'.1 hy'.1
        simp only [Complex.ofReal_zero, add_zero]
        refine ⟨(mul_le_mul_of_nonneg_right (by nlinarith) (hg y)).trans
          (hwX.gradient_le y ⟨hy'.2, hyX⟩), h1 y (h4 hy') fun i => ?_⟩
        have h9 := hzt i
        linarith [hy y hy'.1 _ (hbX i)]
    simpa only [Complex.ofReal_zero, add_zero] using h6
  refine ⟨⟨fun i => (h3 i).le.trans (min_le_left _ _), isClose_of_forall hθ ?_, fun i => ?_⟩,
    fun z hz hzt => ?_⟩
  · rintro z ⟨⟨⟨hzO, hzt⟩, hz⟩, -⟩
    obtain ⟨-, h4, -, h5⟩ := haway z ⟨hzO, hz⟩ hzt
    exact ⟨_, le_rfl, h4, fun s hs => ⟨(h5 s hs).1.trans hη', (h5 s hs).2⟩⟩
  · refine isClose_of_forall hθ ?_
    rintro z ⟨⟨⟨hzt, hzO⟩, hz⟩, hz0⟩
    have hz0' : 0 < ‖z‖ := norm_pos_iff.2 fun h => hz0 (by simp [h])
    have hr := mul_pos hθ hz0'
    have hcr : c * (θ * ‖z‖ / c) = θ * ‖z‖ := mul_div_cancel₀ _ hc.ne'
    have hdX' : ∀ x ∈ X, x ≠ b i → d < ‖x - b i‖ := fun x hx h => by
      simpa using hdX ⟨(⟨x, hx⟩, i), h⟩
    obtain ⟨h4, h5⟩ := hn (z + a n i) ⟨hzO, by simpa [upperHalf] using hz⟩ (θ * ‖z‖ / c)
      (div_pos hr hc) (by
        rw [div_le_iff₀ hc]
        nlinarith [norm_nonneg (z + a n i)]) fun j => by
          rw [div_le_iff₀ hc]
          rcases eq_or_ne j i with rfl | hj
          · rw [add_sub_cancel_right]
            nlinarith
          · have h6 := hdX' _ (hbX j) fun h => hj (hb (Complex.ofReal_injective h))
            have h7 := (h3 i).trans_le ((min_le_right _ _).trans (min_le_right _ _))
            have h8 := (h3 j).trans_le ((min_le_right _ _).trans (min_le_right _ _))
            rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub] at h7 h8
            have h9 : ‖z‖ ≤ ‖z + a n i - a n j‖ := by
              have e : (b j - b i : ℂ) = -(a n j - b j) + ((a n i - b i) + z) -
                (z + a n i - a n j) := by ring
              have h10 := norm_sub_le (-((a n j : ℂ) - b j) + ((a n i - b i) + z))
                (z + a n i - a n j)
              have h11 := norm_add_le (-((a n j : ℂ) - b j)) ((a n i - b i) + z)
              have h12 := norm_add_le ((a n i : ℂ) - b i) z
              rw [← e] at h10
              rw [norm_neg] at h11
              linarith
            nlinarith
    rw [hcr] at h4 h5
    have hy : ∀ y ∈ ball z (θ * ‖z‖), ‖z‖ / 2 < ‖y‖ ∧ ‖y‖ < t₁ ∧ ∀ x ∈ X, ‖y‖ ≤ ‖y + b i - x‖ :=
      fun y hy => by
        have h6 := mem_ball_iff_norm.1 hy
        have h7 := norm_sub_norm_le z y
        have h8 := norm_sub_norm_le y z
        rw [norm_sub_rev] at h7
        refine ⟨by nlinarith, by nlinarith, fun x hx => ?_⟩
        rcases eq_or_ne x (b i) with rfl | hxb
        · rw [add_sub_cancel_right]
        · have h9 := hdX' x hx hxb
          have h10 := norm_sub_le y (y + b i - x)
          rw [show y - (y + b i - x) = x - b i by ring] at h10
          nlinarith
    refine ⟨θ * ‖z‖, mul_le_mul_of_nonneg_left ?_ hθ.le, ?_⟩
    · simpa using ScaledHalfPlane.scale_le (Finset.mem_singleton_self (0 : ℂ)) fun h =>
        hz0 (by simp [h])
    have h6 := hnear (u n) w (a n i) (b i) _ hr z hz (by
      refine hw.mono isOpen_ball fun y hy' j hyj => ?_
      have h6 := hy (y - b i) (by simpa [mem_ball_iff_norm, sub_sub, add_comm] using hy')
      have h7 := h6.1.trans_le (h6.2.2 _ (hbX j))
      rw [sub_add_cancel, hyj, sub_self, norm_zero] at h7
      linarith) h5 fun y hy' => by
        have h6 := hy y hy'.1
        have hyX : y + b i ∉ X := fun h => by
          have h7 := h6.2.2 _ h
          rw [sub_self, norm_zero] at h7
          linarith
        have h7 := hmX _ ‖y‖ hyX fun x hx => by
          rw [one_mul]
          exact h6.2.2 x hx
        refine ⟨(mul_le_mul_of_nonneg_right (by nlinarith) (hg _)).trans
          (hwX.gradient_le _ ⟨by simpa [upperHalf] using hy'.2, hyX⟩), ?_⟩
        have h8 := h2 i (y + a n i) (h4 ⟨by simpa [mem_ball_iff_norm] using hy'.1,
          by simpa [upperHalf] using hy'.2⟩) (by
            rw [add_sub_cancel_right]
            exact h6.2.1.le)
        rwa [add_sub_cancel_right] at h8
    exact ⟨h6.1, fun s hs => ⟨(h6.2.2 s hs).1.trans hη', (h6.2.2 s hs).2⟩⟩
  · refine le_of_mul_le_mul_left ?_ hθ
    rw [← mul_assoc]
    exact (haway z hz hzt).2.2.1

end KnotContact
