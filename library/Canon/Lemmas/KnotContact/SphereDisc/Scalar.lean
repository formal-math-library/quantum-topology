/-
The equation for complex functions with real boundary values on the punctured half plane.
-/
import Canon.Lemmas.Supplements.KnotContact.CylinderEquation
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndChange
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.MotionFields

/-!
# The scalar equation on the punctured half plane

For a right-hand side that decays exponentially at all ends of the punctured half plane the equation
`h_x + i h_y = g` has a solution that is real on the boundary and tends to real constants at the
ends.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate
open Complex (I)
open Bornology (cobounded)

noncomputable section

namespace KnotContact

open Gluing (bump contDiff_bump bump_eq_one bump_eq_zero eventually_bump_eq_zero)

variable {G g : ℂ → ℂ} {a r : ℝ}

theorem add_ofReal_mem_upperHalf {z : ℂ} (hz : z ∈ upperHalf) (a : ℝ) : a + z ∈ upperHalf := by
  simpa [upperHalf] using hz

/-- A function that is smooth up to a boundary point tends to its value there. -/
theorem isExpDecaying_sub_of_contDiffOn (hr : 0 < r)
    (hG : ContDiffOn ℝ ∞ G (upperHalf ∩ Metric.ball a r)) :
    IsExpDecaying (-1) fun w => G (a + Complex.exp w) - G a := by
  have hρ : 0 < r / 3 := by positivity
  have h1 : ContDiffOn ℝ ∞ (fun z => bump a (r / 3) (a + z) • (G (a + z) - G a)) upperHalf := by
    intro z hz
    have hb : ContDiff ℝ ∞ fun z : ℂ => bump a (r / 3) (a + z) :=
      (contDiff_bump hρ).comp (contDiff_const.add contDiff_id)
    by_cases h : ‖z‖ < r
    · have h2 : a + z ∈ upperHalf ∩ Metric.ball (a : ℂ) r :=
        ⟨add_ofReal_mem_upperHalf hz a, by simpa [mem_ball_iff_norm] using h⟩
      have h3 := (hG _ h2).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin upperHalf (Metric.isOpen_ball.mem_nhds h2.2))
      exact hb.contDiffWithinAt.smul ((h3.comp z (contDiffWithinAt_const.add contDiffWithinAt_id)
        fun v hv => add_ofReal_mem_upperHalf hv a).sub contDiffWithinAt_const)
    · have h2 : ∀ᶠ v in 𝓝 z, bump a (r / 3) (a + v) • (G (a + v) - G a) = 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show 2 * (r / 3) < ‖z‖ by linarith [not_lt.1 h])] with v hv
        rw [bump_eq_zero hρ (by simpa using le_of_lt hv), zero_smul]
      exact contDiffWithinAt_const.congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds h2)
        h2.self_of_nhds
  have h2 := isExpDecaying_neg_one_of_flip (g := fun w =>
      bump a (r / 3) (a + Complex.exp w) • (G (a + Complex.exp w) - G a))
    (isExpBelow_of_bound (fun n => isExpBound_comp_endFlip_of_zero h1 (by simp) n) neg_one_lt_zero)
  obtain ⟨R, hR⟩ := exists_forall_exp (p := fun z => bump a (r / 3) z = 1) (a := a) (by
    filter_upwards [Metric.ball_mem_nhds (a : ℂ) hρ] with z hz
    exact bump_eq_one hρ (mem_ball_iff_norm.1 hz).le)
  exact h2.congr (R := R) fun w _ hw => by rw [hR w hw, one_smul]

/-- Translations at infinity. -/
theorem isExpDecaying_exp_sub {f : ℂ → ℂ} (hf : IsExpDecaying 1 fun w => f (Complex.exp w))
    (hs : ContDiffOn ℝ ∞ f (upperHalf \ {0})) (a : ℝ) :
    IsExpDecaying 1 fun w => f (Complex.exp w - a) := by
  obtain ⟨φ, hφ, R, hR⟩ := exists_isStripChange (σ := 1) (R := 0) (.inl rfl) false
    (N := fun w => Complex.exp w - a) (M := fun v => 1 - a * v) one_pos (by fun_prop) (by simp)
    fun w hw => ⟨by simpa [upperHalf] using mapsTo_exp_upperHalf hw.1, by
      rw [flipStrip, cond_false, mul_sub, mul_one, mul_left_comm, ← Complex.exp_add]
      simp⟩
  refine (hφ.isExpDecaying_comp (.inl rfl) (R := 0) hf (hs.comp Complex.contDiff_exp.contDiffOn
    fun w hw => ⟨mapsTo_exp_upperHalf hw.1, Complex.exp_ne_zero w⟩)).congr (R := R)
      fun w hw hwR => by rw [hR w ⟨hw, hwR⟩]

/-- The closed upper half plane without a finite set of real numbers. -/
def offPoints (A : Finset ℝ) : Set ℂ :=
  {z ∈ upperHalf | ∀ a ∈ A, z ≠ (a : ℂ)}

theorem offPoints_mem_nhdsWithin {A : Finset ℝ} {z : ℂ} (hz : z ∈ offPoints A) :
    offPoints A ∈ 𝓝[upperHalf] z :=
  inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((eventually_all_finset A).2
    fun a ha => isOpen_ne.mem_nhds (hz.2 a ha)))

theorem contDiffWithinAt_offPoints {A : Finset ℝ} {z : ℂ}
    (hg : ContDiffOn ℝ ∞ g (offPoints A)) (hz : z ∈ offPoints A) :
    ContDiffWithinAt ℝ ∞ g upperHalf z :=
  (hg z hz).mono_of_mem_nhdsWithin (offPoints_mem_nhdsWithin hz)

/-- One puncture. -/
theorem exists_solution_at (hg : ∀ z ∈ upperHalf, z ≠ a → ContDiffWithinAt ℝ ∞ g upperHalf z)
    (h0 : ∀ᶠ z in cobounded ℂ, g z = 0)
    (hd : IsExpDecaying (-1) fun w => conj (Complex.exp w) * g (a + Complex.exp w)) :
    ∃ (u : ℂ → ℂ) (ρ : ℝ), (∀ z ∈ upperHalf, z ≠ a → ContDiffWithinAt ℝ ∞ u upperHalf z) ∧
      (∀ s : ℝ, s ≠ a → (u s).im = 0) ∧
      (∀ z ∈ upperHalf, z ≠ a →
        fderivWithin ℝ u upperHalf z 1 + I * fderivWithin ℝ u upperHalf z I = g z) ∧
      IsExpDecaying (-1) (fun w => u (a + Complex.exp w)) ∧
      IsExpDecaying 1 fun w => u (Complex.exp w) - ρ := by
  have hs : ContDiffOn ℝ ∞ (fun z => g (a + z)) (upperHalf \ {0}) := fun z hz =>
    ((hg (a + z) (add_ofReal_mem_upperHalf hz.1 a) (by simpa using hz.2)).comp z
      (contDiffWithinAt_const.add contDiffWithinAt_id)
      fun v hv => add_ofReal_mem_upperHalf hv a).mono sdiff_subset
  have he : ContDiffOn ℝ ∞ (fun w => conj (Complex.exp w) * g (a + Complex.exp w)) endStrip :=
    contDiff_conj_exp.contDiffOn.mul (hs.comp Complex.contDiff_exp.contDiffOn
      fun w hw => ⟨mapsTo_exp_upperHalf hw, Complex.exp_ne_zero w⟩)
  obtain ⟨R, hR⟩ := exists_forall_exp_top (p := fun z => g (a + z) = 0)
    ((tendsto_const_add_cobounded (a : ℂ)).eventually h0)
  obtain ⟨u, ρ, hu, -, hre, heq, hi, ho⟩ := LongAxisCapping.exists_coordinate_solution le_rfl
    zero_lt_one one_ne_zero hs (isExpBelow_zero_iff.2 ⟨he, (isExpDecaying_zero 1).congr (R := R)
      fun w _ hw => by rw [hR w hw, mul_zero]⟩) (hd.comp_endFlip he)
  have hm {z : ℂ} (hz : z ∈ upperHalf) : z - a ∈ upperHalf := by simpa [upperHalf] using hz
  have hus {z : ℂ} (hz : z ∈ upperHalf) (h : z ≠ a) : ContDiffWithinAt ℝ ∞ u upperHalf (z - a) :=
    (hu _ ⟨hm hz, sub_ne_zero.2 h⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin upperHalf
      (isOpen_ne.mem_nhds (sub_ne_zero.2 h)))
  refine ⟨fun z => u (z - a), ρ, fun z hz h => (hus hz h).comp z
    (contDiffWithinAt_id.sub contDiffWithinAt_const) fun v hv => hm hv, fun s hs => ?_,
    fun z hz h => ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hre (s - a) (sub_ne_zero.2 hs)
    rw [Complex.ofReal_sub] at hr
    simp [hr]
  · have h1 : HasFDerivWithinAt (fun z => u (z - a)) _ upperHalf z :=
      ((hus hz h).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp z
        ((hasFDerivWithinAt_id z upperHalf).sub_const (a : ℂ)) fun v hv => hm hv
    rw [h1.fderivWithin (uniqueDiffOn_upperHalf z hz)]
    simpa using heq (z - a) (hm hz) (sub_ne_zero.2 h)
  · simpa using isExpDecaying_neg_one_of_flip hi
  · simpa using isExpDecaying_exp_sub (f := fun z => u z - ρ)
      (by simpa using (isExpBelow_zero_iff.1 ho).2) (hu.sub contDiffOn_const) a

theorem exists_ball_offPoints {A : Finset ℝ} (ha : a ∉ A) :
    ∃ r > 0, ∀ z ∈ Metric.ball (a : ℂ) r, ∀ b ∈ A, z ≠ (b : ℂ) :=
  Metric.eventually_nhds_iff_ball.1 ((eventually_all_finset A).2 fun b hb =>
    isOpen_ne.mem_nhds fun h => ha (by rwa [Complex.ofReal_injective h]))

theorem exists_contDiffOn_exp {A : Finset ℝ} (hg : ContDiffOn ℝ ∞ g (offPoints A)) :
    ∃ R, ContDiffOn ℝ ∞ (fun w => g (Complex.exp w)) {w ∈ endStrip | R ≤ 1 * w.re} := by
  obtain ⟨R, hR⟩ := exists_forall_exp_top (p := fun z => ∀ a ∈ A, z ≠ (a : ℂ))
    ((eventually_all_finset A).2 fun a _ => Bornology.eventually_ne_cobounded _)
  exact ⟨R + 1, hg.comp Complex.contDiff_exp.contDiffOn fun w hw =>
    ⟨mapsTo_exp_upperHalf hw.1, hR w ((lt_add_one R).trans_le hw.2)⟩⟩

theorem exists_contDiffOn_add_exp {A : Finset ℝ} (hg : ContDiffOn ℝ ∞ g (offPoints A)) (a : ℝ) :
    ∃ R, ContDiffOn ℝ ∞ (fun w => g (a + Complex.exp w)) {w ∈ endStrip | R ≤ -1 * w.re} := by
  obtain ⟨R, hR⟩ := exists_forall_exp (p := fun z => ∀ b ∈ A.erase a, z ≠ (b : ℂ)) (a := (a : ℂ))
    ((eventually_all_finset _).2 fun b hb => isOpen_ne.mem_nhds fun h =>
      (Finset.mem_erase.1 hb).1 (Complex.ofReal_injective h).symm)
  refine ⟨R + 1, hg.comp (contDiff_const.add Complex.contDiff_exp).contDiffOn fun w hw =>
    ⟨add_exp_mem hw.1 a, fun b hb h => ?_⟩⟩
  by_cases hba : b = a
  · rw [hba, add_eq_left] at h
    exact Complex.exp_ne_zero w h
  · exact hR w ((lt_add_one R).trans_le hw.2) b (Finset.mem_erase.2 ⟨hba, hb⟩) h

/-- A function that is smooth off a finite set tends to its value at the other boundary points. -/
theorem isExpDecaying_sub_of_notMem {A : Finset ℝ} (hg : ContDiffOn ℝ ∞ g (offPoints A))
    (ha : a ∉ A) : IsExpDecaying (-1) fun w => g (a + Complex.exp w) - g a := by
  obtain ⟨r, hr, h⟩ := exists_ball_offPoints ha
  exact isExpDecaying_sub_of_contDiffOn hr (hg.mono fun z hz => ⟨hz.1, h z hz.2⟩)

/-- **The equation with real boundary values** on the half plane without a finite set. -/
theorem exists_solution_offPoints (A : Finset ℝ) (hg : ContDiffOn ℝ ∞ g (offPoints A))
    (h1 : IsExpDecaying 1 fun w => conj (Complex.exp w) * g (Complex.exp w))
    (h0 : ∀ a ∈ A, IsExpDecaying (-1) fun w => conj (Complex.exp w) * g (a + Complex.exp w)) :
    ∃ h : ℂ → ℂ, ContDiffOn ℝ ∞ h (offPoints A) ∧ (∀ s : ℝ, s ∉ A → (h s).im = 0) ∧
      (∀ z ∈ offPoints A,
        fderivWithin ℝ h upperHalf z 1 + I * fderivWithin ℝ h upperHalf z I = g z) ∧
      (∃ ρ : ℝ, IsExpDecaying 1 fun w => h (Complex.exp w) - ρ) ∧
      ∀ a ∈ A, ∃ ρ : ℝ, IsExpDecaying (-1) fun w => h (a + Complex.exp w) - ρ := by
  induction A using Finset.induction_on generalizing g with
  | empty =>
    have hg' : ContDiffOn ℝ ∞ g upperHalf := hg.mono fun z hz => ⟨hz, by simp⟩
    have h2 : ∀ n, IsExpBound n (-1) fun w : ℂ => conj (Complex.exp (((-1 : ℝ) : ℂ) * w)) :=
      fun n => by simpa using (isExpBound_exp (-1) n).clm_comp Complex.conjCLE.toContinuousLinearMap
    have h3 := (isExpBelow_zero_iff.2 ⟨contDiff_conj_exp.contDiffOn.mul (hg'.comp
      Complex.contDiff_exp.contDiffOn mapsTo_exp_upperHalf), h1⟩).mul h2
    obtain ⟨h, hh, hre, heq, hb⟩ := exists_real_solution 0 le_rfl one_lt_two hg'
      ((h3.mono (by simp)).congr fun w _ => by
        simp only [Function.comp_apply]
        rw [mul_right_comm, ← map_mul, ← Complex.exp_add]
        simp)
    refine ⟨h, hh.mono fun z hz => hz.1, fun s _ => hre s, fun z hz => heq z hz.1, ⟨0, ?_⟩, by simp⟩
    simpa using (isExpBelow_zero_iff.1 (hb.mono (γ' := 0) (by simp))).2
  | insert a A ha ih =>
    obtain ⟨r, hr, hA⟩ := exists_ball_offPoints ha
    have hc : 0 < r / 3 := by positivity
    set φ : ℂ → ℂ := fun z => bump a (r / 3) z • g z with hφ
    have hins {z : ℂ} (hz : z ∈ offPoints A) (hza : z ≠ a) : z ∈ offPoints (insert a A) :=
      ⟨hz.1, fun b hb => by
        rcases Finset.mem_insert.1 hb with rfl | hb
        exacts [hza, hz.2 b hb]⟩
    have hbs := (contDiff_bump hc (a := a)).contDiffOn (s := upperHalf)
    have h2 {z : ℂ} (h : r ≤ ‖z - a‖) : φ =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.sub
        continuous_const).norm).mem_nhds (show 2 * (r / 3) < ‖z - a‖ by linarith)] with v hv
      show (bump a (r / 3) v • g v : ℂ) = 0
      rw [bump_eq_zero hc (z := v) (le_of_lt hv), zero_smul]
    have h3 : ∀ᶠ z in 𝓝 (a : ℂ), bump a (r / 3) z = 1 := by
      filter_upwards [Metric.ball_mem_nhds (a : ℂ) hc] with z hz
      exact bump_eq_one hc (mem_ball_iff_norm.1 hz).le
    have h4 : ∀ z ∈ upperHalf, z ≠ a → ContDiffWithinAt ℝ ∞ φ upperHalf z := fun z hz hza => by
      by_cases h : ‖z - a‖ < r
      · exact (hbs z hz).smul (contDiffWithinAt_offPoints hg
          (hins ⟨hz, hA z (mem_ball_iff_norm.2 h)⟩ hza))
      · exact contDiffWithinAt_const.congr_of_eventuallyEq
          (mem_nhdsWithin_of_mem_nhds (h2 (not_lt.1 h))) (h2 (not_lt.1 h)).self_of_nhds
    obtain ⟨R, hR⟩ := exists_forall_exp h3
    obtain ⟨u, ρ, hu, hur, hue, hua, hui⟩ := exists_solution_at h4
      ((eventually_bump_eq_zero hc a).mono fun z hz => by simp only [φ, hz, zero_smul])
      ((h0 a (Finset.mem_insert_self a A)).congr (R := R) fun w _ hw => by
        simp only [φ, hR w hw, one_smul])
    have h5 : ∀ b ∈ A, r ≤ ‖(b : ℂ) - a‖ := fun b hb => by
      by_contra! h
      exact hA b (mem_ball_iff_norm.2 h) b hb rfl
    obtain ⟨h, hh, hhr, hhe, ⟨ρ₁, hhi⟩, hhA⟩ := ih (g := fun z => g z - φ z) (fun z hz => by
        refine ContDiffWithinAt.mono ?_ (fun z hz => hz.1 : offPoints A ⊆ upperHalf)
        by_cases hza : z = a
        · have h6 : ∀ᶠ v in 𝓝 z, g v - φ v = 0 := hza ▸ h3.mono fun v hv => by
            simp only [φ, hv, one_smul, sub_self]
          exact contDiffWithinAt_const.congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds h6)
            h6.self_of_nhds
        · exact (contDiffWithinAt_offPoints hg (hins hz hza)).sub (h4 z hz.1 hza))
      (by
        obtain ⟨R, hR⟩ := exists_forall_exp_top (eventually_bump_eq_zero hc a)
        exact h1.congr (R := R) fun w _ hw => by simp only [φ, hR w hw, zero_smul, sub_zero])
      fun b hb => by
        obtain ⟨R, hR⟩ := exists_forall_exp (h2 (h5 b hb))
        exact (h0 b (Finset.mem_insert_of_mem hb)).congr (R := R) fun w _ hw => by
          rw [hR w hw, Pi.zero_apply, sub_zero]
    have hu' : ContDiffOn ℝ ∞ u (offPoints {a}) := fun z hz =>
      (hu z hz.1 (hz.2 a (Finset.mem_singleton_self a))).mono fun v hv => hv.1
    have hreal {v : ℂ} (hv : v.im = 0) : v = (v.re : ℂ) := Complex.ext rfl (by simpa using hv)
    have hdel {z : ℂ} (hz : z ∈ offPoints (insert a A)) : z ∈ offPoints A ∧ z ≠ a :=
      ⟨⟨hz.1, fun b hb => hz.2 b (Finset.mem_insert_of_mem hb)⟩,
        hz.2 a (Finset.mem_insert_self a A)⟩
    refine ⟨fun z => h z + u z, fun z hz => ?_, fun s hs => ?_, fun z hz => ?_, ⟨ρ₁ + ρ, ?_⟩,
      fun b hb => ?_⟩
    · exact ((contDiffWithinAt_offPoints hh (hdel hz).1).add (hu z hz.1 (hdel hz).2)).mono
        fun v hv => hv.1
    · rw [Finset.mem_insert, not_or] at hs
      rw [Complex.add_im, hhr s hs.2, hur s hs.1, add_zero]
    · obtain ⟨hz', hza⟩ := hdel hz
      rw [fderivWithin_fun_add (uniqueDiffOn_upperHalf z hz.1)
        ((contDiffWithinAt_offPoints hh hz').differentiableWithinAt (by simp))
        ((hu z hz.1 hza).differentiableWithinAt (by simp))]
      have h6 := hhe z hz'
      have h7 := hue z hz.1 hza
      simp only [add_apply]
      linear_combination h6 + h7
    · obtain ⟨R₁, h6⟩ := exists_contDiffOn_exp hh
      obtain ⟨R₂, h7⟩ := exists_contDiffOn_exp hu'
      refine (hhi.add hui (h6.sub contDiffOn_const) (h7.sub contDiffOn_const)).congr (R := 0)
        fun w _ _ => ?_
      simp only [Pi.add_apply]
      push_cast
      ring
    · obtain ⟨R₁, h6⟩ := exists_contDiffOn_add_exp hh b
      obtain ⟨R₂, h7⟩ := exists_contDiffOn_add_exp hu' b
      rcases Finset.mem_insert.1 hb with rfl | hb
      · refine ⟨(h b).re, ((isExpDecaying_sub_of_notMem hh ha).add hua (h6.sub contDiffOn_const)
          h7).congr (R := 0) fun w _ _ => ?_⟩
        rw [Pi.add_apply, ← hreal (hhr b ha), add_sub_right_comm]
      · have hba : b ≠ a := fun h => ha (h ▸ hb)
        obtain ⟨ρ', h8⟩ := hhA b hb
        refine ⟨ρ' + (u b).re, (h8.add (isExpDecaying_sub_of_notMem hu' (by simpa using hba))
          (h6.sub contDiffOn_const) (h7.sub contDiffOn_const)).congr (R := 0) fun w _ _ => ?_⟩
        rw [Pi.add_apply, Complex.ofReal_add, ← hreal (hur b hba), add_sub_add_comm]

/-- **The equation with real boundary values** on the punctured half plane. -/
theorem exists_scalar_solution {k : ℕ} {x : Fin k → ℝ} (hg : ContDiffOn ℝ ∞ g (puncturedHalf x))
    (hd : ∀ e, IsExpDecaying (endSign e) fun w => conj (Complex.exp w) * g (endPoint x e w)) :
    ∃ h : ℂ → ℂ, ContDiffOn ℝ ∞ h (puncturedHalf x) ∧
      (∀ s : ℝ, (∀ i, s ≠ x i) → (h s).im = 0) ∧
      (∀ z ∈ puncturedHalf x,
        fderivWithin ℝ h upperHalf z 1 + I * fderivWithin ℝ h upperHalf z I = g z) ∧
      ∀ e, ∃ ρ : ℝ, IsExpDecaying (endSign e) fun w => h (endPoint x e w) - ρ := by
  have hx : puncturedHalf x = offPoints (Finset.univ.image x) := by
    ext z
    simp [puncturedHalf, offPoints, upperHalf]
  rw [hx] at hg ⊢
  rw [Option.forall, endPoint_none] at hd
  obtain ⟨h, hh, hr, he, hi, ha⟩ := exists_solution_offPoints _ hg hd.1 fun a ha => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact hd.2 i
  refine ⟨h, hh, fun s hs => hr s (by simpa [eq_comm] using hs), he, ?_⟩
  rw [Option.forall, endPoint_none]
  exact ⟨hi, fun i => ha (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))⟩

end KnotContact

end
