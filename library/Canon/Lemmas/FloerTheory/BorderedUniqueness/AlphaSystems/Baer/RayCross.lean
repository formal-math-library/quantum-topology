/-
Two interleaved pairs of rays are the axes up to a homeomorphism of the plane.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Surface.PolarAngle

/-!
# Interleaved rays

Four rays from the origin in cyclic order are carried by a homeomorphism of the plane to the four
halves of the axes, so that two opposite pairs of them are the two axes.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.exists_axes`.
-/

open Set Filter Topology Function Metric
open scoped Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Baer

/-- The ray of an angle, with the origin. -/
def ray (θ : ℝ) : Set ℂ :=
  {z | z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}

/-- A homeomorphism of the circle with the four given values at the four roots of unity. -/
private theorem exists_quarters {a : ℕ → ℝ} (ha : ∀ j < 4, a j < a (j + 1))
    (h4 : a 4 = a 0 + 2 * π) :
    ∃ g : Circle ≃ₜ Circle, ∀ j : ℕ, j ≤ 4 → g (Circle.exp (j * (π / 2))) = Circle.exp (a j) := by
  let lin : ℝ → ℝ → ℝ := fun _ x => x * (π / 2)
  let T : ℝ → ℝ → ℝ := fun _ x => Surface.interpolate a 4 x
  have hlinm : ∀ r ∈ Icc (0 : ℝ) 1, StrictMonoOn (lin r) (Icc 0 (4 : ℕ)) :=
    fun r _ x _ y _ hxy => mul_lt_mul_of_pos_right hxy (half_pos Real.pi_pos)
  have hlint : ∀ r ∈ Icc (0 : ℝ) 1, lin r (4 : ℕ) = lin r 0 + 2 * π := fun r _ => by
    simp only [lin]; push_cast; ring
  have hTm : ∀ r ∈ Icc (0 : ℝ) 1, StrictMonoOn (T r) (Icc 0 (4 : ℕ)) := fun r _ =>
    Surface.strictMonoOn_interpolate ha
  have hTv : ∀ j : ℕ, j ≤ 4 → Surface.interpolate a 4 j = a j := fun j hj =>
    Surface.interpolate_natCast a hj
  have hTt : ∀ r ∈ Icc (0 : ℝ) 1, T r (4 : ℕ) = T r 0 + 2 * π := fun r _ => by
    have h := hTv 0 (by norm_num)
    rw [Nat.cast_zero] at h
    simp only [T]
    rw [hTv 4 le_rfl, h, h4]
  have hTc : Continuous fun x => Surface.interpolate a 4 x :=
    Surface.continuous_interpolate (fun _ => continuous_const) continuous_id
  let P : C(Icc (0 : ℝ) (4 : ℕ), Circle) := ⟨fun x => Circle.exp ((x : ℝ) * (π / 2)), by fun_prop⟩
  let Q : C(Icc (0 : ℝ) (4 : ℕ), Circle) :=
    ⟨fun x => Circle.exp (Surface.interpolate a 4 x),
      Circle.exp.continuous.comp (hTc.comp continuous_subtype_val)⟩
  have hcm : ∀ θ : ℝ, circleMap 0 1 θ = (Circle.exp θ : ℂ) := fun θ => by
    simp [circleMap, Circle.coe_exp]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfib : ∀ x y, P x = P y ↔ Q x = Q y := fun x y => by
    have e1 := Surface.polar_eq_iff hlinm hlint h1 h1 x.2 y.2
    have e2 := Surface.polar_eq_iff hTm hTt h1 h1 x.2 y.2
    rw [hcm, hcm, Circle.coe_inj] at e1 e2
    exact e1.trans e2.symm
  have hsurj : ∀ (g : ℝ → ℝ → ℝ), (∀ r ∈ Icc (0 : ℝ) 1, ContinuousOn (g r) (Icc 0 (4 : ℕ))) →
      (∀ r ∈ Icc (0 : ℝ) 1, g r (4 : ℕ) = g r 0 + 2 * π) →
      ∀ w : Circle, ∃ x : Icc (0 : ℝ) (4 : ℕ), Circle.exp (g 1 x) = w := fun g hc ht w => by
    obtain ⟨x, hx, he⟩ := Surface.exists_polarAngle_eq (ρ := 1) hc ht (z := (w : ℂ))
      (by rw [Circle.norm_coe])
    rw [Circle.norm_coe, hcm, Circle.coe_inj] at he
    exact ⟨⟨x, hx⟩, he⟩
  have hPs : Surjective P := fun w => hsurj lin (fun _ _ => by simp only [lin]; fun_prop) hlint w
  have hQs : Surjective Q := fun w => hsurj T (fun _ _ => hTc.continuousOn) hTt w
  set e : Circle → Circle := fun w => Q (surjInv hPs w)
  have he : ∀ x, e (P x) = Q x := fun x => (hfib _ _).1 (surjInv_eq hPs _)
  have hec : Continuous e :=
    (P.continuous.isClosedMap.isQuotientMap P.continuous hPs).continuous_iff.2
      (by rw [show e ∘ P = Q from funext he]; exact Q.continuous)
  have heb : Bijective e := by
    refine ⟨fun y y' hy => ?_, fun z => ?_⟩
    · rw [← surjInv_eq hPs y, ← surjInv_eq hPs y']
      exact (hfib _ _).2 hy
    · obtain ⟨x, rfl⟩ := hQs z
      exact ⟨P x, he x⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e heb) hec, fun j hj => ?_⟩
  show e (Circle.exp (j * (π / 2))) = _
  rw [show Circle.exp (j * (π / 2)) = P ⟨j, Nat.cast_nonneg j, Nat.cast_le.2 hj⟩ from rfl, he]
  show Circle.exp (Surface.interpolate a 4 j) = _
  rw [hTv j hj]

/-- A homeomorphism of the circle read as a map of the unit circle of the plane. -/
private def planeMap (g : Circle ≃ₜ Circle) (z : ℂ) : ℂ :=
  if h : ‖z‖ = 1 then (g ⟨z, mem_sphere_zero_iff_norm.2 h⟩ : ℂ) else 0

private theorem planeMap_coe (g : Circle ≃ₜ Circle) (w : Circle) :
    planeMap g (w : ℂ) = (g w : ℂ) :=
  dif_pos (Circle.norm_coe w)

/-- The cone of a homeomorphism of the circle. -/
private theorem exists_cone (g : Circle ≃ₜ Circle) :
    ∃ G : ℂ ≃ₜ ℂ, ∀ (c : ℝ), 0 ≤ c → ∀ w : Circle, G (c * (w : ℂ)) = c * (g w : ℂ) := by
  have hs : ∀ g : Circle ≃ₜ Circle, ContinuousOn (planeMap g) (sphere (0 : ℂ) 1) ∧
      MapsTo (planeMap g) (sphere (0 : ℂ) 1) (sphere 0 1) := fun g => by
    refine ⟨continuousOn_iff_continuous_domRestrict.2 ?_, fun z hz => ?_⟩
    · have : (fun z : sphere (0 : ℂ) 1 => planeMap g z) =
          fun z : sphere (0 : ℂ) 1 => (g (z : Circle) : ℂ) := funext fun z => planeMap_coe g z
      show Continuous fun z : sphere (0 : ℂ) 1 => planeMap g z
      rw [this]
      exact continuous_subtype_val.comp g.continuous
    · obtain ⟨w, rfl⟩ : ∃ w : Circle, (w : ℂ) = z := ⟨⟨z, hz⟩, rfl⟩
      rw [planeMap_coe, mem_sphere_zero_iff_norm]
      exact Circle.norm_coe _
  have hinv : ∀ g : Circle ≃ₜ Circle, ∀ z ∈ sphere (0 : ℂ) 1,
      planeMap g.symm (planeMap g z) = z := fun g z hz => by
    obtain ⟨w, rfl⟩ : ∃ w : Circle, (w : ℂ) = z := ⟨⟨z, hz⟩, rfl⟩
    rw [planeMap_coe, planeMap_coe, g.symm_apply_apply]
  refine ⟨{ toFun := Jordan.circleCone (planeMap g)
            invFun := Jordan.circleCone (planeMap g.symm)
            left_inv := Jordan.circleCone_circleCone (hs g).2 (hinv g)
            right_inv := Jordan.circleCone_circleCone (hs g.symm).2 (fun z hz => by
              simpa using hinv g.symm z hz)
            continuous_toFun := Jordan.continuous_circleCone (hs g).1 (hs g).2
            continuous_invFun := Jordan.continuous_circleCone (hs g.symm).1 (hs g.symm).2 },
    fun c hc w => ?_⟩
  show Jordan.circleCone (planeMap g) _ = _
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have hn : ‖(c : ℂ) * (w : ℂ)‖ = c := by simp [abs_of_pos hc, Circle.norm_coe]
  rw [Jordan.circleCone, hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hc.ne'),
    planeMap_coe]

/-- **Interleaved rays.**  The pairs of opposite rays in a cyclic order become the two axes. -/
theorem exists_axes {θ : Fin 4 → ℝ} (h : StrictAnti θ) (hturn : θ 0 < θ 3 + 2 * π) :
    ∃ G : ℂ ≃ₜ ℂ, G 0 = 0 ∧ (∀ z, G z ∈ ray (θ 1) ∪ ray (θ 3) ↔ z.im = 0) ∧
      ∀ z, G z ∈ ray (θ 0) ∪ ray (θ 2) ↔ z.re = 0 := by
  let a : ℕ → ℝ := fun j =>
    if j = 0 then θ 3 else if j = 1 then θ 2 else if j = 2 then θ 1 else
      if j = 3 then θ 0 else θ 3 + 2 * π
  obtain ⟨g, hg⟩ := exists_quarters (a := a) (fun j hj => by
    have h23 : θ 3 < θ 2 := h (by decide)
    have h12 : θ 2 < θ 1 := h (by decide)
    have h01 : θ 1 < θ 0 := h (by decide)
    interval_cases j <;> simp [a] <;> linarith) (by simp [a])
  obtain ⟨G, hG⟩ := exists_cone g
  have hexp : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) = (Circle.exp t : ℂ) := fun t =>
    (Circle.coe_exp t).symm
  have hG0 : G 0 = 0 := by simpa using hG 0 le_rfl 1
  -- each ray is the image of a half axis
  have hray : ∀ (j : ℕ), j ≤ 3 → ∀ z, G z ∈ ray (a j) ↔
      z = (‖z‖ : ℂ) * (Circle.exp (j * (π / 2)) : ℂ) := by
    intro j hj z
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hG0, ray]
    obtain ⟨w, hw⟩ : ∃ w : Circle, z = (‖z‖ : ℂ) * (w : ℂ) := by
      refine ⟨⟨z / (‖z‖ : ℂ), Jordan.div_norm_mem_sphere hz⟩, ?_⟩
      show z = (‖z‖ : ℂ) * (z / (‖z‖ : ℂ))
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]
    have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have hGz : G z = (‖z‖ : ℂ) * (g w : ℂ) := by
      conv_lhs => rw [hw]
      exact hG _ (norm_nonneg z) w
    have hGn : ‖G z‖ = ‖z‖ := by simp [hGz, Circle.norm_coe]
    have hzj : z = (‖z‖ : ℂ) * (Circle.exp (j * (π / 2)) : ℂ) ↔ w = Circle.exp (j * (π / 2)) :=
      ⟨fun e => Circle.coe_injective (mul_left_cancel₀ hn (hw.symm.trans e)),
        fun e => e ▸ hw⟩
    rw [hzj, ray, mem_ofPred_eq, hGn, hGz, mul_right_inj' hn, hexp, Circle.coe_inj,
      ← hg j (by omega), g.injective.eq_iff]
  have e0 : (Circle.exp ((0 : ℕ) * (π / 2)) : ℂ) = 1 := by simp
  have e1 : (Circle.exp ((1 : ℕ) * (π / 2)) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]; push_cast; rw [one_mul]; exact Complex.exp_pi_div_two_mul_I
  have e2 : (Circle.exp ((2 : ℕ) * (π / 2)) : ℂ) = -1 := by
    rw [Circle.coe_exp, show ((((2 : ℕ) : ℝ) * (π / 2) : ℝ) : ℂ) = (π : ℂ) by push_cast; ring,
      Complex.exp_pi_mul_I]
  have e3 : (Circle.exp ((3 : ℕ) * (π / 2)) : ℂ) = -Complex.I := by
    rw [Circle.coe_exp, show ((((3 : ℕ) : ℝ) * (π / 2) : ℝ) : ℂ) = (π : ℂ) + (π / 2 : ℂ) by
      push_cast; ring, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_pi_div_two_mul_I]
    ring
  refine ⟨G, hG0, fun z => ?_, fun z => ?_⟩
  · rw [mem_union, show θ 3 = a 0 by simp [a], show θ 1 = a 2 by simp [a], hray 2 (by norm_num),
      hray 0 (by norm_num), e0, e2, mul_one, mul_neg_one]
    constructor
    · rintro (h | h) <;> rw [h] <;> simp
    · intro hz
      have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])
      rw [hz', Complex.norm_real, Real.norm_eq_abs]
      rcases abs_choice z.re with e | e <;> rw [e]
      · exact Or.inr rfl
      · exact Or.inl (by simp)
  · rw [mem_union, show θ 2 = a 1 by simp [a], show θ 0 = a 3 by simp [a], hray 3 le_rfl,
      hray 1 (by norm_num), e1, e3]
    constructor
    · rintro (h | h) <;> rw [h] <;> simp
    · intro hz
      have hz' : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [hz]) (by simp)
      rw [hz']
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rcases abs_choice z.im with e | e <;> rw [e]
      · exact Or.inr rfl
      · exact Or.inl (by push_cast; ring)

end FloerTheory.BorderedUniqueness.Baer

end
