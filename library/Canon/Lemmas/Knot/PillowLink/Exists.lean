/-
The links of closed curves over the pillowcase lie on the arcs of Schubert's normal form.
-/
import Canon.Lemmas.Knot.PillowLink.Push

/-!
# The four arcs of Schubert's normal form

The link of the curves of `Canon.Lemmas.Knot.PillowLink.Curve` lies over the four arcs of Schubert's
normal form, so an orientation-preserving homeomorphism carries it onto these arcs.

## Main definitions and results

* `Knot.PillowLink.pillowPoint`: the points of the pillowcase in the upper and in the lower half of
  the sphere.
* `Knot.PillowLink.exists_homeomorph_arcs`: the homeomorphism.
-/

open Real Set Metric Function
open scoped Manifold

noncomputable section

namespace Knot.PillowLink

/-- There is an increasing change of parameter that undoes the clock. -/
theorem exists_orderIso_clock :
    ∃ θ : ℝ ≃o ℝ, ∀ t ∈ Icc (0 : ℝ) 1, θ t ∈ Icc 0 π ∧ clock (θ t) = t := by
  have hpi := pi_pos
  set f : ℝ → ℝ := fun s => clock (max 0 (min s π)) + (s - max 0 (min s π)) with hf
  have hlo : ∀ {s}, s ≤ 0 → f s = s := fun {s} hs => by
    simp [hf, min_eq_left (hs.trans hpi.le), max_eq_left hs]
  have hmid : ∀ {s}, s ∈ Icc 0 π → f s = clock s := fun {s} hs => by
    simp [hf, min_eq_left hs.2, max_eq_right hs.1]
  have hhi : ∀ {s}, π ≤ s → f s = 1 + (s - π) := fun {s} hs => by
    simp [hf, min_eq_right hs, max_eq_right hpi.le]
  have hmono : StrictMono f := by
    refine StrictMonoOn.Iic_union_Ici (a := 0) (fun a ha b hb h => ?_) fun a ha b hb h => ?_
    · rwa [hlo ha, hlo hb]
    · rcases le_or_gt b π with h1 | h1
      · rw [hmid ⟨ha, h.le.trans h1⟩, hmid ⟨hb, h1⟩]
        exact strictMonoOn_clock ⟨ha, h.le.trans h1⟩ ⟨hb, h1⟩ h
      · rw [hhi h1.le]
        rcases le_or_gt a π with h2 | h2
        · rw [hmid ⟨ha, h2⟩]
          linarith [(clock_mem_Icc ⟨ha, h2⟩).2]
        · rw [hhi h2.le]
          linarith
  have hsurj : Surjective f := fun y => by
    rcases lt_trichotomy y 0 with h | rfl | h
    · exact ⟨y, hlo h.le⟩
    · exact ⟨0, hlo le_rfl⟩
    · rcases le_or_gt y 1 with h1 | h1
      · obtain ⟨s, hs, e⟩ := intermediate_value_Icc hpi.le contDiff_clock.continuous.continuousOn
          (show y ∈ Icc (clock 0) (clock π) by simpa using ⟨h.le, h1⟩)
        exact ⟨s, (hmid hs).trans e⟩
      · exact ⟨y - 1 + π, by rw [hhi (by linarith)]; ring⟩
  refine ⟨(hmono.orderIsoOfSurjective f hsurj).symm, fun t ht => ?_⟩
  set s := (hmono.orderIsoOfSurjective f hsurj).symm t
  have hs : f s = t := (hmono.orderIsoOfSurjective f hsurj).apply_symm_apply t
  have hm : s ∈ Icc 0 π := by
    constructor
    · by_contra! h
      rw [hlo h.le] at hs
      linarith [ht.1]
    · by_contra! h
      rw [hhi h.le] at hs
      linarith [ht.2]
  exact ⟨hm, (hmid hm).symm.trans hs⟩

/-- The product of the cosines has modulus one exactly over the corners. -/
theorem one_sub_sq_eq_zero_iff {x y : ℝ} :
    √(1 - (cos (π * x) * cos (π * y)) ^ 2) = 0 ↔ sin (π * x) = 0 ∧ sin (π * y) = 0 := by
  have sx := sin_sq_add_cos_sq (π * x)
  have sy := sin_sq_add_cos_sq (π * y)
  have e1 : 1 - (cos (π * x) * cos (π * y)) ^ 2 =
      sin (π * x) ^ 2 + cos (π * x) ^ 2 * sin (π * y) ^ 2 := by
    linear_combination -sx - cos (π * x) ^ 2 * sy
  have e2 : 1 - (cos (π * x) * cos (π * y)) ^ 2 =
      sin (π * y) ^ 2 + cos (π * y) ^ 2 * sin (π * x) ^ 2 := by
    linear_combination -sy - cos (π * y) ^ 2 * sx
  rw [sqrt_eq_zero (by rw [e1]; positivity)]
  constructor
  · intro h
    have p1 : 0 ≤ cos (π * x) ^ 2 * sin (π * y) ^ 2 := by positivity
    have p2 : 0 ≤ cos (π * y) ^ 2 * sin (π * x) ^ 2 := by positivity
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)),
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))⟩
  · rintro ⟨h, h'⟩
    rw [e1, h, h']
    ring

/-- The point of the pillowcase with the coordinates `x` and `y`, pushed to the side of `ε`. -/
def pillowPoint (ε x y : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (√2)⁻¹ • !₂[cos (π * x), cos (π * y), ε * √(1 - (cos (π * x) * cos (π * y)) ^ 2),
    sin (π * x) * sin (π * y)]

/-- Translations by even vectors and the point reflection do not change the point of the
pillowcase. -/
theorem pillowPoint_congr (ε : ℝ) {x y x' y' : ℝ} {a b : ℤ}
    (h : (x' = 2 * a + x ∧ y' = 2 * b + y) ∨ (x' = 2 * a - x ∧ y' = 2 * b - y)) :
    pillowPoint ε x y = pillowPoint ε x' y' := by
  have e : ∀ i, lift x y 0 i = lift x' y' 0 i := fun i => by
    rw [lift_eq_iff.2 ⟨rfl, a, b, h⟩]
  have h0 : cos (π * x) = cos (π * x') := e 0
  have h1 : cos (π * y) = cos (π * y') := e 1
  have h3 : sin (π * x) * sin (π * y) = sin (π * x') * sin (π * y') := e 3
  rw [pillowPoint, pillowPoint, h0, h1, h3]

/-- The point of the sphere over `(x, y)` at the height of the pillowcase. -/
theorem coe_unitLift_height {ε : ℝ} (hε : ε ^ 2 = 1) (x y : ℝ) :
    (unitLift x y (ε * √(1 - (cos (π * x) * cos (π * y)) ^ 2))).1 = pillowPoint ε x y := by
  have h1 : (cos (π * x) * cos (π * y)) ^ 2 ≤ 1 := by
    rw [mul_pow]
    exact mul_le_one₀ (cos_sq_le_one _) (sq_nonneg _) (cos_sq_le_one _)
  have h2 : ‖lift x y (ε * √(1 - (cos (π * x) * cos (π * y)) ^ 2))‖ = √2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _), norm_lift_sq, mul_pow ε, hε,
      sq_sqrt (by linarith), sq_sqrt zero_le_two]
    ring
  have h3 : (√2)⁻¹ = ‖lift x y (ε * √(1 - (cos (π * x) * cos (π * y)) ^ 2))‖⁻¹ := by rw [h2]
  rw [pillowPoint, h3]
  rfl

variable {p : ℕ} {q : ℤ}

/-- On the equator the curve runs over a corner. -/
theorem sin_eq_zero_of_sin_eq_zero {c : ℤ} {t : ℝ} (ht : t ∈ Icc 0 (2 * π)) (h : sin t = 0) :
    sin (π * across q t) = 0 ∧ sin (π * along p c t) = 0 := by
  have hz : ∀ {x : ℝ} (n : ℤ), x = n → sin (π * x) = 0 := fun n hx => by
    rw [hx, mul_comm]
    exact sin_int_mul_pi n
  rcases le_or_gt t π with h1 | h1
  · have hm : t ∈ Icc 0 π := ⟨ht.1, h1⟩
    rw [across_of_mem hm, along_of_mem hm]
    refine ⟨?_, hz c rfl⟩
    rcases hm.1.eq_or_lt with rfl | h2
    · simp
    · rcases h1.eq_or_lt with rfl | h3
      · simp
      · exact absurd h (sin_pos_of_pos_of_lt_pi h2 h3).ne'
  · have h4 : t = 2 * π := by
      by_contra h5
      have := sin_pos_of_pos_of_lt_pi (x := t - π) (by linarith)
        (by linarith [lt_of_le_of_ne ht.2 h5])
      rw [sin_sub_pi, h] at this
      simp at this
    obtain rfl : π + π = t := by rw [h4]; ring
    rw [across_add_pi ⟨pi_pos.le, le_rfl⟩, along_add_pi, clock_pi]
    exact ⟨hz (1 - q) (by push_cast; ring), hz (c - p) (by push_cast; ring)⟩

/-- The times of half a period, for either bridge. -/
abbrev Times := Icc (0 : ℝ) π × Fin 2

/-- An orientation-preserving homeomorphism changes the height of the curves to that of the
pillowcase. -/
theorem exists_homeomorph_curve (hc : IsCoprime (p : ℤ) q) (hq : Odd q) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      PreservesSphereOrientation g ∧ ∀ t ∈ Icc 0 π, ∀ b ∈ ({0, 1} : Set ℤ),
        (g (unitLift (across q t) (along p b t) (sin t)) = unitLift (clock t) b
          (1 * √(1 - (cos (π * clock t) * cos (π * b)) ^ 2))) ∧
        g (unitLift (across q (t + π)) (along p b (t + π)) (sin (t + π))) =
          unitLift (1 - q * clock t) (b - p * clock t)
            (-1 * √(1 - (cos (π * (1 - q * clock t)) * cos (π * (b - p * clock t))) ^ 2)) := by
  have : Nonempty Times := ⟨⟨0, left_mem_Icc.2 pi_pos.le⟩, 0⟩
  have hmem : ∀ (i : Fin 2) (t : Times), (t.1 : ℝ) + (i : ℕ) * π ∈ Icc 0 (2 * π) := fun i t => by
    have h1 := t.1.2.1
    have h2 := t.1.2.2
    have hpi := pi_pos
    fin_cases i <;> constructor <;> simp <;> linarith
  have hs : Continuous fun t : Times => (t.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hb : Continuous fun t : Times => (((t.2 : ℕ) : ℤ) : ℝ) :=
    (continuous_of_discreteTopology (f := fun b : Fin 2 => (((b : ℕ) : ℤ) : ℝ))).comp continuous_snd
  have hclock : Continuous clock := contDiff_clock.continuous
  have hac : ∀ i : Fin 2, Continuous fun t : Times => across q (t.1 + (i : ℕ) * π) := fun i =>
    (contDiff_across q).continuous.comp (hs.add continuous_const)
  have hal : ∀ i : Fin 2, Continuous fun t : Times =>
      along p (t.2 : ℕ) (t.1 + (i : ℕ) * π) := fun i =>
    hb.sub (continuous_const.mul (hclock.comp ((hs.add continuous_const).sub continuous_const)))
  have hsin : ∀ (i : Fin 2) (t : Times),
      0 ≤ (-1) ^ (i : ℕ) * sin (t.1 + (i : ℕ) * π) := fun i t => by
    have h := sin_nonneg_of_nonneg_of_le_pi t.1.2.1 t.1.2.2
    fin_cases i <;> simp [sin_add_pi, h]
  have hinj : ∀ (i : Fin 2) (s t : Times),
      lift (across q (s.1 + (i : ℕ) * π)) (along p (s.2 : ℕ) (s.1 + (i : ℕ) * π)) 0 =
        lift (across q (t.1 + (i : ℕ) * π)) (along p (t.2 : ℕ) (t.1 + (i : ℕ) * π)) 0 → s = t := by
    intro i s t e
    have hside : (s.1 : ℝ) + (i : ℕ) * π ∈ Icc 0 π ∧ (t.1 : ℝ) + (i : ℕ) * π ∈ Icc 0 π ∨
        (s.1 : ℝ) + (i : ℕ) * π ∈ Icc π (2 * π) ∧ (t.1 : ℝ) + (i : ℕ) * π ∈ Icc π (2 * π) := by
      have hs := s.1.2
      have ht := t.1.2
      fin_cases i
      · exact .inl (by simp)
      · refine .inr ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [hs.1, hs.2, ht.1, ht.2]
    obtain ⟨h1, h2⟩ := eq_of_lift_eq hc hq hside e
    have h3 := s.2.2
    have h4 := t.2.2
    exact Prod.ext (Subtype.ext (by simpa using h1)) (Fin.ext (by omega))
  have hz : ∀ (i : Fin 2) (t : Times), sin (t.1 + (i : ℕ) * π) = 0 ↔
      (-1) ^ (i : ℕ) * √(1 - (cos (π * across q (t.1 + (i : ℕ) * π)) *
        cos (π * along p (t.2 : ℕ) (t.1 + (i : ℕ) * π))) ^ 2) = 0 := fun i t => by
    rw [mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num)), one_sub_sq_eq_zero_iff]
    refine ⟨sin_eq_zero_of_sin_eq_zero (hmem i t), fun h => ?_⟩
    by_contra h1
    exact (sin_ne_zero_or (p := p) (c := (t.2 : ℕ)) hc h1).elim (fun h2 => h2 h.1) fun h2 => h2 h.2
  obtain ⟨g, hg, hgt⟩ := exists_change_of_height (T := Times)
    (x := fun i t => across q (t.1 + (i : ℕ) * π))
    (y := fun i t => along p (t.2 : ℕ) (t.1 + (i : ℕ) * π))
    (h := fun i t => sin (t.1 + (i : ℕ) * π))
    (h' := fun i t => (-1) ^ (i : ℕ) * √(1 - (cos (π * across q (t.1 + (i : ℕ) * π)) *
      cos (π * along p (t.2 : ℕ) (t.1 + (i : ℕ) * π))) ^ 2))
    hac hal (fun i => by fun_prop) (fun i => by fun_prop) hinj hz
    (fun t => ⟨by simpa using hsin 0 t, by simp⟩) fun t => ⟨by simpa using hsin 1 t, by simp⟩
  refine ⟨g, hg, fun t ht b hb => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, ((j : ℕ) : ℤ) = b := by
    rcases hb with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have h0 := hgt 0 (⟨t, ht⟩, j)
  have h1 := hgt 1 (⟨t, ht⟩, j)
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
    pow_zero, pow_one] at h0 h1
  rw [across_of_mem ht, along_of_mem ht] at h0
  rw [across_add_pi ht, along_add_pi] at h1
  rw [across_of_mem ht, along_of_mem ht, across_add_pi ht, along_add_pi]
  exact ⟨by simpa using h0, by simpa using h1⟩

/-- Bridges whose numbers differ by an even number are the same. -/
theorem curve_eq_of_dvd {c c' : ℤ} (h : (2 : ℤ) ∣ c' - c) (t : ℝ) :
    curve p q c t = curve p q c' t := by
  obtain ⟨b, hb⟩ := h
  have hb' : (c' : ℝ) - c = 2 * b := by exact_mod_cast hb
  exact lift_eq_iff.2 ⟨rfl, 0, b, .inl ⟨by simp, by rw [along, along]; linarith⟩⟩

/-- Every point of the curves belongs to the first period of the curve of one of two bridges. -/
theorem exists_curve_eq (hq : Odd q) (c : ℤ) (t : ℝ) : ∃ s ∈ Icc 0 π, ∃ b ∈ ({0, 1} : Set ℤ),
    curve p q c t = curve p q b s ∨ curve p q c t = curve p q b (s + π) := by
  obtain ⟨k, s, hs, rfl⟩ := exists_add_int_mul_two_pi t
  rw [curve_add_int_mul_two_pi hq,
    curve_eq_of_dvd (c' := (c - k * p) % 2) (Dvd.intro (-((c - k * p) / 2)) (by omega))]
  have hb : (c - k * p) % 2 ∈ ({0, 1} : Set ℤ) := by
    simp only [mem_insert_iff, mem_singleton_iff]
    omega
  rcases le_or_gt s π with h | h
  · exact ⟨s, ⟨hs.1, h⟩, _, hb, .inl rfl⟩
  · exact ⟨s - π, ⟨by linarith, by linarith [hs.2]⟩, _, hb, .inr (by rw [sub_add_cancel])⟩

/-- An orientation-preserving homeomorphism carries the link of the curves that begin at the bridges
`c i` onto the four arcs of Schubert's normal form.  Both bridges are run through forward, and every
component begins at one of them. -/
theorem exists_homeomorph_arcs (hc : IsCoprime (p : ℤ) q) (hq : Odd q) {n m : ℕ} (hm : 0 < m)
    {c : Fin n → ℤ} (hcs : ∀ b : ℤ, ∃ i k, (2 : ℤ) ∣ b - (c i - k * p))
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : ∀ i t, (K i t : EuclideanSpace ℝ (Fin 4)) =
      ‖curve p q (c i) (m * t)‖⁻¹ • curve p q (c i) (m * t)) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      PreservesSphereOrientation g ∧
        g '' K.carrier = {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ b ∈ ({0, 1} : Set ℝ),
          z.1 = pillowPoint 1 t b ∨ z.1 = pillowPoint (-1) (q * t) (p * t + b)} ∧
        (∀ b ∈ ({0, 1} : Set ℝ), ∃ (i : Fin n) (θ : ℝ ≃o ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
          (g (K i (θ t))).1 = pillowPoint 1 t b) ∧
        ∀ i, ∃ b ∈ ({0, 1} : Set ℝ), (g (K i 0)).1 = pillowPoint 1 0 b := by
  obtain ⟨g, hg, hgt⟩ := exists_homeomorph_curve hc hq
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  -- the homeomorphism in terms of the curves
  let u : ℤ → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun b t =>
    unitLift (across q t) (along p b t) (sin t)
  have hu : ∀ {b b' t t'}, curve p q b t = curve p q b' t' → u b t = u b' t' := fun {b b' t t'} e =>
    Subtype.ext (show ‖curve p q b t‖⁻¹ • curve p q b t = ‖curve p q b' t'‖⁻¹ • curve p q b' t' by
      rw [e])
  have hKu : ∀ i t, K i t = u (c i) (m * t) := fun i t => Subtype.ext (hK i t)
  have hup : ∀ t ∈ Icc 0 π, ∀ b ∈ ({0, 1} : Set ℤ), (g (u b t)).1 = pillowPoint 1 (clock t) b :=
    fun t ht b hb => by rw [(hgt t ht b hb).1, coe_unitLift_height (one_pow 2)]
  have hlo : ∀ t ∈ Icc 0 π, ∀ b ∈ ({0, 1} : Set ℤ), (g (u b (t + π))).1 =
      pillowPoint (-1) (1 - q * clock t) (b - p * clock t) :=
    fun t ht b hb => by rw [(hgt t ht b hb).2, coe_unitLift_height neg_one_sq]
  have hmeet : ∀ (b : ℤ), ∃ i k, ∀ t, K i ((t + (k : ℤ) * (2 * π)) / m) = u b t := fun b => by
    obtain ⟨i, k, h⟩ := hcs b
    refine ⟨i, k, fun t => ?_⟩
    rw [hKu, mul_div_cancel₀ _ hm0.ne']
    exact hu ((curve_add_int_mul_two_pi hq _ _ _).trans (curve_eq_of_dvd h t))
  obtain ⟨θ, hθ⟩ := exists_orderIso_clock
  have hbit : ∀ a : ℤ,
      a % 2 ∈ ({0, 1} : Set ℤ) ∧ ((a % 2 : ℤ) : ℝ) ∈ ({0, 1} : Set ℝ) := fun a => by
    rcases Int.emod_two_eq_zero_or_one a with h | h <;> simp [h]
  have hbit' : ∀ b ∈ ({0, 1} : Set ℝ), ∃ a ∈ ({0, 1} : Set ℤ), (a : ℝ) = b := fun b hb => by
    rcases hb with rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
  have hq2 := hq
  obtain ⟨r, rfl⟩ := hq2
  refine ⟨g, hg, Set.ext fun z => ⟨?_, ?_⟩, fun b hb => ?_, fun i => ?_⟩
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [hKu]
    obtain ⟨s, hs, b, hb, e | e⟩ := exists_curve_eq hq (c i) (m * t)
    · refine ⟨clock s, clock_mem_Icc hs, b, ?_, .inl ?_⟩
      · rcases hb with rfl | rfl <;> simp
      · rw [hu e, hup s hs b hb]
    · have h1 := clock_mem_Icc hs
      refine ⟨1 - clock s, ⟨by linarith [h1.2], by linarith [h1.1]⟩, _, (hbit (b - p)).2, .inr ?_⟩
      rw [hu e, hlo s hs b hb]
      refine pillowPoint_congr (-1) (a := r) (b := -((b - p) / 2)) (.inl ⟨?_, ?_⟩)
      · push_cast
        ring
      · rw [Int.emod_def]
        push_cast
        ring
  · rintro ⟨t, ht, b, hb, e | e⟩
    · obtain ⟨a, ha, rfl⟩ := hbit' b hb
      obtain ⟨i, k, h⟩ := hmeet a
      refine ⟨_, mem_iUnion.2 ⟨i, _, h (θ t)⟩, Subtype.ext ?_⟩
      rw [e, hup _ (hθ t ht).1 a ha, (hθ t ht).2]
    · obtain ⟨a, ha, rfl⟩ := hbit' b hb
      obtain ⟨i, k, h⟩ := hmeet ((p + a) % 2)
      have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨_, mem_iUnion.2 ⟨i, _, h (θ (1 - t) + π)⟩, Subtype.ext ?_⟩
      rw [e, hlo _ (hθ _ ht').1 _ (hbit (p + a)).1, (hθ _ ht').2]
      refine pillowPoint_congr (-1) (a := r) (b := (p + a) / 2) (.inl ⟨?_, ?_⟩)
      · push_cast
        ring
      · rw [Int.emod_def]
        push_cast
        ring
  · obtain ⟨a, ha, rfl⟩ := hbit' b hb
    obtain ⟨i, k, h⟩ := hmeet a
    refine ⟨i, θ.trans ((OrderIso.addRight ((k : ℤ) * (2 * π))).trans
      (OrderIso.divRight₀ (m : ℝ) hm0)), fun t ht => ?_⟩
    have e := hup _ (hθ t ht).1 a ha
    rw [(hθ t ht).2, ← h] at e
    exact e
  · refine ⟨_, (hbit (c i)).2, ?_⟩
    have e := hup 0 (left_mem_Icc.2 pi_pos.le) _ (hbit (c i)).1
    rwa [clock_zero, ← hu (curve_eq_of_dvd (c := c i) (Dvd.intro (-(c i / 2)) (by omega)) 0),
      show (0 : ℝ) = m * 0 by simp, ← hKu, mul_zero] at e

end Knot.PillowLink
