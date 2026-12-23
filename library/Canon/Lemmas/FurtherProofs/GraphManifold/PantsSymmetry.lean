/-
Homeomorphisms of the pair of pants that permute its boundary circles.
-/
import Canon.Manifold3.SeifertManifold

/-!
# Symmetries of the pair of pants

The pair of pants `Manifold3.holedAnnulus 1` is the annulus `1/4 ≤ |z| ≤ 2` without the disc of
radius `1/4` about `3/4`.  Every permutation of its boundary circles is induced by a homeomorphism
that keeps their coordinates, those of `Manifold3.boundaryCircle 1`:
`GraphManifold.exists_pants_perm`.

The two holes are exchanged by a half turn about the point in the middle, followed by half turns of
their collars.  The outer and the inner circle are exchanged by the inversion `z ↦ 1 / (2 z)`, which
moves the circle of the hole by a Möbius map of its disc; this is undone in the collar of the hole.
-/

open Manifold3 Metric Real

noncomputable section

namespace FurtherProofs.GraphManifold

private theorem holeCentre_one : holeCentre 1 0 = 3 / 4 := by
  have h : √(1 / 2 + (1 / (4 * ((1 : ℕ) : ℝ))) ^ 2) = 3 / 4 := by
    rw [show (1 : ℝ) / 2 + (1 / (4 * ((1 : ℕ) : ℝ))) ^ 2 = (3 / 4) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [holeCentre, h]
  simp

private theorem mem_pants {z : ℂ} :
    z ∈ holedAnnulus 1 ↔ ‖z‖ ≤ 2 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 3 / 4‖ := by
  simp [holedAnnulus, holeCentre_one, dist_eq_norm, and_assoc]

/-- The outer circle of the pair of pants. -/
theorem boundaryCircle_zero (u : Circle) : (boundaryCircle 1 0 u : ℂ) = 2 * u := by
  change ((2 : ℝ) : ℂ) * u = _
  simp

/-- The inner circle of the pair of pants. -/
theorem boundaryCircle_one (u : Circle) :
    (boundaryCircle 1 1 u : ℂ) = 1 / 4 * (u⁻¹ : Circle) := by
  change ((1 / 4 : ℝ) : ℂ) * (u⁻¹ : Circle) = _
  simp

/-- The circle of the hole of the pair of pants. -/
theorem boundaryCircle_two (u : Circle) :
    (boundaryCircle 1 2 u : ℂ) = 3 / 4 + 1 / 4 * (u⁻¹ : Circle) := by
  change holeCentre 1 0 + ((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * (u⁻¹ : Circle) = _
  simp [holeCentre_one]

/-! ### Half turns in collars -/

/-- The function that falls from `1` at the radius `a` to `0` at the radius `b`. -/
private def cutoff (a b : ℝ) : C(ℝ, ℝ) :=
  ⟨fun r => max 0 (min 1 ((b - r) / (b - a))), by fun_prop⟩

private theorem cutoff_of_le {a b r : ℝ} (hab : a < b) (hr : r ≤ a) : cutoff a b r = 1 := by
  have h : 1 ≤ (b - r) / (b - a) := (one_le_div₀ (by linarith)).2 (by linarith)
  simp [cutoff, min_eq_left h]

private theorem cutoff_of_ge {a b r : ℝ} (hab : a < b) (hr : b ≤ r) : cutoff a b r = 0 := by
  have h : (b - r) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [cutoff, min_eq_right (h.trans zero_le_one), max_eq_left h]

/-- The half turn about `c` of the disc of radius `a`, which dies out at the radius `b`. -/
private def halfTurn (c : ℂ) (a b : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := c + Circle.exp (π * cutoff a b ‖z - c‖) * (z - c)
  invFun z := c + Circle.exp (-(π * cutoff a b ‖z - c‖)) * (z - c)
  left_inv z := by simp [Circle.norm_coe, -Circle.coe_exp]
  right_inv z := by simp [Circle.norm_coe, -Circle.coe_exp]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem norm_halfTurn_sub (c : ℂ) (a b : ℝ) (z : ℂ) : ‖halfTurn c a b z - c‖ = ‖z - c‖ := by
  simp [halfTurn, Circle.norm_coe, -Circle.coe_exp]

private theorem halfTurn_of_le {a b : ℝ} (hab : a < b) {c z : ℂ} (hz : ‖z - c‖ ≤ a) :
    halfTurn c a b z = 2 * c - z := by
  simp [halfTurn, cutoff_of_le hab hz]
  ring

private theorem halfTurn_of_ge {a b : ℝ} (hab : a < b) {c z : ℂ} (hz : b ≤ ‖z - c‖) :
    halfTurn c a b z = z := by
  simp [halfTurn, cutoff_of_ge hab hz]

/-! ### The exchange of the two holes -/

private theorem norm_three_quarters : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by simp

private theorem norm_three_eighths : ‖(3 / 8 : ℂ)‖ = 3 / 8 := by simp

/-- The half turn of the collar of the inner circle. -/
private def turnInner : holedAnnulus 1 ≃ₜ holedAnnulus 1 :=
  (halfTurn 0 (1 / 4) (3 / 8)).subtype fun z => by
    obtain h | h := le_or_gt (3 / 8) ‖z - 0‖
    · rw [halfTurn_of_ge (by norm_num) h]
    · have key {w : ℂ} (hw : ‖w - 0‖ < 3 / 8) : w ∈ holedAnnulus 1 ↔ 1 / 4 ≤ ‖w - 0‖ := by
        rw [sub_zero] at hw ⊢
        have := norm_sub_norm_le (3 / 4) w
        rw [norm_three_quarters, norm_sub_rev] at this
        rw [mem_pants]
        exact ⟨fun h => h.2.1, fun h => ⟨by linarith, h, by linarith⟩⟩
      change _ ∈ holedAnnulus 1 ↔ _ ∈ holedAnnulus 1
      rw [key h, key (by rwa [norm_halfTurn_sub]), norm_halfTurn_sub]

private theorem mem_pants_of_lt {z : ℂ} (hz : ‖z - 3 / 4‖ < 3 / 8) :
    z ∈ holedAnnulus 1 ↔ 1 / 4 ≤ ‖z - 3 / 4‖ := by
  have h1 := norm_sub_norm_le (3 / 4) z
  have h2 := norm_sub_norm_le z (3 / 4)
  rw [norm_three_quarters, norm_sub_rev] at h1
  rw [norm_three_quarters] at h2
  rw [mem_pants]
  exact ⟨fun h => h.2.2, fun h => ⟨by linarith, by linarith, h⟩⟩

/-- The half turn of the collar of the hole about `3 / 4`. -/
private def turnHole : holedAnnulus 1 ≃ₜ holedAnnulus 1 :=
  (halfTurn (3 / 4) (1 / 4) (3 / 8)).subtype fun z => by
    obtain h | h := le_or_gt (3 / 8) ‖z - 3 / 4‖
    · rw [halfTurn_of_ge (by norm_num) h]
    · rw [mem_pants_of_lt h, mem_pants_of_lt (by rwa [norm_halfTurn_sub]), norm_halfTurn_sub]

/-- The half turn that exchanges the two holes. -/
private def turnHoles : holedAnnulus 1 ≃ₜ holedAnnulus 1 :=
  (halfTurn (3 / 8) (5 / 8) (13 / 8)).subtype fun z => by
    obtain h | h := le_or_gt (13 / 8) ‖z - 3 / 8‖
    · rw [halfTurn_of_ge (by norm_num) h]
    obtain h' | h' := le_or_gt ‖z - 3 / 8‖ (5 / 8)
    · have h1 := norm_add_le (z - 3 / 8) (3 / 8)
      have h2 := norm_sub_le (z - 3 / 8) (3 / 8)
      rw [norm_three_eighths] at h1 h2
      rw [halfTurn_of_le (by norm_num) h', mem_pants, mem_pants,
        show 2 * (3 / 8) - z - 3 / 4 = -z by ring, norm_neg, ← norm_neg (2 * (3 / 8) - z),
        show -(2 * (3 / 8) - z) = z - 3 / 4 by ring]
      ring_nf at h1 h2 h' ⊢
      exact ⟨fun h => ⟨by linarith, h.2.2, h.2.1⟩, fun h => ⟨by linarith, h.2.2, h.2.1⟩⟩
    · have key {w : ℂ} (hw : 5 / 8 < ‖w - 3 / 8‖) (hw' : ‖w - 3 / 8‖ < 13 / 8) :
          w ∈ holedAnnulus 1 := by
        have h1 := norm_sub_norm_le (w - 3 / 8) (3 / 8)
        have h2 := norm_sub_norm_le (w - 3 / 8) (-(3 / 8))
        have h3 := norm_add_le (w - 3 / 8) (3 / 8)
        rw [norm_three_eighths] at h1 h3
        rw [norm_neg, norm_three_eighths] at h2
        ring_nf at h1 h2 h3 hw hw'
        rw [mem_pants]
        ring_nf
        exact ⟨by linarith, by linarith, by linarith⟩
      exact iff_of_true (key h' h) (key (by rwa [norm_halfTurn_sub]) (by rwa [norm_halfTurn_sub]))

private theorem norm_le_of_eq (p q : ℝ) {z : ℂ} {w : Circle} {r : ℝ} (hz : z = p + q * w)
    (hr : |p| + |q| ≤ r) : ‖z‖ ≤ r := by
  refine le_trans ?_ hr
  simpa [hz, Circle.norm_coe] using norm_add_le (p : ℂ) (q * w)

private theorem le_norm_of_eq (p q : ℝ) {z : ℂ} {w : Circle} {r : ℝ} (hz : z = p + q * w)
    (hr : r ≤ |(|p| - |q|)|) : r ≤ ‖z‖ := by
  refine hr.trans ?_
  simpa [hz, Circle.norm_coe] using abs_norm_sub_norm_le (p : ℂ) (-(q * w))

/-- The two holes may be exchanged. -/
private theorem exists_swap_holes :
    ∃ h : holedAnnulus 1 ≃ₜ holedAnnulus 1,
      ∀ i u, h (boundaryCircle 1 i u) = boundaryCircle 1 (Equiv.swap 1 2 i) u := by
  refine ⟨(turnInner.trans turnHole).trans turnHoles, fun i u => Subtype.ext ?_⟩
  change halfTurn _ _ _ (halfTurn _ _ _ (halfTurn _ _ _ (boundaryCircle 1 i u))) = _
  have hab : (1 / 4 : ℝ) < 3 / 8 := by norm_num
  have hcd : (5 / 8 : ℝ) < 13 / 8 := by norm_num
  fin_cases i
  · change halfTurn _ _ _ (halfTurn _ _ _ (halfTurn _ _ _ (boundaryCircle 1 0 u))) =
      (boundaryCircle 1 0 u : ℂ)
    rw [boundaryCircle_zero, halfTurn_of_ge (c := 0) hab, halfTurn_of_ge hab,
      halfTurn_of_ge hcd]
    · exact le_norm_of_eq (-3 / 8) 2 (w := u) (by push_cast; ring) (by norm_num)
    · exact le_norm_of_eq (-3 / 4) 2 (w := u) (by push_cast; ring) (by norm_num)
    · exact le_norm_of_eq 0 2 (w := u) (by push_cast; ring) (by norm_num)
  · change halfTurn _ _ _ (halfTurn _ _ _ (halfTurn _ _ _ (boundaryCircle 1 1 u))) =
      (boundaryCircle 1 2 u : ℂ)
    rw [boundaryCircle_one, boundaryCircle_two, halfTurn_of_le (c := 0) hab,
      halfTurn_of_ge hab, halfTurn_of_le hcd]
    · ring
    · exact norm_le_of_eq (-3 / 8) (-1 / 4) (w := u⁻¹) (by push_cast; ring) (by norm_num)
    · exact le_norm_of_eq (-3 / 4) (-1 / 4) (w := u⁻¹) (by push_cast; ring) (by norm_num)
    · exact norm_le_of_eq 0 (1 / 4) (w := u⁻¹) (by push_cast; ring) (by norm_num)
  · change halfTurn _ _ _ (halfTurn _ _ _ (halfTurn _ _ _ (boundaryCircle 1 2 u))) =
      (boundaryCircle 1 1 u : ℂ)
    rw [boundaryCircle_two, boundaryCircle_one, halfTurn_of_ge (c := 0) hab,
      halfTurn_of_le hab, halfTurn_of_le hcd]
    · ring
    · exact norm_le_of_eq (3 / 8) (-1 / 4) (w := u⁻¹) (by push_cast; ring) (by norm_num)
    · exact norm_le_of_eq 0 (1 / 4) (w := u⁻¹) (by push_cast; ring) (by norm_num)
    · exact le_norm_of_eq (3 / 4) (1 / 4) (w := u⁻¹) (by push_cast; ring) (by norm_num)

/-! ### The exchange of the outer and the inner circle -/

/-- The inversion `z ↦ 1 / (2 z)`. -/
private def inversion : holedAnnulus 1 ≃ₜ holedAnnulus 1 :=
  have ne (z : holedAnnulus 1) : (z : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith [(mem_pants.1 z.2).2.1])
  have mem (z : holedAnnulus 1) : (2 * z : ℂ)⁻¹ ∈ holedAnnulus 1 := by
    obtain ⟨h1, h2, h3⟩ := mem_pants.1 z.2
    have h0 : 0 < ‖(z : ℂ)‖ := by linarith
    have h : ‖(2 * z : ℂ)⁻¹‖ = 1 / (2 * ‖(z : ℂ)‖) := by simp
    have h' : (2 * z : ℂ)⁻¹ - 3 / 4 = (2 - 3 * z) / (4 * z) := by
      field_simp [ne z]
      ring
    rw [mem_pants, h, h', norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [← sq_le_sq₀ (by positivity) (by positivity), Complex.sq_norm, Complex.normSq_apply] at h3 ⊢
    rw [mul_pow, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    simp at h3 ⊢
    linarith
  { toFun z := ⟨(2 * z : ℂ)⁻¹, mem z⟩
    invFun z := ⟨(2 * z : ℂ)⁻¹, mem z⟩
    left_inv z := Subtype.ext (by simp; ring)
    right_inv z := Subtype.ext (by simp; ring)
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.inv₀ (by fun_prop) fun z => ?_) _
      simpa using ne z
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.inv₀ (by fun_prop) fun z => ?_) _
      simpa using ne z }

/-- In the collar of the hole about `3 / 4`, the circles about `3 / 4` are moved by Möbius maps of
the disc, from that with the parameter `a` on the boundary to the identity. -/
private def moebius (a : ℝ) (z : ℂ) : ℂ :=
  3 / 4 + ‖z - 3 / 4‖ * (z - 3 / 4 + a * cutoff (1 / 4) (3 / 8) ‖z - 3 / 4‖ * ‖z - 3 / 4‖) /
    (‖z - 3 / 4‖ + a * cutoff (1 / 4) (3 / 8) ‖z - 3 / 4‖ * (z - 3 / 4))

private theorem abs_mul_cutoff_lt {a : ℝ} (ha : |a| < 1) (r : ℝ) :
    |a * cutoff (1 / 4) (3 / 8) r| < 1 := by
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg a) ?_).trans_lt ha
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

/-- A Möbius map of the disc of radius `‖x‖`, at the boundary point `x`. -/
private theorem moebius_aux {s : ℝ} {x : ℂ} (hs : |s| < 1) (hx : x ≠ 0) :
    (‖x‖ + s * x : ℂ) ≠ 0 ∧ ‖‖x‖ * (x + s * ‖x‖) / (‖x‖ + s * x : ℂ)‖ = ‖x‖ := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h : (‖x‖ + s * x : ℂ) ≠ 0 := fun h => by
    have := congrArg norm (eq_neg_of_add_eq_zero_left h)
    simp at this
    nlinarith
  refine ⟨h, ?_⟩
  have h' : ‖x + s * ‖x‖‖ = ‖(‖x‖ + s * x : ℂ)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    have := Complex.sq_norm x
    rw [Complex.normSq_apply] at this ⊢
    rw [Complex.normSq_apply]
    simp
    linear_combination (s ^ 2 - 1) * this
  rw [norm_div, norm_mul, h', mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h)]
  simp

private theorem norm_moebius_sub {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : z ≠ 3 / 4) :
    ‖moebius a z - 3 / 4‖ = ‖z - 3 / 4‖ := by
  have := (moebius_aux (abs_mul_cutoff_lt ha ‖z - 3 / 4‖) (sub_ne_zero.2 hz)).2
  push_cast at this
  rwa [moebius, add_sub_cancel_left]

private theorem moebius_inverse {r s x : ℂ} (hr : r ≠ 0) (hs : 1 - s ^ 2 ≠ 0) (h : r + s * x ≠ 0) :
    r * (r * (x + s * r) / (r + s * x) + -s * r) / (r + -s * (r * (x + s * r) / (r + s * x))) =
      x := by
  rw [div_add' _ _ _ h, ← mul_div_assoc, ← mul_div_assoc, add_div' _ _ _ h,
    div_div_div_cancel_right₀ h,
    show r * (r * (x + s * r) + -s * r * (r + s * x)) = x * (r ^ 2 * (1 - s ^ 2)) by ring,
    show r * (r + s * x) + -s * (r * (x + s * r)) = r ^ 2 * (1 - s ^ 2) by ring]
  exact mul_div_cancel_right₀ x (mul_ne_zero (pow_ne_zero 2 hr) hs)

private theorem moebius_neg_moebius {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : z ≠ 3 / 4) :
    moebius (-a) (moebius a z) = z := by
  have h0 := sub_ne_zero.2 hz
  have h := (moebius_aux (abs_mul_cutoff_lt ha ‖z - 3 / 4‖) h0).1
  have hs := abs_lt.1 (abs_mul_cutoff_lt ha ‖z - 3 / 4‖)
  have hs' : (1 - (a * cutoff (1 / 4) (3 / 8) ‖z - 3 / 4‖ : ℝ) ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast (by nlinarith : 0 < 1 - (a * cutoff (1 / 4) (3 / 8) ‖z - 3 / 4‖) ^ 2).ne'
  have := moebius_inverse (by exact_mod_cast norm_ne_zero_iff.2 h0) hs' h
  rw [moebius, norm_moebius_sub ha hz, moebius, add_sub_cancel_left]
  push_cast at this ⊢
  rw [neg_mul, this, add_sub_cancel]

private theorem moebius_of_ge (a : ℝ) {z : ℂ} (hz : 3 / 8 ≤ ‖z - 3 / 4‖) : moebius a z = z := by
  have h : (‖z - 3 / 4‖ : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : 0 < ‖z - 3 / 4‖).ne'
  rw [moebius, cutoff_of_ge (by norm_num) hz]
  simp [h]

private theorem moebius_mem {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : z ∈ holedAnnulus 1) :
    moebius a z ∈ holedAnnulus 1 := by
  obtain h | h := le_or_gt (3 / 8) ‖z - 3 / 4‖
  · rwa [moebius_of_ge a h]
  · have hz' : z ≠ 3 / 4 := by
      rintro rfl
      exact absurd (mem_pants.1 hz).2.2 (by norm_num)
    rwa [mem_pants_of_lt (by rwa [norm_moebius_sub ha hz']), norm_moebius_sub ha hz',
      ← mem_pants_of_lt h]

/-- The homeomorphism that moves the collar of the hole by Möbius maps. -/
private def moebiusHomeo {a : ℝ} (ha : |a| < 1) : holedAnnulus 1 ≃ₜ holedAnnulus 1 :=
  have ne (z : holedAnnulus 1) : (z : ℂ) ≠ 3 / 4 := fun h => by
    have := (mem_pants.1 z.2).2.2
    rw [h] at this
    norm_num at this
  have ha' : |-a| < 1 := by rwa [abs_neg]
  have cont {b : ℝ} (hb : |b| < 1) : Continuous fun z : holedAnnulus 1 => moebius b z := by
    refine continuous_const.add (Continuous.div₀ (by fun_prop) (by fun_prop) fun z => ?_)
    have := (moebius_aux (abs_mul_cutoff_lt hb ‖(z : ℂ) - 3 / 4‖) (sub_ne_zero.2 (ne z))).1
    push_cast at this
    exact this
  { toFun z := ⟨moebius a z, moebius_mem ha z.2⟩
    invFun z := ⟨moebius (-a) z, moebius_mem ha' z.2⟩
    left_inv z := Subtype.ext (moebius_neg_moebius ha (ne z))
    right_inv z := Subtype.ext (by simpa using moebius_neg_moebius ha' (ne z))
    continuous_toFun := (cont ha).subtype_mk _
    continuous_invFun := (cont ha').subtype_mk _ }

/-- The inversion acts on the circle of the hole by a Möbius map and a half turn. -/
private theorem moebius_halfTurn {w : ℂ} (hw : ‖w‖ = 1) :
    moebius (-1 / 3) (halfTurn (3 / 4) (1 / 4) (3 / 8) (2 * (3 / 4 + 1 / 4 * w))⁻¹) =
      3 / 4 + 1 / 4 * w := by
  obtain ⟨h, hv⟩ := moebius_aux (s := 1 / 3) (by norm_num [abs_div])
    (norm_ne_zero_iff.1 (hw.symm ▸ one_ne_zero : ‖w‖ ≠ 0))
  rw [hw] at h hv
  push_cast at h hv
  have hi := moebius_inverse (r := 1) (s := 1 / 3) one_ne_zero (by norm_num) h
  obtain ⟨v, hvd⟩ : ∃ v, v = 1 * (w + 1 / 3 * 1) / (1 + 1 / 3 * w) := ⟨_, rfl⟩
  have h' : (2 * (3 / 4 + 1 / 4 * w))⁻¹ = 3 / 4 - 1 / 4 * v := by
    have hvw : v * (1 + 1 / 3 * w) = 1 * (w + 1 / 3 * 1) := by rw [hvd, div_mul_cancel₀ _ h]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -3 / 8 * hvw)
  rw [← hvd] at hi hv
  have hv' : ‖1 / 4 * v‖ = 1 / 4 := by simp [hv]
  rw [h', halfTurn_of_le (by norm_num) (by simp [hv]), show 2 * (3 / 4) - (3 / 4 - 1 / 4 * v) =
    3 / 4 + 1 / 4 * v by ring, moebius, add_sub_cancel_left, hv',
    cutoff_of_le (by norm_num) le_rfl, ← hi]
  push_cast
  rw [show (1 / 4 + -1 / 3 * 1 * (1 / 4 * v) : ℂ) = 1 / 4 * (1 + -(1 / 3) * v) by ring,
    ← div_div]
  ring

/-- The outer and the inner circle may be exchanged. -/
private theorem exists_swap_circles :
    ∃ h : holedAnnulus 1 ≃ₜ holedAnnulus 1,
      ∀ i u, h (boundaryCircle 1 i u) = boundaryCircle 1 (Equiv.swap 0 1 i) u := by
  have ha : |(-1 / 3 : ℝ)| < 1 := by norm_num [abs_div]
  refine ⟨(inversion.trans turnHole).trans (moebiusHomeo ha), fun i u => Subtype.ext ?_⟩
  have hab : (1 / 4 : ℝ) < 3 / 8 := by norm_num
  have hu : (u : ℂ) ≠ 0 := u.coe_ne_zero
  have far {z : ℂ} (hz : 3 / 8 ≤ ‖z - 3 / 4‖) :
      moebius (-1 / 3) (halfTurn (3 / 4) (1 / 4) (3 / 8) z) = z := by
    rw [halfTurn_of_ge hab hz, moebius_of_ge _ hz]
  fin_cases i
  · change moebius (-1 / 3) (halfTurn _ _ _ (2 * (boundaryCircle 1 0 u : ℂ))⁻¹) =
      (boundaryCircle 1 1 u : ℂ)
    have h : (2 * (2 * u) : ℂ)⁻¹ = 1 / 4 * (u⁻¹ : Circle) := by
      rw [Circle.coe_inv]
      field_simp
      norm_num
    rw [boundaryCircle_zero, boundaryCircle_one, h, far]
    exact le_norm_of_eq (-3 / 4) (1 / 4) (w := u⁻¹) (by push_cast; ring) (by norm_num)
  · change moebius (-1 / 3) (halfTurn _ _ _ (2 * (boundaryCircle 1 1 u : ℂ))⁻¹) =
      (boundaryCircle 1 0 u : ℂ)
    have h : (2 * (1 / 4 * (u⁻¹ : Circle)) : ℂ)⁻¹ = 2 * u := by
      rw [Circle.coe_inv]
      field_simp
      norm_num
    rw [boundaryCircle_zero, boundaryCircle_one, h, far]
    exact le_norm_of_eq (-3 / 4) 2 (w := u) (by push_cast; ring) (by norm_num)
  · change moebius (-1 / 3) (halfTurn _ _ _ (2 * (boundaryCircle 1 2 u : ℂ))⁻¹) =
      (boundaryCircle 1 2 u : ℂ)
    rw [boundaryCircle_two, moebius_halfTurn (Circle.norm_coe _)]

/-- Every permutation of the boundary circles of the pair of pants is induced by a homeomorphism
that keeps their coordinates. -/
theorem exists_pants_perm (σ : Equiv.Perm (Fin 3)) :
    ∃ h : holedAnnulus 1 ≃ₜ holedAnnulus 1,
      ∀ i u, h (boundaryCircle 1 i u) = boundaryCircle 1 (σ i) u := by
  have mul {σ τ : Equiv.Perm (Fin 3)}
      (hσ : ∃ h : holedAnnulus 1 ≃ₜ holedAnnulus 1,
        ∀ i u, h (boundaryCircle 1 i u) = boundaryCircle 1 (σ i) u)
      (hτ : ∃ h : holedAnnulus 1 ≃ₜ holedAnnulus 1,
        ∀ i u, h (boundaryCircle 1 i u) = boundaryCircle 1 (τ i) u) :
      ∃ h : holedAnnulus 1 ≃ₜ holedAnnulus 1,
        ∀ i u, h (boundaryCircle 1 i u) = boundaryCircle 1 ((σ * τ) i) u := by
    obtain ⟨f, hf⟩ := hσ
    obtain ⟨g, hg⟩ := hτ
    exact ⟨g.trans f, fun i u => by
      rw [Homeomorph.trans_apply, hg, hf, Equiv.Perm.mul_apply]⟩
  have h1 := exists_swap_circles
  have h2 := exists_swap_holes
  have h : σ = 1 ∨ σ = .swap 0 1 ∨ σ = .swap 1 2 ∨ σ = .swap 0 1 * .swap 1 2 ∨
      σ = .swap 1 2 * .swap 0 1 ∨ σ = .swap 0 1 * (.swap 1 2 * .swap 0 1) := by
    decide +revert
  obtain rfl | rfl | rfl | rfl | rfl | rfl := h
  exacts [⟨.refl _, fun i u => rfl⟩, h1, h2, mul h1 h2, mul h2 h1, mul h1 (mul h2 h1)]

end FurtherProofs.GraphManifold
