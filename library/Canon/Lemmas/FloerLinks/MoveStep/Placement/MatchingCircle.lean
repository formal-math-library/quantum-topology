/-
The cyclic order of points of a circle from the sides of their chords.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingArcs
import Mathlib.Data.Finset.Sort

/-!
# Points of a circle and the sides of their chords

Of three points of the unit circle the third is to the left of the chord of the first two exactly
if the three come in the counterclockwise order.  So the sides tell the cyclic order.

## Main results

* `FloerLinks.MovePlacement.chordSide_pos_iff_angle`: sides and angles.
* `FloerLinks.MovePlacement.chordSide_pos_iff_of_opposite`: the order of two of five points
  from chords whose ends separate one another.
* `FloerLinks.MovePlacement.haveSameOrder_of_chordSide`: the same order from the same sides.
-/

open Set Metric Jordan FoamCat ComplexConjugate

noncomputable section

namespace FloerLinks.MovePlacement

/-- The chord side is unchanged by a cyclic permutation. -/
theorem chordSide_rotate (a b z : ℂ) : chordSide b z a = chordSide a b z := by
  simp only [chordSide, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The chord side changes its sign when the last two points are exchanged. -/
theorem chordSide_swap_right (a b z : ℂ) : chordSide a z b = -chordSide a b z := by
  rw [← chordSide_rotate a z b, chordSide_swap b z a, chordSide_rotate a b z]

/-- Three distinct points of the circle are on no line. -/
theorem chordSide_ne_zero {a b z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z‖ = 1) (hab : a ≠ b)
    (haz : a ≠ z) (hbz : b ≠ z) : chordSide a b z ≠ 0 := fun h => by
  rcases mem_pair_of_chordSide ha hb hab (mem_sphere_zero_iff_norm.2 hz) h with he | he
  exacts [haz he.symm, hbz he.symm]

/-- Of three points of the circle in counterclockwise order the last is to the left. -/
theorem chordSide_circleExp_pos {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ)
    (hγ : γ < α + 2 * Real.pi) :
    0 < chordSide (Circle.exp α : ℂ) (Circle.exp β) (Circle.exp γ) := by
  have e : ∀ θ : ℝ, (Circle.exp θ : ℂ).re = Real.cos θ ∧ (Circle.exp θ : ℂ).im = Real.sin θ :=
    fun θ => by simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  set A := (β - α) / 2 with hA
  set B := (γ - β) / 2 with hB
  have key : chordSide (Circle.exp α : ℂ) (Circle.exp β) (Circle.exp γ) =
      4 * Real.sin A * Real.sin B * Real.sin (A + B) := by
    have h1 : chordSide (Circle.exp α : ℂ) (Circle.exp β) (Circle.exp γ) =
        Real.sin (β - α) + Real.sin (γ - β) + Real.sin (α - γ) := by
      simp only [chordSide, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im, (e _).1, (e _).2, Real.sin_sub]
      ring
    rw [h1, show β - α = 2 * A by ring, show γ - β = 2 * B by ring,
      show α - γ = -(2 * A + 2 * B) by ring, Real.sin_neg, Real.sin_add, Real.sin_two_mul,
      Real.sin_two_mul, Real.cos_two_mul, Real.cos_two_mul, Real.sin_add]
    linear_combination (-4 * Real.sin A * Real.cos A) * Real.sin_sq_add_cos_sq B +
      (-4 * Real.sin B * Real.cos B) * Real.sin_sq_add_cos_sq A
  have hA0 : 0 < A := by rw [hA]; exact div_pos (sub_pos.2 hαβ) zero_lt_two
  have hB0 : 0 < B := by rw [hB]; linarith
  have hAB : A + B < Real.pi := by rw [hA, hB]; linarith
  rw [key]
  exact mul_pos (mul_pos (mul_pos four_pos (Real.sin_pos_of_pos_of_lt_pi hA0
      ((le_add_of_nonneg_right hB0.le).trans_lt hAB)))
    (Real.sin_pos_of_pos_of_lt_pi hB0 ((le_add_of_nonneg_left hA0.le).trans_lt hAB)))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) hAB)

/-- **Sides and angles.**  With the angles in one turn from that of the first point the last of
three points is to the left exactly if it comes after the second. -/
theorem chordSide_pos_iff_angle {φ β γ : ℝ} (hβ : φ < β) (hβ' : β < φ + 2 * Real.pi) (hγ : φ < γ)
    (hγ' : γ < φ + 2 * Real.pi) (hne : β ≠ γ) :
    0 < chordSide (Circle.exp φ : ℂ) (Circle.exp β) (Circle.exp γ) ↔ β < γ := by
  rcases hne.lt_or_gt with h | h
  · exact iff_of_true (chordSide_circleExp_pos hβ h hγ') h
  · refine iff_of_false (fun hp => ?_) h.not_gt
    rw [chordSide_swap_right] at hp
    exact hp.not_ge (neg_nonpos.2 (chordSide_circleExp_pos hγ h hβ').le)

/-- Every point of the unit circle has an angle in the turn from `φ`. -/
theorem exists_angle {z : ℂ} (hz : ‖z‖ = 1) (φ : ℝ) :
    ∃ θ ∈ Ico φ (φ + 2 * Real.pi), (Circle.exp θ : ℂ) = z := by
  refine ⟨toIcoMod Real.two_pi_pos φ z.arg, toIcoMod_mem_Ico _ _ _, ?_⟩
  have h0 : (Circle.exp z.arg : ℂ) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    simpa [hz, Circle.coe_exp] using this
  rw [show toIcoMod Real.two_pi_pos φ z.arg =
    z.arg - toIcoDiv Real.two_pi_pos φ z.arg • (2 * Real.pi) from rfl]
  rw [show z.arg - toIcoDiv Real.two_pi_pos φ z.arg • (2 * Real.pi) =
    z.arg + (-toIcoDiv Real.two_pi_pos φ z.arg : ℤ) * (2 * Real.pi) by simp [sub_eq_add_neg],
    Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, h0]

/-- **The order of two of five points.**  If the ends `x`, `x'` of a chord are on different sides
of that from `p` to `q`, then whether `x` comes before `y` after `p` is told by the sides on
which `x` and `y` are and by the side of `y` of the chord from `x` to `x'`. -/
theorem chordSide_pos_iff_of_opposite {p q x x' y : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (hy : ‖y‖ = 1) (hd : [p, q, x, x', y].Nodup)
    (hopp : 0 < chordSide p q x ↔ ¬ 0 < chordSide p q x') :
    0 < chordSide p x y ↔ (¬ 0 < chordSide p q x ∧ 0 < chordSide p q y) ∨
      ((0 < chordSide p q x ↔ 0 < chordSide p q y) ∧ ¬ 0 < chordSide x x' y) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hpq, hpx, hpx', hpy⟩, ⟨hqx, hqx', hqy⟩, ⟨hxx', hxy⟩, hx'y, -⟩ := hd
  obtain ⟨φ, -, rfl⟩ := exists_angle hp 0
  have get : ∀ {z : ℂ}, ‖z‖ = 1 → (Circle.exp φ : ℂ) ≠ z →
      ∃ θ, φ < θ ∧ θ < φ + 2 * Real.pi ∧ (Circle.exp θ : ℂ) = z := fun {z} hz hne => by
    obtain ⟨θ, hθ, rfl⟩ := exists_angle hz φ
    exact ⟨θ, lt_of_le_of_ne hθ.1 (fun he => hne (by rw [he])), hθ.2, rfl⟩
  obtain ⟨A, hA, hA', rfl⟩ := get hq hpq
  obtain ⟨a, ha, ha', rfl⟩ := get hx hpx
  obtain ⟨b, hb, hb', rfl⟩ := get hx' hpx'
  obtain ⟨c, hc, hc', rfl⟩ := get hy hpy
  have ne : ∀ {u v : ℝ}, (Circle.exp u : ℂ) ≠ Circle.exp v → u ≠ v := fun h he => h (by rw [he])
  rw [chordSide_pos_iff_angle hA hA' ha ha' (ne hqx),
    chordSide_pos_iff_angle hA hA' hb hb' (ne hqx')] at hopp
  rw [chordSide_pos_iff_angle ha ha' hc hc' (ne hxy),
    chordSide_pos_iff_angle hA hA' ha ha' (ne hqx), chordSide_pos_iff_angle hA hA' hc hc' (ne hqy)]
  have cyc : 0 < chordSide (Circle.exp a : ℂ) (Circle.exp b) (Circle.exp c) ↔
      (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
    have one : ∀ {u v w : ℝ}, φ < u → w < φ + 2 * Real.pi → u < v → v < w →
        0 < chordSide (Circle.exp u : ℂ) (Circle.exp v) (Circle.exp w) := fun hu hw h₁ h₂ =>
      chordSide_circleExp_pos h₁ h₂ (hw.trans_le (add_le_add hu.le le_rfl))
    constructor
    · intro h
      by_contra hn
      simp only [not_or, not_and, not_lt] at hn
      rcases (ne hxx').lt_or_gt with h₁ | h₁ <;> rcases (ne hx'y).lt_or_gt with h₂ | h₂
      · exact (hn.1 h₁).not_gt h₂
      · rcases (ne hxy).lt_or_gt with h₃ | h₃
        · have := one ha hb' h₃ h₂
          rw [chordSide_swap_right] at this; linarith
        · exact (hn.2.2 h₃).not_gt h₁
      · rcases (ne hxy).lt_or_gt with h₃ | h₃
        · have := one hb hc' h₁ h₃
          rw [← chordSide_rotate, chordSide_swap_right] at this; exact this.not_ge
              (neg_nonpos.2 h.le)
        · exact (hn.2.1 h₂).not_gt h₃
      · have := one hc ha' h₂ h₁
        linarith [chordSide_swap_right (Circle.exp c : ℂ) (Circle.exp a) (Circle.exp b),
          chordSide_rotate (Circle.exp b : ℂ) (Circle.exp c) (Circle.exp a),
          chordSide_rotate (Circle.exp a : ℂ) (Circle.exp b) (Circle.exp c)]
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact one ha hc' h₁ h₂
      · rw [← chordSide_rotate]; exact one hb ha' h₁ h₂
      · rw [← chordSide_rotate, ← chordSide_rotate]; exact one hc hb' h₁ h₂
  rw [cyc]
  have hac := ne hxy
  have hAa := ne hqx
  have hAb := ne hqx'
  have hAc := ne hqy
  grind

/-- **The same order from the same sides.**  Distinct points of two circles are in the same
cyclic order if, from one base point, they have the same sides in the charts of the discs. -/
theorem haveSameOrder_of_chordSide {ι : Type*} [Fintype ι] {c c' : ℝ × ℝ} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') {p p' : ι → ℝ × ℝ} (hp : ∀ x, ‖planeVector c (p x)‖ = r)
    (hp' : ∀ x, ‖planeVector c' (p' x)‖ = r') (hi : Function.Injective p)
    (hi' : Function.Injective p') (o : ι)
    (h : ∀ x y, x ≠ o → y ≠ o → x ≠ y →
      (0 < chordSide (unitChart c hr (p o)) (unitChart c hr (p x)) (unitChart c hr (p y)) ↔
        0 < chordSide (unitChart c' hr' (p' o)) (unitChart c' hr' (p' x))
          (unitChart c' hr' (p' y)))) :
    HaveSameOrder c c' r r' p p' := by
  classical
  -- angles in one turn from that of the base point
  have angles : ∀ (c : ℝ × ℝ) (r : ℝ) (hr : 0 < r) (p : ι → ℝ × ℝ),
      (∀ x, ‖planeVector c (p x)‖ = r) → Function.Injective p →
      ∃ θ : ι → ℝ, (∀ x, θ x ∈ Ico (θ o) (θ o + 2 * Real.pi)) ∧ Function.Injective θ ∧
        (∀ x, p x = polarPoint c r (θ x)) ∧
        ∀ x, (Circle.exp (θ x) : ℂ) = unitChart c hr (p x) := by
    intro c r hr p hp hi
    have hn : ∀ x, ‖unitChart c hr (p x)‖ = 1 := fun x => by
      rw [norm_unitChart, hp, div_self hr.ne']
    obtain ⟨φ, -, hφ⟩ := exists_angle (hn o) 0
    choose θ hθ he using fun x => exists_angle (hn x) φ
    have hθo : θ o = φ := by
      have h1 := Circle.exp_eq_exp.1 (Subtype.ext ((he o).trans hφ.symm))
      obtain ⟨m, hm⟩ := h1
      have hm0 : m = 0 := by
        have h2 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by
          constructor <;> nlinarith [(hθ o).1, (hθ o).2, Real.pi_pos]
        have h3 : (-1 : ℤ) < m ∧ m < 1 := by exact_mod_cast h2
        omega
      simpa [hm0] using hm
    refine ⟨θ, fun x => hθo ▸ hθ x, fun x y hxy => hi ((unitChart c hr).injective ?_), fun x => ?_,
      he⟩
    · rw [← he x, ← he y, hxy]
    · refine (unitChart c hr).injective ?_
      rw [← he x]
      apply Complex.ext <;>
        simp [unitChart, polarPoint, planeVector, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, ← mul_assoc, inv_mul_cancel₀ hr.ne']
  obtain ⟨θ, hθ, hθi, hθp, hθe⟩ := angles c r hr p hp hi
  obtain ⟨θ', hθ', hθi', hθp', hθe'⟩ := angles c' r' hr' p' hp' hi'
  have hmono : ∀ x y, θ x < θ y → θ' x < θ' y := fun x y hxy => by
    have hy : y ≠ o := fun he => (he ▸ (hθ x).1).not_gt hxy
    have hyo' : θ' o < θ' y := lt_of_le_of_ne (hθ' y).1 fun he => hy (hθi' he).symm
    by_cases hx : x = o
    · exact hx ▸ hyo'
    have hne : x ≠ y := fun he => hxy.ne (he ▸ rfl)
    have key := h x y hx hy hne
    rw [← hθe, ← hθe, ← hθe, ← hθe', ← hθe', ← hθe',
      chordSide_pos_iff_angle (lt_of_le_of_ne (hθ x).1 fun he => hx (hθi he).symm) (hθ x).2
        (lt_of_le_of_ne (hθ y).1 fun he => hy (hθi he).symm) (hθ y).2 (hθi.ne hne),
      chordSide_pos_iff_angle (lt_of_le_of_ne (hθ' x).1 fun he => hx (hθi' he).symm) (hθ' x).2
        hyo' (hθ' y).2 (hθi'.ne hne)] at key
    exact key.1 hxy
  set S : Finset ℝ := Finset.univ.image θ
  have hn : 0 < S.card := Finset.card_pos.2 ⟨θ o, Finset.mem_image_of_mem θ (Finset.mem_univ o)⟩
  have hget : ∀ i : Fin S.card, ∃ x, θ x = S.orderEmbOfFin rfl i := fun i => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (S.orderEmbOfFin_mem rfl i)
    exact ⟨x, hx⟩
  choose f hf using hget
  have hlt : ∀ {i j : Fin S.card}, i < j → θ (f i) < θ (f j) := fun hij => by
    rw [hf, hf]; exact (S.orderEmbOfFin rfl).strictMono hij
  have hknots : ∀ (ψ : ι → ℝ), (∀ x, ψ x ∈ Ico (ψ o) (ψ o + 2 * Real.pi)) →
      (∀ {i j : Fin S.card}, i < j → ψ (f i) < ψ (f j)) →
      IsKnots S.card fun i => if h : i < S.card then ψ (f ⟨i, h⟩)
        else ψ (f ⟨0, hn⟩) + 2 * Real.pi := fun ψ hψ hm => by
    refine ⟨hn, fun i hi => ?_, by simp [hn]⟩
    simp only [dif_pos hi]
    by_cases hi' : i + 1 < S.card
    · simp only [dif_pos hi']
      exact hm (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
    · simp only [dif_neg hi']
      exact (hψ (f ⟨i, hi⟩)).2.trans_le (add_le_add (hψ (f ⟨0, hn⟩)).1 le_rfl)
  refine ⟨S.card, f, _, _, ⟨fun i j hij => ?_, fun x => ?_⟩, hknots θ hθ hlt,
    hknots θ' hθ' fun hij => hmono _ _ (hlt hij), fun i => ?_⟩
  · exact (S.orderEmbOfFin rfl).injective (by rw [← hf, ← hf, hij])
  · have hx : θ x ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; simp [S]
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, hθi (by rw [hf, hi])⟩
  · simp only [dif_pos i.isLt]
    exact ⟨hθp _, hθp' _⟩

end FloerLinks.MovePlacement

end
