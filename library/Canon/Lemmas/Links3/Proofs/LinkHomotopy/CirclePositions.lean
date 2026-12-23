/-
Points that follow one another on a half circle, in clear position.
-/
import Canon.Lemmas.Links3.Proofs.LinkHomotopy.HalfTurns

/-!
# Points on a half circle

Points that follow one another counterclockwise on an open half circle are in clear position, and a
path of clear positions joins them to the points `1, …, n`: bend the real line to the circle.

## Main definitions and results

* `Published3.Links.HalfTurns.IsCounterclockwise`.
* `Published3.Links.HalfTurns.IsCounterclockwise.exists_path`: the path.
-/

open Set Complex
open scoped unitInterval ComplexConjugate

noncomputable section

namespace Published3.Links.HalfTurns

variable {n : ℕ} {x : Fin n → ℂ}

/-- The points lie on the circle of radius one half about the origin, and seen from the origin each
of them comes after the previous ones, by less than a half turn counterclockwise. -/
def IsCounterclockwise (x : Fin n → ℂ) : Prop :=
  (∀ k, ‖x k‖ = 1 / 2) ∧ ∀ j k, j < k → 0 < (conj (x j) * x k).im

/-- The point with coordinate `a` on the circle of curvature `2κ` that touches the real axis at the
origin. -/
def bend (κ a : ℝ) : ℂ := ⟨a / (1 + κ ^ 2 * a ^ 2), κ * a ^ 2 / (1 + κ ^ 2 * a ^ 2)⟩

/-- The angle at which two points of such a circle are seen from a third. -/
theorem re_bend_sub_mul (κ a b c : ℝ) :
    ((bend κ c - bend κ a) * conj (bend κ c - bend κ b)).re =
      (c - a) * (c - b) * (1 + κ ^ 2 * a * b) /
        ((1 + κ ^ 2 * a ^ 2) * (1 + κ ^ 2 * b ^ 2) * (1 + κ ^ 2 * c ^ 2)) := by
  have h : ∀ t : ℝ, 1 + κ ^ 2 * t ^ 2 ≠ 0 := fun t => by positivity
  have ha := h a
  have hb := h b
  have hc := h c
  simp only [bend, mul_re, sub_re, sub_im, conj_re, conj_im]
  field_simp
  ring

/-- Being outside a disc, in terms of the ends of a diameter. -/
theorem norm_sub_lt_iff {u v w : ℂ} :
    ‖(v - u) / 2‖ < ‖w - (u + v) / 2‖ ↔ 0 < ((w - u) * conj (w - v)).re := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply, ← sub_pos]
  have e : ((w - u) * conj (w - v)).re =
      (w.re - u.re) * (w.re - v.re) + (w.im - u.im) * (w.im - v.im) := by
    simp only [mul_re, sub_re, sub_im, conj_re, conj_im]
    ring
  rw [e]
  have h2 : ∀ z : ℂ, (z / 2).re = z.re / 2 ∧ (z / 2).im = z.im / 2 := fun z => by
    simp [← ofReal_ofNat, div_ofReal_re, div_ofReal_im]
  simp only [sub_re, sub_im, (h2 _).1, (h2 _).2, add_re, add_im]
  constructor <;> intro h <;> nlinarith

/-- Images of points in increasing order on a circle that touches the real axis are in clear
position. -/
theorem isClear_bend {a : Fin n → ℝ} (ha : StrictMono a) (h0 : ∀ k, 0 ≤ a k) (κ : ℝ) (c : ℂ)
    {e : ℂ} (he : e ≠ 0) : IsClear fun k => c + e * bend κ (a k) := by
  have key : ∀ j k l, 0 < (a l - a j) * (a l - a k) →
      0 < ((c + e * bend κ (a l) - (c + e * bend κ (a j))) *
        conj (c + e * bend κ (a l) - (c + e * bend κ (a k)))).re := fun j k l h => by
    have e1 : (c + e * bend κ (a l) - (c + e * bend κ (a j))) *
        conj (c + e * bend κ (a l) - (c + e * bend κ (a k))) =
          (normSq e : ℂ) * ((bend κ (a l) - bend κ (a j)) *
            conj (bend κ (a l) - bend κ (a k))) := by
      rw [← mul_conj]
      simp only [map_sub, map_add, map_mul]
      ring
    rw [e1, re_ofReal_mul, re_bend_sub_mul]
    have := h0 j
    have := h0 k
    have := normSq_pos.2 he
    positivity
  refine ⟨fun j k hjk => ?_, fun i k hl hr => norm_sub_lt_iff.2 (key _ _ _ ?_)⟩
  · by_contra hne
    have h1 := key j j k (mul_self_pos.2 (sub_ne_zero.2 (ha.injective.ne (Ne.symm hne))))
    have h2 : c + e * bend κ (a k) - (c + e * bend κ (a j)) = 0 := sub_eq_zero.2 hjk.symm
    rw [h2] at h1
    simp at h1
  · rcases lt_or_gt_of_ne hl with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (ha h)) (sub_neg.2 (ha (h.trans (by
        simp [left, right, Fin.lt_def]))))
    · have h' : right i < k := lt_of_le_of_ne (by
        simp only [left, right, Fin.lt_def, Fin.le_def] at h ⊢; omega) (Ne.symm hr)
      exact mul_pos (sub_pos.2 (ha h)) (sub_pos.2 (ha h'))

/-- The points of a half circle in terms of the coordinates on the circle that touches a line. -/
theorem IsCounterclockwise.exists_bend (hx : IsCounterclockwise x) :
    ∃ (c : ℂ) (a : Fin n → ℝ), ‖c‖ = 1 / 2 ∧ StrictMono a ∧ (∀ k, 0 ≤ a k) ∧
      ∀ k, x k = c + 2 * Complex.I * c * bend 1 (a k) := by
  obtain ⟨c, hc, hck⟩ : ∃ c : ℂ, ‖c‖ = 1 / 2 ∧ ∀ k, x k = c ∨ 0 < (conj c * x k).im := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨(1 / 2 : ℝ), by rw [norm_real]; norm_num, fun k => k.elim0⟩
    · refine ⟨x ⟨0, hn⟩, hx.1 _, fun k => ?_⟩
      rcases Nat.eq_zero_or_pos k.val with h | h
      · exact Or.inl (congrArg x (Fin.ext h))
      · exact Or.inr (hx.2 _ _ h)
  have hcn : c.re ^ 2 + c.im ^ 2 = 1 / 4 := by
    have := congrArg (· ^ 2) hc
    simp only [Complex.sq_norm, normSq_apply] at this
    nlinarith
  have hxn : ∀ k, (x k).re ^ 2 + (x k).im ^ 2 = 1 / 4 := fun k => by
    have := congrArg (· ^ 2) (hx.1 k)
    simp only [Complex.sq_norm, normSq_apply] at this
    nlinarith
  -- the sine and the cosine of the angle from `c`
  let S : Fin n → ℝ := fun k => 4 * (c.re * (x k).im - c.im * (x k).re)
  let C : Fin n → ℝ := fun k => 4 * (c.re * (x k).re + c.im * (x k).im)
  have hSC : ∀ k, S k ^ 2 + C k ^ 2 = 1 := fun k => by
    have : S k ^ 2 + C k ^ 2 = 16 * (c.re ^ 2 + c.im ^ 2) * ((x k).re ^ 2 + (x k).im ^ 2) := by
      simp only [S, C]; ring
    rw [this, hcn, hxn]; norm_num
  have hS : ∀ k, 0 ≤ S k ∧ -1 < C k := fun k => by
    rcases hck k with h | h
    · have h1 : C k = 1 := by simp only [C, h]; linarith
      exact ⟨by simp only [S, h]; linarith, by rw [h1]; norm_num⟩
    · have h1 : 0 < S k := by
        simp only [S]
        simp only [mul_im, conj_re, conj_im] at h
        linarith
      exact ⟨h1.le, by nlinarith [hSC k, sq_nonneg (C k - 1)]⟩
  let a : Fin n → ℝ := fun k => S k / (1 + C k)
  have hN : ∀ k, 1 + a k ^ 2 = 2 / (1 + C k) := fun k => by
    have h := (hS k).2
    have h' : 1 + C k ≠ 0 := by linarith
    simp only [a]
    field_simp
    linear_combination hSC k
  have hxk : ∀ k, x k = c * (C k + S k * Complex.I) := fun k => by
    have h1 : (x k).re = 4 * (c.re ^ 2 + c.im ^ 2) * (x k).re := by rw [hcn]; ring
    have h2 : (x k).im = 4 * (c.re ^ 2 + c.im ^ 2) * (x k).im := by rw [hcn]; ring
    apply Complex.ext
    · simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
      rw [h1]; simp only [S, C]; ring
    · simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
      rw [h2]; simp only [S, C]; ring
  have hSa : ∀ k, S k = 2 * a k / (1 + a k ^ 2) ∧ C k = (1 - a k ^ 2) / (1 + a k ^ 2) := fun k => by
    have h := (hS k).2
    have h' : 1 + C k ≠ 0 := by linarith
    have h2 : 1 - a k ^ 2 = 2 - 2 / (1 + C k) := by rw [← hN k]; ring
    rw [h2, hN k]
    constructor
    · simp only [a]; field_simp
    · field_simp; ring
  have ha0 : ∀ k, 0 ≤ a k := fun k => div_nonneg (hS k).1 (by linarith [(hS k).2])
  refine ⟨c, a, hc, fun j k hjk => ?_, ha0, fun k => ?_⟩
  · have h := hx.2 j k hjk
    have e : (conj (x j) * x k).im = (c.re ^ 2 + c.im ^ 2) * (C j * S k - S j * C k) := by
      rw [hxk j, hxk k]
      simp only [map_mul, map_add, conj_ofReal, conj_I, mul_im, mul_re, add_re, add_im, ofReal_re,
        ofReal_im, I_re, I_im, conj_re, conj_im, neg_re, neg_im]
      ring
    have hj : 0 < 1 + a j ^ 2 := by positivity
    have hk : 0 < 1 + a k ^ 2 := by positivity
    have e2 : C j * S k - S j * C k =
        2 * ((a k - a j) * (1 + a j * a k)) / ((1 + a j ^ 2) * (1 + a k ^ 2)) := by
      rw [(hSa j).1, (hSa j).2, (hSa k).1, (hSa k).2]
      field_simp
      ring
    rw [e, e2, hcn] at h
    by_contra hle
    have : (a k - a j) * (1 + a j * a k) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by
        have := mul_nonneg (ha0 j) (ha0 k); linarith)
    have h3 : 2 * ((a k - a j) * (1 + a j * a k)) / ((1 + a j ^ 2) * (1 + a k ^ 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  · have hb : bend 1 (a k) = ⟨S k / 2, (1 - C k) / 2⟩ := by
      have hk : 1 + a k ^ 2 ≠ 0 := by positivity
      apply Complex.ext
      · simp only [bend, (hSa k).1]; field_simp
      · simp only [bend, (hSa k).2]; field_simp; ring
    rw [hxk k, hb]
    apply Complex.ext <;>
    · simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im, re_ofNat,
        im_ofNat]
      ring

/-- The bent point depends continuously on the curvature and on the coordinate. -/
theorem continuous_bend {Y : Type*} [TopologicalSpace Y] {κ a : Y → ℝ} (hκ : Continuous κ)
    (ha : Continuous a) : Continuous fun y => bend (κ y) (a y) := by
  have h : ∀ y, 1 + κ y ^ 2 * a y ^ 2 ≠ 0 := fun y => by positivity
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((Continuous.div ha (by fun_prop) h).prodMk (Continuous.div (by fun_prop) (by fun_prop) h))

/-- **Bending the line.**  A path of clear positions leads from the points `1, …, n` to points that
follow one another on a half circle. -/
theorem IsCounterclockwise.exists_path (hx : IsCounterclockwise x) :
    ∃ X : I → Fin n → ℂ, (∀ k, Continuous fun r => X r k) ∧ (∀ r, IsClear (X r)) ∧
      X 0 = (ConfigurationSpace.natTuple n).1 ∧ X 1 = x := by
  obtain ⟨c, a, hc, ha, ha0, hxa⟩ := hx.exists_bend
  have hα : exp (arg (2 * Complex.I * c) * Complex.I) = 2 * Complex.I * c := by
    have h := norm_mul_exp_arg_mul_I (2 * Complex.I * c)
    have h1 : ‖2 * Complex.I * c‖ = 1 := by
      rw [norm_mul, norm_mul, norm_I, hc]; norm_num
    rwa [h1, ofReal_one, one_mul] at h
  refine ⟨fun r k => (r : ℝ) * c + exp ((r : ℝ) * (arg (2 * Complex.I * c) * Complex.I)) *
    bend r ((1 - (r : ℝ)) * (k + 1) + r * a k), fun k => ?_, fun r => ?_, ?_, ?_⟩
  · have := continuous_bend (κ := fun r : I => (r : ℝ))
      (a := fun r : I => (1 - (r : ℝ)) * (k + 1) + r * a k) (by fun_prop) (by fun_prop)
    fun_prop
  · refine isClear_bend (fun j k hjk => ?_) (fun k => ?_) _ _ (exp_ne_zero _)
    · have h1 : (j : ℝ) < k := by exact_mod_cast hjk
      have h2 := ha hjk
      have h3 := r.2.1
      have h4 := r.2.2
      rcases h4.lt_or_eq with h | h
      · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h1), mul_nonneg h3 (sub_pos.2 h2).le]
      · simp only [h]; linarith
    · have h3 := r.2.1
      have h4 := sub_nonneg.2 r.2.2
      have := ha0 k
      positivity
  · funext k
    simp [bend, ConfigurationSpace.natTuple]
    apply Complex.ext <;> simp
  · funext k
    simp [hxa k, hα]

end Published3.Links.HalfTurns

end
