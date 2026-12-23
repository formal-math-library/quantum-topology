/-
The holonomy of a turn of two strands about a point: half turns of a tight pair.
-/
import Canon.Lemmas.Kontsevich.Invariance.Family
import Canon.Lemmas.Kontsevich.Invariance.FormsFlat
import Canon.Lemmas.Kontsevich.Plat.SlabAsymptotic
import Canon.Lemmas.Kontsevich.Plat.SlabModel

/-!
# The holonomy of a half turn of a tight pair

In a slab of heights in which two strands turn rigidly about a point while all other strands
stand still far away, the Knizhnik–Zamolodchikov connection is, up to a small error, `i θ'`
times the chord of the two strands, `θ` being the angle of the turn.  Its holonomy is therefore
close to the exponential of `i` times the angle turned times that chord: for half a turn,
`exp (± π i t)`, which is `exp (± t / 2)` in the normalisation of the Kontsevich integral.

The two strands are at `m + r₁ exp (i θ)` and `m + r₂ exp (i θ)` with `r₁ ≠ r₂`: for
`r₂ = - r₁` the pair turns about its midpoint, for `r₂ = 0` the first strand makes a circle
about the second one, which stands still.  The error is controlled by the ratio `R / (D - R)`
of a bound `R` for the radii `‖r₁‖`, `‖r₂‖` and the distance `D` of the other strands from the
centre: the forms of the pairs other than the turning pair are at most this ratio times the
angular velocity, and the `L¹` perturbation bound for iterated integrals does the rest.

The positions are prescribed on an open set of heights only, so that the slab may be bounded by
heights at which the strands start to move otherwise; the angle is a function on the whole line.

## Main definitions

* `Kontsevich.Invariance.Picture.IsTurnOn`: two edges of a picture turn rigidly about a point
  on an open set of heights, and the other edges stand still away from it.
* `Kontsevich.Plat.turnForm`: the forms of the leading part of the connection.

## Main results

* `Picture.IsTurnOn.form_pair`, `Picture.IsTurnOn.norm_form_le`,
  `Picture.IsTurnOn.intervalIntegrable_form`: the forms of a turn.
* `Kontsevich.Plat.wordSeries_iterInt_turnForm`: the holonomy of the leading part.
* `Kontsevich.Plat.asympEq_slabHol_of_isTurnOn`,
  `Kontsevich.Plat.asympEq_slabHol_of_isTurnOn_of_angle`: for a family of pictures with a turn
  whose ratio `R / (D - R)` is negligible, the holonomy of the slab is asymptotically equal to
  the exponential.
-/

open MeasureTheory Set Filter Topology KZAssociator

noncomputable section

namespace Kontsevich

namespace Invariance

namespace Picture

variable {M : Picture} {e f : Fin M.c} {I : Set ℝ} {m r₁ r₂ : ℂ} {θ θ' : ℝ → ℝ} {R D : ℝ}

/-- On the open set `I` of heights the edges `e` and `f` of the picture turn rigidly about the
point `m`: at the height `t` they are at `m + r₁ exp (i θ t)` and `m + r₂ exp (i θ t)`, where
`r₁ ≠ r₂` and the angle `θ` is a function on the line with the continuous derivative `θ'`;
every other edge stands still, at a distance at least `D` from `m`, and `D` is larger than a
bound `R` for the radii `‖r₁‖` and `‖r₂‖` of the turn. -/
structure IsTurnOn (M : Picture) (e f : Fin M.c) (I : Set ℝ) (m r₁ r₂ : ℂ) (θ θ' : ℝ → ℝ)
    (R D : ℝ) : Prop where
  /-- The set of heights is open. -/
  isOpen : IsOpen I
  /-- The two turning edges are different. -/
  ne : e ≠ f
  /-- The position of the first turning edge. -/
  pos_fst : ∀ t ∈ I, M.pos e t = m + r₁ * Complex.exp (θ t * Complex.I)
  /-- The position of the second turning edge. -/
  pos_snd : ∀ t ∈ I, M.pos f t = m + r₂ * Complex.exp (θ t * Complex.I)
  /-- The other edges stand still, away from the centre. -/
  still : ∀ g, g ≠ e → g ≠ f → ∃ w : ℂ, D ≤ ‖w - m‖ ∧ ∀ t ∈ I, M.pos g t = w
  /-- The derivative of the angle. -/
  hasDerivAt : ∀ t, HasDerivAt θ (θ' t) t
  /-- The derivative of the angle is continuous. -/
  continuous : Continuous θ'
  /-- The two turning edges are at different points. -/
  radius_ne : r₁ ≠ r₂
  /-- The bound for the radius of the first turning edge. -/
  norm_fst_le : ‖r₁‖ ≤ R
  /-- The bound for the radius of the second turning edge. -/
  norm_snd_le : ‖r₂‖ ≤ R
  /-- The other edges are outside the circles of the turn. -/
  radius_lt : R < D

/-- The derivative of a point that moves on a circle with the angle `θ`. -/
theorem hasDerivAt_add_mul_exp {θ : ℝ → ℝ} {θ't t : ℝ} (hθ : HasDerivAt θ θ't t) (p c : ℂ) :
    HasDerivAt (fun s => p + c * Complex.exp (θ s * Complex.I))
      (c * (θ't * Complex.I * Complex.exp (θ t * Complex.I))) t := by
  have h1 : HasDerivAt (fun s => ((θ s : ℝ) : ℂ)) (θ't : ℂ) t := hθ.ofReal_comp
  have h2 := ((h1.mul_const Complex.I).cexp.const_mul c).const_add p
  have e : c * (θ't * Complex.I * Complex.exp (θ t * Complex.I)) =
      c * (Complex.exp (θ t * Complex.I) * (θ't * Complex.I)) := by ring
  rw [e]
  exact h2

/-- The form of a pair of edges that both move on circles with the same angle `θ` on an open
set of heights. -/
theorem form_eq_of_pos_eq_add_mul_exp (M : Picture) {I : Set ℝ} (hI : IsOpen I) {θ θ' : ℝ → ℝ}
    (hθ : ∀ t ∈ I, HasDerivAt θ (θ' t) t) {x y : Fin M.c} {px cx py cy : ℂ}
    (hx : ∀ t ∈ I, M.pos x t = px + cx * Complex.exp (θ t * Complex.I))
    (hy : ∀ t ∈ I, M.pos y t = py + cy * Complex.exp (θ t * Complex.I)) {t : ℝ} (ht : t ∈ I) :
    M.form (x, y) t = (cx - cy) * (θ' t * Complex.I * Complex.exp (θ t * Complex.I)) /
      ((px - py) + (cx - cy) * Complex.exp (θ t * Complex.I)) := by
  have hdx : deriv (M.pos x) t = cx * (θ' t * Complex.I * Complex.exp (θ t * Complex.I)) :=
    ((hasDerivAt_add_mul_exp (hθ t ht) px cx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds ht) hx)).deriv
  have hdy : deriv (M.pos y) t = cy * (θ' t * Complex.I * Complex.exp (θ t * Complex.I)) :=
    ((hasDerivAt_add_mul_exp (hθ t ht) py cy).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds ht) hy)).deriv
  show (deriv (M.pos x) t - deriv (M.pos y) t) / (M.pos x t - M.pos y t) = _
  rw [hdx, hdy, hx t ht, hy t ht]
  congr 1 <;> ring

namespace IsTurnOn

/-- In a turn every edge moves on a circle with the angle `θ`: the two turning edges about the
centre with the coefficients `r₁` and `r₂`, the other edges with the coefficient `0`. -/
theorem exists_pos_eq (h : M.IsTurnOn e f I m r₁ r₂ θ θ' R D) (x : Fin M.c) :
    ∃ p c : ℂ, (∀ t ∈ I, M.pos x t = p + c * Complex.exp (θ t * Complex.I)) ∧
      ((x = e ∧ p = m ∧ c = r₁) ∨ (x = f ∧ p = m ∧ c = r₂) ∨
        (x ≠ e ∧ x ≠ f ∧ c = 0 ∧ D ≤ ‖p - m‖)) := by
  by_cases hxe : x = e
  · exact ⟨m, r₁, fun t ht => hxe ▸ h.pos_fst t ht, Or.inl ⟨hxe, rfl, rfl⟩⟩
  by_cases hxf : x = f
  · exact ⟨m, r₂, fun t ht => hxf ▸ h.pos_snd t ht, Or.inr (Or.inl ⟨hxf, rfl, rfl⟩)⟩
  obtain ⟨w, hw, hpos⟩ := h.still x hxe hxf
  refine ⟨w, 0, fun t ht => ?_, Or.inr (Or.inr ⟨hxe, hxf, rfl, hw⟩)⟩
  rw [hpos t ht, zero_mul, add_zero]

/-- The forms of a turn: the form of the turning pair is `i θ'`; the form of any other pair
either vanishes or is the form of a turning edge and an edge that stands still. -/
theorem form_cases (h : M.IsTurnOn e f I m r₁ r₂ θ θ' R D) (q : Fin M.c × Fin M.c) :
    ((q = (e, f) ∨ q = (f, e)) ∧ ∀ t ∈ I, M.form q t = θ' t * Complex.I) ∨
      (q ≠ (e, f) ∧ q ≠ (f, e) ∧ ∀ t ∈ I, M.form q t = 0) ∨
      (q ≠ (e, f) ∧ q ≠ (f, e) ∧ ∃ P c : ℂ, ‖c‖ ≤ R ∧ D ≤ ‖P‖ ∧ ∀ t ∈ I, M.form q t =
        c * (θ' t * Complex.I * Complex.exp (θ t * Complex.I)) /
          (P + c * Complex.exp (θ t * Complex.I))) := by
  obtain ⟨x, y⟩ := q
  obtain ⟨px, cx, hx, hcx⟩ := h.exists_pos_eq x
  obtain ⟨py, cy, hy, hcy⟩ := h.exists_pos_eq y
  have hform := fun t ht =>
    M.form_eq_of_pos_eq_add_mul_exp h.isOpen (fun t _ => h.hasDerivAt t) hx hy (t := t) ht
  have hne := h.ne
  have hr : r₁ - r₂ ≠ 0 := sub_ne_zero.2 h.radius_ne
  have hr' : r₂ - r₁ ≠ 0 := sub_ne_zero.2 h.radius_ne.symm
  have hexp : ∀ t : ℝ, Complex.exp (θ t * Complex.I) ≠ 0 := fun t => Complex.exp_ne_zero _
  have hpair : ∀ {u v : Fin M.c}, (x, y) = (u, v) → x = u ∧ y = v := fun hh => Prod.mk.inj hh
  rcases hcx with ⟨hxe, hpx, hcx⟩ | ⟨hxf, hpx, hcx⟩ | ⟨hxe, hxf, hcx, hDx⟩ <;>
    rcases hcy with ⟨hye, hpy, hcy⟩ | ⟨hyf, hpy, hcy⟩ | ⟨hye, hyf, hcy, hDy⟩
  · -- `(e, e)`
    simp only [hpx, hcx, hpy, hcy] at hform
    refine Or.inr (Or.inl ⟨fun hh => hne (hye.symm.trans (hpair hh).2),
      fun hh => hne ((hpair hh).1.symm.trans hxe).symm, fun t ht => ?_⟩)
    rw [hform t ht]
    simp
  · -- `(e, f)`
    simp only [hpx, hcx, hpy, hcy] at hform
    refine Or.inl ⟨Or.inl (by rw [hxe, hyf]), fun t ht => ?_⟩
    rw [hform t ht, sub_self, zero_add]
    have := hexp t
    field_simp
  · -- `(e, g)`
    simp only [hpx, hcx, hcy] at hform
    refine Or.inr (Or.inr ⟨fun hh => hyf (hpair hh).2, fun hh => hye (hpair hh).2,
      m - py, r₁, h.norm_fst_le, ?_, fun t ht => ?_⟩)
    · rw [norm_sub_rev]; exact hDy
    · rw [hform t ht, sub_zero]
  · -- `(f, e)`
    simp only [hpx, hcx, hpy, hcy] at hform
    refine Or.inl ⟨Or.inr (by rw [hxf, hye]), fun t ht => ?_⟩
    rw [hform t ht, sub_self, zero_add]
    have := hexp t
    field_simp
  · -- `(f, f)`
    simp only [hpx, hcx, hpy, hcy] at hform
    refine Or.inr (Or.inl ⟨fun hh => hne ((hpair hh).1.symm.trans hxf),
      fun hh => hne (hyf.symm.trans (hpair hh).2).symm, fun t ht => ?_⟩)
    rw [hform t ht]
    simp
  · -- `(f, g)`
    simp only [hpx, hcx, hcy] at hform
    refine Or.inr (Or.inr ⟨fun hh => hyf (hpair hh).2, fun hh => hye (hpair hh).2,
      m - py, r₂, h.norm_snd_le, ?_, fun t ht => ?_⟩)
    · rw [norm_sub_rev]; exact hDy
    · rw [hform t ht, sub_zero]
  · -- `(g, e)`
    simp only [hcx, hpy, hcy] at hform
    refine Or.inr (Or.inr ⟨fun hh => hxe (hpair hh).1, fun hh => hxf (hpair hh).1,
      px - m, -r₁, (norm_neg r₁).le.trans h.norm_fst_le, hDx, fun t ht => ?_⟩)
    rw [hform t ht, zero_sub]
  · -- `(g, f)`
    simp only [hcx, hpy, hcy] at hform
    refine Or.inr (Or.inr ⟨fun hh => hxe (hpair hh).1, fun hh => hxf (hpair hh).1,
      px - m, -r₂, (norm_neg r₂).le.trans h.norm_snd_le, hDx, fun t ht => ?_⟩)
    rw [hform t ht, zero_sub]
  · -- `(g, g')`
    simp only [hcx, hcy] at hform
    refine Or.inr (Or.inl ⟨fun hh => hxe (hpair hh).1, fun hh => hxf (hpair hh).1,
      fun t ht => ?_⟩)
    rw [hform t ht]
    simp

/-- The form of the turning pair of a turn is `i θ'`. -/
theorem form_pair (h : M.IsTurnOn e f I m r₁ r₂ θ θ' R D) {t : ℝ} (ht : t ∈ I) :
    M.form (e, f) t = θ' t * Complex.I := by
  rcases h.form_cases (e, f) with ⟨-, hq⟩ | ⟨hq, -⟩ | ⟨hq, -⟩
  · exact hq t ht
  · exact absurd rfl hq
  · exact absurd rfl hq

/-- The form of the turning pair of a turn, in the other order, is `i θ'`. -/
theorem form_pair_swap (h : M.IsTurnOn e f I m r₁ r₂ θ θ' R D) {t : ℝ} (ht : t ∈ I) :
    M.form (f, e) t = θ' t * Complex.I := by
  rcases h.form_cases (f, e) with ⟨-, hq⟩ | ⟨-, hq, -⟩ | ⟨-, hq, -⟩
  · exact hq t ht
  · exact absurd rfl hq
  · exact absurd rfl hq

/-- A point on a circle of radius at most `R` about a point at distance at least `D` from the
origin is at distance at least `D - R` from the origin. -/
theorem le_norm_add_mul_exp {R D : ℝ} {P c : ℂ} (hc : ‖c‖ ≤ R) (hP : D ≤ ‖P‖) (x : ℝ) :
    D - R ≤ ‖P + c * Complex.exp (x * Complex.I)‖ := by
  have h1 : ‖c * Complex.exp (x * Complex.I)‖ = ‖c‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 := norm_sub_norm_le P (-(c * Complex.exp (x * Complex.I)))
  rw [norm_neg, h1, sub_neg_eq_add] at h2
  linarith

/-- **The forms of a turn are small off the turning pair**: the form of a pair other than the
turning pair is at most `R / (D - R)` times the angular velocity, in absolute value. -/
theorem norm_form_le (h : M.IsTurnOn e f I m r₁ r₂ θ θ' R D) {q : Fin M.c × Fin M.c}
    (hq1 : q ≠ (e, f)) (hq2 : q ≠ (f, e)) {t : ℝ} (ht : t ∈ I) :
    ‖M.form q t‖ ≤ R / (D - R) * |θ' t| := by
  have hpos : 0 < D - R := sub_pos.2 h.radius_lt
  have hR : 0 ≤ R := (norm_nonneg r₁).trans h.norm_fst_le
  have hκ : 0 ≤ R / (D - R) * |θ' t| := mul_nonneg (div_nonneg hR hpos.le) (abs_nonneg _)
  rcases h.form_cases q with ⟨hq, -⟩ | ⟨-, -, hq⟩ | ⟨-, -, P, c, hc, hP, hq⟩
  · rcases hq with hq | hq
    · exact absurd hq hq1
    · exact absurd hq hq2
  · rw [hq t ht, norm_zero]
    exact hκ
  · rw [hq t ht, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, Real.norm_eq_abs, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div₀ hR hc hpos (le_norm_add_mul_exp hc hP _)) (abs_nonneg _)

/-- The form of each pair of edges of a turn is, on the heights of the turn, a continuous
function on the line. -/
theorem exists_continuous_form (h : M.IsTurnOn e f I m r₁ r₂ θ θ' R D)
    (q : Fin M.c × Fin M.c) : ∃ Φ : ℝ → ℂ, Continuous Φ ∧ ∀ t ∈ I, M.form q t = Φ t := by
  have hθ'c : Continuous fun t => ((θ' t : ℝ) : ℂ) := Complex.continuous_ofReal.comp h.continuous
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (h.hasDerivAt t).continuousAt
  have hE : Continuous fun t => Complex.exp (θ t * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hθc).mul continuous_const)
  rcases h.form_cases q with ⟨-, hq⟩ | ⟨-, -, hq⟩ | ⟨-, -, P, c, hc, hP, hq⟩
  · exact ⟨_, hθ'c.mul continuous_const, hq⟩
  · exact ⟨_, continuous_const, hq⟩
  · refine ⟨_, (continuous_const.mul ((hθ'c.mul continuous_const).mul hE)).div
      (continuous_const.add (continuous_const.mul hE)) fun t hzero => ?_, hq⟩
    have h1 := le_norm_add_mul_exp hc hP (θ t)
    have h2 : P + c * Complex.exp (θ t * Complex.I) = 0 := hzero
    rw [h2, norm_zero] at h1
    linarith [h.radius_lt]

/-- The forms of a turn are integrable on every interval whose interior consists of heights of
the turn. -/
theorem intervalIntegrable_form (h : M.IsTurnOn e f I m r₁ r₂ θ θ' R D) {a b : ℝ}
    (hab : b ≤ a) (hI : Ioo b a ⊆ I) (q : Fin M.c × Fin M.c) :
    IntervalIntegrable (M.form q) volume b a := by
  obtain ⟨Φ, hΦ, hq⟩ := h.exists_continuous_form q
  refine (hΦ.intervalIntegrable b a).congr_uIoo fun t ht => ?_
  rw [uIoo_of_le hab] at ht
  exact (hq t (hI ht)).symm

end IsTurnOn

end Picture

end Invariance

namespace Plat

open Invariance

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- The forms of the leading part of a turn of the edges `e` and `f` with the angular velocity
`θ'`: the form `i θ'` for the pair of the two edges, in both orders, and zero for every other
pair. -/
def turnForm {c : ℕ} (e f : Fin c) (θ' : ℝ → ℝ) (q : Fin c × Fin c) (t : ℝ) : ℂ :=
  (if q ∈ ({(e, f), (f, e)} : Finset (Fin c × Fin c)) then 1 else 0) * ((θ' t : ℂ) * Complex.I)

/-- The forms of the leading part of a turn are at most the angular velocity in absolute
value. -/
theorem norm_turnForm_le {c : ℕ} (e f : Fin c) (θ' : ℝ → ℝ) (q : Fin c × Fin c) (t : ℝ) :
    ‖turnForm e f θ' q t‖ ≤ |θ' t| := by
  unfold turnForm
  split_ifs
  · rw [one_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  · rw [zero_mul, norm_zero]
    exact abs_nonneg _

/-- The forms of the leading part of a turn with a continuous angular velocity are
continuous. -/
theorem continuous_turnForm {c : ℕ} (e f : Fin c) {θ' : ℝ → ℝ} (hθ' : Continuous θ')
    (q : Fin c × Fin c) : Continuous (turnForm e f θ' q) :=
  continuous_const.mul ((Complex.continuous_ofReal.comp hθ').mul continuous_const)

/-- The integrals of the absolute values of the forms of the leading part of a turn are at most
the integral of the absolute value of the angular velocity. -/
theorem integral_norm_turnForm_le {c : ℕ} (e f : Fin c) {θ' : ℝ → ℝ} (hθ' : Continuous θ')
    {a b : ℝ} (hab : b ≤ a) (q : Fin c × Fin c) :
    ∫ s in b..a, ‖turnForm e f θ' q s‖ ≤ ∫ s in b..a, |θ' s| :=
  intervalIntegral.integral_mono_on hab
    ((continuous_turnForm e f hθ' q).intervalIntegrable b a).norm
    ((continuous_abs.comp hθ').intervalIntegrable b a)
    fun s _ => norm_turnForm_le e f θ' q s

/-- **The holonomy of the leading part of a turn** from the height `b` to the height `a` is the
exponential of `i (θ a - θ b)` times the sum of the elements of the two orders of the turning
pair. -/
theorem wordSeries_iterInt_turnForm {c : ℕ} (τ : Fin c × Fin c → 𝒜 1) {e f : Fin c}
    (hef : e ≠ f) {θ θ' : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ (θ' t) t) (hθ' : Continuous θ')
    (a b : ℝ) :
    wordSeries τ (fun l => iterInt (turnForm e f θ') l a b) =
      expS (τ (e, f) + τ (f, e)) (((θ a - θ b : ℝ) : ℂ) * Complex.I) := by
  have hne : (e, f) ≠ (f, e) := fun hh => hef (Prod.mk.inj hh).1
  have key := wordSeries_iterInt_mul_deriv τ
    (fun q => if q ∈ ({(e, f), (f, e)} : Finset (Fin c × Fin c)) then (1 : ℂ) else 0)
    isOpen_univ convex_univ (θ := fun t => (θ t : ℂ) * Complex.I)
    (θ' := fun t => (θ' t : ℂ) * Complex.I)
    (fun t _ => ((hθ t).ofReal_comp.mul_const Complex.I))
    ((Complex.continuous_ofReal.comp hθ').mul continuous_const).continuousOn
    (mem_univ a) (mem_univ b)
  have e1 : (θ a : ℂ) * Complex.I - (θ b : ℂ) * Complex.I =
      ((θ a - θ b : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have e2 : ∑ q : Fin c × Fin c,
      (if q ∈ ({(e, f), (f, e)} : Finset (Fin c × Fin c)) then (1 : ℂ) else 0) • τ q =
        τ (e, f) + τ (f, e) := by
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hne]
  rw [e1, e2] at key
  exact key

/-- For an angle that is monotone on `[b, a]`, the integral of the absolute value of the angular
velocity is the absolute value of the angle turned. -/
theorem integral_abs_eq_abs_sub {θ θ' : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ (θ' t) t)
    (hθ' : Continuous θ') {a b : ℝ} (hab : b ≤ a)
    (hsign : (∀ t ∈ Icc b a, 0 ≤ θ' t) ∨ (∀ t ∈ Icc b a, θ' t ≤ 0)) :
    ∫ s in b..a, |θ' s| = |θ a - θ b| := by
  have hu : uIcc b a = Icc b a := uIcc_of_le hab
  have hftc : ∫ s in b..a, θ' s = θ a - θ b :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hθ t) (hθ'.intervalIntegrable b a)
  rcases hsign with hs | hs
  · have h1 : ∫ s in b..a, |θ' s| = ∫ s in b..a, θ' s :=
      intervalIntegral.integral_congr fun s hs' => abs_of_nonneg (hs s (hu ▸ hs'))
    have h2 : 0 ≤ ∫ s in b..a, θ' s := intervalIntegral.integral_nonneg hab hs
    rw [h1, hftc, abs_of_nonneg (hftc ▸ h2)]
  · have h1 : ∫ s in b..a, |θ' s| = ∫ s in b..a, -θ' s :=
      intervalIntegral.integral_congr fun s hs' => abs_of_nonpos (hs s (hu ▸ hs'))
    have h2 : 0 ≤ ∫ s in b..a, -θ' s :=
      intervalIntegral.integral_nonneg hab fun s hs' => neg_nonneg.2 (hs s hs')
    rw [intervalIntegral.integral_neg, hftc] at h1 h2
    rw [h1, abs_of_nonpos (neg_nonneg.1 h2)]

variable {M : Picture} {e f : Fin M.c} {I : Set ℝ} {m r₁ r₂ : ℂ} {θ θ' : ℝ → ℝ} {R D : ℝ}

/-- **The forms of a turn are close to their leading part.**  If the heights strictly between
`b` and `a` are heights of a turn, the integrals over `[b, a]` of the absolute values of the
differences of the forms of the picture and the forms of the leading part are at most
`R / (D - R)` times the integral of the absolute value of the angular velocity. -/
theorem integral_norm_form_sub_turnForm_le (h : M.IsTurnOn e f I m r₁ r₂ θ θ' R D) {a b : ℝ}
    (hab : b ≤ a) (hI : Ioo b a ⊆ I) (q : Fin M.c × Fin M.c) :
    ∫ s in b..a, ‖M.form q s - turnForm e f θ' q s‖ ≤ R / (D - R) * ∫ s in b..a, |θ' s| := by
  have hpos : 0 < D - R := sub_pos.2 h.radius_lt
  have hR : 0 ≤ R := (norm_nonneg r₁).trans h.norm_fst_le
  have habs : IntervalIntegrable (fun s => |θ' s|) volume b a :=
    (continuous_abs.comp h.continuous).intervalIntegrable b a
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_ae_restrict hab
    ((h.intervalIntegrable_form hab hI q).sub
      ((continuous_turnForm e f h.continuous q).intervalIntegrable b a)).norm
    (habs.const_mul _) ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => ?_
  show ‖M.form q s - turnForm e f θ' q s‖ ≤ R / (D - R) * |θ' s|
  have hsI : s ∈ I := hI hs
  by_cases hq : q ∈ ({(e, f), (f, e)} : Finset (Fin M.c × Fin M.c))
  · have hform : M.form q s = θ' s * Complex.I := by
      rcases Finset.mem_insert.1 hq with hq | hq
      · rw [hq]; exact h.form_pair hsI
      · rw [Finset.mem_singleton.1 hq]; exact h.form_pair_swap hsI
    have e1 : turnForm e f θ' q s = θ' s * Complex.I := by rw [turnForm, if_pos hq, one_mul]
    rw [e1, hform, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg hR hpos.le) (abs_nonneg _)
  · have e1 : turnForm e f θ' q s = 0 := by rw [turnForm, if_neg hq, zero_mul]
    rw [e1, sub_zero]
    exact h.norm_form_le (fun hh => hq (hh ▸ Finset.mem_insert_self _ _))
      (fun hh => hq (hh ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hsI

/-- **The holonomy of a turn of a tight pair.**  Let the pictures of a family have, for all
small `ε > 0`, a turn of the edges `e` and `f` at the heights strictly between `b ε` and `a ε`,
with radii at most `R ε` and all other edges at distance at least `D ε` from the centre.  If
the integral of the absolute value of the angular velocity is bounded by a tempered function of
`ε` and `R ε / (D ε - R ε)` is negligible, then the holonomy of the slab from `b ε` to `a ε` is
asymptotically equal to the exponential of `i` times the angle turned times the sum of the
elements of the two orders of the turning pair. -/
theorem asympEq_slabHol_of_isTurnOn (F : PictureFamily) (τ : Fin F.c × Fin F.c → 𝒜 1)
    {e f : Fin F.c} {a b : ℝ → ℝ} {I : ℝ → Set ℝ} {m r₁ r₂ : ℝ → ℂ} {θ θ' : ℝ → ℝ → ℝ}
    {R D V : ℝ → ℝ}
    (h : ∀ᶠ ε in 𝓝[>] 0,
      (F.pic ε).IsTurnOn e f (I ε) (m ε) (r₁ ε) (r₂ ε) (θ ε) (θ' ε) (R ε) (D ε))
    (hab : ∀ᶠ ε in 𝓝[>] 0, b ε ≤ a ε ∧ Ioo (b ε) (a ε) ⊆ I ε)
    (hV : ∀ᶠ ε in 𝓝[>] 0, ∫ s in (b ε)..(a ε), |θ' ε s| ≤ V ε)
    (hVt : (fun ε => (V ε : ℂ)) ∈ tempered)
    (hκ : (fun ε => ((R ε / (D ε - R ε) : ℝ) : ℂ)) ∈ negligible) :
    AsympEq 𝒜 (slabHol τ (fun q ε => (F.pic ε).form q) a b)
      fun ε => expS (τ (e, f) + τ (f, e)) (((θ ε (a ε) - θ ε (b ε) : ℝ) : ℂ) * Complex.I) := by
  have hηn : (fun ε => ((R ε / (D ε - R ε) * V ε : ℝ) : ℂ)) ∈ negligible := by
    have h1 := mul_mem_negligible hκ hVt
    have e1 : ((fun ε => ((R ε / (D ε - R ε) : ℝ) : ℂ)) * fun ε => (V ε : ℂ)) =
        fun ε => ((R ε / (D ε - R ε) * V ε : ℝ) : ℂ) := by
      funext ε
      rw [Pi.mul_apply, Complex.ofReal_mul]
    rwa [e1] at h1
  have step1 : AsympEq 𝒜 (slabHol τ (fun q ε => (F.pic ε).form q) a b)
      (slabHol τ (fun q ε => turnForm e f (θ' ε) q) a b) := by
    refine asympEq_slabHol τ (Λ := V) (η := fun ε => R ε / (D ε - R ε) * V ε)
      (hab.mono fun ε hε => hε.1) ?_ ?_ ?_ ?_ hVt hηn
    · filter_upwards [h, hab] with ε hε hε' q
      exact hε.intervalIntegrable_form hε'.1 hε'.2 q
    · filter_upwards [h] with ε hε q
      exact (continuous_turnForm e f hε.continuous q).intervalIntegrable _ _
    · filter_upwards [h, hab, hV] with ε hε hε' hε'' q
      exact (integral_norm_turnForm_le e f hε.continuous hε'.1 q).trans hε''
    · filter_upwards [h, hab, hV] with ε hε hε' hε'' q
      exact (integral_norm_form_sub_turnForm_le hε hε'.1 hε'.2 q).trans
        (mul_le_mul_of_nonneg_left hε''
          (div_nonneg ((norm_nonneg _).trans hε.norm_fst_le) (sub_pos.2 hε.radius_lt).le))
  refine step1.trans (AsympEq.of_eventuallyEq ?_)
  filter_upwards [h] with ε hε
  exact wordSeries_iterInt_turnForm τ hε.ne hε.hasDerivAt hε.continuous _ _

/-- **The holonomy of a turn, with a given angle.**  In the situation of
`Kontsevich.Plat.asympEq_slabHol_of_isTurnOn`, if the angle turned between the heights `b ε`
and `a ε` is `α` for all small `ε > 0`, the holonomy of the slab is asymptotically equal to the
constant `exp (i α (τ (e, f) + τ (f, e)))`. -/
theorem asympEq_slabHol_of_isTurnOn_of_angle (F : PictureFamily) (τ : Fin F.c × Fin F.c → 𝒜 1)
    {e f : Fin F.c} {a b : ℝ → ℝ} {I : ℝ → Set ℝ} {m r₁ r₂ : ℝ → ℂ} {θ θ' : ℝ → ℝ → ℝ}
    {R D V : ℝ → ℝ} {α : ℝ}
    (h : ∀ᶠ ε in 𝓝[>] 0,
      (F.pic ε).IsTurnOn e f (I ε) (m ε) (r₁ ε) (r₂ ε) (θ ε) (θ' ε) (R ε) (D ε))
    (hab : ∀ᶠ ε in 𝓝[>] 0, b ε ≤ a ε ∧ Ioo (b ε) (a ε) ⊆ I ε)
    (hV : ∀ᶠ ε in 𝓝[>] 0, ∫ s in (b ε)..(a ε), |θ' ε s| ≤ V ε)
    (hVt : (fun ε => (V ε : ℂ)) ∈ tempered)
    (hκ : (fun ε => ((R ε / (D ε - R ε) : ℝ) : ℂ)) ∈ negligible)
    (hα : ∀ᶠ ε in 𝓝[>] 0, θ ε (a ε) - θ ε (b ε) = α) :
    AsympEq 𝒜 (slabHol τ (fun q ε => (F.pic ε).form q) a b)
      fun _ => expS (τ (e, f) + τ (f, e)) ((α : ℂ) * Complex.I) :=
  (asympEq_slabHol_of_isTurnOn F τ h hab hV hVt hκ).trans
    (AsympEq.of_eventuallyEq (hα.mono fun ε hε => by simp only [hε]))

/-- The sum of the chords of the two orders of a pair of different edges is the chord joining
the two edges. -/
theorem chordLetter_add_chordLetter_swap {c : ℕ} {e f : Fin c} (h : e ≠ f) :
    chordLetter c (e, f) + chordLetter c (f, e) = StrandChord.ChordAlgebra.chordPart ℂ 1 e f := by
  unfold chordLetter
  rcases lt_or_gt_of_ne h with hlt | hlt
  · rw [if_pos hlt, if_neg (not_lt.2 hlt.le), add_zero]
  · rw [if_neg (not_lt.2 hlt.le), if_pos hlt, zero_add]
    exact StrandChord.ChordAlgebra.chordPart_comm 1 h.symm

end Plat

end Kontsevich

end
