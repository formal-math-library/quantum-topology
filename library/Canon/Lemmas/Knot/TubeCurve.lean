/-
Closed curves inside a tubular neighbourhood of a link, and the torus curves among them.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.CurveFamily

/-!
# Curves inside a tube

A tube `T` of a link parametrizes a solid torus around the `i`-th component by `ℝ × ℂ`.  A closed
curve `t ↦ (c₁ t, c₂ t)` in the solid torus is carried by `T` to a knot in the ambient manifold.

## Main definitions and results

* `Knot.Tube.periodic_int`: the parametrization of a tube is unchanged when the circle coordinate
  moves by an integer number of periods.
* `Knot.Tube.curve`: the knot `t ↦ T i (c₁ t, c₂ t)` carried by a tube, for a closed curve of the
  solid torus that is smooth, has nowhere vanishing velocity and is injective modulo the period.
* `Knot.Tube.torusKnot`: the torus curve `t ↦ T i (q t, z e^{ipt})` of complex radius `z ≠ 0` as
  a knot, for coprime integers `p` and `q`.
* `Knot.Tube.torusKnot_isotopic`: torus curves of the same type in the same tube are isotopic,
  whatever their non-zero complex radii.
* `Knot.Tube.component_isotopic_torusKnot_one`: the `i`-th component is isotopic to the torus
  curve of type `(p, 1)` in its tube.
* `Knot.Tube.not_torus_of_not_isCoprime`: for `p` and `q` not coprime no knot is parametrized by
  the torus curve.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The parametrization of a tube is unchanged when the circle coordinate moves by an integer
number of periods. -/
theorem periodic_int (T : Tube L) (i : Fin n) (t : ℝ) (k : ℤ) (w : ℂ) :
    T i (t + k * (2 * Real.pi), w) = T i (t, w) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : t + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) = t + (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
      push_cast; ring
    rw [h, T.periodic]
    exact ih
  | pred k ih =>
    have h : t + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) =
        t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
      push_cast; ring
    rw [← T.periodic, ← h]
    exact ih

/-- The knot carried by a tube from a closed curve `t ↦ (c₁ t, c₂ t)` of the solid torus: the
curve is smooth, after one period of the parameter its circle coordinate has advanced by `m`
periods and its disc coordinate is back, its velocity `(a t, b t)` vanishes nowhere, and two
parameters giving the same point of the solid torus differ by a multiple of the period. -/
noncomputable def curve (T : Tube L) (i : Fin n) (c₁ : ℝ → ℝ) (c₂ : ℝ → ℂ) (m : ℤ)
    (a : ℝ → ℝ) (b : ℝ → ℂ) (h₁ : ContDiff ℝ ∞ c₁) (h₂ : ContDiff ℝ ∞ c₂)
    (hper₁ : ∀ t, c₁ (t + 2 * Real.pi) = c₁ t + m * (2 * Real.pi))
    (hper₂ : ∀ t, c₂ (t + 2 * Real.pi) = c₂ t)
    (hd₁ : ∀ t, HasDerivAt c₁ (a t) t) (hd₂ : ∀ t, HasDerivAt c₂ (b t) t)
    (hab : ∀ t, a t ≠ 0 ∨ b t ≠ 0)
    (hinj : ∀ s t, c₂ s = c₂ t → (∃ k : ℤ, c₁ s - c₁ t = k * (2 * Real.pi)) →
      ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    Link (𝓡 3) M 1 where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun _ t := T i (c₁ t, c₂ t)
  contMDiff' _ := contMDiff_comp_curve (T.contMDiff i) h₁ h₂
  periodic' _ t := by
    change T i (c₁ (t + 2 * Real.pi), c₂ (t + 2 * Real.pi)) = T i (c₁ t, c₂ t)
    rw [hper₁, hper₂, T.periodic_int]
  mfderiv_ne_zero' _ t :=
    mfderiv_comp_ne_zero (T.contMDiff i) (hd₁ t) (hd₂ t) (hab t) (T.mfderiv_injective i _)
  injective' _ _ s t h :=
    ⟨Subsingleton.elim _ _, hinj s t (T.injective h).2.1 (T.injective h).2.2⟩

@[simp] theorem curve_apply (T : Tube L) (i : Fin n) (c₁ : ℝ → ℝ) (c₂ : ℝ → ℂ) (m : ℤ)
    (a : ℝ → ℝ) (b : ℝ → ℂ) (h₁ : ContDiff ℝ ∞ c₁) (h₂ : ContDiff ℝ ∞ c₂)
    (hper₁ : ∀ t, c₁ (t + 2 * Real.pi) = c₁ t + m * (2 * Real.pi))
    (hper₂ : ∀ t, c₂ (t + 2 * Real.pi) = c₂ t)
    (hd₁ : ∀ t, HasDerivAt c₁ (a t) t) (hd₂ : ∀ t, HasDerivAt c₂ (b t) t)
    (hab : ∀ t, a t ≠ 0 ∨ b t ≠ 0)
    (hinj : ∀ s t, c₂ s = c₂ t → (∃ k : ℤ, c₁ s - c₁ t = k * (2 * Real.pi)) →
      ∃ k : ℤ, s - t = k * (2 * Real.pi)) (j : Fin 1) (t : ℝ) :
    T.curve i c₁ c₂ m a b h₁ h₂ hper₁ hper₂ hd₁ hd₂ hab hinj j t = T i (c₁ t, c₂ t) := rfl

/-- A family of knots carried by a tube from a family of curves of the solid torus that is
jointly smooth in the parameter of the family and the parameter of the curves is a smooth family
of links. -/
theorem isSmoothFamily_of_curves (T : Tube L) (i : Fin n) (F : ℝ → Link (𝓡 3) M 1)
    (c₁ : ℝ → ℝ → ℝ) (c₂ : ℝ → ℝ → ℂ) (h₁ : ContDiff ℝ ∞ fun x : ℝ × ℝ => c₁ x.1 x.2)
    (h₂ : ContDiff ℝ ∞ fun x : ℝ × ℝ => c₂ x.1 x.2)
    (hF : ∀ u t, F u 0 t = T i (c₁ u t, c₂ u t)) : Link.IsSmoothFamily F := by
  intro j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  have e : (fun x : ℝ × ℝ => F x.1 0 x.2) = fun x : ℝ × ℝ => T i (c₁ x.1 x.2, c₂ x.1 x.2) :=
    funext fun x => hF x.1 x.2
  rw [e]
  exact (T.contMDiff i).comp
    ((Link.contMDiff_prod_iff_contDiff.2 h₁).prodMk (Link.contMDiff_prod_iff_contDiff.2 h₂))

/-! ### Torus curves -/

/-- The derivative of the disc coordinate `t ↦ z e^{ipt}` of a torus curve. -/
theorem hasDerivAt_mul_cexp (p : ℤ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I))
      (z * (Complex.exp (((p : ℝ) * t : ℝ) * Complex.I) * ((p : ℝ) * Complex.I))) t := by
  have h1 : HasDerivAt (fun t : ℝ => (((p : ℝ) * t : ℝ) : ℂ)) ((p : ℝ) : ℂ) t := by
    have h := ((hasDerivAt_id t).const_mul (p : ℝ)).ofReal_comp
    simpa using h
  have h2 := (h1.mul_const Complex.I).cexp
  exact h2.const_mul z

/-- The disc coordinate `t ↦ z e^{ipt}` of a torus curve is smooth, jointly with a smoothly
varying radius. -/
theorem contDiff_mul_cexp (p : ℤ) {ρ : ℝ → ℂ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => ρ x.1 * Complex.exp (((p : ℝ) * x.2 : ℝ) * Complex.I) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => (((p : ℝ) * x.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)
  exact (hρ.comp contDiff_fst).mul (h1.mul contDiff_const).cexp

/-- The disc coordinate `t ↦ z e^{ipt}` of a torus curve is smooth. -/
theorem contDiff_const_mul_cexp (p : ℤ) (z : ℂ) :
    ContDiff ℝ ∞ fun t : ℝ => z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => (((p : ℝ) * t : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (h1.mul contDiff_const).cexp

/-- The disc coordinate `t ↦ z e^{ipt}` of a torus curve has period `2π`. -/
theorem mul_cexp_periodic (p : ℤ) (z : ℂ) (t : ℝ) :
    z * Complex.exp (((p : ℝ) * (t + 2 * Real.pi) : ℝ) * Complex.I) =
      z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I) := by
  have h : (((p : ℝ) * (t + 2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      (((p : ℝ) * t : ℝ) : ℂ) * Complex.I + p * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- If the disc coordinates `z e^{ips}` and `z e^{ipt}` of two points of a torus curve of
non-zero radius agree, then `p (s - t)` is a multiple of `2π`. -/
theorem exists_int_of_mul_cexp_eq {p : ℤ} {z : ℂ} (hz : z ≠ 0) {s t : ℝ}
    (h : z * Complex.exp (((p : ℝ) * s : ℝ) * Complex.I) =
      z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) :
    ∃ k : ℤ, (p : ℝ) * (s - t) = k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hz h)
  refine ⟨k, ?_⟩
  have h2 : (((p : ℝ) * (s - t) : ℝ) : ℂ) * Complex.I =
      ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    push_cast at hk
    linear_combination hk
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2

/-- The torus curve `t ↦ T i (q t, z e^{ipt})` of type `(p, q)` and of complex radius `z ≠ 0` in
a tube, as a knot; the integers `p` and `q` are coprime.  It runs `q` times along the core of the
solid torus and `p` times around it. -/
noncomputable def torusKnot (T : Tube L) (i : Fin n) (p q : ℤ) (z : ℂ) (hz : z ≠ 0)
    (h : IsCoprime p q) : Link (𝓡 3) M 1 :=
  T.curve i (fun t => (q : ℝ) * t) (fun t => z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) q
    (fun _ => (q : ℝ))
    (fun t => z * (Complex.exp (((p : ℝ) * t : ℝ) * Complex.I) * ((p : ℝ) * Complex.I)))
    (contDiff_const.mul contDiff_id) (contDiff_const_mul_cexp p z) (fun t => by ring)
    (mul_cexp_periodic p z) (fun t => by simpa using (hasDerivAt_id t).const_mul (q : ℝ))
    (hasDerivAt_mul_cexp p z)
    (fun t => by
      by_cases hq : q = 0
      · right
        have hp : p ≠ 0 := by
          rintro rfl
          rw [hq] at h
          exact not_isCoprime_zero_zero h
        have hp' : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp
        exact mul_ne_zero hz (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hp' Complex.I_ne_zero))
      · left
        exact_mod_cast hq)
    (fun s t h₂ h₁ => by
      obtain ⟨a, b, hab⟩ := h
      obtain ⟨k₁, hk₁⟩ := h₁
      obtain ⟨k₂, hk₂⟩ := exists_int_of_mul_cexp_eq hz h₂
      refine ⟨a * k₂ + b * k₁, ?_⟩
      have hab' : (a : ℝ) * p + b * q = 1 := by exact_mod_cast hab
      push_cast
      have e : s - t = (a * p + b * q) * (s - t) := by rw [hab', one_mul]
      rw [e]
      linear_combination (a : ℝ) * hk₂ + (b : ℝ) * hk₁)

@[simp] theorem torusKnot_apply (T : Tube L) (i : Fin n) (p q : ℤ) (z : ℂ) (hz : z ≠ 0)
    (h : IsCoprime p q) (j : Fin 1) (t : ℝ) :
    T.torusKnot i p q z hz h j t =
      T i ((q : ℝ) * t, z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) := rfl

/-- The torus curve of type `(-p, -q)` is the torus curve of type `(p, q)` run backwards. -/
theorem torusKnot_neg_neg (T : Tube L) (i : Fin n) (p q : ℤ) (z : ℂ) (hz : z ≠ 0)
    (h : IsCoprime p q) :
    T.torusKnot i (-p) (-q) z hz h.neg_neg = (T.torusKnot i p q z hz h).reverse := by
  ext j t
  simp only [torusKnot_apply, Link.reverse_apply]
  congr 2
  · push_cast; ring
  · push_cast; ring_nf

/-- Torus curves of the same type in the same tube are isotopic, whatever their non-zero complex
radii: the radius is moved along the path `u ↦ z e^{u log (z'/z)}`, which avoids `0`. -/
theorem torusKnot_isotopic (T : Tube L) (i : Fin n) (p q : ℤ) {z z' : ℂ} (hz : z ≠ 0)
    (hz' : z' ≠ 0) (h : IsCoprime p q) :
    (T.torusKnot i p q z hz h).IsotopicB (T.torusKnot i p q z' hz' h) := by
  set ρ : ℝ → ℂ := fun u => z * Complex.exp ((u : ℂ) * Complex.log (z' / z)) with hρ
  have hρ0 : ∀ u, ρ u ≠ 0 := fun u => mul_ne_zero hz (Complex.exp_ne_zero _)
  have hρs : ContDiff ℝ ∞ ρ := by
    have h1 : ContDiff ℝ ∞ fun u : ℝ => (u : ℂ) * Complex.log (z' / z) :=
      Complex.ofRealCLM.contDiff.mul contDiff_const
    exact contDiff_const.mul h1.cexp
  refine ⟨fun u => T.torusKnot i p q (ρ u) (hρ0 u) h, ?_, ?_, ?_⟩
  · exact T.isSmoothFamily_of_curves i (fun u => T.torusKnot i p q (ρ u) (hρ0 u) h)
      (fun _ t => (q : ℝ) * t)
      (fun u t => ρ u * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I))
      (contDiff_const.mul contDiff_snd) (contDiff_mul_cexp p hρs) (fun u t => rfl)
  · ext j t
    simp [hρ]
  · ext j t
    have e : ρ 1 = z' := by
      simp only [hρ, Complex.ofReal_one, one_mul]
      rw [Complex.exp_log (div_ne_zero hz' hz), mul_div_cancel₀ _ hz]
    simp [e]

/-- The closed curve `t ↦ T i (t, z e^{ipt})` in a tube, which runs once along the core while it
turns `p` times around it at the complex radius `z`; the radius may be zero, and then the curve
is the core. -/
noncomputable def longKnot (T : Tube L) (i : Fin n) (p : ℤ) (z : ℂ) : Link (𝓡 3) M 1 :=
  T.curve i (fun t => t) (fun t => z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) 1
    (fun _ => 1)
    (fun t => z * (Complex.exp (((p : ℝ) * t : ℝ) * Complex.I) * ((p : ℝ) * Complex.I)))
    contDiff_id (contDiff_const_mul_cexp p z) (fun t => by simp)
    (mul_cexp_periodic p z) (fun t => hasDerivAt_id t) (hasDerivAt_mul_cexp p z)
    (fun _ => Or.inl one_ne_zero) (fun _ _ _ h₁ => h₁)

@[simp] theorem longKnot_apply (T : Tube L) (i : Fin n) (p : ℤ) (z : ℂ) (j : Fin 1) (t : ℝ) :
    T.longKnot i p z j t = T i (t, z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) := rfl

/-- At radius zero the curve `longKnot` is the core of the tube. -/
theorem longKnot_zero (T : Tube L) (i : Fin n) (p : ℤ) : T.longKnot i p 0 = L.component i := by
  ext j t
  simp [T.core]

/-- At a non-zero radius the curve `longKnot` is the torus curve of type `(p, 1)`. -/
theorem longKnot_eq_torusKnot (T : Tube L) (i : Fin n) (p : ℤ) (z : ℂ) (hz : z ≠ 0) :
    T.longKnot i p z = T.torusKnot i p 1 z hz isCoprime_one_right := by
  ext j t
  simp

/-- A torus curve of type `(p, 1)` is isotopic to the core of the tube: the radius shrinks to
zero. -/
theorem component_isotopic_torusKnot_one (T : Tube L) (i : Fin n) (p : ℤ) (z : ℂ) (hz : z ≠ 0) :
    (L.component i).IsotopicB (T.torusKnot i p 1 z hz isCoprime_one_right) := by
  refine ⟨fun u => T.longKnot i p ((u : ℂ) * z), ?_, ?_, ?_⟩
  · exact T.isSmoothFamily_of_curves i (fun u => T.longKnot i p ((u : ℂ) * z)) (fun _ t => t)
      (fun u t => ((u : ℂ) * z) * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I))
      contDiff_snd (contDiff_mul_cexp p (Complex.ofRealCLM.contDiff.mul contDiff_const))
      (fun u t => rfl)
  · simp only [Complex.ofReal_zero, zero_mul]
    exact T.longKnot_zero i p
  · simp only [Complex.ofReal_one, one_mul]
    exact T.longKnot_eq_torusKnot i p z hz

/-- For integers `p` and `q` that are not coprime, the torus curve `t ↦ T i (q t, z e^{ipt})` is
not the parametrization of a knot: it is constant when `p = q = 0`, and otherwise it runs
`gcd p q` times through the same closed curve. -/
theorem not_torus_of_not_isCoprime (T : Tube L) (i : Fin n) {p q : ℤ} (z : ℂ)
    (h : ¬ IsCoprime p q) (C : Link (𝓡 3) M 1) :
    ¬ ∀ t : ℝ, C 0 t = T i ((q : ℝ) * t, z * Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) := by
  intro hC
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  set d : ℕ := Int.gcd p q with hd
  have hd1 : d ≠ 1 := fun h1 => h (Int.isCoprime_iff_gcd_eq_one.2 h1)
  obtain ⟨p', hp'⟩ : (d : ℤ) ∣ p := Int.gcd_dvd_left p q
  obtain ⟨q', hq'⟩ : (d : ℤ) ∣ q := Int.gcd_dvd_right p q
  by_cases hd0 : d = 0
  · -- the curve is constant
    have hp0 : p = 0 := by rw [hp', hd0]; simp
    have hq0 : q = 0 := by rw [hq', hd0]; simp
    have e : C 0 1 = C 0 0 := by rw [hC 1, hC 0, hp0, hq0]; simp
    obtain ⟨-, k, hk⟩ := C.injective e
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      nlinarith
    · rw [hk0] at hk; norm_num at hk
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hk0
      nlinarith
  · -- the curve closes up after the fraction `1 / d` of a period
    have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have hd2 : (2 : ℝ) ≤ d := by
      have : 2 ≤ d := by omega
      exact_mod_cast this
    have hpr : (p : ℝ) = d * p' := by exact_mod_cast hp'
    have hqr : (q : ℝ) = d * q' := by exact_mod_cast hq'
    have e : C 0 (2 * Real.pi / d) = C 0 0 := by
      rw [hC, hC]
      have h1 : (q : ℝ) * (2 * Real.pi / d) = (q : ℝ) * 0 + q' * (2 * Real.pi) := by
        rw [hqr]; field_simp; ring
      have h2 : ((((p : ℝ) * (2 * Real.pi / d) : ℝ)) : ℂ) * Complex.I =
          (((p : ℝ) * 0 : ℝ) : ℂ) * Complex.I + p' * (2 * Real.pi * Complex.I) := by
        have h3 : (p : ℝ) * (2 * Real.pi / d) = p' * (2 * Real.pi) := by
          rw [hpr]; field_simp
        rw [h3]; push_cast; ring
      rw [h1, h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, T.periodic_int]
    obtain ⟨-, k, hk⟩ := C.injective e
    have hk' : (1 : ℝ) = k * d := by
      rw [sub_zero] at hk
      have hpi0 : (2 * Real.pi) ≠ 0 := by positivity
      have hd0' : (d : ℝ) ≠ 0 := hdpos.ne'
      have h4 : (1 : ℝ) * (2 * Real.pi) = k * d * (2 * Real.pi) := by
        have h5 : 2 * Real.pi = 2 * Real.pi / d * d := by field_simp
        rw [one_mul]
        calc 2 * Real.pi = 2 * Real.pi / d * d := h5
          _ = k * (2 * Real.pi) * d := by rw [hk]
          _ = k * d * (2 * Real.pi) := by ring
      exact mul_right_cancel₀ hpi0 h4
    have hk'' : (1 : ℤ) = k * d := by exact_mod_cast hk'
    have hdvd : (d : ℤ) ∣ 1 := ⟨k, by rw [hk'']; ring⟩
    have : d = 1 := by
      have := Int.natAbs_dvd_natAbs.2 hdvd
      simpa using this
    exact hd1 this

end Tube

end Knot
