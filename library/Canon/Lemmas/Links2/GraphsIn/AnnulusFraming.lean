/-
Framings of the round annulus of the cube, and their homotopies.
-/
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.Topology.CircleDegree

/-!
# Framings of the round annulus

The core of the round annulus is a horizontal circle.  Its framings make a number of full turns
around the circle, and this number does not change in a homotopy of framings.

## Main definitions and results

* `Published2.GraphsIn.turnedFrame a k`: the framing of the circle that begins at the angle `a` from
  the vertical and makes `k` turns.
* `Published2.GraphsIn.turnedAnnulus X a k`: the round annulus with this framing.
* `Published2.GraphsIn.eq_of_homotopy_turnedFrame`: homotopic framings make the same number of
  turns.
* `Published2.GraphsIn.mem_strands_spaceGraph_iff`: the ribbons of a ribbon graph drawn in space.
-/

namespace Published2.GraphsIn

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

/-- The framing of the round circle that makes `k` turns: at the parameter `s` it is the vertical
vector turned by the angle `a + 2 π k s` towards the radius. -/
noncomputable def turnedFrame (a : ℝ) (k : ℤ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin (a + 2 * Real.pi * k * s) * Real.cos (2 * Real.pi * s),
    Real.sin (a + 2 * Real.pi * k * s) * Real.sin (2 * Real.pi * s),
    Real.cos (a + 2 * Real.pi * k * s))

theorem contDiff_turnedFrame (a : ℝ) (k : ℤ) : ContDiff ℝ ∞ (turnedFrame a k) := by
  unfold turnedFrame
  fun_prop

theorem periodic_turnedFrame (a : ℝ) (k : ℤ) : Function.Periodic (turnedFrame a k) 1 := by
  intro s
  have e : a + 2 * Real.pi * k * (s + 1) = a + 2 * Real.pi * k * s + k * (2 * Real.pi) := by ring
  simp only [turnedFrame, e, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  simp only [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- A combination of the velocity of the round circle and of a radial and a vertical vector vanishes
only if its coefficients do. -/
theorem eq_zero_of_combination {a b c s : ℝ}
    (h : a • deriv roundStrand s +
      (b * Real.cos (2 * Real.pi * s), b * Real.sin (2 * Real.pi * s), c) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [deriv_roundStrand] at h
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, zero_add, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  refine ⟨?_, ?_, h3⟩
  · have : a * (Real.pi / 2) = 0 := by
      linear_combination Real.cos (2 * Real.pi * s) * h2 - Real.sin (2 * Real.pi * s) * h1 -
        a * (Real.pi / 2) * e
    simpa [Real.pi_ne_zero] using this
  · linear_combination Real.cos (2 * Real.pi * s) * h1 + Real.sin (2 * Real.pi * s) * h2 - b * e

/-- The turned framing is nowhere tangent to the round circle. -/
theorem linearIndependent_turnedFrame (a : ℝ) (k : ℤ) (s : ℝ) :
    LinearIndependent ℝ ![deriv roundStrand s, turnedFrame a k s] := by
  rw [LinearIndependent.pair_iff]
  intro x y h
  obtain ⟨h1, h2, h3⟩ := eq_zero_of_combination (a := x)
    (b := y * Real.sin (a + 2 * Real.pi * k * s))
    (c := y * Real.cos (a + 2 * Real.pi * k * s)) (s := s) (by
      rw [← h, turnedFrame]
      simp only [Prod.smul_mk, smul_eq_mul, mul_assoc])
  refine ⟨h1, ?_⟩
  linear_combination Real.sin (a + 2 * Real.pi * k * s) * h2 +
    Real.cos (a + 2 * Real.pi * k * s) * h3 -
      y * Real.sin_sq_add_cos_sq (a + 2 * Real.pi * k * s)

/-- Homotopic framings of the round circle make the same number of turns. -/
theorem eq_of_homotopy_turnedFrame {a a' : ℝ} {k k' : ℤ} {n : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hn : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ n p.1 p.2) (Icc 0 1 ×ˢ range roundStrand))
    (hind : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      LinearIndependent ℝ ![deriv roundStrand s, n t (roundStrand s)])
    (h0 : ∀ s, ∃ b > (0 : ℝ), ∃ c : ℝ,
      n 0 (roundStrand s) = b • turnedFrame a k s + c • deriv roundStrand s)
    (h1 : ∀ s, ∃ b > (0 : ℝ), ∃ c : ℝ,
      n 1 (roundStrand s) = b • turnedFrame a' k' s + c • deriv roundStrand s) : k = k' := by
  -- the radial and the vertical component of the field along the circle
  let p : Circle → ℝ × ℝ × ℝ := fun z ↦
    (1 / 2 + 1 / 4 * (z : ℂ).re, 1 / 2 + 1 / 4 * (z : ℂ).im, 1 / 2)
  have hp : ∀ s : ℝ, p (Circle.exp (2 * Real.pi * s)) = roundStrand s := fun s ↦ by
    simp only [p, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      roundStrand]
  have hex : ∀ z : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = z := fun z ↦ by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    exact ⟨x / (2 * Real.pi), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  let w : unitInterval × Circle → ℂ := fun q ↦
    ((n q.1 (p q.2)).1 * (q.2 : ℂ).re + (n q.1 (p q.2)).2.1 * (q.2 : ℂ).im : ℝ) +
      (n q.1 (p q.2)).2.2 * Complex.I
  have hw : Continuous w := by
    have hp' : Continuous p := by fun_prop
    have hnp : Continuous fun q : unitInterval × Circle ↦ n q.1 (p q.2) := by
      refine hn.comp_continuous (f := fun q : unitInterval × Circle ↦ ((q.1 : ℝ), p q.2))
        (by fun_prop) fun q ↦ ⟨q.1.2, ?_⟩
      obtain ⟨s, hs⟩ := hex q.2
      exact ⟨s, by rw [← hp, hs]⟩
    have hre : Continuous fun q : unitInterval × Circle ↦ (q.2 : ℂ).re := by fun_prop
    have him : Continuous fun q : unitInterval × Circle ↦ (q.2 : ℂ).im := by fun_prop
    exact (Complex.continuous_ofReal.comp ((hnp.fst.mul hre).add (hnp.snd.fst.mul him))).add
      ((Complex.continuous_ofReal.comp hnp.snd.snd).mul continuous_const)
  have hw0 : ∀ q, w q ≠ 0 := by
    rintro ⟨t, z⟩ h
    obtain ⟨s, rfl⟩ := hex z
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [w, hp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
      Complex.zero_re, Complex.zero_im] at hre him
    have hi := hind t t.2 s
    rw [LinearIndependent.pair_iff] at hi
    set m := n t (roundStrand s)
    have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    have hpi := Real.pi_pos
    refine one_ne_zero (hi (-(2 / Real.pi * (m.2.1 * Real.cos (2 * Real.pi * s) -
      m.1 * Real.sin (2 * Real.pi * s)))) 1 ?_).2
    rw [deriv_roundStrand, one_smul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change -(2 / Real.pi * (m.2.1 * Real.cos (2 * Real.pi * s) -
        m.1 * Real.sin (2 * Real.pi * s))) * -(Real.pi / 2 * Real.sin (2 * Real.pi * s)) + m.1 = 0
      field_simp
      linear_combination Real.cos (2 * Real.pi * s) * hre - m.1 * e
    · change -(2 / Real.pi * (m.2.1 * Real.cos (2 * Real.pi * s) -
        m.1 * Real.sin (2 * Real.pi * s))) * (Real.pi / 2 * Real.cos (2 * Real.pi * s)) + m.2.1 = 0
      field_simp
      linear_combination Real.sin (2 * Real.pi * s) * hre - m.2.1 * e
    · change -(2 / Real.pi * (m.2.1 * Real.cos (2 * Real.pi * s) -
        m.1 * Real.sin (2 * Real.pi * s))) * 0 + m.2.2 = 0
      rw [mul_zero, zero_add, him]
  let c : unitInterval × Circle → Circle := fun q ↦
    ⟨w q / ‖w q‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hw0 q))])⟩
  have hc : Continuous c :=
    (hw.div (Complex.continuous_ofReal.comp hw.norm) fun q ↦
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw0 q))).subtype_mk _
  have hval : ∀ (t : unitInterval) (a : ℝ) (k : ℤ), (∀ s, ∃ b > (0 : ℝ), ∃ c : ℝ,
      n t (roundStrand s) = b • turnedFrame a k s + c • deriv roundStrand s) →
      Circle.degree ⟨fun z ↦ c (t, z), by fun_prop⟩ = -k := by
    intro t a k h
    refine Circle.degree_eq_of_lift (F := fun x ↦ Real.pi / 2 - a - k * x) (by fun_prop)
      (fun x ↦ Circle.ext ?_) (t := 0) (by push_cast; ring)
    obtain ⟨s, rfl⟩ : ∃ s, x = 2 * Real.pi * s :=
      ⟨x / (2 * Real.pi), (mul_div_cancel₀ _ Real.two_pi_pos.ne').symm⟩
    obtain ⟨b, hb, c', hbc⟩ := h s
    have e := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    have hφ : Real.pi / 2 - a - k * (2 * Real.pi * s) =
        Real.pi / 2 - (a + 2 * Real.pi * k * s) := by ring
    have hwv : w (t, Circle.exp (2 * Real.pi * s)) =
        b * Complex.exp ((Real.pi / 2 - a - k * (2 * Real.pi * s) : ℝ) * Complex.I) := by
      rw [hφ]
      apply Complex.ext
      · simp only [w, hp, hbc, turnedFrame, deriv_roundStrand, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re,
          Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, Prod.smul_mk,
          smul_eq_mul, Prod.mk_add_mk, Real.cos_pi_div_two_sub]
        linear_combination b * Real.sin (a + 2 * Real.pi * k * s) * e
      · simp only [w, hp, hbc, turnedFrame, deriv_roundStrand, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.ofReal_im,
          Complex.im_ofReal_mul, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, Prod.smul_mk,
          smul_eq_mul, Prod.mk_add_mk, Real.sin_pi_div_two_sub]
    change Complex.exp _ =
      w (t, Circle.exp (2 * Real.pi * s)) / ‖w (t, Circle.exp (2 * Real.pi * s))‖
    rw [hwv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hb.le, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hb.ne')]
  have hdeg := Circle.degree_eq_of_homotopic (f := ⟨fun z ↦ c (0, z), by fun_prop⟩)
    (g := ⟨fun z ↦ c (1, z), by fun_prop⟩)
    ⟨{  toFun := c
        continuous_toFun := hc
        map_zero_left := fun _ ↦ rfl
        map_one_left := fun _ ↦ rfl }⟩
  rw [hval 0 a k (by simpa using h0), hval 1 a' k' (by simpa using h1)] at hdeg
  exact neg_injective hdeg

/-- Two framings of the round circle that make the same number of turns are homotopic. -/
theorem exists_homotopy_turnedFrame (a a' : ℝ) (k : ℤ) : ∃ n : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ n p.1 p.2) (Icc 0 1 ×ˢ range roundStrand) ∧
      ∀ t s, n t (roundStrand s) = turnedFrame ((1 - t) * a + t * a') k s := by
  let ζ : ℝ × ℝ × ℝ → ℂ := fun p ↦ (4 * (p.1 - 1 / 2) : ℝ) + (4 * (p.2.1 - 1 / 2) : ℝ) * Complex.I
  let W : ℝ → ℝ × ℝ × ℝ → ℂ := fun t p ↦
    Complex.exp (((1 - t) * a + t * a' : ℝ) * Complex.I) * ζ p ^ k
  have hζ : ∀ s, ζ (roundStrand s) = Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := fun s ↦ by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [ζ, roundStrand]
    push_cast
    ring
  have hW : ∀ t s, W t (roundStrand s) =
      Complex.exp (((1 - t) * a + t * a' + 2 * Real.pi * k * s : ℝ) * Complex.I) := fun t s ↦ by
    simp only [W, hζ]
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hWc : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ W p.1 p.2) (Icc 0 1 ×ˢ range roundStrand) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.zpow₀ (by fun_prop) k ?_)
    rintro ⟨t, p⟩ ⟨-, s, hs⟩
    refine Or.inl ?_
    change ζ p ≠ 0
    rw [show p = roundStrand s from hs.symm, hζ]
    exact Complex.exp_ne_zero _
  refine ⟨fun t p ↦ ((W t p).im * (ζ p).re, (W t p).im * (ζ p).im, (W t p).re), ?_, fun t s ↦ ?_⟩
  · have hζc : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ ζ p.2 := by fun_prop
    exact ((Complex.continuous_im.comp_continuousOn hWc).mul
      (Complex.continuous_re.comp hζc).continuousOn).prodMk
      (((Complex.continuous_im.comp_continuousOn hWc).mul
        (Complex.continuous_im.comp hζc).continuousOn).prodMk
        (Complex.continuous_re.comp_continuousOn hWc))
  · simp only [hW, hζ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, turnedFrame]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The round annulus coloured `X`, directed counterclockwise, whose framing makes `k` turns and
begins at the angle `a` from the vertical. -/
noncomputable def turnedAnnulus (X : C) (a : ℝ) (k : ℤ) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty where
  __ := Diagram.roundAnnulus X true
  framing := fun _ => turnedFrame a k
  framing_contDiff := fun _ => contDiff_turnedFrame a k
  framing_independent := fun _ s _ => linearIndependent_turnedFrame a k s
  annular_periodic := fun _ _ => ⟨periodic_roundStrand, periodic_turnedFrame a k⟩
  legs_attached := fun c => Fin.elim0 c
  free_end := by
    rintro ⟨r, e⟩ hb
    exact absurd hb.1 (by simp [Diagram.roundAnnulus, annulusGraph])

/-- The ribbons of a ribbon graph drawn in space are those of its diagram. -/
theorem mem_strands_spaceGraph_iff (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    {z : Σ x : ℝ × ℝ × ℝ,
      TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C} :
    z ∈ (spaceGraph D).strands ↔ (z.1, z.2.1, z.2.2.1, z.2.2.2) ∈ D.strandFigure := by
  have hc : (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C ↦
      (⟨id z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) id z.1 z.2.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) id z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C)) =
      fun z ↦ ⟨z.1, z.2.1, z.2.2.1, z.2.2.2⟩ := by
    funext z
    simp only [mfderiv_id]
    rfl
  change z ∈ (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C ↦
      (⟨id z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) id z.1 z.2.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) id z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C)) ''
    D.strandFigure ↔ _
  rw [hc]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · exact fun hz ↦ ⟨_, hz, rfl⟩

/-- The ribbons of a round annulus of space whose framing makes `k` turns. -/
theorem mem_strands_turnedAnnulus_iff {X : C} {a : ℝ} {k : ℤ} {z : Σ x : ℝ × ℝ × ℝ,
      TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C} :
    z ∈ (spaceGraph (turnedAnnulus X a k)).strands ↔
      ∃ s : ℝ, ∃ b > (0 : ℝ), ∃ c > (0 : ℝ), ∃ d : ℝ, z = ⟨roundStrand s, b • deriv roundStrand s,
        c • turnedFrame a k s + d • deriv roundStrand s, X⟩ := by
  rw [mem_strands_spaceGraph_iff]
  constructor
  · rintro ⟨r, s, -, b, hb, c, hc, d, h⟩
    refine ⟨s, b, hb, c, hc, d, ?_⟩
    have h' : (z.1, z.2.1, z.2.2.1, z.2.2.2) = (roundStrand s, (b * 1) • deriv roundStrand s,
      c • turnedFrame a k s + d • deriv roundStrand s, X) := h
    rw [mul_one] at h'
    exact congrArg (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C ↦
      (⟨w.1, w.2.1, w.2.2.1, w.2.2.2⟩ : Σ x : ℝ × ℝ × ℝ,
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C)) h'
  · rintro ⟨s, b, hb, c, hc, d, rfl⟩
    refine ⟨(0 : Fin 1), Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, b, hb, c, hc,
      d, ?_⟩
    have hd : Function.Periodic (deriv roundStrand) 1 := fun y => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · y) (funext periodic_roundStrand)
    have e : ∀ {f : ℝ → ℝ × ℝ × ℝ}, Function.Periodic f 1 → f (Int.fract s) = f s := fun hf ↦ by
      have h := hf.sub_int_mul_eq (x := s) ⌊s⌋
      rwa [mul_one] at h
    change _ = (roundStrand (Int.fract s), (b * 1) • deriv roundStrand (Int.fract s),
      c • turnedFrame a k (Int.fract s) + d • deriv roundStrand (Int.fract s), X)
    rw [mul_one, e periodic_roundStrand, e hd, e (periodic_turnedFrame a k)]
    rfl

/-- A round annulus has no coupon. -/
theorem coupons_turnedAnnulus (X : C) (a : ℝ) (k : ℤ) :
    (spaceGraph (turnedAnnulus X a k)).coupons = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro w ⟨w₀, ⟨c, -⟩, -⟩
  exact Fin.elim0 c

/-- The ribbons of a turned annulus are those of another one with the field of its framing vectors.
-/
theorem strands_turnedAnnulus_eq (X : C) (a a' : ℝ) (k k' : ℤ)
    {n : ∀ p : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p}
    (hn : ∀ s, n (roundStrand s) = turnedFrame a' k' s) :
    (spaceGraph (turnedAnnulus X a' k')).strands = {z | (∃ ν, (⟨z.1, z.2.1, ν, z.2.2.2⟩ :
      Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) ∈
        (spaceGraph (turnedAnnulus X a k)).strands) ∧
          ∃ a > (0 : ℝ), ∃ b : ℝ, z.2.2.1 = a • n z.1 + b • z.2.1} := by
  ext z
  rw [mem_strands_turnedAnnulus_iff]
  constructor
  · rintro ⟨s, b, hb, c, hc, d, rfl⟩
    refine ⟨⟨_, mem_strands_turnedAnnulus_iff.2 ⟨s, b, hb, 1, one_pos, 0, rfl⟩⟩, c, hc, d / b, ?_⟩
    have h : ∀ v w : ℝ × ℝ × ℝ, c • v + d • w = c • v + (d / b) • (b • w) := fun v w ↦ by
      rw [smul_smul, div_mul_cancel₀ _ hb.ne']
    exact (h _ _).trans (by rw [← hn]; rfl)
  · obtain ⟨x, τ, ν, Y⟩ := z
    rintro ⟨⟨ν', hν'⟩, c, hc, d, h⟩
    obtain ⟨s, b, hb, c', hc', d', hz⟩ := mem_strands_turnedAnnulus_iff.1 hν'
    obtain rfl : x = roundStrand s := congrArg Sigma.fst hz
    obtain rfl : τ = b • deriv roundStrand s :=
      congrArg (fun z : Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C ↦ (z.2.1 : ℝ × ℝ × ℝ)) hz
    obtain rfl : Y = X := congrArg (fun z : Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C ↦ z.2.2.2) hz
    have h' : ν = c • turnedFrame a' k' s + (d * b) • deriv roundStrand s := by
      rw [mul_smul, ← hn]
      exact h
    rw [h']
    exact ⟨s, b, hb, c, hc, d * b, rfl⟩

end Published2.GraphsIn
