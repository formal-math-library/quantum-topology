/-
The metric glued from truncated tetrahedra is a deformed hyperbolic structure.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelMetric
import Canon.Lemmas.Topology.FundamentalShadowLink.Pieces

/-!
# The metric of a block model is a deformed hyperbolic structure

The proofs glue a metric on the complement of a fundamental shadow link from truncated hyperbolic
tetrahedra.  This metric is the official structure `(N \ L)_a` for the parameters `a` of the model,
if they vanish on no component.

## Main statements

* `Published2.Links.FundamentalShadowLink.isDeformedLinkStructure_metric`
-/

namespace Published2.Links.FundamentalShadowLink

/-- The inclusion of the complement of the link in the space that carries the glued metric. -/
def puncturedInclusion {g : ℕ} (D : _root_.FundamentalShadowLink g)
    (a : ConnectedComponents D.link → ℝ) (x : ↑D.linkᶜ) : D.Punctured a :=
  ⟨x.1, fun ⟨h, _⟩ => x.2 h⟩

theorem puncturedInclusion_injective {g : ℕ} (D : _root_.FundamentalShadowLink g)
    (a : ConnectedComponents D.link → ℝ) : Function.Injective (puncturedInclusion D a) :=
  fun x y h => Subtype.ext
    (show (puncturedInclusion D a x).1 = (puncturedInclusion D a y).1 by rw [h])

/-- The infimum of the lengths of the paths between two points. -/
private noncomputable def innerDist {X : Type*} (m : MetricSpace X) (x y : X) : ENNReal :=
  ⨅ γ : Path x y, eVariationOn (⇑γ) Set.univ

private theorem innerDist_triangle {X : Type*} (m : MetricSpace X) (x y z : X) :
    innerDist m x z ≤ innerDist m x y + innerDist m y z := by
  unfold innerDist
  rw [ENNReal.iInf_add]
  refine le_iInf fun γ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun γ' => (iInf_le _ (γ.trans γ')).trans ?_
  have h2 : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have hs := eVariationOn.union (⇑(γ.trans γ'))
    (isGreatest_Iic (a := (⟨1 / 2, h2⟩ : unitInterval)))
    (isLeast_Ici (a := (⟨1 / 2, h2⟩ : unitInterval)))
  rw [Set.Iic_union_Ici] at hs
  refine hs.le.trans (add_le_add ?_ ?_)
  · have hm : Monotone fun t : unitInterval =>
        Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) := fun s t h =>
      Set.monotone_projIcc zero_le_one (by
        have h' : (s : ℝ) ≤ t := h
        linarith)
    refine (eVariationOn.eq_of_eqOn fun t ht => ?_).trans_le
      (eVariationOn.comp_le_of_monotoneOn (⇑γ) _ (hm.monotoneOn _) (Set.mapsTo_univ _ _))
    have ht' : (t : ℝ) ≤ 1 / 2 := ht
    have h : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
    rw [Path.trans_apply, dif_pos ht']
    exact congrArg (⇑γ) (Set.projIcc_of_mem zero_le_one h).symm
  · have hm : Monotone fun t : unitInterval =>
        Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) := fun s t h =>
      Set.monotone_projIcc zero_le_one (by
        have h' : (s : ℝ) ≤ t := h
        linarith)
    refine (eVariationOn.eq_of_eqOn fun t ht => ?_).trans_le
      (eVariationOn.comp_le_of_monotoneOn (⇑γ') _ (hm.monotoneOn _) (Set.mapsTo_univ _ _))
    have ht' : 1 / 2 ≤ (t : ℝ) := ht
    rw [Path.trans_apply]
    split_ifs with h
    · refine Eq.trans (b := γ 1) (congrArg (⇑γ) (Subtype.ext ?_))
        (Eq.trans (b := γ' 0) (γ.target.trans γ'.source.symm) (congrArg (⇑γ') ?_))
      · show 2 * (t : ℝ) = 1
        linarith
      · exact (Set.projIcc_of_le_left zero_le_one (by linarith)).symm
    · have h' : 2 * (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
      exact congrArg (⇑γ') (Set.projIcc_of_mem zero_le_one h').symm

/-- A Lipschitz curve, given by a relation, bounds the infimum of the lengths. -/
private theorem innerDist_le {X : Type*} (m : MetricSpace X) {x y : X} (P : ℝ → X → Prop)
    (K : NNReal) (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ z, P t z)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u v, P s u → P t v →
      dist u v ≤ K * |s - t|) (hx : P 0 x) (hy : P 1 y) : innerDist m x y ≤ K := by
  haveI : Nonempty X := ⟨x⟩
  choose! c hc using h
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : c 0 = x := dist_le_zero.1 (by simpa using hd 0 m0 0 m0 _ _ (hc 0 m0) hx)
  have h1 : c 1 = y := dist_le_zero.1 (by simpa using hd 1 m1 1 m1 _ _ (hc 1 m1) hy)
  have hl : LipschitzOnWith K c (Set.Icc (0 : ℝ) 1) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht => hd s hs t ht _ _ (hc s hs) (hc t ht)
  have hcont : Continuous fun t : unitInterval => c t :=
    continuousOn_iff_continuous_restrict.1 hl.continuousOn
  refine (iInf_le _ (⟨⟨fun t : unitInterval => c t, hcont⟩, h0, h1⟩ : Path x y)).trans ?_
  have h2 := hl.comp_eVariationOn_le (g := fun t : unitInterval => (t : ℝ)) (s := Set.univ)
    (fun t _ => t.2)
  have hm : Monotone fun t : unitInterval => (t : ℝ) := fun _ _ h => h
  have h3 := (hm.monotoneOn Set.univ).eVariationOn_le (Set.mem_univ 0) (Set.mem_univ 1)
  have hu : Set.univ ∩ Set.Icc (0 : unitInterval) 1 = Set.univ :=
    Set.eq_univ_of_forall fun t => ⟨trivial, t.2.1, t.2.2⟩
  rw [hu] at h3
  have h4 : eVariationOn (fun t : unitInterval => (t : ℝ)) Set.univ ≤ 1 :=
    h3.trans (by simp)
  exact h2.trans ((mul_le_mul' le_rfl h4).trans_eq (mul_one _))

private theorem arcosh_le {x d : ℝ} (hx : 1 ≤ x) (hd : 0 ≤ d) (h : x ≤ Real.cosh d) :
    Real.arcosh x ≤ d :=
  (le_abs_self _).trans ((Real.cosh_le_cosh.1 (by rwa [Real.cosh_arcosh hx])).trans_eq
    (abs_of_nonneg hd))

private theorem one_add_sq_le_cosh {y : ℝ} (hy : 0 ≤ y) : 1 + y ^ 2 / 2 ≤ Real.cosh y := by
  have h1 := Real.cosh_two_mul (y / 2)
  have h2 := Real.cosh_sq (y / 2)
  have h3 : y / 2 ≤ Real.sinh (y / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h4 := pow_le_pow_left₀ (by linarith : 0 ≤ y / 2) h3 2
  rw [show 2 * (y / 2) = y by ring] at h1
  nlinarith

/-- The distance of a hyperbolic cone of angle `A` around an axis. -/
private noncomputable def coneD (A : ℝ) (c d : ℂ × ℝ) : ℝ :=
  Real.arcosh (Real.cosh (c.2 - d.2) * Real.cosh ‖c.1‖ * Real.cosh ‖d.1‖ -
    Real.sinh ‖c.1‖ * Real.sinh ‖d.1‖ *
      Real.cos (min (A / (2 * Real.pi) * |(c.1 * (starRingEnd ℂ) d.1).arg|) Real.pi))

private noncomputable def polar (ρ θ t : ℝ) : ℂ × ℝ :=
  ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I), t)

private theorem norm_polar {ρ : ℝ} (h : 0 ≤ ρ) (θ t : ℝ) : ‖(polar ρ θ t).1‖ = ρ := by
  show ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h]

private theorem coneD_axis (A t₀ : ℝ) (c : ℂ × ℝ) :
    coneD A (0, t₀) c = Real.arcosh (Real.cosh (t₀ - c.2) * Real.cosh ‖c.1‖) := by
  simp [coneD]

private theorem one_le_cosh_mul (x y : ℝ) : 1 ≤ Real.cosh x * Real.cosh y := by
  nlinarith [Real.one_le_cosh x, Real.one_le_cosh y]

private theorem coneD_axis_le (A : ℝ) {t₀ δ : ℝ} {c : ℂ × ℝ} (ht : |t₀ - c.2| ≤ δ)
    (hc : ‖c.1‖ ≤ δ) : coneD A (0, t₀) c ≤ 2 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans ht
  rw [coneD_axis]
  refine arcosh_le (one_le_cosh_mul _ _) (by linarith) ?_
  have h1 : Real.cosh (t₀ - c.2) ≤ Real.cosh δ :=
    Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg hδ])
  have h2 : Real.cosh ‖c.1‖ ≤ Real.cosh δ :=
    Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg hδ, abs_of_nonneg (norm_nonneg _)])
  have h3 := mul_le_mul h1 h2 (Real.cosh_pos _).le (Real.cosh_pos _).le
  rw [Real.cosh_two_mul]
  nlinarith [sq_nonneg (Real.sinh δ)]

private theorem coneD_axis_lt {A t₀ δ : ℝ} {c : ℂ × ℝ} (h : coneD A (0, t₀) c < δ) :
    |t₀ - c.2| < δ ∧ ‖c.1‖ < δ := by
  rw [coneD_axis] at h
  have hx := one_le_cosh_mul (t₀ - c.2) ‖c.1‖
  have h0 : 0 ≤ Real.arcosh (Real.cosh (t₀ - c.2) * Real.cosh ‖c.1‖) := by
    first
      | exact Real.arcosh_nonneg hx
      | (unfold Real.arcosh
         exact Real.log_nonneg (le_add_of_le_of_nonneg hx (Real.sqrt_nonneg _)))
  have e := Real.cosh_arcosh hx
  have h1 : Real.cosh (t₀ - c.2) ≤
      Real.cosh (Real.arcosh (Real.cosh (t₀ - c.2) * Real.cosh ‖c.1‖)) := by
    rw [e]
    exact le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _)
  have h2 : Real.cosh ‖c.1‖ ≤
      Real.cosh (Real.arcosh (Real.cosh (t₀ - c.2) * Real.cosh ‖c.1‖)) := by
    rw [e]
    exact le_mul_of_one_le_left (Real.cosh_pos _).le (Real.one_le_cosh _)
  have h3 := Real.cosh_le_cosh.1 h1
  have h4 := Real.cosh_le_cosh.1 h2
  rw [abs_of_nonneg h0] at h3 h4
  exact ⟨h3.trans_lt h, ((le_abs_self _).trans h4).trans_lt h⟩

private theorem abs_arg_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |((c : ℂ) * Complex.exp ((x : ℂ) * Complex.I)).arg| ≤ |x| := by
  by_cases hx : x ∈ Set.Ioc (-Real.pi) Real.pi
  · have e : ((c : ℂ) * Complex.exp ((x : ℂ) * Complex.I)).arg = x := by
      rw [Complex.exp_mul_I]
      exact Complex.arg_mul_cos_add_sin_mul_I hc hx
    exact le_of_eq (by rw [e])
  · exact (Complex.abs_arg_le_pi _).trans
      (not_lt.1 fun h => hx ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩)

private theorem polar_mul_conj (ρ ρ' θ θ' t t' : ℝ) :
    (polar ρ θ t).1 * (starRingEnd ℂ) (polar ρ' θ' t').1 =
      ((ρ * ρ' : ℝ) : ℂ) * Complex.exp (((θ - θ' : ℝ) : ℂ) * Complex.I) := by
  have e' : Complex.exp (((θ - θ' : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ' : ℂ) * -Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e']
  simp only [polar, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem abs_arg_polar {ρ ρ' : ℝ} (h : 0 < ρ) (h' : 0 < ρ') (θ θ' t t' : ℝ) :
    |((polar ρ θ t).1 * (starRingEnd ℂ) (polar ρ' θ' t').1).arg| ≤ |θ - θ'| := by
  rw [polar_mul_conj]
  exact abs_arg_le (mul_pos h h') _

private theorem coneD_polar {A : ℝ} (hA : 0 < A) {ρ ρ' : ℝ} (h : 0 < ρ) (h' : 0 < ρ')
    (θ θ' t t' : ℝ) : ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ A / (2 * Real.pi) * |θ - θ'| ∧
      coneD A (polar ρ θ t) (polar ρ' θ' t') =
        Real.arcosh (Real.cosh (t - t') * Real.cosh ρ * Real.cosh ρ' -
          Real.sinh ρ * Real.sinh ρ' * Real.cos φ) := by
  have hk : 0 ≤ A / (2 * Real.pi) := div_nonneg hA.le (by linarith [Real.pi_pos])
  refine ⟨min (A / (2 * Real.pi) *
    |((polar ρ θ t).1 * (starRingEnd ℂ) (polar ρ' θ' t').1).arg|) Real.pi,
    le_min (mul_nonneg hk (abs_nonneg _)) Real.pi_pos.le,
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (abs_arg_polar h h' θ θ' t t') hk), ?_⟩
  unfold coneD
  rw [norm_polar h.le, norm_polar h'.le]
  rfl

private theorem coneD_angular {A : ℝ} (hA : 0 < A) {ρ : ℝ} (h : 0 < ρ) (θ θ' t : ℝ) :
    coneD A (polar ρ θ t) (polar ρ θ' t) ≤
      Real.sinh ρ * (A / (2 * Real.pi) * |θ - θ'|) := by
  obtain ⟨φ, h0, h1, e⟩ := coneD_polar hA h h θ θ' t t
  rw [e, sub_self t, Real.cosh_zero]
  generalize A / (2 * Real.pi) * |θ - θ'| = w at h1 ⊢
  have hS : 0 ≤ Real.sinh ρ := Real.sinh_nonneg_iff.2 h.le
  have c2 := Real.cosh_sq ρ
  have h3 := Real.cos_le_one φ
  have h4 : 1 - φ ^ 2 / 2 ≤ Real.cos φ := Real.one_sub_sq_div_two_le_cos
  have hw := mul_nonneg hS (h0.trans h1)
  have h5 := one_add_sq_le_cosh hw
  have h6 := pow_le_pow_left₀ h0 h1 2
  have hSS := mul_self_nonneg (Real.sinh ρ)
  refine arcosh_le ?_ hw ?_
  · nlinarith [mul_nonneg hSS (sub_nonneg.2 h3)]
  · nlinarith [mul_le_mul_of_nonneg_left h4 hSS, mul_le_mul_of_nonneg_left h6 hSS]

private theorem coneD_radial {A : ℝ} (hA : 0 < A) {ρ ρ' : ℝ} (h : 0 < ρ) (h' : 0 < ρ')
    (θ t : ℝ) : coneD A (polar ρ θ t) (polar ρ' θ t) ≤ |ρ - ρ'| := by
  obtain ⟨φ, h0, h1, e⟩ := coneD_polar hA h h' θ θ t t
  have hφ : φ = 0 := le_antisymm (by simpa using h1) h0
  rw [e, sub_self t, Real.cosh_zero, hφ, Real.cos_zero, one_mul, mul_one, ← Real.cosh_sub]
  exact arcosh_le (Real.one_le_cosh _) (abs_nonneg _) (Real.cosh_abs _).ge

private theorem coneD_vertical {A : ℝ} (hA : 0 < A) {ρ : ℝ} (h : 0 < ρ)
    (h2 : Real.cosh ρ ≤ 2) (θ t t' : ℝ) :
    coneD A (polar ρ θ t) (polar ρ θ t') ≤ 2 * |t - t'| := by
  obtain ⟨φ, h0, h1, e⟩ := coneD_polar hA h h θ θ t t'
  have hφ : φ = 0 := le_antisymm (by simpa using h1) h0
  rw [e, hφ, Real.cos_zero]
  have c2 := Real.cosh_sq ρ
  have hC := Real.one_le_cosh (t - t')
  have h4 : Real.cosh ρ ^ 2 ≤ 4 := by nlinarith [Real.cosh_pos ρ]
  refine arcosh_le ?_ (by positivity) ?_
  · nlinarith [mul_nonneg (sq_nonneg (Real.cosh ρ)) (sub_nonneg.2 hC)]
  · have h5 := Real.cosh_two_mul |t - t'|
    have h6 := Real.cosh_sq |t - t'|
    rw [Real.cosh_abs] at h5 h6
    rw [h5]
    nlinarith [mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 hC),
      sq_nonneg (Real.cosh (t - t') - 1)]

private theorem cosh_le_two {ρ : ℝ} (h : 0 ≤ ρ) (h' : ρ ≤ 1) : Real.cosh ρ ≤ 2 := by
  have h1 : Real.cosh ρ ≤ Real.cosh 1 :=
    Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg h, abs_one])
  have h2 := Real.cosh_eq 1
  have h3 := Real.exp_one_lt_d9
  have h4 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  linarith

private theorem mix {l b x y s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : l < x) (hy : l < y)
    (hx' : x < b) (hy' : y < b) : l < x + s * (y - x) ∧ x + s * (y - x) < b := by
  have h1 : 0 ≤ 1 - s := by linarith [hs.2]
  rcases le_total x y with h | h
  · have p := mul_nonneg hs.1 (sub_nonneg.2 h)
    have q := mul_nonneg h1 (sub_nonneg.2 h)
    constructor <;> nlinarith
  · have p := mul_nonneg hs.1 (sub_nonneg.2 h)
    have q := mul_nonneg h1 (sub_nonneg.2 h)
    constructor <;> nlinarith

private theorem abs_mix (x d s s' : ℝ) : |x + s * d - (x + s' * d)| = |s - s'| * |d| := by
  rw [← abs_mul]
  congr 1
  ring

/-- Near the axis of a cone, points off the axis are joined by short paths off the axis. -/
private theorem innerDist_cone {X : Type*} (m : MetricSpace X) (B : X → Prop) (φ : X → ℂ × ℝ)
    (A t₀ r : ℝ) (hA : 0 < A) (hr : 0 < r) (hne : ∀ u, B u → (φ u).1 ≠ 0)
    (hφ : ∀ u v, B u → B v → coneD A (φ u) (φ v) = dist u v)
    (him : ∀ c : ℂ × ℝ, c.1 ≠ 0 → coneD A (0, t₀) c < r → ∃ u, B u ∧ φ u = c)
    (ε : NNReal) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ u v, B u → B v →
      coneD A (0, t₀) (φ u) < δ → coneD A (0, t₀) (φ v) < δ → innerDist m u v ≤ ε := by
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  obtain ⟨η, hη, hs⟩ := Metric.continuousAt_iff.1 (Real.continuous_sinh.continuousAt (x := 0))
    ((ε : ℝ) / (3 * (A + 1))) (by positivity)
  obtain ⟨δ, hδ, hδη, hδ1, hδr, hδε⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ δ ≤ 1 ∧ δ ≤ r / 3 ∧ δ ≤ (ε : ℝ) / 12 :=
    ⟨min (min η 1) (min (r / 3) ((ε : ℝ) / 12)),
      lt_min (lt_min hη one_pos) (lt_min (by positivity) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have step : ∀ (c : ℝ → ℂ × ℝ) (K : NNReal),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (c s).1 ≠ 0 ∧ coneD A (0, t₀) (c s) < r) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
        coneD A (c s) (c s') ≤ K * |s - s'|) →
      ∀ u v, B u → B v → φ u = c 0 → φ v = c 1 → innerDist m u v ≤ K := by
    intro c K h hd u v hu hv eu ev
    refine innerDist_le m (fun s z => B z ∧ φ z = c s) K
      (fun s hs => him _ (h s hs).1 (h s hs).2) ?_ ⟨hu, eu⟩ ⟨hv, ev⟩
    rintro s hs s' hs' x y ⟨hx, ex⟩ ⟨hy, ey⟩
    rw [← hφ x y hx hy, ex, ey]
    exact hd s hs s' hs'
  have pol : ∀ u, B u → coneD A (0, t₀) (φ u) < δ → ∃ ρ θ t : ℝ, φ u = polar ρ θ t ∧
      0 < ρ ∧ ρ < δ ∧ t₀ - δ < t ∧ t < t₀ + δ ∧ |θ| ≤ Real.pi := by
    intro u hu h
    obtain ⟨h1, h2⟩ := coneD_axis_lt h
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    exact ⟨‖(φ u).1‖, (φ u).1.arg, (φ u).2,
      Prod.ext (Complex.norm_mul_exp_arg_mul_I _).symm rfl, norm_pos_iff.2 (hne u hu), h2,
      by linarith, by linarith, Complex.abs_arg_le_pi _⟩
  have inr : ∀ ρ θ t : ℝ, 0 < ρ → ρ < δ → t₀ - δ < t → t < t₀ + δ →
      (polar ρ θ t).1 ≠ 0 ∧ coneD A (0, t₀) (polar ρ θ t) < r := by
    intro ρ θ t h h' ht ht'
    refine ⟨show (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 from
      mul_ne_zero (Complex.ofReal_ne_zero.2 h.ne') (Complex.exp_ne_zero _), ?_⟩
    have h1 : |t₀ - (polar ρ θ t).2| ≤ δ :=
      show |t₀ - t| ≤ δ from abs_le.2 ⟨by linarith, by linarith⟩
    exact (coneD_axis_le A h1 ((norm_polar h.le θ t).trans_le h'.le)).trans_lt (by linarith)
  refine ⟨δ, hδ, fun u v hu hv hu' hv' => ?_⟩
  obtain ⟨ρ₁, θ₁, t₁, eu, p₁, q₁, a₁, b₁, c₁⟩ := pol u hu hu'
  obtain ⟨ρ₂, θ₂, t₂, ev, p₂, q₂, a₂, b₂, c₂⟩ := pol v hv hv'
  have i₁ := inr ρ₁ θ₂ t₁ p₁ q₁ a₁ b₁
  have i₂ := inr ρ₂ θ₂ t₁ p₂ q₂ a₁ b₁
  obtain ⟨w₁, hw₁, e₁⟩ := him _ i₁.1 i₁.2
  obtain ⟨w₂, hw₂, e₂⟩ := him _ i₂.1 i₂.2
  have hK : ((ε / 3 : NNReal) : ℝ) = (ε : ℝ) / 3 := by push_cast; ring
  have s₁ : innerDist m u w₁ ≤ (ε / 3 : NNReal) := by
    refine step (fun s => polar ρ₁ (θ₁ + s * (θ₂ - θ₁)) t₁) (ε / 3)
      (fun s _ => inr _ _ _ p₁ q₁ a₁ b₁) (fun s _ s' _ => ?_) u w₁ hu hw₁
      (by simp [eu]) (by simp [e₁])
    refine (coneD_angular hA p₁ _ _ t₁).trans ?_
    rw [abs_mix, hK]
    have hS : 0 ≤ Real.sinh ρ₁ := Real.sinh_nonneg_iff.2 p₁.le
    have h1 : dist ρ₁ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos p₁]
      linarith
    have h2 := hs h1
    rw [Real.dist_eq, Real.sinh_zero, sub_zero, abs_of_nonneg hS] at h2
    have h3 := (le_div_iff₀ (by positivity)).1 h2.le
    have h4 : Real.sinh ρ₁ * A ≤ (ε : ℝ) / 3 := by nlinarith
    have h5 : |θ₂ - θ₁| ≤ 2 * Real.pi := by
      have := abs_le.1 c₁
      have := abs_le.1 c₂
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hk : 0 ≤ A / (2 * Real.pi) := by positivity
    have h6 : A / (2 * Real.pi) * (|s - s'| * |θ₂ - θ₁|) ≤ A * |s - s'| :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)) hk).trans_eq
        (by
          have := Real.pi_ne_zero
          field_simp)
    calc _ ≤ Real.sinh ρ₁ * (A * |s - s'|) := mul_le_mul_of_nonneg_left h6 hS
      _ = Real.sinh ρ₁ * A * |s - s'| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
  have s₂ : innerDist m w₁ w₂ ≤ (ε / 3 : NNReal) := by
    refine step (fun s => polar (ρ₁ + s * (ρ₂ - ρ₁)) θ₂ t₁) (ε / 3)
      (fun s hs => inr _ _ _ (mix hs p₁ p₂ q₁ q₂).1 (mix hs p₁ p₂ q₁ q₂).2 a₁ b₁)
      (fun s hs s' hs' => ?_) w₁ w₂ hw₁ hw₂ (by simp [e₁]) (by simp [e₂])
    refine (coneD_radial hA (mix hs p₁ p₂ q₁ q₂).1 (mix hs' p₁ p₂ q₁ q₂).1 _ _).trans ?_
    rw [abs_mix, hK, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have s₃ : innerDist m w₂ v ≤ (ε / 3 : NNReal) := by
    refine step (fun s => polar ρ₂ θ₂ (t₁ + s * (t₂ - t₁))) (ε / 3)
      (fun s hs => inr _ _ _ p₂ q₂ (mix hs a₁ a₂ b₁ b₂).1 (mix hs a₁ a₂ b₁ b₂).2)
      (fun s hs s' hs' => ?_) w₂ v hw₂ hv (by simp [e₂]) (by simp [ev])
    refine (coneD_vertical hA p₂ (cosh_le_two p₂.le (by linarith)) _ _ _).trans ?_
    rw [abs_mix, hK]
    have h1 : |t₂ - t₁| ≤ (ε : ℝ) / 6 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (s - s'))]
  refine ((innerDist_triangle m u w₁ v).trans
    (add_le_add s₁ ((innerDist_triangle m w₁ w₂ v).trans (add_le_add s₂ s₃)))).trans_eq ?_
  rw [← ENNReal.coe_add, ← ENNReal.coe_add]
  exact congrArg ENNReal.ofNNReal (NNReal.eq (by push_cast; ring))

/-- The point of the hyperboloid model that corresponds to a point of the upper half-space. -/
private noncomputable def mink (x : Hyperbolic.UpperHalfSpace) : Fin 4 → ℝ :=
  ![(x.1.1.re ^ 2 + x.1.1.im ^ 2 + x.1.2 ^ 2 + 1) / (2 * x.1.2), x.1.1.re / x.1.2,
    x.1.1.im / x.1.2, (x.1.1.re ^ 2 + x.1.1.im ^ 2 + x.1.2 ^ 2 - 1) / (2 * x.1.2)]

/-- The Lorentzian form, positive on the hyperboloid. -/
private def lorentz (X Y : Fin 4 → ℝ) : ℝ :=
  X 0 * Y 0 - X 1 * Y 1 - X 2 * Y 2 - X 3 * Y 3

private theorem lorentz_aux {p q t p' q' t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    1 + ((p - p') * (p - p') + (q - q') * (q - q') + (t - t') ^ 2) / (2 * t * t') =
      (p ^ 2 + q ^ 2 + t ^ 2 + 1) / (2 * t) * ((p' ^ 2 + q' ^ 2 + t' ^ 2 + 1) / (2 * t')) -
        p / t * (p' / t') - q / t * (q' / t') -
        (p ^ 2 + q ^ 2 + t ^ 2 - 1) / (2 * t) * ((p' ^ 2 + q' ^ 2 + t' ^ 2 - 1) / (2 * t')) := by
  field_simp
  ring

private theorem cosh_dist (x y : Hyperbolic.UpperHalfSpace) :
    Real.cosh (dist x y) = lorentz (mink x) (mink y) := by
  have hx : 0 < x.1.2 := x.2
  have hy : 0 < y.1.2 := y.2
  have e : dist x y = 2 * Real.arsinh (Real.sqrt (Complex.normSq (x.1.1 - y.1.1) +
      (x.1.2 - y.1.2) ^ 2) / (2 * Real.sqrt (x.1.2 * y.1.2))) := rfl
  have hd : Real.cosh (dist x y) = 1 + (Complex.normSq (x.1.1 - y.1.1) +
      (x.1.2 - y.1.2) ^ 2) / (2 * x.1.2 * y.1.2) := by
    rw [e, Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh, div_pow, mul_pow,
      Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)),
      Real.sq_sqrt (mul_pos hx hy).le]
    ring
  rw [hd, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  exact lorentz_aux hx hy

private theorem lorentz_self (x : Hyperbolic.UpperHalfSpace) :
    lorentz (mink x) (mink x) = 1 :=
  (cosh_dist x x).symm.trans (by rw [dist_self, Real.cosh_zero])

private theorem lorentz_comb (x y : Hyperbolic.UpperHalfSpace) (a b a' b' : ℝ) :
    lorentz (a • mink x + b • mink y) (a' • mink x + b' • mink y) =
      a * a' + (a * b' + b * a') * Real.cosh (dist x y) + b * b' := by
  have hx := lorentz_self x
  have hy := lorentz_self y
  have h := cosh_dist x y
  simp only [lorentz] at hx hy h
  simp only [lorentz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination a * a' * hx + b * b' * hy - (a * b' + b * a') * h

private theorem cosh_inj {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : Real.cosh p = Real.cosh q) :
    p = q := by
  have h1 := Real.cosh_le_cosh.1 h.le
  have h2 := Real.cosh_le_cosh.1 h.ge
  rw [abs_of_nonneg hp, abs_of_nonneg hq] at h1 h2
  exact le_antisymm h1 h2

private theorem mink_injective {x y : Hyperbolic.UpperHalfSpace} (h : mink x = mink y) :
    x = y :=
  dist_le_zero.1 (cosh_inj dist_nonneg le_rfl
    (by rw [cosh_dist, h, lorentz_self, Real.cosh_zero])).le

private theorem mink_pos (x : Hyperbolic.UpperHalfSpace) : 0 < mink x 0 - mink x 3 := by
  have e : mink x 0 - mink x 3 = 1 / x.1.2 := by
    show (x.1.1.re ^ 2 + x.1.1.im ^ 2 + x.1.2 ^ 2 + 1) / (2 * x.1.2) -
      (x.1.1.re ^ 2 + x.1.1.im ^ 2 + x.1.2 ^ 2 - 1) / (2 * x.1.2) = 1 / x.1.2
    ring
  rw [e]
  exact one_div_pos.2 x.2

private theorem comb_pos (x y : Hyperbolic.UpperHalfSpace) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < a ∨ 0 < b) :
    0 < (a • mink x + b • mink y) 0 - (a • mink x + b • mink y) 3 := by
  have e : (a • mink x + b • mink y) 0 - (a • mink x + b • mink y) 3 =
      a * (mink x 0 - mink x 3) + b * (mink y 0 - mink y 3) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h (mink_pos x)) (mul_nonneg hb (mink_pos y).le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (mink_pos x).le) (mul_pos h (mink_pos y))

private theorem exists_mink {V : Fin 4 → ℝ} (h : lorentz V V = 1) (hp : 0 < V 0 - V 3) :
    ∃ z, mink z = V := by
  obtain ⟨u, hu⟩ : ∃ u, u = V 0 - V 3 := ⟨_, rfl⟩
  rw [← hu] at hp
  have h' : V 0 * V 0 - V 1 * V 1 - V 2 * V 2 - V 3 * V 3 = 1 := h
  have hi : u * u⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have h1 : V 1 ^ 2 + V 2 ^ 2 + 1 = u * (V 0 + V 3) := by
    rw [hu]
    linear_combination (-1 : ℝ) * h'
  have hN : (V 1 / u) ^ 2 + (V 2 / u) ^ 2 + (1 / u) ^ 2 = (V 0 + V 3) / u := by
    calc _ = (V 1 ^ 2 + V 2 ^ 2 + 1) / u ^ 2 := by ring
      _ = _ := by rw [h1, pow_two, mul_div_mul_left _ _ hp.ne']
  refine ⟨⟨((⟨V 1 / u, V 2 / u⟩ : ℂ), 1 / u), one_div_pos.2 hp⟩, ?_⟩
  funext k
  fin_cases k
  · show ((V 1 / u) ^ 2 + (V 2 / u) ^ 2 + (1 / u) ^ 2 + 1) / (2 * (1 / u)) = V 0
    rw [hN, div_eq_iff (by positivity)]
    linear_combination u⁻¹ * hu - hi
  · show V 1 / u / (1 / u) = V 1
    rw [div_eq_iff (by positivity)]
    ring
  · show V 2 / u / (1 / u) = V 2
    rw [div_eq_iff (by positivity)]
    ring
  · show ((V 1 / u) ^ 2 + (V 2 / u) ^ 2 + (1 / u) ^ 2 - 1) / (2 * (1 / u)) = V 3
    rw [hN, div_eq_iff (by positivity)]
    linear_combination hi - u⁻¹ * hu

private theorem sinh_identity (d p q : ℝ) :
    Real.sinh (d - p) * Real.sinh (d - q) +
      (Real.sinh (d - p) * Real.sinh q + Real.sinh p * Real.sinh (d - q)) * Real.cosh d +
      Real.sinh p * Real.sinh q = Real.sinh d ^ 2 * Real.cosh (p - q) := by
  simp only [Real.sinh_sub, Real.cosh_sub]
  linear_combination -(Real.sinh p * Real.sinh q) * Real.cosh_sq d

private theorem comb_eq {d : ℝ} (hd : 0 < d) (p q : ℝ) :
    Real.sinh (d - p) / Real.sinh d * (Real.sinh (d - q) / Real.sinh d) +
      (Real.sinh (d - p) / Real.sinh d * (Real.sinh q / Real.sinh d) +
        Real.sinh p / Real.sinh d * (Real.sinh (d - q) / Real.sinh d)) * Real.cosh d +
      Real.sinh p / Real.sinh d * (Real.sinh q / Real.sinh d) = Real.cosh (p - q) := by
  have hS : Real.sinh d ≠ 0 := (Real.sinh_pos_iff.2 hd).ne'
  calc _ = (Real.sinh (d - p) * Real.sinh (d - q) +
      (Real.sinh (d - p) * Real.sinh q + Real.sinh p * Real.sinh (d - q)) * Real.cosh d +
      Real.sinh p * Real.sinh q) / Real.sinh d ^ 2 := by ring
    _ = _ := by rw [sinh_identity, mul_div_cancel_left₀ _ (pow_ne_zero 2 hS)]

/-- Two points of hyperbolic space are joined by a geodesic, which is a segment in the
hyperboloid model. -/
private theorem exists_geodesic (x y : Hyperbolic.UpperHalfSpace) :
    ∃ c : ℝ → Hyperbolic.UpperHalfSpace, c 0 = x ∧ c 1 = y ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist (c s) (c t) = dist x y * |s - t|) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (s < 1 → 0 < a) ∧ (0 < s → 0 < b) ∧
        mink (c s) = a • mink x + b • mink y := by
  by_cases hxy : x = y
  · subst hxy
    refine ⟨fun _ => x, rfl, rfl, fun _ _ _ _ => by simp, fun s hs =>
      ⟨1 - s, s, by linarith [hs.2], hs.1, fun h => by linarith, fun h => h, ?_⟩⟩
    show mink x = _
    rw [← add_smul, sub_add_cancel, one_smul]
  · have hd : 0 < dist x y := dist_pos.2 hxy
    have hS : 0 < Real.sinh (dist x y) := Real.sinh_pos_iff.2 hd
    haveI : Nonempty Hyperbolic.UpperHalfSpace := ⟨x⟩
    have ha : ∀ s : ℝ, s < 1 →
        0 < Real.sinh (dist x y - s * dist x y) / Real.sinh (dist x y) := fun s h =>
      div_pos (Real.sinh_pos_iff.2 (by nlinarith [mul_pos (sub_pos.2 h) hd])) hS
    have hb : ∀ s : ℝ, 0 < s → 0 < Real.sinh (s * dist x y) / Real.sinh (dist x y) :=
      fun s h => div_pos (Real.sinh_pos_iff.2 (mul_pos h hd)) hS
    have ha' : ∀ s : ℝ, s ≤ 1 →
        0 ≤ Real.sinh (dist x y - s * dist x y) / Real.sinh (dist x y) := fun s h =>
      div_nonneg (Real.sinh_nonneg_iff.2 (by nlinarith [mul_nonneg (sub_nonneg.2 h) hd.le])) hS.le
    have hb' : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sinh (s * dist x y) / Real.sinh (dist x y) :=
      fun s h => div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg h hd.le)) hS.le
    have hex : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ z, mink z =
        (Real.sinh (dist x y - s * dist x y) / Real.sinh (dist x y)) • mink x +
          (Real.sinh (s * dist x y) / Real.sinh (dist x y)) • mink y := by
      intro s hs
      refine exists_mink ?_ (comb_pos x y (ha' s hs.2) (hb' s hs.1) ?_)
      · rw [lorentz_comb, comb_eq hd, sub_self, Real.cosh_zero]
      · rcases hs.1.eq_or_lt with h | h
        · exact Or.inl (ha s (by linarith))
        · exact Or.inr (hb s h)
    choose! c hc using hex
    refine ⟨c, mink_injective ?_, mink_injective ?_, fun s hs t ht => ?_, fun s hs =>
      ⟨_, _, ha' s hs.2, hb' s hs.1, ha s, hb s, hc s hs⟩⟩
    · rw [hc 0 ⟨le_rfl, zero_le_one⟩, zero_mul, sub_zero, Real.sinh_zero, zero_div, zero_smul,
        add_zero, div_self hS.ne', one_smul]
    · rw [hc 1 ⟨zero_le_one, le_rfl⟩, one_mul, sub_self, Real.sinh_zero, zero_div, zero_smul,
        zero_add, div_self hS.ne', one_smul]
    · have e : dist x y * |s - t| = |s * dist x y - t * dist x y| := by
        rw [← sub_mul, abs_mul, abs_of_pos hd, mul_comm]
      refine cosh_inj dist_nonneg (mul_nonneg hd.le (abs_nonneg _)) ?_
      rw [e, Real.cosh_abs, cosh_dist, hc s hs, hc t ht, lorentz_comb, comb_eq hd]

private theorem pairing_segment (n : Fin 4 → ℝ) {X Y Z : Fin 4 → ℝ} {a b : ℝ}
    (h : Z = a • X + b • Y) : _root_.UpperHalfSpace.minkowskiPairing Z n =
      a * _root_.UpperHalfSpace.minkowskiPairing X n +
        b * _root_.UpperHalfSpace.minkowskiPairing Y n := by
  rw [h]
  simp only [_root_.UpperHalfSpace.minkowskiPairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem pairing_segment' (n : Fin 4 → ℝ) {X Y Z : Fin 4 → ℝ} {a b : ℝ}
    (h : Z = a • X + b • Y) : _root_.UpperHalfSpace.minkowskiPairing n Z =
      a * _root_.UpperHalfSpace.minkowskiPairing n X +
        b * _root_.UpperHalfSpace.minkowskiPairing n Y := by
  rw [h]
  simp only [_root_.UpperHalfSpace.minkowskiPairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem faceCoord_segment (T : _root_.UpperHalfSpace.TruncatedTetrahedron)
    {x y z : Hyperbolic.UpperHalfSpace} {a b : ℝ}
    (h : mink z = a • mink x + b • mink y)
    (i : Fin 4) : T.faceCoord z i = a * T.faceCoord x i + b * T.faceCoord y i := by
  first
    | exact pairing_segment _ h
    | exact pairing_segment' _ h
    | unfold _root_.UpperHalfSpace.TruncatedTetrahedron.faceCoord

private theorem body_segment (T : _root_.UpperHalfSpace.TruncatedTetrahedron)
    {x y z : Hyperbolic.UpperHalfSpace} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : mink z = a • mink x + b • mink y)
    (hx : x ∈ T.body) (hy : y ∈ T.body) : z ∈ T.body := by
  have hx' : ∀ i, 0 ≤ T.faceCoord x i ∧ 0 ≤ T.vertexGram.mulVec (T.faceCoord x) i := hx
  have hy' : ∀ i, 0 ≤ T.faceCoord y i ∧ 0 ≤ T.vertexGram.mulVec (T.faceCoord y) i := hy
  have e : T.faceCoord z = a • T.faceCoord x + b • T.faceCoord y :=
    funext fun i => faceCoord_segment T h i
  show ∀ i, 0 ≤ T.faceCoord z i ∧ 0 ≤ T.vertexGram.mulVec (T.faceCoord z) i
  intro i
  rw [e, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  exact ⟨add_nonneg (mul_nonneg ha (hx' i).1) (mul_nonneg hb (hy' i).1),
    add_nonneg (mul_nonneg ha (hx' i).2) (mul_nonneg hb (hy' i).2)⟩

/-- Glued points of the blocks both have a coordinate zero, or neither has. -/
private theorem glued_zero_iff {g : ℕ} (D : _root_.FundamentalShadowLink g)
    (p q : Fin g × _root_.FundamentalShadowLink.Block × Bool) (h : D.Glued p q) :
    (∃ j, p.2.1.1 j = 0) ↔ ∃ j, q.2.1.1 j = 0 := by
  unfold _root_.FundamentalShadowLink.Glued at h
  rcases h with ⟨-, h, -⟩ | ⟨i, -, -, h, -⟩
  · rw [h]
  · constructor
    · rintro ⟨j, hj⟩
      exact ⟨D.gluing (p.1, i) j, (h j).trans hj⟩
    · rintro ⟨j, hj⟩
      obtain ⟨k, rfl⟩ := (D.gluing (p.1, i)).surjective j
      exact ⟨k, (h k).symm.trans hj⟩

/-- The link has finitely many components, since finitely many edges of blocks cover it. -/
private theorem finite_components {g : ℕ} (D : _root_.FundamentalShadowLink g) :
    Finite (ConnectedComponents D.link) := by
  have hx : ∀ x : ↑D.link, ∃ (q : Fin g × _root_.FundamentalShadowLink.Block × Bool)
      (i j : Fin 4), i ≠ j ∧ q.2.1.1 i = 0 ∧ q.2.1.1 j = 0 ∧
        @Eq D.Space (Quot.mk D.Glued q) x.1 := by
    intro x
    have hx := x.2
    try unfold _root_.FundamentalShadowLink.link at hx
    obtain ⟨q, ⟨i, j, hij, hi, hj⟩, e⟩ := hx
    exact ⟨q, i, j, hij, hi, hj, e⟩
  choose q i j hij hi hj e using hx
  have key : ∀ x y : ↑D.link, (q x).1 = (q y).1 → (q x).2.2 = (q y).2.2 → i x = i y →
      j x = j y → ConnectedComponents.mk x = ConnectedComponents.mk y := by
    intro x y h1 h2 h3 h4
    have bx : (∀ k, 0 ≤ (q x).2.1.1 k ∧ (q x).2.1.1 k ≤ 2 / 3) ∧
        ∑ k, (q x).2.1.1 k = 1 := (q x).2.1.2
    have bY : (∀ k, 0 ≤ (q y).2.1.1 k ∧ (q y).2.1.1 k ≤ 2 / 3) ∧
        ∑ k, (q y).2.1.1 k = 1 := (q y).2.1.2
    have hyi : (q y).2.1.1 (i x) = 0 := by
      rw [h3]
      exact hi y
    have hyj : (q y).2.1.1 (j x) = 0 := by
      rw [h4]
      exact hj y
    have hc : ∀ t : unitInterval,
        (∀ k, 0 ≤ (1 - (t : ℝ)) * (q x).2.1.1 k + (t : ℝ) * (q y).2.1.1 k ∧
          (1 - (t : ℝ)) * (q x).2.1.1 k + (t : ℝ) * (q y).2.1.1 k ≤ 2 / 3) ∧
        ∑ k, ((1 - (t : ℝ)) * (q x).2.1.1 k + (t : ℝ) * (q y).2.1.1 k) = 1 := by
      intro t
      have t0 : 0 ≤ (t : ℝ) := t.2.1
      have t1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
      refine ⟨fun k => ⟨add_nonneg (mul_nonneg t1 (bx.1 k).1) (mul_nonneg t0 (bY.1 k).1), ?_⟩, ?_⟩
      · have p1 := mul_le_mul_of_nonneg_left (bx.1 k).2 t1
        have p2 := mul_le_mul_of_nonneg_left (bY.1 k).2 t0
        linarith
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, bx.2, bY.2]
        ring
    have hv : Continuous fun (t : unitInterval) (k : Fin 4) =>
        (1 - (t : ℝ)) * (q x).2.1.1 k + (t : ℝ) * (q y).2.1.1 k :=
      continuous_pi fun k => by fun_prop
    obtain ⟨f, hf, hfv⟩ : ∃ f : unitInterval → _root_.FundamentalShadowLink.Block,
        Continuous f ∧ ∀ t k, (f t).1 k =
          (1 - (t : ℝ)) * (q x).2.1.1 k + (t : ℝ) * (q y).2.1.1 k :=
      ⟨fun t => ⟨fun k => (1 - (t : ℝ)) * (q x).2.1.1 k + (t : ℝ) * (q y).2.1.1 k, hc t⟩,
        by
          first
            | exact hv.subtype_mk _
            | exact continuous_induced_rng.2 hv,
        fun _ _ => rfl⟩
    have f0 : f 0 = (q x).2.1 := Subtype.ext (funext fun k => by
      rw [hfv]
      simp)
    have f1 : f 1 = (q y).2.1 := Subtype.ext (funext fun k => by
      rw [hfv]
      simp)
    have p0 : ((q x).1, f 0, (q x).2.2) = q x := Prod.ext rfl (Prod.ext f0 rfl)
    have p1 : ((q x).1, f 1, (q x).2.2) = q y := Prod.ext h1 (Prod.ext f1 h2)
    have hp : Continuous fun t : unitInterval => ((q x).1, f t, (q x).2.2) :=
      continuous_const.prodMk (hf.prodMk continuous_const)
    obtain ⟨F, hF, hFv⟩ : ∃ F : unitInterval → D.Space, Continuous F ∧
        ∀ t, @Eq D.Space (F t) (Quot.mk D.Glued ((q x).1, f t, (q x).2.2)) :=
      ⟨fun t => Quot.mk D.Glued ((q x).1, f t, (q x).2.2),
        by
          first
            | exact continuous_quot_mk.comp hp
            | exact continuous_coinduced_rng.comp hp
            | (unfold _root_.FundamentalShadowLink.Space
               exact continuous_quot_mk.comp hp),
        fun _ => rfl⟩
    have hl : ∀ t, F t ∈ D.link := by
      intro t
      rw [hFv]
      have z1 : (f t).1 (i x) = 0 := by
        rw [hfv, hi x, hyi, mul_zero, mul_zero, add_zero]
      have z2 : (f t).1 (j x) = 0 := by
        rw [hfv, hj x, hyj, mul_zero, mul_zero, add_zero]
      exact ⟨((q x).1, f t, (q x).2.2), ⟨i x, j x, hij x, z1, z2⟩, rfl⟩
    have e0 : F 0 = x.1 := by
      rw [hFv, p0]
      exact e x
    have e1 : F 1 = y.1 := by
      rw [hFv, p1]
      exact e y
    obtain ⟨G, hG, g0, g1⟩ : ∃ G : unitInterval → ↑D.link, Continuous G ∧ G 0 = x ∧ G 1 = y :=
      ⟨fun t => ⟨F t, hl t⟩, hF.subtype_mk hl, Subtype.ext e0, Subtype.ext e1⟩
    have h : G 0 ∈ connectedComponent (G 1) :=
      (isPreconnected_range hG).subset_connectedComponent (Set.mem_range_self 1)
        (Set.mem_range_self 0)
    rw [g0, g1] at h
    exact ConnectedComponents.coe_eq_coe'.2 h
  have hs : ∀ c : ConnectedComponents ↑D.link, ∃ x : ↑D.link, ConnectedComponents.mk x = c :=
    ConnectedComponents.surjective_coe
  choose r hr using hs
  refine Finite.of_injective (fun c : ConnectedComponents ↑D.link =>
    ((q (r c)).1, (q (r c)).2.2, i (r c), j (r c))) fun c c' h => ?_
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact (hr c).symm.trans ((key _ _ h1 h2 h3 h4).trans (hr c'))

private theorem glue_notMem_link {g : ℕ} {D : _root_.FundamentalShadowLink g}
    {a : ConnectedComponents D.link → ℝ} (Y : D.BlockModel a) (i : Fin g × Bool)
    (X : Y.Piece i) (h : ∀ j, 0 < (Y.tet i.1).faceCoord X.1 j) : (Y.glue i X).1 ∉ D.link := by
  intro hl
  have h0 : ∀ j, ((Y.block i.1) X).1.1 j ≠ 0 := fun j e =>
    (h j).ne' ((Y.block_eq_zero i.1 X j).1 e)
  unfold _root_.FundamentalShadowLink.BlockModel.glue at hl
  try unfold _root_.FundamentalShadowLink.link at hl
  obtain ⟨q, ⟨i', j', -, hi', -⟩, e⟩ := hl
  have e' : (∃ j, q.2.1.1 j = 0) = ∃ j, ((Y.block i.1) X).1.1 j = 0 :=
    congrArg (Quot.lift
      (fun p : Fin g × _root_.FundamentalShadowLink.Block × Bool => ∃ j, p.2.1.1 j = 0)
      fun p q h => propext (glued_zero_iff D p q h)) e
  obtain ⟨j, hj⟩ := e'.mp ⟨i', hi'⟩
  exact h0 j hj

private theorem exists_interior {g : ℕ} {D : _root_.FundamentalShadowLink g}
    {a : ConnectedComponents D.link → ℝ} (Y : D.BlockModel a) (i : Fin g × Bool) :
    ∃ o : Y.Piece i, ∀ j, 0 < (Y.tet i.1).faceCoord o.1 j := by
  have h : ∃ q : D.OpenBlock a i.1, ∀ j, q.1.1 j ≠ 0 := by
    unfold _root_.FundamentalShadowLink.OpenBlock
    refine ⟨⟨⟨fun _ => 1 / 4, ?_⟩, ?_⟩, fun j => by norm_num⟩
    · exact ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_four]⟩
    · unfold _root_.FundamentalShadowLink.openBlock
      rintro ⟨hl, -⟩
      try unfold _root_.FundamentalShadowLink.link at hl
      obtain ⟨q, ⟨i', j', -, hi', -⟩, e⟩ := hl
      have e' : (∃ j, q.2.1.1 j = 0) = ∃ _ : Fin 4, (1 / 4 : ℝ) = 0 :=
        congrArg (Quot.lift
          (fun p : Fin g × _root_.FundamentalShadowLink.Block × Bool => ∃ j, p.2.1.1 j = 0)
          fun p q h => propext (glued_zero_iff D p q h)) e
      obtain ⟨_, hj⟩ := e'.mp ⟨i', hi'⟩
      norm_num at hj
  obtain ⟨q, hq⟩ := h
  have hb : ∀ j, 0 ≤ (Y.tet i.1).faceCoord ((Y.block i.1).symm q).1 j ∧
      0 ≤ (Y.tet i.1).vertexGram.mulVec
        ((Y.tet i.1).faceCoord ((Y.block i.1).symm q).1) j := ((Y.block i.1).symm q).2
  refine ⟨(Y.block i.1).symm q, fun j => lt_of_le_of_ne (hb j).1 fun h => hq j ?_⟩
  have e := (Y.block_eq_zero i.1 ((Y.block i.1).symm q) j).2 h.symm
  rwa [Homeomorph.apply_symm_apply] at e

private theorem exists_interior_near {g : ℕ} {D : _root_.FundamentalShadowLink g}
    {a : ConnectedComponents D.link → ℝ} (Y : D.BlockModel a) (i : Fin g × Bool)
    (p : Y.Piece i) {η : ℝ} (hη : 0 < η) :
    ∃ q : Y.Piece i, dist q p < η ∧ ∀ j, 0 < (Y.tet i.1).faceCoord q.1 j := by
  obtain ⟨o, ho⟩ := exists_interior Y i
  obtain ⟨c, h0, -, hc, hm⟩ := exists_geodesic p.1 o.1
  have hp : ∀ j, 0 ≤ (Y.tet i.1).faceCoord p.1 j ∧
      0 ≤ (Y.tet i.1).vertexGram.mulVec ((Y.tet i.1).faceCoord p.1) j := p.2
  obtain ⟨s, hs, hs0, hlt⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, 0 < s ∧ dist p o * s < η := by
    have hd : 0 ≤ dist p o := dist_nonneg
    have hpos : 0 < dist p o + η := by linarith
    have h1 : 0 < η / (dist p o + η) := div_pos hη hpos
    have h2 : η / (dist p o + η) * (dist p o + η) = η := div_mul_cancel₀ _ hpos.ne'
    exact ⟨η / (dist p o + η), ⟨h1.le, (div_le_one hpos).2 (by linarith)⟩, h1,
      by nlinarith [mul_pos h1 hη]⟩
  obtain ⟨a', b', ha, hb, -, hb', e⟩ := hm s hs
  refine ⟨(⟨c s, body_segment _ ha hb e p.2 o.2⟩ : ↥(Y.tet i.1).body), ?_, fun j => ?_⟩
  · have h3 := hc s hs 0 ⟨le_rfl, zero_le_one⟩
    rw [h0, sub_zero, abs_of_pos hs0] at h3
    exact lt_of_eq_of_lt h3 hlt
  · show 0 < (Y.tet i.1).faceCoord (c s) j
    rw [faceCoord_segment _ e]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hp j).1) (mul_pos (hb' hs0) (ho j))

/-- The point of the upper half-space with given cylindrical coordinates around the axis. -/
private noncomputable def cyl (ρ θ t : ℝ) : Hyperbolic.UpperHalfSpace :=
  ⟨((⟨Real.exp t * (Real.sinh ρ / Real.cosh ρ) * Real.cos θ,
    Real.exp t * (Real.sinh ρ / Real.cosh ρ) * Real.sin θ⟩ : ℂ), Real.exp t / Real.cosh ρ),
    div_pos (Real.exp_pos t) (Real.cosh_pos ρ)⟩

private theorem mink_cyl (ρ θ t : ℝ) : mink (cyl ρ θ t) =
    ![Real.cosh t * Real.cosh ρ, Real.sinh ρ * Real.cos θ, Real.sinh ρ * Real.sin θ,
      Real.sinh t * Real.cosh ρ] := by
  have hE : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have hC : Real.cosh ρ ≠ 0 := (Real.cosh_pos ρ).ne'
  have key : (Real.exp t * (Real.sinh ρ / Real.cosh ρ) * Real.cos θ) ^ 2 +
      (Real.exp t * (Real.sinh ρ / Real.cosh ρ) * Real.sin θ) ^ 2 +
      (Real.exp t / Real.cosh ρ) ^ 2 = Real.exp t ^ 2 := by
    calc _ = Real.exp t ^ 2 * (Real.sinh ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + 1) /
          Real.cosh ρ ^ 2 := by ring
      _ = _ := by
        rw [Real.cos_sq_add_sin_sq, mul_one, ← Real.cosh_sq,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 hC)]
  funext k
  fin_cases k
  · show ((Real.exp t * (Real.sinh ρ / Real.cosh ρ) * Real.cos θ) ^ 2 +
      (Real.exp t * (Real.sinh ρ / Real.cosh ρ) * Real.sin θ) ^ 2 +
      (Real.exp t / Real.cosh ρ) ^ 2 + 1) / (2 * (Real.exp t / Real.cosh ρ)) =
        Real.cosh t * Real.cosh ρ
    rw [key, Real.cosh_eq t, Real.exp_neg]
    field_simp <;> ring
  · show Real.exp t * (Real.sinh ρ / Real.cosh ρ) * Real.cos θ / (Real.exp t / Real.cosh ρ) =
      Real.sinh ρ * Real.cos θ
    field_simp <;> ring
  · show Real.exp t * (Real.sinh ρ / Real.cosh ρ) * Real.sin θ / (Real.exp t / Real.cosh ρ) =
      Real.sinh ρ * Real.sin θ
    field_simp <;> ring
  · show ((Real.exp t * (Real.sinh ρ / Real.cosh ρ) * Real.cos θ) ^ 2 +
      (Real.exp t * (Real.sinh ρ / Real.cosh ρ) * Real.sin θ) ^ 2 +
      (Real.exp t / Real.cosh ρ) ^ 2 - 1) / (2 * (Real.exp t / Real.cosh ρ)) =
        Real.sinh t * Real.cosh ρ
    rw [key, Real.sinh_eq t, Real.exp_neg]
    field_simp <;> ring

private theorem cosh_dist_cyl (ρ θ t ρ' θ' t' : ℝ) :
    Real.cosh (dist (cyl ρ θ t) (cyl ρ' θ' t')) =
      Real.cosh (t - t') * Real.cosh ρ * Real.cosh ρ' -
        Real.sinh ρ * Real.sinh ρ' * Real.cos (θ - θ') := by
  rw [cosh_dist, mink_cyl, mink_cyl]
  show Real.cosh t * Real.cosh ρ * (Real.cosh t' * Real.cosh ρ') -
    Real.sinh ρ * Real.cos θ * (Real.sinh ρ' * Real.cos θ') -
    Real.sinh ρ * Real.sin θ * (Real.sinh ρ' * Real.sin θ') -
    Real.sinh t * Real.cosh ρ * (Real.sinh t' * Real.cosh ρ') = _
  rw [Real.cosh_sub, Real.cos_sub]
  ring

private theorem cyl_z {ρ : ℝ} (h : 0 < ρ) (θ t : ℝ) : (cyl ρ θ t).1.1 =
    Complex.exp (((t + Real.log (Real.sinh ρ / Real.cosh ρ) : ℝ) : ℂ) + (θ : ℂ) * Complex.I) := by
  have hp : 0 < Real.sinh ρ / Real.cosh ρ := div_pos (Real.sinh_pos_iff.2 h) (Real.cosh_pos ρ)
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_add, Real.exp_log hp]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rfl

private theorem cyl_rot {ρ : ℝ} (h : 0 < ρ) (α θ t : ℝ) :
    (cyl ρ (α * (θ + 2 * Real.pi)) t).1.1 =
      Complex.exp ((Real.pi : ℂ) * (α : ℂ) * Complex.I) *
        Complex.exp ((Real.pi : ℂ) * (α : ℂ) * Complex.I) * (cyl ρ (α * θ) t).1.1 := by
  rw [cyl_z h, cyl_z h, ← Complex.exp_add, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  generalize Real.log (Real.sinh ρ / Real.cosh ρ) = l
  push_cast
  ring

/-- A diagonal unitary matrix acts on the upper half-space by a rotation around the axis. -/
private theorem moebius_diag {e e' : ℂ} (hc : (starRingEnd ℂ) e' = e) (hn : ‖e'‖ = 1)
    (h : Matrix.det !![e, 0; 0, e'] = 1) (x : Hyperbolic.UpperHalfSpace) :
    (Hyperbolic.moebius (⟨!![e, 0; 0, e'], h⟩ : Matrix.SpecialLinearGroup (Fin 2) ℂ) x).1.1 =
        e * e * x.1.1 ∧
      (Hyperbolic.moebius (⟨!![e, 0; 0, e'], h⟩ : Matrix.SpecialLinearGroup (Fin 2) ℂ) x).1.2 =
        x.1.2 := by
  have hq : Complex.normSq e' = 1 := by rw [Complex.normSq_eq_norm_sq, hn, one_pow]
  have hc' : (starRingEnd ℂ) e = e' := by rw [← hc, Complex.conj_conj]
  have hn' : ‖e‖ = 1 := by
    rw [← hc]
    simpa using hn
  have hq' : Complex.normSq e = 1 := by rw [Complex.normSq_eq_norm_sq, hn', one_pow]
  constructor
  · obtain ⟨v, hv⟩ : ∃ v, v = e * e * x.1.1 := ⟨_, rfl⟩
    rw [← hv]
    unfold Hyperbolic.moebius
    conv_lhs =>
      arg 1
      whnf
    simp [hc, hc', hn, hn', hq, hq']
    have hz : x.z = x.1.1 := rfl
    linear_combination (-1 : ℂ) * hv + e ^ 2 * hz
  · unfold Hyperbolic.moebius
    conv_lhs =>
      arg 1
      whnf
    simp [hc, hc', hn, hn', hq, hq']
    rfl

/-- Away from its axis, a cone unrolls to hyperbolic space. -/
private theorem cosh_coneD_polar {α ρ ρ' θ θ' : ℝ} (h : 0 < ρ) (h' : 0 < ρ')
    (hθ : |θ - θ'| < Real.pi) (hα : |α| * |θ - θ'| ≤ Real.pi) (t t' : ℝ) :
    Real.cosh (coneD (2 * Real.pi * |α|) (polar ρ θ t) (polar ρ' θ' t')) =
      Real.cosh (dist (cyl ρ (α * θ) t) (cyl ρ' (α * θ') t')) := by
  have e : ((polar ρ θ t).1 * (starRingEnd ℂ) (polar ρ' θ' t').1).arg = θ - θ' := by
    rw [polar_mul_conj, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I (mul_pos h h')
      ⟨(abs_lt.1 hθ).1, (abs_lt.1 hθ).2.le⟩
  have k : 2 * Real.pi * |α| / (2 * Real.pi) = |α| :=
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne'
  have c : coneD (2 * Real.pi * |α|) (polar ρ θ t) (polar ρ' θ' t') =
      Real.arcosh (Real.cosh (dist (cyl ρ (α * θ) t) (cyl ρ' (α * θ') t'))) := by
    unfold coneD
    rw [norm_polar h.le, norm_polar h'.le, e, k, min_eq_left hα, ← abs_mul, Real.cos_abs,
      mul_sub α θ θ', cosh_dist_cyl]
    rfl
  rw [c, Real.cosh_arcosh (Real.one_le_cosh _)]

/-- The hyperbolic cosine of the distance of a cone. -/
private noncomputable def coneC (A : ℝ) (c d : ℂ × ℝ) : ℝ :=
  Real.cosh (c.2 - d.2) * Real.cosh ‖c.1‖ * Real.cosh ‖d.1‖ -
    Real.sinh ‖c.1‖ * Real.sinh ‖d.1‖ *
      Real.cos (min (A / (2 * Real.pi) * |(c.1 * (starRingEnd ℂ) d.1).arg|) Real.pi)

private theorem cosh_coneD (A : ℝ) (c d : ℂ × ℝ) : Real.cosh (coneD A c d) = coneC A c d := by
  refine Real.cosh_arcosh ?_
  have h1 := Real.one_le_cosh (‖c.1‖ - ‖d.1‖)
  rw [Real.cosh_sub] at h1
  have h2 := mul_nonneg (sub_nonneg.2 (Real.one_le_cosh (c.2 - d.2)))
    (mul_pos (Real.cosh_pos ‖c.1‖) (Real.cosh_pos ‖d.1‖)).le
  have h3 := mul_nonneg (mul_nonneg (Real.sinh_nonneg_iff.2 (norm_nonneg c.1))
    (Real.sinh_nonneg_iff.2 (norm_nonneg d.1))) (sub_nonneg.2 (Real.cos_le_one
      (min (A / (2 * Real.pi) * |(c.1 * (starRingEnd ℂ) d.1).arg|) Real.pi)))
  nlinarith

private theorem coneC_self (A : ℝ) (d : ℂ × ℝ) : coneC A d d = 1 := by
  unfold coneC
  rw [Complex.mul_conj, Complex.arg_ofReal_of_nonneg (Complex.normSq_nonneg _), abs_zero,
    mul_zero, min_eq_left Real.pi_pos.le, Real.cos_zero, sub_self, Real.cosh_zero]
  linear_combination Real.cosh_sq ‖d.1‖

private theorem continuousAt_coneC (A : ℝ) (d : ℂ × ℝ) :
    ContinuousAt (fun c => coneC A c d) d := by
  have c1 : Continuous fun c : ℂ × ℝ => Real.cosh (c.2 - d.2) * Real.cosh ‖c.1‖ :=
    (Real.continuous_cosh.comp (continuous_snd.sub continuous_const)).mul
      (Real.continuous_cosh.comp continuous_fst.norm)
  by_cases h : d.1 = 0
  · have e : (fun c => coneC A c d) =
        fun c : ℂ × ℝ => Real.cosh (c.2 - d.2) * Real.cosh ‖c.1‖ := by
      funext c
      simp [coneC, h]
    rw [e]
    exact c1.continuousAt
  · have hs : d.1 * (starRingEnd ℂ) d.1 ∈ Complex.slitPlane := by
      rw [Complex.mul_conj]
      exact Complex.ofReal_mem_slitPlane.2 (Complex.normSq_pos.2 h)
    have hf : ContinuousAt (fun c : ℂ × ℝ => c.1 * (starRingEnd ℂ) d.1) d :=
      (continuous_fst.mul continuous_const).continuousAt
    have harg : ContinuousAt (fun c : ℂ × ℝ => (c.1 * (starRingEnd ℂ) d.1).arg) d :=
      Filter.Tendsto.comp (Complex.continuousAt_arg hs) hf
    have hG : Continuous fun x : ℝ => Real.cos (min (A / (2 * Real.pi) * |x|) Real.pi) :=
      Real.continuous_cos.comp ((continuous_const.mul continuous_abs).min continuous_const)
    have hcos : ContinuousAt (fun c : ℂ × ℝ => Real.cos
        (min (A / (2 * Real.pi) * |(c.1 * (starRingEnd ℂ) d.1).arg|) Real.pi)) d :=
      ContinuousAt.comp (g := fun x : ℝ => Real.cos (min (A / (2 * Real.pi) * |x|) Real.pi))
        (f := fun c : ℂ × ℝ => (c.1 * (starRingEnd ℂ) d.1).arg) hG.continuousAt harg
    have c2 : Continuous fun c : ℂ × ℝ => Real.sinh ‖c.1‖ * Real.sinh ‖d.1‖ :=
      (Real.continuous_sinh.comp continuous_fst.norm).mul continuous_const
    exact (c1.mul continuous_const).continuousAt.sub (c2.continuousAt.mul hcos)

/-- A radial homeomorphism of a normed space to its ball of radius `δ`. -/
private noncomputable def squash {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ)
    (z : E) : E := (δ / (1 + ‖z‖)) • z

/-- The inverse of `squash`. -/
private noncomputable def unsquash {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ)
    (c : E) : E := (δ - ‖c‖)⁻¹ • c

section Squash

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {δ : ℝ}

private theorem squash_coeff_pos (hδ : 0 < δ) (z : E) : 0 < δ / (1 + ‖z‖) :=
  div_pos hδ (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z))

private theorem sub_norm_squash (hδ : 0 < δ) (z : E) :
    δ - ‖squash δ z‖ = δ / (1 + ‖z‖) := by
  have hn : 1 + ‖z‖ ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z)).ne'
  have q : δ / (1 + ‖z‖) * (1 + ‖z‖) = δ := div_mul_cancel₀ _ hn
  rw [squash, norm_smul, Real.norm_of_nonneg (squash_coeff_pos hδ z).le]
  generalize δ / (1 + ‖z‖) = k at q ⊢
  linear_combination -q

private theorem norm_squash_lt (hδ : 0 < δ) (z : E) : ‖squash δ z‖ < δ := by
  have h1 := sub_norm_squash hδ z
  have h2 := squash_coeff_pos hδ z
  linarith

private theorem unsquash_squash (hδ : 0 < δ) (z : E) : unsquash δ (squash δ z) = z := by
  rw [unsquash, sub_norm_squash hδ, squash, smul_smul,
    inv_mul_cancel₀ (squash_coeff_pos hδ z).ne', one_smul]

private theorem squash_unsquash {c : E} (hc : ‖c‖ < δ) : squash δ (unsquash δ c) = c := by
  have hp : 0 < δ - ‖c‖ := sub_pos.2 hc
  have i : (δ - ‖c‖) * (δ - ‖c‖)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have h : δ / (1 + ‖unsquash δ c‖) = δ - ‖c‖ := by
    rw [unsquash, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le),
      div_eq_iff (add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg (inv_nonneg.2 hp.le) (norm_nonneg c))).ne']
    generalize (δ - ‖c‖)⁻¹ = k at i ⊢
    linear_combination (-‖c‖) * i
  rw [squash, h, unsquash, smul_smul, i, one_smul]

private theorem squash_eq_zero (hδ : 0 < δ) {z : E} : squash δ z = 0 ↔ z = 0 :=
  ⟨fun h => (smul_eq_zero.1 h).resolve_left (squash_coeff_pos hδ z).ne',
    fun h => by rw [h, squash, smul_zero]⟩

private theorem continuous_squash : Continuous (squash δ : E → E) :=
  (continuous_const.div (continuous_const.add continuous_norm)
    fun z => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z)).ne').smul continuous_id

private theorem continuousOn_unsquash : ContinuousOn (unsquash δ : E → E) {c | ‖c‖ < δ} := by
  have h1 : ContinuousOn (fun c : E => δ - ‖c‖) {c | ‖c‖ < δ} :=
    (continuous_const.sub continuous_norm).continuousOn
  have h2 : ContinuousOn (fun c : E => (δ - ‖c‖)⁻¹) {c | ‖c‖ < δ} :=
    h1.inv₀ fun c hc => (sub_pos.2 (show ‖c‖ < δ from hc)).ne'
  exact h2.smul continuousOn_id

end Squash

/-- Near a point of the axis, a cone has a chart onto the whole of `ℂ × ℝ`. -/
private theorem exists_cone_chart_aux {X : Type*} [MetricSpace X] (p : X) {A r : ℝ} (hr : 0 < r)
    (ψ : X → ℂ × ℝ) (h0 : (ψ p).1 = 0)
    (hdist : ∀ u ∈ Metric.ball p r, ∀ v ∈ Metric.ball p r, coneD A (ψ u) (ψ v) = dist u v)
    (him : ψ '' Metric.ball p r = {c | coneD A (ψ p) c < r}) :
    ∃ (δ : ℝ) (φ : OpenPartialHomeomorph X (ℂ × ℝ)), 0 < δ ∧ p ∈ φ.source ∧
      φ.target = Set.univ ∧ ∀ u ∈ φ.source, u ∈ Metric.ball p r ∧
        ψ u = (squash δ (φ u).1, (ψ p).2 + squash δ (φ u).2) := by
  haveI : Nonempty X := ⟨p⟩
  obtain ⟨t₀, hp⟩ : ∃ t₀, ψ p = (0, t₀) := ⟨(ψ p).2, Prod.ext h0 rfl⟩
  have hpr : p ∈ Metric.ball p r := Metric.mem_ball_self hr
  have hax : ∀ u ∈ Metric.ball p r, coneD A (0, t₀) (ψ u) = dist p u := fun u hu => by
    rw [← hp]
    exact hdist p hpr u hu
  have hex : ∀ c, coneD A (0, t₀) c < r → ∃ u, u ∈ Metric.ball p r ∧ ψ u = c := by
    intro c hc
    have h : c ∈ ψ '' Metric.ball p r := by
      rw [him, hp]
      exact hc
    exact h
  choose! G hG hψG using hex
  have hGψ : ∀ u ∈ Metric.ball p r, G (ψ u) = u := by
    intro u hu
    have h1 : coneD A (0, t₀) (ψ u) < r := by
      rw [hax u hu, dist_comm]
      exact hu
    have h2 := hdist _ (hG _ h1) u hu
    rw [hψG _ h1, hdist u hu u hu, dist_self] at h2
    exact dist_le_zero.1 h2.ge
  have hK : ∀ c ∈ Metric.closedBall ((0 : ℂ), t₀) (r / 3), coneD A (0, t₀) c < r := by
    intro c hc
    have h : max (dist c.1 0) (dist c.2 t₀) ≤ r / 3 := hc
    obtain ⟨h1, h2⟩ := max_le_iff.1 h
    rw [dist_zero_right] at h1
    rw [dist_comm, Real.dist_eq] at h2
    exact (coneD_axis_le A h2 h1).trans_lt (by linarith)
  have hGc : ContinuousOn G (Metric.closedBall ((0 : ℂ), t₀) (r / 3)) := by
    rw [Metric.continuousOn_iff]
    intro c hc ε hε
    obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.1 (continuousAt_coneC A c) (ε ^ 2 / 2)
      (by positivity)
    refine ⟨d, hd, fun c' hc' hcc => ?_⟩
    have h1 : dist (coneC A c' c) (coneC A c c) < ε ^ 2 / 2 := h hcc
    rw [coneC_self, Real.dist_eq] at h1
    have h2 := hdist _ (hG c' (hK c' hc')) _ (hG c (hK c hc))
    rw [hψG _ (hK c' hc'), hψG _ (hK c hc)] at h2
    have h3 := one_add_sq_le_cosh (dist_nonneg (x := G c') (y := G c))
    rw [← h2, cosh_coneD] at h3
    rw [← h2]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith [(abs_lt.1 h1).2])
  have hψc : ContinuousOn ψ (G '' Metric.closedBall ((0 : ℂ), t₀) (r / 3)) := by
    refine continuousOn_iff_isClosed.2 fun T hT =>
      ⟨G '' (Metric.closedBall ((0 : ℂ), t₀) (r / 3) ∩ T),
        (((isCompact_closedBall _ _).inter_right hT).image_of_continuousOn
          (hGc.mono Set.inter_subset_left)).isClosed, ?_⟩
    ext u
    constructor
    · rintro ⟨hu, c, hc, rfl⟩
      have hu' : ψ (G c) ∈ T := hu
      rw [hψG c (hK c hc)] at hu'
      exact ⟨⟨c, ⟨hc, hu'⟩, rfl⟩, ⟨c, hc, rfl⟩⟩
    · rintro ⟨⟨c, ⟨hc, hcT⟩, rfl⟩, h⟩
      refine ⟨?_, h⟩
      show ψ (G c) ∈ T
      rw [hψG c (hK c hc)]
      exact hcT
  have hsub : Metric.ball p (r / 3) ⊆ G '' Metric.closedBall ((0 : ℂ), t₀) (r / 3) := by
    intro u hu
    have hur : u ∈ Metric.ball p r := Metric.ball_subset_ball (by linarith) hu
    have h1 : coneD A (0, t₀) (ψ u) < r / 3 := by
      rw [hax u hur, dist_comm]
      exact hu
    obtain ⟨h2, h3⟩ := coneD_axis_lt h1
    refine ⟨ψ u, ?_, hGψ u hur⟩
    show max (dist (ψ u).1 0) (dist (ψ u).2 t₀) ≤ r / 3
    rw [dist_zero_right, dist_comm, Real.dist_eq]
    exact max_le h3.le h2.le
  have hδ : 0 < r / 9 := by linarith
  have mem : ∀ c : ℂ × ℝ, c ∈ Metric.ball ((0 : ℂ), t₀) (r / 9) ↔
      ‖c.1‖ < r / 9 ∧ ‖c.2 - t₀‖ < r / 9 := by
    intro c
    have e : dist c ((0 : ℂ), t₀) = max (dist c.1 0) (dist c.2 t₀) := rfl
    rw [Metric.mem_ball, e, max_lt_iff, dist_zero_right, dist_eq_norm]
  have box : ∀ c : ℂ × ℝ, (squash (r / 9) c.1, t₀ + squash (r / 9) c.2) ∈
      Metric.ball ((0 : ℂ), t₀) (r / 9) := by
    intro c
    refine (mem _).2 ⟨norm_squash_lt hδ _, ?_⟩
    show ‖t₀ + squash (r / 9) c.2 - t₀‖ < r / 9
    rw [add_sub_cancel_left]
    exact norm_squash_lt hδ _
  have boxK : ∀ c ∈ Metric.ball ((0 : ℂ), t₀) (r / 9),
      c ∈ Metric.closedBall ((0 : ℂ), t₀) (r / 3) := fun c hc =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hc)
  have hcψ : ContinuousOn ψ (Metric.ball p (r / 3)) := hψc.mono hsub
  let φ : OpenPartialHomeomorph X (ℂ × ℝ) :=
    { toFun := fun u => (unsquash (r / 9) (ψ u).1, unsquash (r / 9) ((ψ u).2 - t₀))
      invFun := fun c => G (squash (r / 9) c.1, t₀ + squash (r / 9) c.2)
      source := Metric.ball p (r / 3) ∩ ψ ⁻¹' Metric.ball ((0 : ℂ), t₀) (r / 9)
      target := Set.univ
      map_source' := fun _ _ => trivial
      map_target' := by
        intro c _
        have h1 := hK _ (boxK _ (box c))
        obtain ⟨h2, h3⟩ := (mem _).1 (box c)
        constructor
        · have h4 := hax _ (hG _ h1)
          rw [hψG _ h1] at h4
          rw [Metric.mem_ball, dist_comm, ← h4]
          rw [Real.norm_eq_abs, abs_sub_comm] at h3
          have h5 : coneD A (0, t₀) (squash (r / 9) c.1, t₀ + squash (r / 9) c.2) ≤
              2 * (r / 9) := coneD_axis_le A h3.le h2.le
          exact h5.trans_lt (by linarith)
        · show ψ (G (squash (r / 9) c.1, t₀ + squash (r / 9) c.2)) ∈
            Metric.ball ((0 : ℂ), t₀) (r / 9)
          rw [hψG _ h1]
          exact box c
      left_inv' := by
        rintro u ⟨hu, hu'⟩
        obtain ⟨h1, h2⟩ := (mem _).1 hu'
        show G (squash (r / 9) (unsquash (r / 9) (ψ u).1),
          t₀ + squash (r / 9) (unsquash (r / 9) ((ψ u).2 - t₀))) = u
        rw [squash_unsquash h1, squash_unsquash h2, add_sub_cancel]
        exact hGψ u (Metric.ball_subset_ball (by linarith) hu)
      right_inv' := by
        intro c _
        show (unsquash (r / 9) (ψ (G _)).1, unsquash (r / 9) ((ψ (G _)).2 - t₀)) = c
        rw [hψG _ (hK _ (boxK _ (box c)))]
        refine Prod.ext (unsquash_squash hδ _) ?_
        show unsquash (r / 9) (t₀ + squash (r / 9) c.2 - t₀) = c.2
        rw [add_sub_cancel_left, unsquash_squash hδ]
      open_source := hcψ.isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
      open_target := isOpen_univ
      continuousOn_toFun := by
        have h := hcψ.mono (Set.inter_subset_left
          (t := ψ ⁻¹' Metric.ball ((0 : ℂ), t₀) (r / 9)))
        exact (continuousOn_unsquash.comp (continuous_fst.comp_continuousOn h)
          fun u hu => ((mem _).1 hu.2).1).prodMk
          (continuousOn_unsquash.comp
            ((continuous_snd.comp_continuousOn h).sub continuousOn_const)
            fun u hu => ((mem _).1 hu.2).2)
      continuousOn_invFun :=
        hGc.comp ((continuous_squash.comp continuous_fst).prodMk
          (continuous_const.add (continuous_squash.comp continuous_snd))).continuousOn
          fun c _ => boxK _ (box c) }
  refine ⟨r / 9, φ, hδ, ⟨Metric.mem_ball_self (by linarith), ?_⟩, rfl, ?_⟩
  · show ψ p ∈ Metric.ball ((0 : ℂ), t₀) (r / 9)
    rw [hp]
    exact Metric.mem_ball_self hδ
  · rintro u ⟨hu, hu'⟩
    obtain ⟨h1, h2⟩ := (mem _).1 hu'
    refine ⟨Metric.ball_subset_ball (by linarith) hu, ?_⟩
    rw [hp]
    refine Prod.ext (squash_unsquash h1).symm ?_
    show (ψ u).2 = t₀ + squash (r / 9) (unsquash (r / 9) ((ψ u).2 - t₀))
    rw [squash_unsquash h2, add_sub_cancel]

private theorem exists_cone_chart {N X : Type*} [TopologicalSpace N] [t : TopologicalSpace X]
    {ι : X → N} (hι : Topology.IsOpenEmbedding ι) (m : MetricSpace X)
    (hm : m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t) (p : X) {A r : ℝ}
    (hr : 0 < r) (ψ : X → ℂ × ℝ) (h0 : (ψ p).1 = 0)
    (hdist : ∀ u ∈ Metric.ball p r, ∀ v ∈ Metric.ball p r, coneD A (ψ u) (ψ v) = dist u v)
    (him : ψ '' Metric.ball p r = {c | coneD A (ψ p) c < r}) :
    ∃ (δ : ℝ) (φ : OpenPartialHomeomorph N (ℂ × ℝ)), 0 < δ ∧ ι p ∈ φ.source ∧
      φ.target = Set.univ ∧ ∀ x ∈ φ.source, ∃ u ∈ Metric.ball p r, ι u = x ∧
        ψ u = (squash δ (φ x).1, (ψ p).2 + squash δ (φ x).2) := by
  subst hm
  obtain ⟨δ, φ, hδ, hp, ht, hs⟩ := exists_cone_chart_aux p hr ψ h0 hdist him
  haveI : Nonempty X := ⟨p⟩
  obtain ⟨e, he, hes⟩ : ∃ e : OpenPartialHomeomorph X N, (∀ u, e u = ι u) ∧
      e.source = Set.univ := ⟨hι.toOpenPartialHomeomorph ι, fun _ => rfl, rfl⟩
  have hmem : ∀ u, u ∈ e.source := fun u => by
    rw [hes]
    trivial
  refine ⟨δ, e.symm.trans φ, hδ, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, ← he p]
    refine ⟨e.map_source (hmem p), ?_⟩
    show e.symm (e p) ∈ φ.source
    rw [e.left_inv (hmem p)]
    exact hp
  · rw [OpenPartialHomeomorph.trans_target, ht]
    exact Set.eq_univ_of_forall fun c => ⟨trivial, hmem _⟩
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    obtain ⟨h1, h2⟩ := hx
    exact ⟨e.symm x, (hs _ h2).1, (he _).symm.trans (e.right_inv h1), (hs _ h2).2⟩

/-- The radius of the image of `exp w` under `squash`, in terms of the real part of `w`. -/
private noncomputable def coneR (δ x : ℝ) : ℝ := δ / (1 + Real.exp x) * Real.exp x

private theorem coneR_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 < coneR δ x :=
  mul_pos (div_pos hδ (add_pos one_pos (Real.exp_pos x))) (Real.exp_pos x)

private theorem continuous_coneR (δ : ℝ) : Continuous (coneR δ) :=
  (continuous_const.div (continuous_const.add Real.continuous_exp)
    fun x => (add_pos one_pos (Real.exp_pos x)).ne').mul Real.continuous_exp

private theorem squash_exp (δ : ℝ) (w : ℂ) : squash δ (Complex.exp w) =
    (coneR δ w.re : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) := by
  have e : Complex.exp w =
      ((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  rw [squash, Complex.norm_exp, Complex.real_smul, e, coneR, Complex.ofReal_mul, mul_assoc]

/-- **The metric of a block model is an official deformed hyperbolic structure** on the complement
of the fundamental shadow link, for parameters that vanish on no component. -/
theorem isDeformedLinkStructure_metric {g : ℕ} {D : _root_.FundamentalShadowLink g}
    {a : ConnectedComponents D.link → ℝ} (h₀ : ∀ c, a c ≠ 0) (Y : D.BlockModel a) :
    Hyperbolic.IsDeformedLinkStructure D.link a
      (MetricSpace.induced (puncturedInclusion D a) (puncturedInclusion_injective D a)
        Y.metric) := by
  have spec : ∀ {p : MetricSpace (D.Punctured a) → Prop} (h : ∃ m, p m),
      Y.metric = h.choose → p Y.metric := fun h e => by
    rw [e]
    exact h.choose_spec
  constructor
  · exact (congrArg (TopologicalSpace.induced (puncturedInclusion D a))
      Y.metric_topology).trans induced_compose
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun y _ => ?_, fun y hy => hy.elim⟩, ?_⟩
    · obtain ⟨ε, hε, f, hf, him⟩ :=
        Y.isConeManifold_metric.1 (puncturedInclusion D a y) y.2
      have ho : IsOpen {z : D.Punctured a | z.1 ∉ D.link} :=
        D.isClosed_link.isOpen_compl.preimage continuous_subtype_val
      rw [← Y.metric_topology] at ho
      letI := Y.metric
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 ho (puncturedInclusion D a y) y.2
      letI := MetricSpace.induced (puncturedInclusion D a) (puncturedInclusion_injective D a)
        Y.metric
      refine ⟨min ε δ, lt_min hε hδ, fun z => f (puncturedInclusion D a z),
        fun u hu v hv => hf _ (Metric.ball_subset_ball (min_le_left ε δ)
          (show puncturedInclusion D a u ∈
            Metric.ball (puncturedInclusion D a y) (min ε δ) from hu)) _
          (Metric.ball_subset_ball (min_le_left ε δ)
          (show puncturedInclusion D a v ∈
            Metric.ball (puncturedInclusion D a y) (min ε δ) from hv)), ?_⟩
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' : puncturedInclusion D a u ∈
            Metric.ball (puncturedInclusion D a y) (min ε δ) := hu
        exact (hf _ (Metric.ball_subset_ball (min_le_left ε δ) hu') _
          (Metric.mem_ball_self hε)).trans_lt hu'
      · intro hz
        obtain ⟨u, hu, rfl⟩ : z ∈ f '' Metric.ball (puncturedInclusion D a y) ε := by
          rw [him]
          exact Metric.ball_subset_ball (min_le_left ε δ) hz
        have hu' : u ∈ Metric.ball (puncturedInclusion D a y) (min ε δ) :=
          (hf _ hu _ (Metric.mem_ball_self hε)).symm.trans_lt hz
        exact ⟨⟨u.1, hsub (Metric.ball_subset_ball (min_le_right ε δ) hu')⟩, hu', rfl⟩
    · intro x y
      refine le_antisymm (le_iInf fun γ => ?_) ?_
      · letI := MetricSpace.induced (puncturedInclusion D a) (puncturedInclusion_injective D a)
          Y.metric
        have h := eVariationOn.edist_le (⇑γ) (Set.mem_univ 0) (Set.mem_univ 1)
        rwa [@Path.source _ (_) _ _ γ, @Path.target _ (_) _ _ γ] at h
      · have hs := spec _ rfl
        have hd := hs.2 (puncturedInclusion D a x) (puncturedInclusion D a y)
        unfold Metric.Glued.gluedDist at hd
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        by_cases hn : {L | Metric.Glued.Chain Y.glue (puncturedInclusion D a x)
            (puncturedInclusion D a y) L}.Nonempty
        · have ho : IsOpen {z : D.Punctured a | z.1 ∉ D.link} :=
            D.isClosed_link.isOpen_compl.preimage continuous_subtype_val
          rw [← Y.metric_topology] at ho
          letI := Y.metric
          let m : MetricSpace ↑D.linkᶜ := MetricSpace.induced (puncturedInclusion D a)
            (puncturedInclusion_injective D a) Y.metric
          have chain_nonneg : ∀ p q L, Metric.Glued.Chain Y.glue p q L → 0 ≤ L := by
            clear hn hd hs
            intro p q L hL
            induction hL
            · exact le_rfl
            · rename_i ih
              exact add_nonneg ih dist_nonneg
          have glue_le : ∀ i p' q', dist (Y.glue i p') (Y.glue i q') ≤ dist p' q' := by
            intro i p' q'
            have h := hs.2 (Y.glue i p') (Y.glue i q')
            unfold Metric.Glued.gluedDist at h
            have hc : Metric.Glued.Chain Y.glue (Y.glue i p') (Y.glue i q')
                (0 + dist p' q') := by
              constructor
              constructor
            rw [zero_add] at hc
            exact h.trans_le (csInf_le ⟨0, fun L hL => chain_nonneg _ _ L hL⟩ hc)
          have short : ∀ (p : D.Punctured a) (ε : NNReal), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
              ∀ u v : ↑D.linkᶜ, dist (puncturedInclusion D a u) p < δ →
                dist (puncturedInclusion D a v) p < δ → innerDist m u v ≤ ε := by
            clear hn hd hs
            intro p ε hε
            have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
            by_cases hp : p.1 ∈ D.link
            · obtain ⟨hangle, r, hr, ψ, hψ, hdist, him⟩ := Y.isConeManifold_metric.2 p hp
              unfold Hyperbolic.IsConeManifold.coneDist at hdist him
              have hpr : p ∈ Metric.ball p r := Metric.mem_ball_self hr
              have hp0 : ψ p = (0, (ψ p).2) := Prod.ext ((hψ p hpr).2 hp) rfl
              obtain ⟨δ, hδ, h⟩ := innerDist_cone m
                (fun u => puncturedInclusion D a u ∈ Metric.ball p r)
                (fun u => ψ (puncturedInclusion D a u))
                (Hyperbolic.deformedLinkVolume.angle D.link a p) (ψ p).2 r hangle hr
                (fun u hu h0 => u.2 ((hψ _ hu).1 h0))
                (fun u v hu hv => hdist _ hu _ hv)
                (fun c hc h => by
                  have hc' : c ∈ ψ '' Metric.ball p r := by
                    rw [him]
                    rw [← hp0] at h
                    exact h
                  obtain ⟨q, hq, rfl⟩ := hc'
                  exact ⟨⟨q.1, fun hl => hc ((hψ q hq).2 hl)⟩, hq, rfl⟩) ε hε
              have near : ∀ u : ↑D.linkᶜ, dist (puncturedInclusion D a u) p < min δ r →
                  coneD (Hyperbolic.deformedLinkVolume.angle D.link a p) (0, (ψ p).2)
                    (ψ (puncturedInclusion D a u)) < δ := by
                intro u hu
                rw [← hp0]
                refine lt_of_eq_of_lt (hdist p hpr _ (hu.trans_le (min_le_right _ _))) ?_
                rw [dist_comm]
                exact hu.trans_le (min_le_left _ _)
              exact ⟨min δ r, lt_min hδ hr, fun u v hu hv =>
                h u v (hu.trans_le (min_le_right _ _)) (hv.trans_le (min_le_right _ _))
                  (near u hu) (near v hv)⟩
            · obtain ⟨r, hr, f, hf, him⟩ := Y.isConeManifold_metric.1 p hp
              obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.isOpen_iff.1 ho p hp
              have hR : 0 < min r δ₀ := lt_min hr hδ₀
              have hRr := min_le_left r δ₀
              have hRδ := min_le_right r δ₀
              have hpr : p ∈ Metric.ball p r := Metric.mem_ball_self hr
              refine ⟨min (min r δ₀ / 4) ((ε : ℝ) / 2),
                lt_min (by linarith) (half_pos hε'), fun u v hu hv => ?_⟩
              have hu₁ := hu.trans_le (min_le_left _ _)
              have hu₂ := hu.trans_le (min_le_right _ _)
              have hv₁ := hv.trans_le (min_le_left _ _)
              have hv₂ := hv.trans_le (min_le_right _ _)
              have hur : puncturedInclusion D a u ∈ Metric.ball p r :=
                Metric.mem_ball.2 (by linarith)
              have hvr : puncturedInclusion D a v ∈ Metric.ball p r :=
                Metric.mem_ball.2 (by linarith)
              have huv := (hf _ hur _ hvr).trans_le (dist_triangle_right _ _ p)
              obtain ⟨c, h0, h1, hc, -⟩ := exists_geodesic (f (puncturedInclusion D a u))
                (f (puncturedInclusion D a v))
              refine innerDist_le m (fun s z => puncturedInclusion D a z ∈ Metric.ball p r ∧
                f (puncturedInclusion D a z) = c s) ε ?_ ?_ ⟨hur, h0.symm⟩ ⟨hvr, h1.symm⟩
              · intro s hs
                have h2 : dist (c s) (f p) < min r δ₀ := by
                  have h3 := hc s hs 0 ⟨le_rfl, zero_le_one⟩
                  rw [h0, sub_zero, abs_of_nonneg hs.1] at h3
                  have h4 := dist_triangle (c s) (f (puncturedInclusion D a u)) (f p)
                  rw [h3, hf _ hur _ hpr] at h4
                  have h5 : dist (f (puncturedInclusion D a u)) (f (puncturedInclusion D a v)) * s
                      ≤ dist (f (puncturedInclusion D a u)) (f (puncturedInclusion D a v)) :=
                    mul_le_of_le_one_right dist_nonneg hs.2
                  linarith
                obtain ⟨q, hq, hqs⟩ : c s ∈ f '' Metric.ball p r := by
                  rw [him]
                  exact h2.trans_le hRr
                have hq' : q ∈ Metric.ball p δ₀ := Metric.mem_ball.2 (by
                  rw [← hf _ hq _ hpr, hqs]
                  exact h2.trans_le hRδ)
                exact ⟨⟨q.1, hsub hq'⟩, hq, hqs⟩
              · rintro s hs t ht z z' ⟨hz, ez⟩ ⟨hz', ez'⟩
                have h2 := hf _ hz _ hz'
                rw [ez, ez', hc s hs t ht] at h2
                refine (show dist z z' = _ from h2.symm).trans_le
                  (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
                linarith
          have piece : ∀ i p' q' (ε : NNReal), 0 < ε → ∀ δ : ℝ, 0 < δ →
              ∃ v w : ↑D.linkᶜ, dist (puncturedInclusion D a v) (Y.glue i p') < δ ∧
                dist (puncturedInclusion D a w) (Y.glue i q') < δ ∧
                innerDist m v w ≤ ENNReal.ofReal (dist p' q') + ε := by
            clear hn hd hs short
            intro i p' q' ε hε δ hδ
            have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
            obtain ⟨v, hv, hv'⟩ := exists_interior_near Y i p' (lt_min hδ (half_pos hε'))
            obtain ⟨w, hw, hw'⟩ := exists_interior_near Y i q' (lt_min hδ (half_pos hε'))
            obtain ⟨c, h0, h1, hc, hm⟩ := exists_geodesic v.1 w.1
            have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ X : Y.Piece i, X.1 = c s ∧
                ∀ j, 0 < (Y.tet i.1).faceCoord X.1 j := by
              intro s hs
              obtain ⟨a', b', ha, hb, ha', hb', e⟩ := hm s hs
              refine ⟨(⟨c s, body_segment _ ha hb e v.2 w.2⟩ : ↥(Y.tet i.1).body), rfl,
                fun j => ?_⟩
              show 0 < (Y.tet i.1).faceCoord (c s) j
              rw [faceCoord_segment _ e]
              rcases hs.1.eq_or_lt with h | h
              · exact add_pos_of_pos_of_nonneg (mul_pos (ha' (by linarith)) (hv' j))
                  (mul_nonneg hb (hw' j).le)
              · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hv' j).le)
                  (mul_pos (hb' h) (hw' j))
            refine ⟨⟨(Y.glue i v).1, glue_notMem_link Y i v hv'⟩,
              ⟨(Y.glue i w).1, glue_notMem_link Y i w hw'⟩,
              (glue_le i v p').trans_lt (hv.trans_le (min_le_left _ _)),
              (glue_le i w q').trans_lt (hw.trans_le (min_le_left _ _)), ?_⟩
            refine (innerDist_le m (fun s z => ∃ X : Y.Piece i, X.1 = c s ∧
              puncturedInclusion D a z = Y.glue i X) (dist v w).toNNReal ?_ ?_
              ⟨v, h0.symm, rfl⟩ ⟨w, h1.symm, rfl⟩).trans ?_
            · intro s hs
              obtain ⟨X, hX, hX'⟩ := hmem s hs
              exact ⟨⟨(Y.glue i X).1, glue_notMem_link Y i X hX'⟩, X, hX, rfl⟩
            · rintro s hs t ht z z' ⟨X, hX, hz⟩ ⟨X', hX', hz'⟩
              rw [Real.coe_toNNReal _ dist_nonneg]
              calc dist z z' = dist (puncturedInclusion D a z) (puncturedInclusion D a z') := rfl
                _ = dist (Y.glue i X) (Y.glue i X') := by rw [hz, hz']
                _ ≤ dist X X' := glue_le i X X'
                _ = dist X.1 X'.1 := rfl
                _ = dist (c s) (c t) := by rw [hX, hX']
                _ = _ := hc s hs t ht
            · have h2 : dist v w ≤ dist p' q' + ε := by
                have h3 := dist_triangle4 v p' q' w
                rw [dist_comm q' w] at h3
                linarith [hv.trans_le (min_le_right _ _), hw.trans_le (min_le_right _ _)]
              exact (ENNReal.ofReal_le_ofReal h2).trans
                (ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal]))
          have key : ∀ p q L, Metric.Glued.Chain Y.glue p q L → ∀ u : ↑D.linkᶜ,
              puncturedInclusion D a u = p → 0 ≤ L ∧ ∀ ε : NNReal, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
                ∀ v : ↑D.linkᶜ, dist (puncturedInclusion D a v) q < δ →
                  innerDist m u v ≤ ENNReal.ofReal L + ε := by
            intro p q L hL u hu
            induction hL
            · refine ⟨le_rfl, fun ε hε => ?_⟩
              obtain ⟨δ, hδ, h⟩ := short p ε hε
              exact ⟨δ, hδ, fun v hv =>
                (h u v (by rw [hu, dist_self]; exact hδ) hv).trans le_add_self⟩
            · rename_i L' i p' q' hc ih
              refine ⟨add_nonneg ih.1 dist_nonneg, fun ε hε => ?_⟩
              have h3 : 0 < ε / 3 := div_pos hε (by norm_num)
              obtain ⟨δ₁, hδ₁, h₁⟩ := ih.2 (ε / 3) h3
              obtain ⟨δ₂, hδ₂, h₂⟩ := short (Y.glue i q') (ε / 3) h3
              obtain ⟨v, w, hv, hw, hvw⟩ :=
                piece i p' q' (ε / 3) h3 (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
              refine ⟨δ₂, hδ₂, fun z hz => ?_⟩
              refine ((innerDist_triangle m u v z).trans
                (add_le_add le_rfl (innerDist_triangle m v w z))).trans
                ((add_le_add (h₁ v (hv.trans_le (min_le_left _ _))) (add_le_add hvw
                  (h₂ w z (hw.trans_le (min_le_right _ _)) hz))).trans_eq ?_)
              have e : (ε : ENNReal) = ((ε / 3 : NNReal) : ENNReal) + ((ε / 3 : NNReal) : ENNReal)
                  + ((ε / 3 : NNReal) : ENNReal) := by
                rw [← ENNReal.coe_add, ← ENNReal.coe_add]
                exact congrArg ENNReal.ofNNReal (NNReal.eq (by push_cast; ring))
              rw [ENNReal.ofReal_add ih.1 dist_nonneg, e]
              ring
          have h2 : 0 < ε / 2 := div_pos hε (by norm_num)
          obtain ⟨L, hL, hlt⟩ := exists_lt_of_csInf_lt hn
            (hd.symm.trans_lt (lt_add_of_pos_right _ (NNReal.coe_pos.2 h2)))
          obtain ⟨δ, hδ, h⟩ := (key _ _ L hL x rfl).2 (ε / 2) h2
          have e : ((ε / 2 : NNReal) : ENNReal) + ((ε / 2 : NNReal) : ENNReal) = ε := by
            rw [← ENNReal.coe_add]
            exact congrArg ENNReal.ofNNReal (NNReal.eq (by push_cast; ring))
          have hle := (ENNReal.ofReal_le_ofReal hlt.le).trans ENNReal.ofReal_add_le
          rw [ENNReal.ofReal_coe_nnreal] at hle
          refine (h y (by rw [dist_self]; exact hδ)).trans
            ((add_le_add hle le_rfl).trans_eq ?_)
          rw [add_assoc, e]
          exact congrArg (· + (ε : ENNReal)) (@edist_dist _ m.toPseudoMetricSpace x y).symm
        · have h0 := hd.trans ((congrArg sInf (Set.not_nonempty_iff_eq_empty.1 hn)).trans
            Real.sInf_empty)
          have hxy : x = y :=
            puncturedInclusion_injective D a (@eq_of_dist_eq_zero _ Y.metric _ _ h0)
          subst hxy
          letI := MetricSpace.induced (puncturedInclusion D a) (puncturedInclusion_injective D a)
            Y.metric
          refine (iInf_le _ (@Path.refl _ (_) x)).trans ?_
          refine (eVariationOn.constant_on ?_).trans_le (by simp)
          rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
          rfl
  · exact ⟨Y.metric, Y.metric_topology, Y.completeSpace_metric, fun _ _ _ _ => rfl⟩
  · refine lt_of_le_of_lt ?_ (Y.metricVolume_metric.trans_lt ENNReal.ofReal_lt_top)
    letI := Y.metric
    letI := MetricSpace.induced (puncturedInclusion D a) (puncturedInclusion_injective D a)
      Y.metric
    have hi : Isometry (puncturedInclusion D a) := Isometry.of_dist_eq fun _ _ => rfl
    unfold Hyperbolic.deformedVolume.metricVolume
    letI : MeasurableSpace (D.Punctured a) := @borel _ UniformSpace.toTopologicalSpace
    haveI : @BorelSpace (D.Punctured a) UniformSpace.toTopologicalSpace _ :=
      @BorelSpace.mk _ UniformSpace.toTopologicalSpace _ rfl
    letI : MeasurableSpace ↑D.linkᶜ := @borel _ UniformSpace.toTopologicalSpace
    haveI : @BorelSpace ↑D.linkᶜ UniformSpace.toTopologicalSpace _ :=
      @BorelSpace.mk _ UniformSpace.toTopologicalSpace _ rfl
    have h := (hi.hausdorffMeasure_image (d := 3) (Or.inl (by norm_num)) Set.univ).symm.le.trans
      (MeasureTheory.measure_mono (Set.subset_univ _))
    first
      | exact h
      | exact mul_le_mul' h le_rfl
      | exact mul_le_mul' le_rfl h
  · clear spec
    intro y
    have ha := h₀ (ConnectedComponents.mk y)
    have hfin : Finite (ConnectedComponents D.link) := finite_components D
    have hcl : IsClosed {z : ↑D.link | a (ConnectedComponents.mk z) = 0} :=
      (Set.toFinite {c | a c = 0}).isClosed.preimage ConnectedComponents.continuous_coe
    have hrange : Set.range (fun x : D.Punctured a => x.1) =
        (Subtype.val '' {z : ↑D.link | a (ConnectedComponents.mk z) = 0})ᶜ := by
      ext x
      constructor
      · rintro ⟨⟨u, hu⟩, rfl⟩ ⟨z, hz, e⟩
        have e' : z.1 = u := e
        subst e'
        exact hu ⟨z.2, hz⟩
      · intro hx
        exact ⟨⟨x, fun ⟨h, h0⟩ => hx ⟨⟨x, h⟩, h0, rfl⟩⟩, rfl⟩
    have hι : Topology.IsOpenEmbedding (fun x : D.Punctured a => x.1) :=
      ⟨Topology.IsEmbedding.subtypeVal, by
        rw [hrange]
        exact (D.isClosed_link.isClosedEmbedding_subtypeVal.isClosedMap _ hcl).isOpen_compl⟩
    obtain ⟨p, hpy⟩ : ∃ p : D.Punctured a, p.1 = y.1 := ⟨⟨y.1, fun ⟨_, h⟩ => ha h⟩, rfl⟩
    have hpl : p.1 ∈ D.link := by
      rw [hpy]
      exact y.2
    have hA : Hyperbolic.deformedLinkVolume.angle D.link a p =
        2 * Real.pi * |a (ConnectedComponents.mk y)| := by
      have e : (⟨p.1, hpl⟩ : ↑D.link) = y := Subtype.ext hpy
      unfold Hyperbolic.deformedLinkVolume.angle
      rw [dif_pos hpl, e]
    obtain ⟨-, r, hr, ψ, hψ, hdist, him⟩ := Y.isConeManifold_metric.2 p hpl
    unfold Hyperbolic.IsConeManifold.coneDist at hdist him
    rw [hA] at him
    simp only [hA] at hdist
    unfold Hyperbolic.IsDeformedLinkStructure.HasMeridianHolonomy
    generalize a (ConnectedComponents.mk y) = α at ha hdist him ⊢
    letI := Y.metric
    have hd : ∀ u ∈ Metric.ball p r, ∀ v ∈ Metric.ball p r,
        coneD (2 * Real.pi * |α|) (ψ u) (ψ v) = dist u v := hdist
    obtain ⟨δ, φ, hδ, hp, ht, hs⟩ := exists_cone_chart hι Y.metric Y.metric_topology p
      (A := 2 * Real.pi * |α|) hr ψ ((hψ p (Metric.mem_ball_self hr)).2 hpl) hd him
    have pt : ∀ (q : ℂ × ℝ) x, φ.symm (Complex.exp q.1, q.2) = x →
        ∃ u ∈ Metric.ball p r, u.1 = x ∧
          ψ u = polar (coneR δ q.1.re) q.1.im ((ψ p).2 + squash δ q.2) := by
      intro q x h
      have hq : (Complex.exp q.1, q.2) ∈ φ.target := by
        rw [ht]
        trivial
      have hx : x ∈ φ.source := by
        rw [← h]
        exact φ.map_target hq
      have hφ : φ x = (Complex.exp q.1, q.2) := by
        rw [← h]
        exact φ.right_inv hq
      obtain ⟨u, hu, e, eu⟩ := hs x hx
      rw [hφ] at eu
      exact ⟨u, hu, e, eu.trans (Prod.ext (squash_exp δ q.1) rfl)⟩
    have hre : ∀ w : ℂ, (w + 2 * (Real.pi : ℂ) * Complex.I).re = w.re := fun w => by simp
    have him' : ∀ w : ℂ, (w + 2 * (Real.pi : ℂ) * Complex.I).im = w.im + 2 * Real.pi :=
      fun w => by simp
    have hconj : (starRingEnd ℂ) (Complex.exp (-((Real.pi : ℂ) * (α : ℂ) * Complex.I))) =
        Complex.exp ((Real.pi : ℂ) * (α : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]
      simp
    have hnorm : ‖Complex.exp (-((Real.pi : ℂ) * (α : ℂ) * Complex.I))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    refine ⟨φ, fun q => cyl (coneR δ q.1.re) (α * q.1.im) ((ψ p).2 + squash δ q.2),
      ⟨!![Complex.exp ((Real.pi : ℂ) * (α : ℂ) * Complex.I), 0;
        0, Complex.exp (-((Real.pi : ℂ) * (α : ℂ) * Complex.I))],
        by simp [Matrix.det_fin_two_of, ← Complex.exp_add]⟩,
      hpy ▸ hp, ht, ?_, ?_, by simp, by simp, ?_, fun _ => ?_⟩
    · intro x hx
      obtain ⟨u, hu, e, eu⟩ := hs x hx
      have e' : u.1 = x := e
      have h := hψ u hu
      rw [eu] at h
      constructor
      · intro hl
        exact (squash_eq_zero hδ).1 (h.2 (show u.1 ∈ D.link by rw [e']; exact hl))
      · intro h'
        have hl : u.1 ∈ D.link := h.1 ((squash_eq_zero hδ).2 h')
        rwa [e'] at hl
    · intro q₀
      have hκ : 0 < 1 / (1 + |α|) := by positivity
      refine ⟨(fun q : ℂ × ℝ => q.1.im) ⁻¹' Metric.ball q₀.1.im (1 / (1 + |α|)),
        (Complex.continuous_im.comp continuous_fst).continuousAt.preimage_mem_nhds
          (Metric.ball_mem_nhds _ hκ), fun q hq q' hq' x x' hx hx' => ?_⟩
      obtain ⟨u, hu, e, eu⟩ := pt q _ hx
      obtain ⟨u', hu', e', eu'⟩ := pt q' _ hx'
      have h1 : |q.1.im - q'.1.im| < 2 * (1 / (1 + |α|)) := by
        have h2 : dist q.1.im q₀.1.im < 1 / (1 + |α|) := hq
        have h3 : dist q'.1.im q₀.1.im < 1 / (1 + |α|) := hq'
        have h4 := dist_triangle_right q.1.im q'.1.im q₀.1.im
        rw [← Real.dist_eq]
        linarith
      have h2 : 1 / (1 + |α|) * (1 + |α|) = 1 :=
        div_mul_cancel₀ _ (by positivity)
      have h3 : 1 / (1 + |α|) ≤ 1 := by nlinarith [mul_nonneg hκ.le (abs_nonneg α)]
      have h4 : |α| * |q.1.im - q'.1.im| ≤ Real.pi := by
        nlinarith [mul_le_mul_of_nonneg_left h1.le (abs_nonneg α), Real.pi_gt_three]
      have key : dist (cyl (coneR δ q.1.re) (α * q.1.im) ((ψ p).2 + squash δ q.2))
          (cyl (coneR δ q'.1.re) (α * q'.1.im) ((ψ p).2 + squash δ q'.2)) = dist u u' := by
        refine cosh_inj dist_nonneg dist_nonneg ?_
        rw [← hd u hu u' hu', eu, eu']
        exact (cosh_coneD_polar (coneR_pos hδ _) (coneR_pos hδ _)
          (by linarith [Real.pi_gt_three]) h4 _ _).symm
      have i : u = puncturedInclusion D a x := Subtype.ext e
      have i' : u' = puncturedInclusion D a x' := Subtype.ext e'
      rw [i, i'] at key
      exact key
    · intro w s
      show cyl (coneR δ (w + 2 * (Real.pi : ℂ) * Complex.I).re)
        (α * (w + 2 * (Real.pi : ℂ) * Complex.I).im) ((ψ p).2 + squash δ s) = _
      rw [hre, him']
      refine Subtype.ext (Prod.ext ?_ ?_)
      · refine Eq.trans ?_ (moebius_diag hconj hnorm _ _).1.symm
        exact cyl_rot (coneR_pos hδ _) α _ _
      · refine Eq.trans ?_ (moebius_diag hconj hnorm _ _).2.symm
        rfl
    · have hc : Continuous fun q : ℂ × ℝ => coneR δ q.1.re :=
        (continuous_coneR δ).comp (Complex.continuous_re.comp continuous_fst)
      have hlog : Continuous fun q : ℂ × ℝ =>
          Real.log (Real.sinh (coneR δ q.1.re) / Real.cosh (coneR δ q.1.re)) :=
        ((Real.continuous_sinh.comp hc).div (Real.continuous_cosh.comp hc)
          fun _ => (Real.cosh_pos _).ne').log fun _ =>
            (div_pos (Real.sinh_pos_iff.2 (coneR_pos hδ _)) (Real.cosh_pos _)).ne'
      refine ⟨fun q => (((ψ p).2 + squash δ q.2 +
        Real.log (Real.sinh (coneR δ q.1.re) / Real.cosh (coneR δ q.1.re)) : ℝ) : ℂ) +
          ((α * q.1.im : ℝ) : ℂ) * Complex.I, ?_, fun q => cyl_z (coneR_pos hδ _) _ _, ?_⟩
      · exact (Complex.continuous_ofReal.comp ((continuous_const.add
          (continuous_squash.comp continuous_snd)).add hlog)).add
          ((Complex.continuous_ofReal.comp (continuous_const.mul
            (Complex.continuous_im.comp continuous_fst))).mul continuous_const)
      · intro w s
        simp only [hre, him']
        push_cast
        ring

end Published2.Links.FundamentalShadowLink
