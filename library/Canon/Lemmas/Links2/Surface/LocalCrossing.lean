/-
Transversal crossings of two curves near a point of a surface.
-/
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Torus.CircleCurve

/-!
# Crossings near a point

Two subsets `a` and `b` of a surface cross transversally at a common point `x` when, within some
open neighbourhood `U` of `x`, they cross once in the sense of `Surface.CrossOnce`.

* `exists_crossOnce_iff_exists_chart`: this means that a plane chart about `x` takes the two sets
  to the two coordinate axes.
* `exists_crossOnce_of_chart`, `exists_crossOnce_of_hasStrictFDerivAt`: criteria by local
  coordinates and by regular equations with independent differentials.
* `not_crossOnce_of_side`: a curve on one side of another one touches it and does not cross.
* `exists_crossOnce_torus_slopes`, `exists_crossOnce_circles`: straight curves of different slopes
  on the torus, and two circles of the plane, cross at all their common points.
-/

open Topology Metric Set Surface

namespace Published2.LocalCrossing

variable {X : Type*} [TopologicalSpace X] {a b : Set X} {x : X}

/-- Two sets cross within a neighbourhood of their common point `x` exactly when an open embedding
of the plane sends the origin to `x` and takes the horizontal axis to the first set and the
vertical axis to the second. -/
theorem exists_crossOnce_iff_exists_chart :
    (x ∈ a ∩ b ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ CrossOnce (a ∩ U) (b ∩ U)) ↔
      ∃ φ : ℝ × ℝ → X, IsOpenEmbedding φ ∧
        φ (0, 0) = x ∧ φ ⁻¹' a = {p | p.2 = 0} ∧ φ ⁻¹' b = {p | p.1 = 0} := by
  constructor
  · rintro ⟨⟨hxa, hxb⟩, U, hU, hxU, h⟩
    obtain ⟨φ, hφ, hab, ha, hb, hr⟩ :=
      h.exists_chart_subset hU (inter_subset_left.trans inter_subset_right)
    have hpre : φ ⁻¹' U = univ := eq_univ_of_forall fun p => hr (mem_range_self p)
    refine ⟨φ, hφ, ?_, ?_, ?_⟩
    · have : x ∈ (a ∩ U) ∩ (b ∩ U) := ⟨⟨hxa, hxU⟩, hxb, hxU⟩
      rw [hab] at this
      exact this.symm
    · rw [← ha, preimage_inter, hpre, inter_univ]
    · rw [← hb, preimage_inter, hpre, inter_univ]
  · rintro ⟨φ, hφ, rfl, ha, hb⟩
    have ha' : ∀ p, φ p ∈ a ↔ p.2 = 0 := fun p => by
      rw [← mem_preimage, ha]
      rfl
    have hb' : ∀ p, φ p ∈ b ↔ p.1 = 0 := fun p => by
      rw [← mem_preimage, hb]
      rfl
    refine ⟨⟨(ha' _).2 rfl, (hb' _).2 rfl⟩, range φ, hφ.isOpen_range, mem_range_self _, φ, hφ,
      ?_, ?_, ?_⟩
    · ext y
      constructor
      · rintro ⟨⟨hya, p, rfl⟩, hyb, -⟩
        rw [mem_singleton_iff, (Prod.ext ((hb' p).1 hyb) ((ha' p).1 hya) : p = (0, 0))]
      · rintro rfl
        exact ⟨⟨(ha' _).2 rfl, mem_range_self _⟩, (hb' _).2 rfl, mem_range_self _⟩
    · rw [preimage_inter, preimage_range, inter_univ, ha]
    · rw [preimage_inter, preimage_range, inter_univ, hb]

/-- A criterion by local coordinates: if some coordinates about `x` vanish at `x` and the sets
are, near `x`, the zero sets of the second and of the first coordinate, then they cross at `x`. -/
theorem exists_crossOnce_of_chart (χ : OpenPartialHomeomorph X (ℝ × ℝ)) (hx : x ∈ χ.source)
    (hx0 : χ x = 0) (ha : ∀ᶠ y in 𝓝 x, y ∈ a ↔ (χ y).2 = 0)
    (hb : ∀ᶠ y in 𝓝 x, y ∈ b ↔ (χ y).1 = 0) :
    x ∈ a ∩ b ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ CrossOnce (a ∩ U) (b ∩ U) := by
  have h0 : (0 : ℝ × ℝ) ∈ χ.target := hx0 ▸ χ.map_source hx
  have hs0 : χ.symm 0 = x := by rw [← hx0, χ.left_inv hx]
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ χ.target ∧ (χ.symm p ∈ a ↔ p.2 = 0) ∧
      (χ.symm p ∈ b ↔ p.1 = 0) := by
    have hc : Filter.Tendsto χ.symm (𝓝 (0 : ℝ × ℝ)) (𝓝 x) := by
      have := χ.symm.continuousAt (x := 0) h0
      rwa [ContinuousAt, hs0] at this
    filter_upwards [χ.open_target.mem_nhds h0, hc.eventually ha, hc.eventually hb] with p hp h1 h2
    rw [χ.right_inv hp] at h1 h2
    exact ⟨hp, h1, h2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hsh : ∀ p, planeShrink ε p ∈ ball (0 : ℝ × ℝ) ε := planeShrink_mem_ball hε
  have hφ : IsOpenEmbedding fun p => χ.symm (planeShrink ε p) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · refine continuous_iff_continuousAt.2 fun p => ?_
      exact ContinuousAt.comp (χ.symm.continuousAt (hball _ (hsh p)).1)
        (isOpenEmbedding_planeShrink hε).continuous.continuousAt
    · intro p q hpq
      exact (isOpenEmbedding_planeShrink hε).injective
        (χ.symm.injOn (hball _ (hsh p)).1 (hball _ (hsh q)).1 hpq)
    · intro V hV
      have hV' := (isOpenEmbedding_planeShrink hε).isOpenMap V hV
      have hsub : planeShrink ε '' V ⊆ χ.symm.source := by
        rintro _ ⟨p, -, rfl⟩
        exact (hball _ (hsh p)).1
      have := χ.symm.isOpen_image_of_subset_source hV' hsub
      rwa [image_image] at this
  refine exists_crossOnce_iff_exists_chart.2 ⟨_, hφ, ?_, ?_, ?_⟩
  · have : planeShrink ε (0, 0) = 0 := planeShrink_zero ε
    simp only [this, hs0]
  · ext p
    rw [mem_preimage, (hball _ (hsh p)).2.1, planeShrink_snd_eq_zero hε, mem_ofPred_eq]
  · ext p
    rw [mem_preimage, (hball _ (hsh p)).2.2, planeShrink_fst_eq_zero hε, mem_ofPred_eq]

/-- A criterion by regular equations: if near a point `x` of a plane the sets are given by two
equations whose differentials at `x` are linearly independent, then they cross at `x`. -/
theorem exists_crossOnce_of_hasStrictFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : Set E} {x : E} {F : E → ℝ × ℝ} {F' : E ≃L[ℝ] ℝ × ℝ}
    (hF : HasStrictFDerivAt F (F' : E →L[ℝ] ℝ × ℝ) x) (hx : F x = 0)
    (ha : ∀ᶠ y in 𝓝 x, y ∈ a ↔ (F y).2 = 0) (hb : ∀ᶠ y in 𝓝 x, y ∈ b ↔ (F y).1 = 0) :
    x ∈ a ∩ b ∧ ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ CrossOnce (a ∩ U) (b ∩ U) :=
  exists_crossOnce_of_chart (hF.toOpenPartialHomeomorph F) hF.mem_toOpenPartialHomeomorph_source
    hx ha hb

/-- If a curve `b` lies on the side `0 ≤ h` of a curve `a` with the equation `h = 0`, while `h`
takes negative values arbitrarily near their common point `x`, then `a` and `b` cross in no
neighbourhood of `x`: they touch. -/
theorem not_crossOnce_of_side {h : X → ℝ} (hc : Continuous h) (ha : ∀ y, y ∈ a ↔ h y = 0)
    (hb : ∀ y ∈ b, 0 ≤ h y) (hx : ∃ᶠ y in 𝓝 x, h y < 0) :
    ¬ (x ∈ a ∩ b ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ CrossOnce (a ∩ U) (b ∩ U)) := by
  intro hab
  obtain ⟨φ, hφ, rfl, hφa, hφb⟩ := exists_crossOnce_iff_exists_chart.1 hab
  have hmem_a : ∀ p : ℝ × ℝ, h (φ p) = 0 ↔ p.2 = 0 := fun p => by
    rw [← ha, ← mem_preimage, hφa]
    rfl
  have hmem_b : ∀ t : ℝ, 0 ≤ h (φ (0, t)) := fun t => hb _ <| by
    rw [← mem_preimage, hφb]
    rfl
  have hpos : ∀ p : ℝ × ℝ, 0 ≤ h (φ p) := by
    intro p
    by_contra hneg
    rw [not_le] at hneg
    have hp : p.2 ≠ 0 := fun h0 => hneg.ne ((hmem_a p).2 h0)
    -- on the horizontal line through `p` the function `h` would change its sign
    have hcont : Continuous fun t : ℝ => h (φ (t, p.2)) :=
      hc.comp (hφ.continuous.comp (by fun_prop))
    have h0 : 0 < h (φ (0, p.2)) :=
      lt_of_le_of_ne (hmem_b _) fun h0 => hp ((hmem_a (0, p.2)).1 h0.symm)
    obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range fun t : ℝ => h (φ (t, p.2)) :=
      mem_range_of_exists_le_of_exists_ge hcont ⟨p.1, hneg.le⟩ ⟨0, h0.le⟩
    exact hp ((hmem_a (t, p.2)).1 ht)
  have hev : ∀ᶠ y in 𝓝 (φ (0, 0)), 0 ≤ h y := by
    filter_upwards [hφ.isOpen_range.mem_nhds (mem_range_self _)]
    rintro _ ⟨p, rfl⟩
    exact hpos p
  obtain ⟨y, hy, hy'⟩ := (hx.and_eventually hev).exists
  exact hy'.not_gt hy

/-! ### Straight curves on the torus -/

/-- The exponential map of the circle takes the value `1` only at `0` near `0`. -/
theorem circleExp_eq_one_iff {t : ℝ} (ht : |t| ≤ 2) : Circle.exp t = 1 ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, Circle.exp_zero]⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h.trans Circle.exp_zero.symm)
  rw [zero_add] at hm
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : |t| = |(m : ℝ)| * (2 * Real.pi) := by
      rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  rw [hm, hm0]
  simp

/-- Straight curves of slopes `(p, q)` and `(r, s)` on the torus, `p s ≠ q r`, cross at each of
their common points. -/
theorem exists_crossOnce_torus_slopes {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (hd : p * s - q * r ≠ 0) {x : Circle × Circle}
    (hx : x ∈ (range fun z : Circle => (z ^ p, z ^ q)) ∩ range fun z : Circle => (z ^ r, z ^ s)) :
    x ∈ (range fun z : Circle => (z ^ p, z ^ q)) ∩ (range fun z : Circle => (z ^ r, z ^ s)) ∧
      ∃ U : Set (Circle × Circle), IsOpen U ∧ x ∈ U ∧
        CrossOnce ((range fun z : Circle => (z ^ p, z ^ q)) ∩ U)
          ((range fun z : Circle => (z ^ r, z ^ s)) ∩ U) := by
  rw [Torus.range_slopeMap_eq_kernel hpq, Torus.range_slopeMap_eq_kernel hrs] at *
  obtain ⟨hx1, hx2⟩ := hx
  rw [mem_ofPred_eq] at hx1 hx2
  -- a bound for the four slopes
  obtain ⟨N, hN1, hp, hq, hr, hs⟩ : ∃ N : ℝ, 1 ≤ N ∧ |(p : ℝ)| ≤ N ∧ |(q : ℝ)| ≤ N ∧
      |(r : ℝ)| ≤ N ∧ |(s : ℝ)| ≤ N := by
    refine ⟨1 + |(p : ℝ)| + |(q : ℝ)| + |(r : ℝ)| + |(s : ℝ)|, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg (p : ℝ), abs_nonneg (q : ℝ), abs_nonneg (r : ℝ), abs_nonneg (s : ℝ)]
  have hdR : ((p : ℝ) * s - q * r) ≠ 0 := by exact_mod_cast hd
  have hε : (0 : ℝ) < 1 / (2 * N ^ 2) := by positivity
  set ε := 1 / (2 * N ^ 2) with hεdef
  have hεN : 2 * N ^ 2 * ε = 1 := by rw [hεdef]; field_simp
  have hεN' : N * ε ≤ 1 / 2 := by
    have : N * ε * N = 1 / 2 := by linear_combination hεN / 2
    nlinarith [mul_pos (by linarith : (0 : ℝ) < N) hε]
  -- the linear chart of the torus with the two slopes as axes
  let Φ : ℝ × ℝ → Circle × Circle := fun t =>
    (x.1 * Circle.exp (p * t.1 + r * t.2), x.2 * Circle.exp (q * t.1 + s * t.2))
  have hΦo : IsOpenMap Φ := by
    have h1 : IsOpenMap (planeFrame ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ)) hdR) :=
      (planeFrame _ _ hdR).toHomeomorph.isOpenMap
    have h2 : IsOpenMap (Prod.map Circle.exp Circle.exp) :=
      isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap
    have h3 : IsOpenMap fun y : Circle × Circle => x * y := (Homeomorph.mulLeft x).isOpenMap
    have h4 := h3.comp (h2.comp h1)
    have h5 : ((fun y : Circle × Circle => x * y) ∘ Prod.map Circle.exp Circle.exp ∘
        planeFrame ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ)) hdR) = Φ := by
      funext t
      simp only [Function.comp_apply, planeFrame_apply, Φ]
      refine Prod.ext ?_ ?_
      · simp [mul_comm]
      · simp [mul_comm]
    rwa [h5] at h4
  have hball : ∀ t : ℝ × ℝ, t ∈ ball (0 : ℝ × ℝ) ε → |t.1| < ε ∧ |t.2| < ε := by
    intro t ht
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at ht
    exact ht
  have hinj : InjOn Φ (ball (0 : ℝ × ℝ) ε) := by
    intro t ht t' ht' h
    obtain ⟨a1, a2⟩ := hball t ht
    obtain ⟨b1, b2⟩ := hball t' ht'
    have hsmall : ∀ m n : ℤ, |(m : ℝ)| ≤ N → |(n : ℝ)| ≤ N →
        |(m * t.1 + n * t.2) - (m * t'.1 + n * t'.2)| ≤ 2 := by
      intro m n hm hn
      have e1 : |t.1 - t'.1| ≤ 2 * ε := (abs_sub _ _).trans (by linarith)
      have e2 : |t.2 - t'.2| ≤ 2 * ε := (abs_sub _ _).trans (by linarith)
      calc |(m * t.1 + n * t.2) - (m * t'.1 + n * t'.2)|
          = |m * (t.1 - t'.1) + n * (t.2 - t'.2)| := by ring_nf
        _ ≤ |(m : ℝ)| * |t.1 - t'.1| + |(n : ℝ)| * |t.2 - t'.2| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
        _ ≤ N * (2 * ε) + N * (2 * ε) := by gcongr
        _ ≤ 2 := by linarith
    have key : ∀ (y : Circle) (u v : ℝ), |u - v| ≤ 2 → y * Circle.exp u = y * Circle.exp v →
        u = v := by
      intro y u v huv h
      have h1 := mul_left_cancel h
      have h2 : Circle.exp (u - v) = 1 := by rw [Circle.exp_sub, h1, div_self']
      exact sub_eq_zero.1 ((circleExp_eq_one_iff huv).1 h2)
    have e1 := key _ _ _ (hsmall p r hp hr) (congrArg Prod.fst h)
    have e2 := key _ _ _ (hsmall q s hq hs) (congrArg Prod.snd h)
    refine Prod.ext ?_ ?_
    · apply mul_left_cancel₀ hdR
      linear_combination (s : ℝ) * e1 - (r : ℝ) * e2
    · apply mul_left_cancel₀ hdR
      linear_combination (p : ℝ) * e2 - (q : ℝ) * e1
  have hsh := planeShrink_mem_ball hε
  have hdet : |(p : ℝ) * s - q * r| * ε ≤ 2 := by
    have : |(p : ℝ) * s - q * r| ≤ 2 * N ^ 2 := by
      calc |(p : ℝ) * s - q * r| ≤ |(p : ℝ)| * |(s : ℝ)| + |(q : ℝ)| * |(r : ℝ)| := by
            rw [← abs_mul, ← abs_mul]
            exact abs_sub _ _
        _ ≤ N * N + N * N := by gcongr
        _ = 2 * N ^ 2 := by ring
    nlinarith
  refine exists_crossOnce_iff_exists_chart.2 ⟨Φ ∘ planeShrink ε, ?_, ?_, ?_, ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact (by fun_prop : Continuous Φ).comp (isOpenEmbedding_planeShrink hε).continuous
    · exact fun t t' h => (isOpenEmbedding_planeShrink hε).injective (hinj (hsh t) (hsh t') h)
    · exact hΦo.comp (isOpenEmbedding_planeShrink hε).isOpenMap
  · have : planeShrink ε (0, 0) = 0 := planeShrink_zero ε
    simp [this, Φ]
  · ext t
    have h2 := (hball _ (hsh t)).2
    change _ ↔ t.2 = 0
    rw [← planeShrink_snd_eq_zero hε t]
    set u := planeShrink ε t
    have : (Φ u).1 ^ (-q) * (Φ u).2 ^ p = Circle.exp (((p : ℝ) * s - q * r) * u.2) := by
      calc (Φ u).1 ^ (-q) * (Φ u).2 ^ p
          = (x.1 ^ (-q) * x.2 ^ p) * (Circle.exp (p * u.1 + r * u.2) ^ (-q) *
              Circle.exp (q * u.1 + s * u.2) ^ p) := by
            simp only [Φ, mul_zpow]
            exact mul_mul_mul_comm _ _ _ _
        _ = _ := by
            rw [hx1, one_mul, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
            congr 1
            push_cast
            ring
    rw [mem_preimage, Function.comp_apply, mem_ofPred_eq, this, circleExp_eq_one_iff,
      mul_eq_zero, or_iff_right hdR]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)).trans hdet
  · ext t
    have h1 := (hball _ (hsh t)).1
    change _ ↔ t.1 = 0
    rw [← planeShrink_fst_eq_zero hε t]
    set u := planeShrink ε t
    have : (Φ u).1 ^ (-s) * (Φ u).2 ^ r = Circle.exp (((p : ℝ) * s - q * r) * -u.1) := by
      calc (Φ u).1 ^ (-s) * (Φ u).2 ^ r
          = (x.1 ^ (-s) * x.2 ^ r) * (Circle.exp (p * u.1 + r * u.2) ^ (-s) *
              Circle.exp (q * u.1 + s * u.2) ^ r) := by
            simp only [Φ, mul_zpow]
            exact mul_mul_mul_comm _ _ _ _
        _ = _ := by
            rw [hx2, one_mul, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
            congr 1
            push_cast
            ring
    rw [mem_preimage, Function.comp_apply, mem_ofPred_eq, this, circleExp_eq_one_iff,
      mul_eq_zero, or_iff_right hdR, neg_eq_zero]
    rw [abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)).trans hdet

/-! ### Circles of the plane -/

/-- The two common points of the unit circles about `0` and `1`. -/
theorem mem_sphere_inter_sphere {z : ℂ} :
    z ∈ sphere (0 : ℂ) 1 ∩ sphere 1 1 ↔ z.re = 1 / 2 ∧ z.im ^ 2 = 3 / 4 := by
  have h1 : z ∈ sphere (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply, one_pow, sq, sq]
  have h2 : z ∈ sphere (1 : ℂ) 1 ↔ (z.re - 1) ^ 2 + z.im ^ 2 = 1 := by
    rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply, one_pow, sq, sq]
    simp
  rw [mem_inter_iff, h1, h2]
  constructor
  · rintro ⟨e1, e2⟩
    have : z.re = 1 / 2 := by linarith
    exact ⟨this, by rw [this] at e1; linarith⟩
  · rintro ⟨e1, e2⟩
    rw [e1, e2]
    norm_num

/-- The unit circles about `0` and `1` of the plane cross at their common points. -/
theorem exists_crossOnce_circles {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1 ∩ sphere 1 1) :
    z ∈ sphere (0 : ℂ) 1 ∩ sphere 1 1 ∧ ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      CrossOnce (sphere (0 : ℂ) 1 ∩ U) (sphere 1 1 ∩ U) := by
  obtain ⟨hre, him⟩ := mem_sphere_inter_sphere.1 hz
  have him0 : z.im ≠ 0 := fun h => by
    rw [h] at him
    norm_num at him
  let G : ℝ × ℝ → ℝ × ℝ := fun p => ((p.1 - 1) ^ 2 + p.2 ^ 2 - 1, p.1 ^ 2 + p.2 ^ 2 - 1)
  have hdet : (2 * (z.re - 1), 2 * z.re).1 * (2 * z.im, 2 * z.im).2 -
      (2 * (z.re - 1), 2 * z.re).2 * (2 * z.im, 2 * z.im).1 ≠ 0 := by
    have : (2 * (z.re - 1)) * (2 * z.im) - (2 * z.re) * (2 * z.im) = -4 * z.im := by ring
    simpa only [this] using mul_ne_zero (by norm_num) him0
  have hG : HasStrictFDerivAt G (planeFrame _ _ hdet : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (z.re, z.im) := by
    have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (z.re, z.im) := hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (z.re, z.im) := hasStrictFDerivAt_snd
    have h3 := ((((h1.sub_const 1).pow 2).add (h2.pow 2)).sub_const 1).prodMk
      (((h1.pow 2).add (h2.pow 2)).sub_const 1)
    exact h3.congr_fderiv (by ext <;> simp [planeFrame_apply])
  have hF : HasStrictFDerivAt (G ∘ Complex.equivRealProdCLM)
      ((Complex.equivRealProdCLM.trans (planeFrame _ _ hdet) : ℂ ≃L[ℝ] ℝ × ℝ) : ℂ →L[ℝ] ℝ × ℝ) z :=
    HasStrictFDerivAt.comp z (by exact hG) Complex.equivRealProdCLM.hasStrictFDerivAt
  refine exists_crossOnce_of_hasStrictFDerivAt hF ?_ ?_ ?_
  · refine Prod.ext ?_ ?_
    · change (z.re - 1) ^ 2 + z.im ^ 2 - 1 = 0
      rw [hre, him]
      norm_num
    · change z.re ^ 2 + z.im ^ 2 - 1 = 0
      rw [hre, him]
      norm_num
  · refine Filter.Eventually.of_forall fun w => ?_
    change w ∈ _ ↔ w.re ^ 2 + w.im ^ 2 - 1 = 0
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply, one_pow, sub_eq_zero, sq, sq]
  · refine Filter.Eventually.of_forall fun w => ?_
    change w ∈ _ ↔ (w.re - 1) ^ 2 + w.im ^ 2 - 1 = 0
    rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply, one_pow, sub_eq_zero, sq, sq]
    simp

end Published2.LocalCrossing
