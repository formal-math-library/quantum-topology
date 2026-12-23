import Canon.DAHA.GenusTwo.Operators
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.GenusTwoSheets
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.SmoothLoop
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.PantsDecomposition
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Order.CompletePartialOrder

/-!
# Six curves on the standard surface of genus two

The standard surface is the double of the unit disc with two round holes.  The three seams are
the `A` curves; the three ovals in which the plane `y = 0` cuts the surface are the `B` curves.

## Main results

* `FurtherProofs.DInvariant.GenusTwoDAHA.StandardSurface.standardLoops`: the six curves.
* `FurtherProofs.DInvariant.GenusTwoDAHA.StandardSurface.crossOnce_of_axis_chart`: a crossing in
  the coordinates `y` and `z / √G` near a point where a seam meets the axis.
* `FurtherProofs.DInvariant.GenusTwoDAHA.StandardSurface.isSmoothLoop_oval`: an oval over an
  interval is a smooth loop.
* `FurtherProofs.DInvariant.GenusTwoDAHA.StandardSurface.pairwise_disjoint_seam`,
  `FurtherProofs.DInvariant.GenusTwoDAHA.StandardSurface.isConnected_compl_seam`: the seams.
* `FurtherProofs.DInvariant.GenusTwoDAHA.StandardSurface.isPantsDecomposition_seam`,
  `FurtherProofs.DInvariant.GenusTwoDAHA.StandardSurface.crossOnce_seam_oval`: the incidences of
  the six curves. -/

open Set Topology Surface FurtherProofs.DInvariant.Surface
  FurtherProofs.DInvariant.Surface.GenusTwo

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.GenusTwoDAHA

open _root_.GenusTwoDAHA

namespace StandardSurface

/-- Euclidean three-space, in which the standard surface lies. -/
@[reducible] def E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The oval over the interval `[a, b]` of the axis `y = 0`. -/
def oval (a b : ℝ) : Set (standard 2) :=
  {q | (q : E3) 1 = 0 ∧ a ≤ (q : E3) 0 ∧ (q : E3) 0 ≤ b}

/-- The seams: the outer one and the two boundary circles of the holes. -/
def seam : Fin 3 → Set (standard 2) :=
  ![range outerLoop, range (holeLoop 2 0), range (holeLoop 2 1)]

/-- The six curves: the seams, and the ovals disjoint from the seam of the same index. -/
def standardLoops : Loop → Set (standard 2)
  | .A k => seam k
  | .B k => ![oval (-1 / 3) (1 / 3), oval (2 / 3) 1, oval (-1) (-2 / 3)] k

/-- A point of `ℝ³` from its coordinates, as a point of the surface where that is possible. -/
def pt (x y z : ℝ) : standard 2 :=
  haveI := Classical.propDecidable ((!₂[x, y, z] : E3) ∈ standard 2)
  if h : (!₂[x, y, z] : E3) ∈ standard 2 then ⟨!₂[x, y, z], h⟩ else outerLoop 1

/-- A point of the surface given by coordinates has these coordinates. -/
theorem coe_pt {x y z : ℝ} (h : (!₂[x, y, z] : E3) ∈ standard 2) :
    (pt x y z : E3) = !₂[x, y, z] := by
  rw [pt, dif_pos h]

/-- Points of the surface with equal coordinates are equal. -/
theorem eq_of_coord {p q : standard 2} (h0 : (p : E3) 0 = (q : E3) 0)
    (h1 : (p : E3) 1 = (q : E3) 1) (h2 : (p : E3) 2 = (q : E3) 2) : p = q :=
  Subtype.ext (PiLp.ext fun k => by fin_cases k <;> assumption)

/-- A point of the unit circle is `(cos t, sin t)` for some `t`. -/
theorem exists_circle {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = u ∧ Real.sin t = v := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨⟨u, v⟩, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk]
    show ⟨u, v⟩ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
    nlinarith⟩
  have h1 : Complex.exp (t * Complex.I) = ⟨u, v⟩ := by
    rw [← Circle.coe_exp, ht]
  exact ⟨t, by simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h1,
    by simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im h1⟩

/-- The outer seam is the unit circle in the plane `z = 0`. -/
theorem mem_range_outerLoop_iff (q : standard 2) :
    q ∈ range outerLoop ↔ (q : E3) 2 = 0 ∧ (q : E3) 0 ^ 2 + (q : E3) 1 ^ 2 = 1 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨rfl, re_sq_add_im_sq z⟩
  · rintro ⟨h2, h⟩
    obtain ⟨t, hc, hs⟩ := exists_circle h
    exact ⟨Circle.exp t, eq_of_coord
      (show (Circle.exp t : ℂ).re = _ by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hc])
      (show (Circle.exp t : ℂ).im = _ by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hs])
      (show (0 : ℝ) = _ from h2.symm)⟩

/-- The seam of a hole is the circle of radius `1/6` about its centre in the plane `z = 0`. -/
theorem mem_range_holeLoop_iff (i : Fin 2) (q : standard 2) :
    q ∈ range (holeLoop 2 i) ↔
      (q : E3) 2 = 0 ∧ ((q : E3) 0 - holeCentre 2 i) ^ 2 + (q : E3) 1 ^ 2 = 1 / 36 := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨rfl, ?_⟩
    show (holeCentre 2 i + holeRadius 2 * (z : ℂ).re - holeCentre 2 i) ^ 2 +
      (holeRadius 2 * (z : ℂ).im) ^ 2 = 1 / 36
    have := re_sq_add_im_sq z
    rw [holeRadius_two]
    nlinarith
  · rintro ⟨h2, h⟩
    obtain ⟨t, hc, hs⟩ := exists_circle (u := 6 * ((q : E3) 0 - holeCentre 2 i))
      (v := 6 * (q : E3) 1) (by nlinarith)
    refine ⟨Circle.exp t, eq_of_coord
      (show holeCentre 2 i + holeRadius 2 * (Circle.exp t : ℂ).re = _ by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hc, holeRadius_two]; ring)
      (show holeRadius 2 * (Circle.exp t : ℂ).im = _ by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hs, holeRadius_two]; ring)
      (show (0 : ℝ) = _ from h2.symm)⟩

/-! ### Crossings -/

/-- Near the point `(c + σρ, 0, 0)` the coordinates `y` and `s = z / √G` form a chart, in which
the seam through the point is `s = 0` and the axis is `y = 0`. -/
theorem crossOnce_of_axis_chart {a b : Set (standard 2)} {c σ ρ ε δ : ℝ} {G : ℝ → ℝ → ℝ}
    (hρ : 0 < ρ) (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1) (hδ : 0 < δ) (hδρ : 2 * δ ^ 2 < ρ ^ 2)
    (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2)
    (hprof : ∀ x y, (1 - x ^ 2 - y ^ 2) * (((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) *
      ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36)) = ε * ((x - c) ^ 2 + y ^ 2 - ρ ^ 2) * G x y)
    (hpos : ∀ x y, |y| < δ → 0 < σ * (x - c) → ρ ^ 2 - 2 * δ ^ 2 < (x - c) ^ 2 →
      (x - c) ^ 2 < ρ ^ 2 + δ ^ 2 → 0 < G x y)
    (ha : ∀ q : standard 2, |(q : E3) 1| < δ → 0 < σ * ((q : E3) 0 - c) →
      ((q : E3) 0 - c) ^ 2 < ρ ^ 2 + δ ^ 2 → 0 < G ((q : E3) 0) ((q : E3) 1) →
      (q ∈ a ↔ ((q : E3) 2 = 0 ∧ ((q : E3) 0 - c) ^ 2 + (q : E3) 1 ^ 2 = ρ ^ 2)))
    (hb : ∀ q : standard 2, |(q : E3) 1| < δ → 0 < σ * ((q : E3) 0 - c) →
      ρ ^ 2 - 2 * δ ^ 2 < ((q : E3) 0 - c) ^ 2 → ((q : E3) 0 - c) ^ 2 < ρ ^ 2 + δ ^ 2 →
      0 ≤ ε * (((q : E3) 0 - c) ^ 2 + (q : E3) 1 ^ 2 - ρ ^ 2) →
      (q ∈ b ↔ (q : E3) 1 = 0))
    (hab : ∀ q : standard 2, q ∈ a → q ∈ b →
      (q : E3) 0 = c + σ * ρ ∧ (q : E3) 1 = 0 ∧ (q : E3) 2 = 0) :
    CrossOnce a b := by
  let x : ℝ × ℝ → ℝ := fun p => c + σ * Real.sqrt (ρ ^ 2 + ε * p.2 ^ 2 - p.1 ^ 2)
  let f : ℝ × ℝ → standard 2 := fun p => pt (x p) p.1 (p.2 * Real.sqrt (G (x p) p.1))
  have hεabs : -1 ≤ ε ∧ ε ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have key : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) δ,
      |p.1| < δ ∧ 0 < σ * (x p - c) ∧ ρ ^ 2 - 2 * δ ^ 2 < (x p - c) ^ 2 ∧
        (x p - c) ^ 2 < ρ ^ 2 + δ ^ 2 ∧ 0 < G (x p) p.1 ∧
        ε * ((x p - c) ^ 2 + p.1 ^ 2 - ρ ^ 2) = p.2 ^ 2 ∧
        (f p : E3) = !₂[x p, p.1, p.2 * Real.sqrt (G (x p) p.1)] := by
    intro p hp
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hp
    have h1 : p.1 ^ 2 < δ ^ 2 := sq_lt_sq' (abs_lt.1 hp.1).1 (abs_lt.1 hp.1).2
    have h2 : p.2 ^ 2 < δ ^ 2 := sq_lt_sq' (abs_lt.1 hp.2).1 (abs_lt.1 hp.2).2
    have hin : 0 < ρ ^ 2 + ε * p.2 ^ 2 - p.1 ^ 2 := by
      nlinarith [sq_nonneg p.2, sq_nonneg p.1]
    have hsq := Real.sq_sqrt hin.le
    have hx : (x p - c) ^ 2 = ρ ^ 2 + ε * p.2 ^ 2 - p.1 ^ 2 := by
      simp only [x, add_sub_cancel_left, mul_pow, hσ, one_mul, hsq]
    have hxpos : 0 < σ * (x p - c) := by
      simp only [x, add_sub_cancel_left, ← mul_assoc, ← sq, hσ, one_mul]
      exact Real.sqrt_pos.2 hin
    have hlo : ρ ^ 2 - 2 * δ ^ 2 < (x p - c) ^ 2 := by
      rw [hx]; nlinarith [sq_nonneg p.2, sq_nonneg p.1]
    have hhi : (x p - c) ^ 2 < ρ ^ 2 + δ ^ 2 := by
      rw [hx]; nlinarith [sq_nonneg p.2, sq_nonneg p.1]
    have hGp := hpos _ _ hp.1 hxpos hlo hhi
    have hE : ε * ((x p - c) ^ 2 + p.1 ^ 2 - ρ ^ 2) = p.2 ^ 2 := by
      rw [hx]; linear_combination p.2 ^ 2 * hε
    refine ⟨hp.1, hxpos, hlo, hhi, hGp, hE, coe_pt ?_⟩
    rw [mem_iff]
    show (p.2 * Real.sqrt (G (x p) p.1)) ^ 2 = (1 - x p ^ 2 - p.1 ^ 2) *
      (((x p + 1 / 2) ^ 2 + p.1 ^ 2 - 1 / 36) * ((x p - 1 / 2) ^ 2 + p.1 ^ 2 - 1 / 36))
    rw [hprof, hE, mul_pow, Real.sq_sqrt hGp.le]
  let W : Set (standard 2) := {q | |(q : E3) 1| < δ ∧ 0 < σ * ((q : E3) 0 - c) ∧
    0 < G ((q : E3) 0) ((q : E3) 1) ∧
    |(q : E3) 2| < δ * Real.sqrt (G ((q : E3) 0) ((q : E3) 1))}
  have hc : ∀ k : Fin 3, Continuous fun q : standard 2 => (q : E3) k := fun k => by fun_prop
  have hGq : Continuous fun q : standard 2 => G ((q : E3) 0) ((q : E3) 1) :=
    hG.comp ((hc 0).prodMk (hc 1))
  have hWopen : IsOpen W :=
    (isOpen_lt (hc 1).abs continuous_const).inter
      ((isOpen_lt continuous_const (continuous_const.mul ((hc 0).sub continuous_const))).inter
        ((isOpen_lt continuous_const hGq).inter
          (isOpen_lt (hc 2).abs (continuous_const.mul hGq.sqrt))))
  let g : standard 2 → ℝ × ℝ := fun q =>
    ((q : E3) 1, (q : E3) 2 / Real.sqrt (G ((q : E3) 0) ((q : E3) 1)))
  have hgf : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) δ, g (f p) = p ∧ f p ∈ W := by
    intro p hp
    obtain ⟨h1, h2, -, -, h5, -, h7⟩ := key p hp
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hp
    have hs := Real.sqrt_pos.2 h5
    refine ⟨?_, ?_⟩
    · refine Prod.ext ?_ ?_
      · show (f p : E3) 1 = p.1
        rw [h7]; rfl
      · show (f p : E3) 2 / Real.sqrt (G ((f p : E3) 0) ((f p : E3) 1)) = p.2
        rw [h7]
        show p.2 * Real.sqrt (G (x p) p.1) / Real.sqrt (G (x p) p.1) = p.2
        field_simp
    · show |(f p : E3) 1| < δ ∧ _
      rw [h7]
      refine ⟨h1, h2, h5, ?_⟩
      show |p.2 * Real.sqrt (G (x p) p.1)| < δ * Real.sqrt (G (x p) p.1)
      rw [abs_mul, abs_of_pos hs]
      exact mul_lt_mul_of_pos_right hp.2 hs
  have hfg : ∀ q ∈ W, g q ∈ Metric.ball (0 : ℝ × ℝ) δ ∧ f (g q) = q := by
    intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := hq
    have hs := Real.sqrt_pos.2 h3
    have hball : g q ∈ Metric.ball (0 : ℝ × ℝ) δ := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      refine ⟨h1, ?_⟩
      show |(q : E3) 2 / Real.sqrt _| < δ
      rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs]
      exact h4
    refine ⟨hball, ?_⟩
    obtain ⟨-, -, -, -, -, -, h7⟩ := key _ hball
    have hE : (g q).2 ^ 2 = ε * (((q : E3) 0 - c) ^ 2 + (q : E3) 1 ^ 2 - ρ ^ 2) := by
      show ((q : E3) 2 / Real.sqrt _) ^ 2 = _
      rw [div_pow, Real.sq_sqrt h3.le, (mem_iff _).1 q.2, hprof]
      field_simp
    have hx : x (g q) = (q : E3) 0 := by
      have : ρ ^ 2 + ε * (g q).2 ^ 2 - (g q).1 ^ 2 = (σ * ((q : E3) 0 - c)) ^ 2 := by
        rw [hE, mul_pow, hσ]
        show ρ ^ 2 + _ - (q : E3) 1 ^ 2 = _
        linear_combination (((q : E3) 0 - c) ^ 2 + (q : E3) 1 ^ 2 - ρ ^ 2) * hε
      show c + σ * Real.sqrt _ = _
      rw [this, Real.sqrt_sq h2.le, ← mul_assoc, ← sq, hσ]
      ring
    apply eq_of_coord <;> rw [h7]
    · exact hx
    · rfl
    · show (q : E3) 2 / Real.sqrt _ * Real.sqrt (G (x (g q)) ((q : E3) 1)) = _
      rw [hx]
      field_simp
  have hball : ∀ p, planeShrink δ p ∈ Metric.ball (0 : ℝ × ℝ) δ := planeShrink_mem_ball hδ
  have hsh := isOpenEmbedding_planeShrink hδ
  let φ : ℝ × ℝ → standard 2 := f ∘ planeShrink δ
  have hcontf : ContinuousOn f (Metric.ball (0 : ℝ × ℝ) δ) := by
    rw [continuousOn_iff_continuous_domRestrict, Topology.IsInducing.subtypeVal.continuous_iff]
    have hxc : Continuous x := by fun_prop
    have hF : Continuous fun p : ℝ × ℝ =>
        (!₂[x p, p.1, p.2 * Real.sqrt (G (x p) p.1)] : E3) :=
      continuous_vec3 hxc continuous_fst
        (continuous_snd.mul (hG.comp (hxc.prodMk continuous_fst)).sqrt)
    exact (hF.comp continuous_subtype_val).congr fun p => ((key p.1 p.2).2.2.2.2.2.2).symm
  have hcont : Continuous φ := hcontf.comp_continuous hsh.continuous hball
  have hinj : Function.Injective φ := fun p p' h => hsh.injective (by
    rw [← (hgf _ (hball p)).1, ← (hgf _ (hball p')).1]
    exact congrArg g h)
  have hgc : ContinuousOn g W :=
    ((hc 1).continuousOn).prodMk ((hc 2).continuousOn.div hGq.sqrt.continuousOn
      fun q hq => (Real.sqrt_pos.2 hq.2.2.1).ne')
  have hopen : IsOpenMap φ := fun U hU => by
    have himg : φ '' U = W ∩ g ⁻¹' (planeShrink δ '' U) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(hgf _ (hball p)).2, ⟨p, hp, (hgf _ (hball p)).1.symm⟩⟩
      · rintro ⟨hq, p, hp, hpg⟩
        exact ⟨p, hp, by show f _ = q; rw [hpg, (hfg q hq).2]⟩
    rw [himg]
    exact hgc.isOpen_inter_preimage hWopen (hsh.isOpenMap U hU)
  have h0 : planeShrink δ (0, 0) = 0 := planeShrink_zero δ
  have hcentre : (φ (0, 0) : E3) = !₂[c + σ * ρ, 0, 0] := by
    show (f (planeShrink δ (0, 0)) : E3) = _
    rw [(key _ (hball _)).2.2.2.2.2.2, h0]
    have : x 0 = c + σ * ρ := by
      show c + σ * Real.sqrt (ρ ^ 2 + ε * (0 : ℝ) ^ 2 - (0 : ℝ) ^ 2) = _
      norm_num [Real.sqrt_sq hρ.le]
    simp [this]
  have hpre : ∀ p, (φ p ∈ a ↔ (planeShrink δ p).2 = 0) ∧
      (φ p ∈ b ↔ (planeShrink δ p).1 = 0) := by
    intro p
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := key _ (hball p)
    change (φ p : E3) = _ at h7
    have e0 : (φ p : E3) 0 = x (planeShrink δ p) := by rw [h7]; rfl
    have e1 : (φ p : E3) 1 = (planeShrink δ p).1 := by rw [h7]; rfl
    have e2 : (φ p : E3) 2 = (planeShrink δ p).2 *
        Real.sqrt (G (x (planeShrink δ p)) (planeShrink δ p).1) := by rw [h7]; rfl
    constructor
    · rw [ha (φ p) (by rwa [e1]) (by rwa [e0]) (by rwa [e0]) (by rwa [e0, e1]), e0, e1, e2]
      constructor
      · rintro ⟨h, -⟩
        exact (mul_eq_zero.1 h).resolve_right (Real.sqrt_pos.2 h5).ne'
      · intro h
        refine ⟨by rw [h, zero_mul], ?_⟩
        rw [h] at h6
        linear_combination ε * h6 - ((x (planeShrink δ p) - c) ^ 2 +
          (planeShrink δ p).1 ^ 2 - ρ ^ 2) * hε
    · rw [hb (φ p) (by rwa [e1]) (by rwa [e0]) (by rwa [e0]) (by rwa [e0])
        (by rw [e0, e1, h6]; exact sq_nonneg _), e1]
  refine ⟨φ, .of_continuous_injective_isOpenMap hcont hinj hopen, ?_, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨hqa, hqb⟩
      obtain ⟨e0, e1, e2⟩ := hab q hqa hqb
      refine eq_of_coord ?_ ?_ ?_ <;> rw [hcentre]
      · exact e0
      · exact e1
      · exact e2
    · rintro rfl
      exact ⟨(hpre _).1.2 (by rw [h0]; rfl), (hpre _).2.2 (by rw [h0]; rfl)⟩
  · ext p
    exact (hpre p).1.trans (planeShrink_snd_eq_zero hδ p)
  · ext p
    exact (hpre p).2.trans (planeShrink_fst_eq_zero hδ p)

/-! ### Ovals -/

/-- The oval over `[c - r, c + r]` is a smooth loop, when the profile on the axis is
`r² - (x - c)²` times a factor positive on the interval. -/
theorem isSmoothLoop_oval {c r : ℝ} (hr : 0 < r) {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R)
    (hprof : ∀ x : ℝ, (1 - x ^ 2) * (((x + 1 / 2) ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 - 1 / 36)) =
      (r ^ 2 - (x - c) ^ 2) * R x)
    (hpos : ∀ x, c - r ≤ x → x ≤ c + r → 0 < R x) :
    IsSmoothLoop (𝓡 2) (oval (c - r) (c + r)) := by
  have hR' : ∀ t, 0 < R (c + r * Real.cos t) := fun t =>
    hpos _ (by nlinarith [Real.neg_one_le_cos t])
        (add_le_add le_rfl (mul_le_of_le_one_right hr.le (Real.cos_le_one t)))
  let x : ℝ → ℝ := fun t => c + r * Real.cos t
  let z : ℝ → ℝ := fun t => r * Real.sin t * Real.sqrt (R (x t))
  let F : ℝ → E3 := fun t => !₂[x t, 0, z t]
  have hmem : ∀ t, F t ∈ standard 2 := fun t => by
    rw [mem_iff]
    show (r * Real.sin t * Real.sqrt (R (x t))) ^ 2 = (1 - x t ^ 2 - (0 : ℝ) ^ 2) *
      (((x t + 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36) * ((x t - 1 / 2) ^ 2 + (0 : ℝ) ^ 2 - 1 / 36))
    rw [mul_pow, Real.sq_sqrt (hR' t).le]
    linear_combination -(hprof (x t)) + r ^ 2 * R (x t) * Real.sin_sq_add_cos_sq t
  let γ : ℝ → standard 2 := fun t => ⟨F t, hmem t⟩
  have hx : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
  have hz : ContDiff ℝ ∞ z :=
    (contDiff_const.mul Real.contDiff_sin).mul ((hR.comp hx).sqrt fun t => (hR' t).ne')
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact hx
    · exact contDiff_const
    · exact hz
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ := contMDiff_standard_of_comp_val 2 hF.contMDiff
  have hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0 := by
    intro t h0
    have hc := mfderiv_comp t
      ((contMDiff_standard_val 2).mdifferentiableAt (x := γ t) (by simp))
      (hsm.mdifferentiableAt (x := t) (by simp))
    rw [h0, ContinuousLinearMap.comp_zero] at hc
    have hF0 : fderiv ℝ F t = 0 := by
      rw [← mfderiv_eq_fderiv]
      exact hc
    have hdF := (hF.differentiable (by simp) t).hasFDerivAt
    rw [hF0] at hdF
    have hx0 : HasDerivAt x 0 t := by
      have h := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp t hdF)).hasDerivAt
      simp at h
      exact h
    have hz0 : HasDerivAt z 0 t := by
      have h := (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp t hdF)).hasDerivAt
      simp at h
      exact h
    have hsin : Real.sin t = 0 := by
      have := hx0.unique (((Real.hasDerivAt_cos t).const_mul r).const_add c)
      simpa [hr.ne'] using this
    have hsq : HasDerivAt (fun t => Real.sqrt (R (x t))) (deriv (fun t => Real.sqrt (R (x t))) t) t :=
      (((hR.comp hx).sqrt fun t => (hR' t).ne').differentiable (by simp) t).hasDerivAt
    have := hz0.unique (((Real.hasDerivAt_sin t).const_mul r).mul hsq)
    rw [hsin] at this
    have hcos : Real.cos t ≠ 0 := fun h => by
      simpa [h, hsin] using Real.sin_sq_add_cos_sq t
    simp [hr.ne', hcos] at this
    exact (Real.sqrt_pos.2 (hR' t)).ne' this
  have hper : Function.Periodic γ (2 * Real.pi) := fun t =>
    Subtype.ext (by simp [γ, F, x, z])
  have hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro s t h
    have h0 : x s = x t := congrArg (fun q : standard 2 => (q : E3) 0) h
    have h2 : z s = z t := congrArg (fun q : standard 2 => (q : E3) 2) h
    have hcos : Real.cos s = Real.cos t := by simpa [x, hr.ne'] using h0
    have hsin : Real.sin s = Real.sin t := by
      have : z s = r * Real.sin s * Real.sqrt (R (x t)) := by simp only [z, h0]
      rw [h2] at this
      simp [z, hr.ne'] at this
      exact (this.resolve_right (Real.sqrt_pos.2 (hR' t)).ne').symm
    have he : Circle.exp s = Circle.exp t := Circle.ext (Complex.ext
      (by simpa [Complex.exp_ofReal_mul_I_re] using hcos)
      (by simpa [Complex.exp_ofReal_mul_I_im] using hsin))
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
    exact ⟨k, sub_eq_iff_eq_add'.2 hk⟩
  have hrange : range γ = oval (c - r) (c + r) := by
    ext q
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨rfl, ?_, ?_⟩
      · show c - r ≤ c + r * Real.cos t
        nlinarith [Real.neg_one_le_cos t]
      · show c + r * Real.cos t ≤ c + r
        exact add_le_add le_rfl (mul_le_of_le_one_right hr.le (Real.cos_le_one t))
    · rintro ⟨h1, hlo, hhi⟩
      have hRq := hpos _ hlo hhi
      have hs := Real.sqrt_pos.2 hRq
      have heq := (mem_iff _).1 q.2
      rw [h1] at heq
      obtain ⟨t, hc, hs'⟩ := exists_circle (u := ((q : E3) 0 - c) / r)
        (v := (q : E3) 2 / (r * Real.sqrt (R ((q : E3) 0)))) (by
          rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hRq.le]
          field_simp
          linear_combination heq + hprof ((q : E3) 0))
      have hxt : x t = (q : E3) 0 := by simp only [x, hc]; field_simp; exact add_sub_cancel _ _
      refine ⟨t, eq_of_coord hxt h1.symm ?_⟩
      show r * Real.sin t * Real.sqrt (R (x t)) = _
      rw [hxt, hs']
      field_simp
  exact hrange ▸ isSmoothLoop_range_of_periodic hsm hper hd hinj

/-! ### The seams -/

/-- The three seams are pairwise disjoint. -/
theorem pairwise_disjoint_seam : Pairwise fun i j => Disjoint (seam i) (seam j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    exact disjoint_range_outerLoop_holeLoop _ | exact (disjoint_range_outerLoop_holeLoop _).symm |
    exact disjoint_range_holeLoop (by decide)

/-- The outer seam is a smooth loop. -/
theorem isSmoothLoop_outer : IsSmoothLoop (𝓡 2) (range outerLoop) := by
  have hF : ContDiff ℝ ∞ fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : E3) := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
    · exact contDiff_const
  have hcoe : ∀ t : ℝ, ((outerLoop (Circle.exp t) : standard 2) : E3) =
      !₂[Real.cos t, Real.sin t, 0] := fun t => by
    show outerParam (Circle.exp t) = _
    simp [outerParam, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t => outerLoop (Circle.exp t) :=
    contMDiff_standard_of_comp_val 2 (by simpa only [hcoe] using hF.contMDiff)
  have h := isSmoothLoop_range_of_periodic hsm (Circle.periodic_exp.comp outerLoop) (fun t h0 => by
    have hc := mfderiv_comp t
      ((contMDiff_standard_val 2).mdifferentiableAt (x := outerLoop (Circle.exp t)) (by simp))
      (hsm.mdifferentiableAt (x := t) (by simp))
    rw [h0, ContinuousLinearMap.comp_zero] at hc
    have hF0 : fderiv ℝ (fun t : ℝ => (!₂[Real.cos t, Real.sin t, 0] : E3)) t = 0 := by
      rw [← mfderiv_eq_fderiv, ← funext hcoe]
      exact hc
    have hdF := (hF.differentiable (by simp) t).hasFDerivAt
    rw [hF0] at hdF
    have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp t hdF)).hasDerivAt
    have h2 := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp t hdF)).hasDerivAt
    have e1 := h1.unique (Real.hasDerivAt_cos t)
    have e2 := h2.unique (Real.hasDerivAt_sin t)
    simp at e1 e2
    simpa [e1, ← e2] using Real.sin_sq_add_cos_sq t) fun s t hst => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (outerLoop_injective hst)
      exact ⟨k, by linarith⟩
  rwa [show range (fun t => outerLoop (Circle.exp t)) = range outerLoop from
    (Circle.exp_surjective.range_comp outerLoop)] at h

/-- Every point of a seam is in the closure of the upper and of the lower sheet. -/
theorem mem_closure_sheets {k : Fin 3} {q : standard 2} (hq : q ∈ seam k) :
    q ∈ closure {q : standard 2 | 0 < (q : E3) 2} ∧
      q ∈ closure {q : standard 2 | (q : E3) 2 < 0} := by
  -- a ray in the plane from the point of the seam into the region under the sheets
  have hray : (q : E3) 2 = 0 ∧ ∃ v : ℂ, ∀ t : ℝ, 0 < t → t < 1 →
      0 < prof (Surface.GenusTwo.proj q + t • v) := by
    have key : ∀ i : Fin 2, q ∈ range (holeLoop 2 i) → (q : E3) 2 = 0 ∧ ∃ v : ℂ, ∀ t : ℝ,
        0 < t → t < 1 → 0 < prof (Surface.GenusTwo.proj q + t • v) := by
      intro i h
      obtain ⟨h2, he⟩ := (mem_range_holeLoop_iff i q).1 h
      refine ⟨h2, ⟨(q : E3) 0 - holeCentre 2 i, (q : E3) 1⟩, fun t h0 h1 => ?_⟩
      have hx : |(q : E3) 0 - holeCentre 2 i| ≤ 1 / 6 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((q : E3) 1)]
      rw [abs_le] at hx
      simp only [prof, Surface.GenusTwo.proj, Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [holeCentre_zero] at he hx ⊢
        refine mul_pos ?_ (mul_pos ?_ ?_) <;> nlinarith [mul_pos h0 (sub_pos.2 h1)]
      · rw [holeCentre_one] at he hx ⊢
        refine mul_pos ?_ (mul_pos ?_ ?_) <;> nlinarith [mul_pos h0 (sub_pos.2 h1)]
    fin_cases k
    · obtain ⟨h2, he⟩ := (mem_range_outerLoop_iff q).1 hq
      refine ⟨h2, (1 / 8 : ℝ) • -Surface.GenusTwo.proj q, fun t h0 h1 => ?_⟩
      have hx : |(q : E3) 0| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((q : E3) 1)]
      rw [abs_le] at hx
      simp only [prof, Surface.GenusTwo.proj, Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, Complex.neg_re, Complex.neg_im, smul_eq_mul]
      refine mul_pos ?_ (mul_pos ?_ ?_) <;> nlinarith [mul_pos h0 (sub_pos.2 h1)]
    · exact key 0 hq
    · exact key 1 hq
  obtain ⟨h0, v, hv⟩ := hray
  have hE : ∀ s : ℝ, s ^ 2 = 1 → q ∈ closure {q : standard 2 | 0 < s * (q : E3) 2} := by
    intro s hs
    have hmem : ∀ t : ℝ, t ∈ Ico (0 : ℝ) 1 → 0 ≤ prof (Surface.GenusTwo.proj q + t • v) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [zero_smul, add_zero, ← sq_height]
        exact sq_nonneg _
      · exact (hv t ht0 ht.2).le
    let path : ℝ → standard 2 := fun t =>
      toSurface (sheetPt s) (Surface.GenusTwo.proj q + t • v)
    have hcont : ContinuousOn path (Ico 0 1) :=
      (continuousOn_toSurface (E := {w | 0 ≤ prof w}) (continuous_sheetPt s).continuousOn
        fun w hw => sheetPt_mem hs hw).comp (by fun_prop) hmem
    have hstart : path 0 = q := by
      refine Subtype.ext ?_
      show (toSurface (sheetPt s) _ : E3) = _
      rw [coe_toSurface (sheetPt_mem hs (hmem 0 ⟨le_rfl, one_pos⟩)), zero_smul, add_zero]
      refine PiLp.ext fun k => ?_
      fin_cases k
      · rfl
      · rfl
      · show s * Real.sqrt (prof (Surface.GenusTwo.proj q)) = (q : E3) 2
        rw [← sq_height, h0]
        simp
    rw [← hstart]
    refine ((hcont 0 ⟨le_rfl, one_pos⟩).mono Ioo_subset_Ico_self).mem_closure ?_ fun t ht => ?_
    · rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨le_rfl, zero_le_one⟩
    · show 0 < s * (path t : E3) 2
      rw [show (path t : E3) = sheetPt s _ from
        coe_toSurface (sheetPt_mem hs (hv t ht.1 ht.2).le)]
      show 0 < s * (s * Real.sqrt _)
      rw [← mul_assoc, ← sq, hs, one_mul]
      exact Real.sqrt_pos.2 (hv t ht.1 ht.2)
  constructor
  · simpa using hE 1 (one_pow 2)
  · simpa using hE (-1) (by norm_num)

/-- A seam does not separate the surface. -/
theorem isConnected_compl_seam (k : Fin 3) : IsConnected (seam k)ᶜ := by
  let U : Set (standard 2) := {q | 0 < (q : E3) 2}
  let V : Set (standard 2) := {q | (q : E3) 2 < 0}
  have hconn : ∀ {W : Set (standard 2)}, (W ≃ₜ {w : ℂ | 0 < prof w}) → IsConnected W := by
    intro W e
    have : ConnectedSpace {w : ℂ | 0 < prof w} :=
      isConnected_iff_connectedSpace.1 isConnected_setOf_prof_pos
    exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
  let R : Set (standard 2) := ⋃ j ∈ ({j | j ≠ k} : Set (Fin 3)), seam j
  have hR : ∀ q ∈ R, q ∈ closure U ∧ q ∈ closure V := fun q hq => by
    obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hq
    exact mem_closure_sheets hj
  have hne : R.Nonempty := by
    have : ∀ k : Fin 3, ∃ j, j ≠ k := by decide
    obtain ⟨j, hj⟩ := this k
    have hs : (seam j).Nonempty := by fin_cases j <;> exact range_nonempty _
    exact hs.mono (subset_biUnion_of_mem (u := seam) hj)
  have hzero : ∀ j, ∀ q ∈ seam j, (q : E3) 2 = 0 := fun j q hq => by
    fin_cases j <;> obtain ⟨z, rfl⟩ := hq <;> rfl
  have heq : (seam k)ᶜ = (U ∪ R) ∪ (V ∪ R) := by
    ext q
    constructor
    · intro hq
      rcases lt_trichotomy ((q : E3) 2) 0 with h | h | h
      · exact .inr (.inl h)
      · have h' : prof (Surface.GenusTwo.proj q) = 0 := by rw [← sq_height, h]; norm_num
        have : ∃ j, q ∈ seam j := by
          simp only [prof, Surface.GenusTwo.proj, mul_eq_zero] at h'
          rcases h' with h' | h' | h'
          · exact ⟨0, (mem_range_outerLoop_iff q).2 ⟨h, by linarith⟩⟩
          · exact ⟨1, (mem_range_holeLoop_iff 0 q).2
              ⟨h, by rw [holeCentre_zero]; linear_combination h'⟩⟩
          · exact ⟨2, (mem_range_holeLoop_iff 1 q).2
              ⟨h, by rw [holeCentre_one]; linear_combination h'⟩⟩
        obtain ⟨j, hj⟩ := this
        exact .inl (.inr (mem_iUnion₂.2 ⟨j, fun e => hq (e ▸ hj), hj⟩))
      · exact .inl (.inl h)
    · rintro ((h | h) | (h | h)) hk
      · exact (ne_of_gt h) (hzero k q hk)
      · obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 h
        exact (pairwise_disjoint_seam hj).notMem_of_mem_left hj' hk
      · exact (ne_of_lt h) (hzero k q hk)
      · obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 h
        exact (pairwise_disjoint_seam hj).notMem_of_mem_left hj' hk
  rw [heq]
  refine IsConnected.union ?_
    ((hconn upperSheet).subset_closure subset_union_left
      (union_subset subset_closure fun q hq => (hR q hq).1))
    ((hconn (lowerSheet.trans upperSheet)).subset_closure subset_union_left
      (union_subset subset_closure fun q hq => (hR q hq).2))
  exact hne.mono fun q hq => ⟨.inr hq, .inr hq⟩

/-- The six curves are smooth loops. -/
theorem isSmoothLoop_standardLoops (l : Loop) : IsSmoothLoop (𝓡 2) (standardLoops l) := by
  rcases l with k | k
  · fin_cases k
    exacts [isSmoothLoop_outer, isSmoothLoop_range_holeLoop 2 0, isSmoothLoop_range_holeLoop 2 1]
  · revert k
    intro k
    fin_cases k
    · show IsSmoothLoop (𝓡 2) (oval (-1 / 3) (1 / 3))
      rw [show (-1 / 3 : ℝ) = 0 - 1 / 3 by norm_num,
        show oval (0 - 1 / 3) (1 / 3) = oval (0 - 1 / 3) (0 + 1 / 3) by norm_num]
      exact isSmoothLoop_oval (by norm_num)
        (R := fun x => (1 - x ^ 2) * (4 / 9 - x ^ 2)) (by fun_prop) (fun x => by ring)
        fun x h1 h2 => mul_pos (by nlinarith) (by nlinarith)
    · show IsSmoothLoop (𝓡 2) (oval (2 / 3) 1)
      rw [show oval (2 / 3) 1 = oval (5 / 6 - 1 / 6) (5 / 6 + 1 / 6) by norm_num]
      exact isSmoothLoop_oval (by norm_num)
        (R := fun x => (1 + x) * (x ^ 2 - 1 / 9) * (x + 2 / 3)) (by fun_prop) (fun x => by ring)
        fun x h1 h2 => mul_pos (mul_pos (add_pos zero_lt_one (lt_of_lt_of_le (by norm_num) h1))
            (by nlinarith)) (by linarith)
    · show IsSmoothLoop (𝓡 2) (oval (-1) (-2 / 3))
      rw [show oval (-1) (-2 / 3) = oval (-5 / 6 - 1 / 6) (-5 / 6 + 1 / 6) by norm_num]
      exact isSmoothLoop_oval (by norm_num)
        (R := fun x => (1 - x) * (x ^ 2 - 1 / 9) * (2 / 3 - x)) (by fun_prop) (fun x => by ring)
        fun x h1 h2 => mul_pos (mul_pos (sub_pos.2 (h2.trans_lt (by norm_num))) (by nlinarith))
            (sub_pos.2 (h2.trans_lt (by norm_num)))

/-- The ovals are pairwise disjoint. -/
theorem pairwise_disjoint_oval :
    Pairwise fun i j => Disjoint (standardLoops (.B i)) (standardLoops (.B j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (rw [Set.disjoint_left]; rintro q ⟨-, h1, h2⟩ ⟨-, h3, h4⟩; linarith)

/-- The seams form a pants decomposition. -/
theorem isPantsDecomposition_seam :
    IsPantsDecomposition (range fun k => standardLoops (.A k)) := by
  have hseam : ∀ k, IsSimpleClosedCurve (seam k) ∧ ¬ IsContractibleCurve (seam k) := by
    intro k
    fin_cases k
    exacts [⟨isSimpleClosedCurve_range_outerLoop, not_isContractibleCurve_range_outerLoop⟩,
      ⟨isSimpleClosedCurve_range_holeLoop 0, not_isContractibleCurve_range_holeLoop 0⟩,
      ⟨isSimpleClosedCurve_range_holeLoop 1, not_isContractibleCurve_range_holeLoop 1⟩]
  have hiso : ∀ i j, i ≠ j → ¬ Knot.AmbientIsotopic (seam i) (seam j) := by
    intro i j hij
    have h01 : ¬ Knot.AmbientIsotopic (seam 0) (seam 1) :=
      not_ambientIsotopic_range_outerLoop_holeLoop 0
    have h02 : ¬ Knot.AmbientIsotopic (seam 0) (seam 2) :=
      not_ambientIsotopic_range_outerLoop_holeLoop 1
    have h12 : ¬ Knot.AmbientIsotopic (seam 1) (seam 2) :=
      not_ambientIsotopic_range_holeLoop (by decide)
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | assumption
      | exact fun h => h01 (Surface.CurveSystem.ambientIsotopic_symm h)
      | exact fun h => h02 (Surface.CurveSystem.ambientIsotopic_symm h)
      | exact fun h => h12 (Surface.CurveSystem.ambientIsotopic_symm h)
  refine ⟨⟨2, isOfType_of_homeomorph_standard (Homeomorph.refl _)⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro c ⟨k, rfl⟩
    exact hseam k
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hij' : i ≠ j := fun e => hij (by rw [e])
    exact ⟨pairwise_disjoint_seam hij', hiso i j hij'⟩
  · intro Q hQ hsub c hc
    by_contra hcP
    have hd : ∀ k, Disjoint c (seam k) ∧ ¬ Knot.AmbientIsotopic c (seam k) := fun k =>
      hQ.2 hc (hsub ⟨k, rfl⟩) fun e => hcP (e ▸ ⟨k, rfl⟩)
    rcases ambientIsotopic_seam_of_disjoint (hQ.1 c hc).1 (hQ.1 c hc).2 (hd 0).1
      (fun i => by fin_cases i; exacts [(hd 1).1, (hd 2).1]) with h | ⟨i, h⟩
    · exact (hd 0).2 h
    · fin_cases i
      exacts [(hd 1).2 h, (hd 2).2 h]

/-- An oval misses the seam of its index. -/
theorem disjoint_seam_oval (k : Fin 3) :
    Disjoint (standardLoops (.A k)) (standardLoops (.B k)) := by
  revert k
  intro k
  fin_cases k <;> rw [Set.disjoint_left]
  · intro q hq ⟨h1, h2, h3⟩
    obtain ⟨-, he⟩ := (mem_range_outerLoop_iff q).1 hq
    nlinarith
  · intro q hq ⟨h1, h2, h3⟩
    obtain ⟨-, he⟩ := (mem_range_holeLoop_iff 0 q).1 hq
    rw [holeCentre_zero, h1] at he
    nlinarith
  · intro q hq ⟨h1, h2, h3⟩
    obtain ⟨-, he⟩ := (mem_range_holeLoop_iff 1 q).1 hq
    rw [holeCentre_one, h1] at he
    nlinarith

/-- An oval crosses each of the other two seams once. -/
theorem crossOnce_seam_oval (i k : Fin 3) (hik : i ≠ k) :
    CrossOnce (standardLoops (.A i)) (standardLoops (.B k)) := by
  revert i k
  intro i k hik
  fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | skip
  · show CrossOnce (range outerLoop) (oval (2 / 3) 1)
    refine crossOnce_of_axis_chart (c := 0) (σ := 1) (ρ := 1) (ε := -1) (δ := 1 / 24)
      (G := fun x y => ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (fun x y => by ring) (fun x y hy h1 h2 h3 => ?_) (fun q _ _ _ _ => ?_)
      (fun q hy h1 h2 h3 h4 => ?_) (fun q hq hq' => ?_)
    · have : y ^ 2 < 1 / 576 := by nlinarith [abs_lt.1 hy]
      refine mul_pos ?_ ?_ <;> nlinarith
    · rw [mem_range_outerLoop_iff q]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linear_combination h'⟩
    · constructor
      · exact fun h => h.1
      · intro h
        rw [h] at h4
        exact ⟨h, by nlinarith, by nlinarith⟩
    · obtain ⟨hz, he⟩ := (mem_range_outerLoop_iff q).1 hq
      obtain ⟨h, h', h''⟩ := hq'
      rw [h] at he
      exact ⟨by nlinarith, h, hz⟩
  · show CrossOnce (range outerLoop) (oval (-1) (-2 / 3))
    refine crossOnce_of_axis_chart (c := 0) (σ := -1) (ρ := 1) (ε := -1) (δ := 1 / 24)
      (G := fun x y => ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (fun x y => by ring) (fun x y hy h1 h2 h3 => ?_) (fun q _ _ _ _ => ?_)
      (fun q hy h1 h2 h3 h4 => ?_) (fun q hq hq' => ?_)
    · have : y ^ 2 < 1 / 576 := by nlinarith [abs_lt.1 hy]
      refine mul_pos ?_ ?_ <;> nlinarith
    · rw [mem_range_outerLoop_iff q]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linear_combination h'⟩
    · constructor
      · exact fun h => h.1
      · intro h
        rw [h] at h4
        exact ⟨h, by nlinarith, by nlinarith⟩
    · obtain ⟨hz, he⟩ := (mem_range_outerLoop_iff q).1 hq
      obtain ⟨h, h', h''⟩ := hq'
      rw [h] at he
      exact ⟨by nlinarith, h, hz⟩
  · show CrossOnce (range (holeLoop 2 0)) (oval (-1 / 3) (1 / 3))
    refine crossOnce_of_axis_chart (c := (-1 / 2)) (σ := 1) (ρ := (1 / 6)) (ε := 1) (δ := 1 / 24)
      (G := fun x y => (1 - x ^ 2 - y ^ 2) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (fun x y => by ring) (fun x y hy h1 h2 h3 => ?_) (fun q _ _ _ _ => ?_)
      (fun q hy h1 h2 h3 h4 => ?_) (fun q hq hq' => ?_)
    · have : y ^ 2 < 1 / 576 := by nlinarith [abs_lt.1 hy]
      refine mul_pos ?_ ?_ <;> nlinarith
    · rw [mem_range_holeLoop_iff 0 q, holeCentre_zero]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linear_combination h'⟩
    · constructor
      · exact fun h => h.1
      · intro h
        rw [h] at h4
        exact ⟨h, by nlinarith, by nlinarith⟩
    · obtain ⟨hz, he⟩ := (mem_range_holeLoop_iff 0 q).1 hq
      obtain ⟨h, h', h''⟩ := hq'
      rw [holeCentre_zero, h] at he
      exact ⟨by nlinarith, h, hz⟩
  · show CrossOnce (range (holeLoop 2 0)) (oval (-1) (-2 / 3))
    refine crossOnce_of_axis_chart (c := (-1 / 2)) (σ := -1) (ρ := (1 / 6)) (ε := 1) (δ := 1 / 24)
      (G := fun x y => (1 - x ^ 2 - y ^ 2) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (fun x y => by ring) (fun x y hy h1 h2 h3 => ?_) (fun q _ _ _ _ => ?_)
      (fun q hy h1 h2 h3 h4 => ?_) (fun q hq hq' => ?_)
    · have : y ^ 2 < 1 / 576 := by nlinarith [abs_lt.1 hy]
      refine mul_pos ?_ ?_ <;> nlinarith
    · rw [mem_range_holeLoop_iff 0 q, holeCentre_zero]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linear_combination h'⟩
    · constructor
      · exact fun h => h.1
      · intro h
        rw [h] at h4
        exact ⟨h, by nlinarith, by nlinarith⟩
    · obtain ⟨hz, he⟩ := (mem_range_holeLoop_iff 0 q).1 hq
      obtain ⟨h, h', h''⟩ := hq'
      rw [holeCentre_zero, h] at he
      exact ⟨by nlinarith, h, hz⟩
  · show CrossOnce (range (holeLoop 2 1)) (oval (-1 / 3) (1 / 3))
    refine crossOnce_of_axis_chart (c := (1 / 2)) (σ := -1) (ρ := (1 / 6)) (ε := 1) (δ := 1 / 24)
      (G := fun x y => (1 - x ^ 2 - y ^ 2) * ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (fun x y => by ring) (fun x y hy h1 h2 h3 => ?_) (fun q _ _ _ _ => ?_)
      (fun q hy h1 h2 h3 h4 => ?_) (fun q hq hq' => ?_)
    · have : y ^ 2 < 1 / 576 := by nlinarith [abs_lt.1 hy]
      refine mul_pos ?_ ?_ <;> nlinarith
    · rw [mem_range_holeLoop_iff 1 q, holeCentre_one]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linear_combination h'⟩
    · constructor
      · exact fun h => h.1
      · intro h
        rw [h] at h4
        exact ⟨h, by nlinarith, by nlinarith⟩
    · obtain ⟨hz, he⟩ := (mem_range_holeLoop_iff 1 q).1 hq
      obtain ⟨h, h', h''⟩ := hq'
      rw [holeCentre_one, h] at he
      exact ⟨by nlinarith, h, hz⟩
  · show CrossOnce (range (holeLoop 2 1)) (oval (2 / 3) 1)
    refine crossOnce_of_axis_chart (c := (1 / 2)) (σ := 1) (ρ := (1 / 6)) (ε := 1) (δ := 1 / 24)
      (G := fun x y => (1 - x ^ 2 - y ^ 2) * ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (fun x y => by ring) (fun x y hy h1 h2 h3 => ?_) (fun q _ _ _ _ => ?_)
      (fun q hy h1 h2 h3 h4 => ?_) (fun q hq hq' => ?_)
    · have : y ^ 2 < 1 / 576 := by nlinarith [abs_lt.1 hy]
      refine mul_pos ?_ ?_ <;> nlinarith
    · rw [mem_range_holeLoop_iff 1 q, holeCentre_one]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linear_combination h'⟩
    · constructor
      · exact fun h => h.1
      · intro h
        rw [h] at h4
        exact ⟨h, by nlinarith, by nlinarith⟩
    · obtain ⟨hz, he⟩ := (mem_range_holeLoop_iff 1 q).1 hq
      obtain ⟨h, h', h''⟩ := hq'
      rw [holeCentre_one, h] at he
      exact ⟨by nlinarith, h, hz⟩

end StandardSurface

end FurtherProofs.DInvariant.GenusTwoDAHA

end
