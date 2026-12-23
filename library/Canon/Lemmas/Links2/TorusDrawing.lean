/-
Framed links drawn on a torus with one crossing.
-/
import Canon.Knot.Framed
import Canon.Lemmas.Links2.SkeinPicture
import Canon.Lemmas.Skein.HopfTriple

/-!
# Framed links drawn on a torus

A curve in a plane with two periods is carried to a torus in `ℝ³`, framed by the normal of the
torus.  A meridian and an equator that cross once give a Hopf link or, with the heights exchanged,
an unlink; the smoothing of the crossing gives an unknot.

## Main definitions

* `Published2.TorusDrawing.torusLink`: the framed link drawn by given curves.
* `Published2.TorusDrawing.crossingLink s`: the link of a meridian and an equator.
* `Published2.TorusDrawing.smoothingLink`: the unknot that arises from it.
-/

open Set Skein Skein.TorusChart Skein.HopfTriple
open scoped Topology ContDiff

noncomputable section

namespace Published2.TorusDrawing

variable {n : ℕ}

/-- Curves in a plane with two periods. -/
structure IsDrawing (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (c i)
  periodic : ∀ i, ∃ a b : ℤ, ∀ t, c i (t + 1) = c i t + !₂[10 * (a : ℝ), 10 * (b : ℝ), 0]
  injective : ∀ i j s t, torusChart (c i s) = torusChart (c j t) → i = j ∧ ∃ k : ℤ, t = s + k
  linearIndependent : ∀ i t, LinearIndependent ℝ ![deriv (c i) t, Homfly.vertical]

/-- The chart of the torus has two periods. -/
theorem torusChart_add (p : EuclideanSpace ℝ (Fin 3)) (a b : ℤ) :
    torusChart (p + !₂[10 * (a : ℝ), 10 * (b : ℝ), 0]) = torusChart p :=
  torusChart_eq_of_lattice (m := a) (n := b) (by simp) (by simp) (by simp)

/-- So does its derivative. -/
theorem fderiv_torusChart_add (p : EuclideanSpace ℝ (Fin 3)) (a b : ℤ) :
    fderiv ℝ torusChart (p + !₂[10 * (a : ℝ), 10 * (b : ℝ), 0]) = fderiv ℝ torusChart p := by
  rw [← fderiv_comp_add_right]
  congr 1
  exact funext fun q => torusChart_add q a b

/-- The velocity of a curve drawn on the torus. -/
theorem hasDerivAt_torusChart {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    HasDerivAt (fun t => torusChart (γ (t / (2 * Real.pi))))
      (fderiv ℝ torusChart (γ (t / (2 * Real.pi)))
        ((2 * Real.pi)⁻¹ • deriv γ (t / (2 * Real.pi)))) t := by
  have h1 : HasDerivAt (fun t : ℝ => t / (2 * Real.pi)) (2 * Real.pi)⁻¹ t := by
    simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
  exact (differentiableAt_torusChart _).hasFDerivAt.comp_hasDerivAt t
    ((hγ.differentiable (by simp) _).hasDerivAt.scomp t h1)

/-- The framed link drawn on the torus by curves in a plane with two periods. -/
def torusLink (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (h : IsDrawing c) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n where
  toFun i t := torusChart (c i (t / (2 * Real.pi)))
  contMDiff' i :=
    (contDiff_torusChart.comp ((h.contDiff i).comp (contDiff_id.div_const _))).contMDiff
  periodic' i t := by
    obtain ⟨a, b, hab⟩ := h.periodic i
    simp only [add_div, div_self Real.two_pi_pos.ne', hab, torusChart_add]
  mfderiv_ne_zero' i t h0 := by
    have h1 := (hasDerivAt_torusChart (h.contDiff i) t).deriv
    rw [mfderiv_eq_fderiv] at h0
    rw [← fderiv_apply_one_eq_deriv, h0] at h1
    have h2 := injective_fderiv_torusChart _ (h1.symm.trans (map_zero _).symm)
    have h3 := (h.linearIndependent i (t / (2 * Real.pi))).ne_zero 0
    exact h3 ((smul_eq_zero.1 h2).resolve_left (inv_ne_zero Real.two_pi_pos.ne'))
  injective' i j s t hst := by
    obtain ⟨hij, k, hk⟩ := h.injective i j _ _ hst
    refine ⟨hij, -k, ?_⟩
    have := Real.two_pi_pos.ne'
    field_simp at hk
    push_cast
    linarith
  framing i t := fderiv ℝ torusChart (c i (t / (2 * Real.pi))) Homfly.vertical
  contDiff_framing' i := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ torusChart) := contDiff_torusChart.fderiv_right (by simp)
    exact (h1.comp ((h.contDiff i).comp (contDiff_id.div_const _))).clm_apply contDiff_const
  periodic_framing' i t := by
    obtain ⟨a, b, hab⟩ := h.periodic i
    simp only [add_div, div_self Real.two_pi_pos.ne', hab, fderiv_torusChart_add]
  not_tangent' i t a h0 := by
    rw [(hasDerivAt_torusChart (h.contDiff i) t).deriv, ← map_smul] at h0
    have h1 := injective_fderiv_torusChart _ h0
    have h2 := LinearIndependent.pair_iff.1 (h.linearIndependent i (t / (2 * Real.pi)))
      (a * (2 * Real.pi)⁻¹) (-1) (by rw [h1, smul_smul]; module)
    norm_num at h2

/-- A meridian and the outer equator of the torus, moved apart where they meet. -/
def crossingCurves (s : ℤˣ) : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun t => !₂[10 * t, 0, (s : ℤ) * hillP t], fun t => !₂[0, 10 * t, -(s : ℤ) * hillP t]]

theorem contDiff_crossingCurves (s : ℤˣ) : ∀ i, ContDiff ℝ ∞ (crossingCurves s i) := by
  refine Fin.forall_fin_two.2 ⟨contDiff_euclidean.2 fun a => ?_, contDiff_euclidean.2 fun a => ?_⟩
  · fin_cases a
    exacts [contDiff_const.mul contDiff_id, contDiff_const, contDiff_const.mul contDiff_hillP]
  · fin_cases a
    exacts [contDiff_const, contDiff_const.mul contDiff_id, contDiff_const.mul contDiff_hillP]

theorem isDrawing_crossingCurves (s : ℤˣ) : IsDrawing (crossingCurves s) where
  contDiff := contDiff_crossingCurves s
  periodic := by
    refine Fin.forall_fin_two.2 ⟨⟨1, 0, fun t => ?_⟩, ⟨0, 1, fun t => ?_⟩⟩
    · ext a
      fin_cases a <;> simp [crossingCurves, mul_add, hillP_add_one]
    · ext a
      fin_cases a <;> simp [crossingCurves, mul_add, hillP_add_one]
  injective := by
    have key (u t : ℝ) : torusChart (crossingCurves s 0 u) ≠ torusChart (crossingCurves s 1 t) := by
      intro h
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h2⟩ := torusChart_eq_iff.1 h
      simp [crossingCurves] at ha hb h2
      have h3 : hillP u = 1 := by
        have : u = 0 + ((-a : ℤ) : ℝ) := by push_cast; linarith
        rw [this, hillP_add_int]
        simp [hillP]
      have h4 : hillP t = 1 := by
        rw [show t = 0 + (b : ℝ) by linarith, hillP_add_int]
        simp [hillP]
      rw [h3, h4] at h2
      rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num at h2
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun u t h => ⟨rfl, ?_⟩, fun u t h => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun u t h => ?_, fun u t h => ⟨rfl, ?_⟩⟩⟩
    · obtain ⟨⟨a, ha⟩, -, -⟩ := torusChart_eq_iff.1 h
      simp [crossingCurves] at ha
      exact ⟨a, by linarith⟩
    · exact absurd h (key u t)
    · exact absurd h.symm (key t u)
    · obtain ⟨-, ⟨b, hb⟩, -⟩ := torusChart_eq_iff.1 h
      simp [crossingCurves] at hb
      exact ⟨b, by linarith⟩
  linearIndependent := by
    refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · exact SkeinPicture.linearIndependent_vertical (contDiff_crossingCurves s 0) (c := 10) (d := 0)
        (by norm_num) (fun t => by simp [crossingCurves]) t
    · exact SkeinPicture.linearIndependent_vertical (contDiff_crossingCurves s 1) (c := 10) (d := 0)
        (by norm_num) (fun t => by simp [crossingCurves]) t

/-- A curve that winds once around the torus in each direction. -/
def smoothingCurves (_ : Fin 1) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  zeroCore (t, 0)

theorem isDrawing_smoothingCurves : IsDrawing smoothingCurves where
  contDiff _ := contDiff_zeroCore.comp (contDiff_id.prodMk contDiff_const)
  periodic _ := ⟨1, 1, fun t => by
    have h : 20 * (t + 1) + 5 = 20 * t + 5 + 20 := by ring
    ext a
    fin_cases a <;> simp [smoothingCurves, zeroCore, h, zig_add_twenty] <;> ring⟩
  injective i j s t h :=
    ⟨Subsingleton.elim i j, (torusChart_zeroCore_eq (by simp) (by simp) h).2⟩
  linearIndependent _ t := SkeinPicture.linearIndependent_vertical
    (contDiff_zeroCore.comp (contDiff_id.prodMk contDiff_const)) (c := 20) (d := 5) (by norm_num)
    (fun t => by simp; ring) t

/-- The Hopf link and the unlink of two components, which differ by a crossing change. -/
def crossingLink (s : ℤˣ) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2 :=
  torusLink (crossingCurves s) (isDrawing_crossingCurves s)

/-- The unknot that arises from them by smoothing the crossing. -/
def smoothingLink : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  torusLink smoothingCurves isDrawing_smoothingCurves

/-- The height of a string in the cube. -/
theorem mem_standardBall {x y z : ℝ} :
    !₂[x, y, z] ∈ Skein.standardBall ↔ |x| ≤ 3 ∧ |y| ≤ 3 ∧ |z| ≤ 3 := by
  simp [Skein.standardBall, Fin.forall_fin_succ]

/-- The part of a string of the smoothing in the cube. -/
theorem smoothingArc_mem {σ : ℝ} (hσ : |σ| = 1) (t : ℝ) :
    Homfly.smoothingArc σ t ∈ Skein.standardBall ↔ |t| ≤ 3 := by
  have h1 := Skein.abs_le_smoothAbs t
  have h2 : |t| ≤ 3 → Skein.smoothAbs t ≤ 3 := fun ht => by
    by_cases h : 3 / 2 ≤ |t|
    · rwa [Skein.smoothAbs_eq_abs_of_le h]
    · linarith [Skein.smoothAbs_le t]
  have h3 : |t| ≤ 3 ↔ -3 ≤ t ∧ t ≤ 3 := abs_le
  rw [Homfly.smoothingArc, mem_standardBall, abs_zero, abs_le, abs_le]
  rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
  all_goals
    constructor
    · rintro ⟨h4, h5, -⟩
      rw [abs_le] at h1
      exact h3.2 ⟨by linarith, by linarith⟩
    · intro ht
      have := h2 ht
      rw [abs_le] at ht h1
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by norm_num⟩

/-- The periodic hill vanishes away from the integers. -/
theorem hillP_eq_zero {y : ℝ} (h1 : 1 / 10 ≤ |y|) (h2 : |y| ≤ 9 / 10) : hillP y = 0 := by
  refine Real.smoothTransition_one_sub_mul_self_eq_zero ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  suffices h : 1 / 10 ≤ |y - round y| by linarith
  rcases eq_or_ne (round y) 0 with h0 | h0
  · simpa [h0] using h1
  · have h3 : (1 : ℝ) ≤ |(round y : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h4 := abs_sub_abs_le_abs_sub (round y : ℝ) y
    rw [abs_sub_comm] at h4
    linarith

/-- The two coordinate axes of the plane of the drawing. -/
def axes : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun x => !₂[x, 0, 0], fun x => !₂[0, x, 0]]

/-- Outside the ball the curves of the crossing are the axes. -/
theorem crossingCurves_outside (s : ℤˣ) (i : Fin 2) {t : ℝ}
    (h : torusChart (crossingCurves s i t) ∉ torusChart '' standardBall) :
    ∃ r : ℤ, 3 < |10 * (t - r)| ∧ |10 * (t - r)| ≤ 5 ∧
      ∀ᶠ u in 𝓝 t, ∀ s', crossingCurves s' i u = axes i (10 * u) := by
  have h5 : |10 * (t - round t)| ≤ 5 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    linarith [abs_sub_round t]
  have h3 : 3 < |10 * (t - round t)| := by
    by_contra! h3
    refine h ⟨crossingCurves s i (t - round t), ?_, ?_⟩
    · have h1 : |(s : ℤ) * hillP (t - round t)| ≤ 3 := by
        have h1 := hillP_nonneg (t - round t)
        have h2 : hillP (t - round t) ≤ 1 := Real.smoothTransition.le_one _
        rw [abs_mul, abs_of_nonneg h1]
        rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> linarith
      fin_cases i
      · exact mem_standardBall.2 ⟨h3, by norm_num, h1⟩
      · exact mem_standardBall.2 ⟨by norm_num, h3, by rwa [neg_mul, abs_neg]⟩
    · have h1 : hillP (t - round t) = hillP t := by
        have := hillP_add_int t (-round t)
        push_cast at this
        exact this
      fin_cases i
      · exact torusChart_eq_of_lattice (m := -round t) (n := 0) (by simp [crossingCurves]; ring)
          (by simp [crossingCurves]) (by simp [crossingCurves, h1])
      · exact torusChart_eq_of_lattice (m := 0) (n := -round t) (by simp [crossingCurves])
          (by simp [crossingCurves]; ring) (by simp [crossingCurves, h1])
  refine ⟨round t, h3, h5, ?_⟩
  have hc : Continuous fun u : ℝ => |10 * (u - round t)| := by fun_prop
  filter_upwards [(hc.tendsto t).eventually (lt_mem_nhds h3),
    (hc.tendsto t).eventually (gt_mem_nhds (h5.trans_lt (by norm_num : (5 : ℝ) < 9)))] with u h1 h2
  have h0 : hillP u = 0 := by
    have := hillP_add_int u (-round t)
    push_cast at this
    rw [← this]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h1 h2
    exact hillP_eq_zero (by rw [← sub_eq_add_neg]; linarith) (by rw [← sub_eq_add_neg]; linarith)
  intro s'
  fin_cases i <;> simp [crossingCurves, axes, h0]

/-- Away from its corner a string of the smoothing lies on the axes. -/
theorem smoothingArc_eq_axes (i : Fin 2) {e x : ℝ} (he : e = ![-1, 1] i * SignType.sign x)
    (hx : 3 / 2 ≤ |x|) : Homfly.smoothingArc e x = axes i x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [sign_neg h] at he
    rw [Homfly.smoothingArc, smoothAbs_eq_abs_of_le hx, abs_of_neg h, he]
    fin_cases i <;> simp [axes]
  · norm_num at hx
  · rw [sign_pos h] at he
    rw [Homfly.smoothingArc, smoothAbs_eq_abs_of_le hx, abs_of_pos h, he]
    fin_cases i <;> simp [axes]

/-- The curve of the smoothing, near the strings of the smoothing. -/
theorem smoothingCurves_apply (e : Fin 2) {x : ℝ} (hx : |x| ≤ 17 / 2) (k : ℤ) :
    smoothingCurves 0 ((x - 5 + 10 * (e : ℕ)) / 20 + k) =
      Homfly.smoothingArc (![1, -1] e) x + !₂[10 * (k : ℝ), 10 * ((k + (e : ℕ) : ℤ) : ℝ), 0] := by
  have h1 : 20 * ((x - 5 + 10 * (e : ℕ)) / 20 + k) + 5 = x + 10 * (e : ℕ) + 20 * k := by ring
  have h2 : zig x = smoothAbs x := zig_of_abs_le hx
  rw [smoothingCurves, zeroCore]
  simp only [h1, zig_add_int]
  fin_cases e
  · ext a
    fin_cases a <;> simp [Homfly.smoothingArc, h2] <;> ring
  · ext a
    fin_cases a <;> simp [Homfly.smoothingArc, h2, zig_add_ten] <;> ring

/-- Near the axes the curves of the crossing are the axes. -/
theorem crossingCurves_eq_axes (s : ℤˣ) (i : Fin 2) {v : ℝ} (h1 : 1 / 10 ≤ |v|)
    (h2 : |v| ≤ 9 / 10) : crossingCurves s i v = axes i (10 * v) := by
  fin_cases i <;> simp [crossingCurves, axes, hillP_eq_zero h1 h2]

/-- The string of the smoothing that lies on a given half of an axis. -/
theorem exists_string (i : Fin 2) {x : ℝ} (hx : 3 < |x|) :
    ∃ e : Fin 2, (![1, -1] e : ℝ) = ![-1, 1] i * SignType.sign x ∧
      (![1, -1] i : ℝ) = ![-1, 1] e * SignType.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · exact ⟨i, by fin_cases i <;> simp [sign_neg h], by fin_cases i <;> simp [sign_neg h]⟩
  · norm_num at hx
  · exact ⟨![1, 0] i, by fin_cases i <;> simp [sign_pos h], by fin_cases i <;> simp [sign_pos h]⟩

/-- A string of the smoothing lies on the same axis near a point outside the ball. -/
theorem eventually_smoothingArc {e : Fin 2} {i : Fin 2} {x : ℝ} (hx : 3 < |x|) (hx' : |x| ≤ 5)
    (h : (![1, -1] e : ℝ) = ![-1, 1] i * SignType.sign x) :
    ∀ᶠ y in 𝓝 x, 1 ≤ |y| ∧ |y| ≤ 17 / 2 ∧ Homfly.smoothingArc (![1, -1] e) y = axes i y := by
  have h1 : ∀ᶠ y in 𝓝 x, 3 < |y| := continuous_abs.tendsto x |>.eventually (lt_mem_nhds hx)
  have h2 : ∀ᶠ y in 𝓝 x, |y| < 17 / 2 :=
    continuous_abs.tendsto x |>.eventually (gt_mem_nhds (hx'.trans_lt (by norm_num)))
  have h3 : ∀ᶠ y in 𝓝 x, SignType.sign y = SignType.sign x := by
    rcases lt_trichotomy x 0 with h0 | rfl | h0
    · exact (gt_mem_nhds h0).mono fun y hy => by rw [sign_neg hy, sign_neg h0]
    · norm_num at hx
    · exact (lt_mem_nhds h0).mono fun y hy => by rw [sign_pos hy, sign_pos h0]
  filter_upwards [h1, h2, h3] with y h1 h2 h3
  exact ⟨by linarith, h2.le, smoothingArc_eq_axes i (by rw [h, h3]) (by linarith)⟩

end Published2.TorusDrawing
