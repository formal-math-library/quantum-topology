/-
Framed links which run along an arc beside a circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.SameCurves
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Polar
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Arcs beside a circle

In an exchange the component which moves may run along any arc of the plane along the circle,
a graph over the imaginary axis which passes the circle on one side, framed upright at its ends
and possibly lying in the plane in between.  All arcs which pass on one side give isotopic links,
the two sides the two links of the exchange.

## Main definitions

* `HandleCalculus.IsArc`: the arcs; `HandleCalculus.bendArc`: those of the exchange.
* `HandleCalculus.crossTurn`, `HandleCalculus.crossField`: their framings.
* `HandleCalculus.windowParam`, `HandleCalculus.arcSplice`: putting a piece into a loop.
* `HandleCalculus.arcLink`: the link with the arc put in, of the curves
  `HandleCalculus.arcCurve` and the framings `HandleCalculus.arcFraming`.

## Main results

* `HandleCalculus.arcLink_isIsotopicVia`, `HandleCalculus.isIsotopicVia_arcLink_near`,
  `HandleCalculus.isIsotopicVia_arcLink_far`
-/

noncomputable section

open Set Function Filter Real
open scoped ContDiff Topology
open Canon (SpatialFramedLink IsEmbeddedNear tubeNormal arcBend nearArc farArc IsFraming)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An arc beside the circle: a graph over the imaginary axis which is the axis near the ends of
the window `|y| ≤ 2` and misses the origin. -/
structure IsArc (p : ℝ → ℂ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ p
  /-- Near and past the ends it is the axis. -/
  eq_line : ∀ y : ℝ, 31 / 16 ≤ |y| → p y = y * Complex.I
  /-- It rises. -/
  im_deriv_pos : ∀ y, 0 < (deriv p y).im
  /-- It passes beside the origin at the middle. -/
  im_zero : (p 0).im = 0
  /-- It misses the origin. -/
  re_ne_zero : (p 0).re ≠ 0
  /-- Inside the window it is within the radius two. -/
  norm_lt : ∀ y, |y| < 2 → ‖p y‖ < 2

namespace IsArc

variable {p q : ℝ → ℂ}

theorem strictMono_im (hp : IsArc p) : StrictMono fun y => (p y).im :=
  strictMono_of_deriv_pos fun y => by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y
      (hp.contDiff.differentiable (by simp) y).hasDerivAt
    rw [show (fun y => (p y).im) = Complex.imCLM ∘ p from rfl, h.deriv]
    exact hp.im_deriv_pos y

theorem ne_zero (hp : IsArc p) (y : ℝ) : p y ≠ 0 := fun e => by
  obtain rfl : y = 0 := hp.strictMono_im.injective
    (show (p y).im = (p 0).im by rw [e, hp.im_zero]; rfl)
  exact hp.re_ne_zero (by rw [e]; rfl)

theorem mem_polarDomain (hp : IsArc p) {y : ℝ} (hy : |y| ≤ 2) (h : ℝ) :
    (h, p y) ∈ polarDomain := by
  refine ⟨hp.ne_zero y, ?_⟩
  rcases hy.lt_or_eq with h' | h'
  · linarith [hp.norm_lt y h']
  · rw [hp.eq_line y (by rw [h']; norm_num)]
    simp [h']
    norm_num

/-- Arcs on one side mix. -/
theorem mix (hp : IsArc p) (hq : IsArc q) (hs : 0 < (p 0).re * (q 0).re) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsArc fun y => (1 - t) • p y + t • q y where
  contDiff := (hp.contDiff.const_smul _).add (hq.contDiff.const_smul _)
  eq_line y hy := by rw [hp.eq_line y hy, hq.eq_line y hy, ← add_smul, sub_add_cancel, one_smul]
  im_deriv_pos y := by
    have h := (((hp.contDiff.differentiable (by simp) y).hasDerivAt.const_smul (1 - t))).add
      ((hq.contDiff.differentiable (by simp) y).hasDerivAt.const_smul t)
    rw [show (fun y => (1 - t) • p y + t • q y) = (1 - t) • p + t • q from rfl, h.deriv]
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    rcases ht.1.eq_or_lt with rfl | h'
    · simpa using hp.im_deriv_pos y
    · nlinarith [hp.im_deriv_pos y, hq.im_deriv_pos y, mul_pos h' (hq.im_deriv_pos y), ht.2]
  im_zero := by simp [hp.im_zero, hq.im_zero]
  re_ne_zero := by
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    intro e
    have h : ((1 - t) * (p 0).re + t * (q 0).re) * (p 0).re = 0 := by rw [e, zero_mul]
    have h2 : 0 < (p 0).re * (p 0).re := mul_self_pos.2 hp.re_ne_zero
    rcases ht.1.eq_or_lt with rfl | h'
    · simp at h
      exact hp.re_ne_zero h
    · nlinarith [mul_pos h' hs, mul_nonneg (sub_nonneg.2 ht.2) h2.le]
  norm_lt y hy := mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 2 (mem_ball_zero_iff.2 (hp.norm_lt y hy))
    (mem_ball_zero_iff.2 (hq.norm_lt y hy)) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t))

end IsArc

/-- The arc of an exchange on the side `d`. -/
def bendArc (d y : ℝ) : ℂ := ⟨d * arcBend y, y⟩

theorem isArc_bendArc {d : ℝ} (hd : d = 1 ∨ d = -1) : IsArc (bendArc d) := by
  have hd0 : d ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have e : bendArc d = fun y : ℝ => ((d * arcBend y : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
    funext y
    apply Complex.ext <;> simp [bendArc]
  have hc : ContDiff ℝ ∞ (bendArc d) := by
    rw [e]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Canon.contDiff_arcBend)).add
      (Complex.ofRealCLM.contDiff.mul contDiff_const)
  refine ⟨hc, fun y hy => ?_, fun y => ?_, rfl, ?_, fun y hy => ?_⟩
  · rw [bendArc, Canon.arcBend_eq_zero (by linarith), mul_zero]
    apply Complex.ext <;> simp
  · have h : HasDerivAt (Complex.imCLM ∘ bendArc d) (deriv (bendArc d) y).im y :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hc.differentiable (by simp) y).hasDerivAt
    rw [h.unique (hasDerivAt_id y)]
    exact one_pos
  · simp [bendArc, Canon.arcBend_zero, hd0]
  · have h : ‖bendArc d y‖ ^ 2 = arcBend y ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [bendArc]
      linear_combination (arcBend y * arcBend y) * hd2
    rcases le_or_gt 1 |y| with h1 | h1
    · rw [Canon.arcBend_eq_zero h1, zero_pow two_ne_zero, zero_add, ← sq_abs y] at h
      rw [(pow_left_inj₀ (norm_nonneg _) (abs_nonneg y) two_ne_zero).1 h]
      exact hy
    · nlinarith [Canon.arcBend_le_one y, Canon.arcBend_nonneg y, sq_abs y, abs_nonneg y,
        norm_nonneg (bendArc d y)]

/-- The turn of the framing from upright into the plane of the arc. -/
def crossTurn (x : ℝ) : ℝ := π / 2 * smoothTransition ((49 / 100 - x ^ 2) / (13 / 100))

theorem crossTurn_of_le {x : ℝ} (h : |x| ≤ 3 / 5) : crossTurn x = π / 2 := by
  rw [crossTurn, smoothTransition.one_of_one_le, mul_one]
  rw [one_le_div (by norm_num)]
  nlinarith [sq_abs x, abs_nonneg x]

theorem crossTurn_of_ge {x : ℝ} (h : 7 / 10 ≤ |x|) : crossTurn x = 0 := by
  rw [crossTurn, smoothTransition.zero_of_nonpos, mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs x]) (by norm_num)

variable {G : ℝ → ℂ → E3}

/-- The framing at the point `z` of the plane along the circle: upright by `σ` far up and down,
in the plane near the middle as far as `l` says. -/
def crossField (G : ℝ → ℂ → E3) (σ l : ℝ) (z : ℂ) : E3 :=
  (σ * cos (l * crossTurn z.im)) • tubeNormal G (z.arg / (2 * π), (‖z‖ : ℂ)) +
    sin (l * crossTurn z.im) • fderiv ℝ (polarTube G) (0, z) (0, ((-(4 / π) : ℝ) : ℂ))

theorem crossField_of_ge {σ l : ℝ} {z : ℂ} (h : 7 / 10 ≤ |z.im|) :
    crossField G σ l z = σ • tubeNormal G (z.arg / (2 * π), (‖z‖ : ℂ)) := by
  simp [crossField, crossTurn_of_ge h]

theorem crossField_zero {σ : ℝ} {z : ℂ} :
    crossField G σ 0 z = σ • tubeNormal G (z.arg / (2 * π), (‖z‖ : ℂ)) := by
  simp [crossField]

theorem crossField_middle {σ : ℝ} {z : ℂ} (h : |z.im| ≤ 3 / 5) :
    crossField G σ 1 z = fderiv ℝ (polarTube G) (0, z) (0, ((-(4 / π) : ℝ) : ℂ)) := by
  simp [crossField, crossTurn_of_le h]

theorem contDiffAt_tubeNormal_polar (hs : ContDiff ℝ ∞ (uncurry G))
    (hp : ∀ x w, G (x + 1) w = G x w) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun ζ : ℂ => tubeNormal G (ζ.arg / (2 * π), (‖ζ‖ : ℂ))) z := by
  have h : ContDiffAt ℝ ∞
      (fun ζ : ℂ => (2 * π * ‖ζ‖)⁻¹ • fderiv ℝ (polarTube G) (0, ζ) (1, 0)) z := by
    refine ((contDiffAt_const.mul (contDiffAt_norm ℝ hz)).inv ?_).smul
      ((((contDiffAt_polarTube hs hp (q := ((0 : ℝ), z)) hz).fderiv_right (m := ∞) (by simp)).comp z
        (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const)
    exact mul_ne_zero two_pi_pos.ne' (norm_ne_zero_iff.2 hz)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with ζ hζ
  rw [fderiv_polarTube_turn hs hp hζ, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_pi_pos.ne' (norm_ne_zero_iff.2 hζ)), one_smul]

theorem contDiffAt_crossField (hs : ContDiff ℝ ∞ (uncurry G))
    (hp : ∀ x w, G (x + 1) w = G x w) (σ : ℝ) {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => crossField G σ q.1 q.2) q := by
  have ht : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.1 * crossTurn q.2.im) q :=
    contDiffAt_fst.mul (contDiffAt_const.mul ((smoothTransition.contDiff.contDiffAt).comp q
      ((contDiffAt_const.sub ((Complex.imCLM.contDiff.contDiffAt.comp q contDiffAt_snd).pow 2)
        ).div_const _)))
  refine ((contDiffAt_const.mul ht.cos).smul
    ((contDiffAt_tubeNormal_polar hs hp hq).comp q contDiffAt_snd)).add (ht.sin.smul ?_)
  exact (((contDiffAt_polarTube hs hp (q := ((0 : ℝ), q.2)) hq).fderiv_right (m := ∞) (by simp)
    ).comp q (contDiffAt_const.prodMk contDiffAt_snd)).clm_apply contDiffAt_const

/-- The framing is nowhere along a rising arc. -/
theorem crossField_ne_smul (hG : IsEmbeddedNear G {p | ‖p.2‖ < 3}) (hs : ContDiff ℝ ∞ (uncurry G))
    (hp : ∀ x w, G (x + 1) w = G x w) {σ : ℝ} (hσ : σ ≠ 0) (l : ℝ) {z v : ℂ}
    (hz : ((0 : ℝ), z) ∈ polarDomain) (hv : v.im ≠ 0) (c : ℝ) :
    crossField G σ l z ≠ c • fderiv ℝ (polarTube G) (0, z) (0, v) := by
  intro e
  have h2 : (2 * π * ‖z‖) ≠ 0 := mul_ne_zero two_pi_pos.ne' (norm_ne_zero_iff.2 hz.1)
  have hn : tubeNormal G (z.arg / (2 * π), (‖z‖ : ℂ)) =
      (2 * π * ‖z‖)⁻¹ • fderiv ℝ (polarTube G) (0, z) (1, 0) := by
    rw [fderiv_polarTube_turn hs hp hz.1, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [crossField, hn, smul_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add] at e
  have h := injective_fderiv_polarTube hG hs hp hz e
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero, smul_zero,
    zero_add, Prod.mk.injEq] at h
  obtain ⟨h1, h3⟩ := h
  have h4 := congrArg Complex.im h3
  simp only [Complex.smul_im, Complex.ofReal_im, smul_eq_mul, mul_zero] at h4
  have hc : c = 0 := (mul_eq_zero.1 h4.symm).resolve_right hv
  subst hc
  have hcos : cos (l * crossTurn z.im) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (inv_ne_zero h2))).resolve_left hσ
  have h5 := congrArg Complex.re h3
  simp only [Complex.smul_re, Complex.ofReal_re, smul_eq_mul, zero_mul] at h5
  have hsin : sin (l * crossTurn z.im) = 0 :=
    (mul_eq_zero.1 h5).resolve_right (neg_ne_zero.2 (div_ne_zero (by norm_num) pi_ne_zero))
  simpa [hcos, hsin] using Real.sin_sq_add_cos_sq (l * crossTurn z.im)

/-- The parameter of the window at the time `u`. -/
def windowParam (u : ℝ) : ℝ := 8 * Int.fract u - 2

/-- A loop with the arc `p` put in on the first half of each period. -/
def arcSplice {α : Type*} (γ : ℝ → α) (f : ℝ → α) (u : ℝ) : α :=
  if Int.fract u ≤ 1 / 2 then f (windowParam u) else γ u

/-- Splicing a smooth family which agrees with the loop near the ends of the window. -/
theorem contDiff_arcSplice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E}
    (hγ : ContDiff ℝ ∞ γ) {f : ℝ → ℝ → E}
    (hf : ∀ a, ∀ y ∈ Icc (-2 : ℝ) 2, ContDiffAt ℝ ∞ (uncurry f) (a, y))
    (hend : ∀ a u, Int.fract u ≤ 1 / 2 → 31 / 16 ≤ |windowParam u| → f a (windowParam u) = γ u) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => arcSplice γ (f q.1) q.2 := by
  refine contDiff_iff_contDiffAt.2 fun ⟨a, u⟩ => ?_
  by_cases hu : Int.fract u ∈ Ioo (0 : ℝ) (1 / 2)
  · set n := ⌊u⌋
    have hn : (n : ℝ) < u ∧ u < n + 1 / 2 := by
      constructor <;> linarith [hu.1, hu.2, Int.self_sub_floor u]
    have hw : windowParam u = 8 * (u - n) - 2 := rfl
    have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => uncurry f (q.1, 8 * (q.2 - n) - 2)) (a, u) :=
      ContDiffAt.comp (g := uncurry f) (a, u)
        (hf a _ ⟨by linarith [hn.1], by linarith [hn.2]⟩) (by fun_prop)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (show u ∈ Ioo (n : ℝ) (n + 1 / 2) from hn))] with q hq
    have hf' : Int.fract q.2 = q.2 - n := by
      rw [Int.fract, show ⌊q.2⌋ = n from Int.floor_eq_iff.2 ⟨hq.1.le, by linarith [hq.2]⟩]
    rw [arcSplice, if_pos (by rw [hf']; linarith [hq.2])]
    simp [windowParam, hf', uncurry]
  · refine (hγ.contDiffAt.comp (a, u) contDiffAt_snd).congr_of_eventuallyEq ?_
    have hfu := Int.fract_lt_one u
    have hnu : Int.fract u = 0 ∨ 1 / 2 ≤ Int.fract u := by
      rcases eq_or_lt_of_le (Int.fract_nonneg u) with h | h
      · exact .inl h.symm
      · exact .inr (not_lt.1 fun h' => hu ⟨h, h'⟩)
    set n := ⌊u⌋
    have hopen : IsOpen {v : ℝ | (n : ℝ) - 1 / 256 < v ∧ v < n + 1 / 256 ∨
        (n : ℝ) + 127 / 256 < v ∧ v < n + 1 + 1 / 256} :=
      (isOpen_Ioo (a := (n : ℝ) - 1 / 256)).union isOpen_Ioo
    have hmem : (n : ℝ) - 1 / 256 < u ∧ u < n + 1 / 256 ∨
        (n : ℝ) + 127 / 256 < u ∧ u < n + 1 + 1 / 256 := by
      rcases hnu with h | h
      · left; constructor <;> linarith [Int.self_sub_floor u]
      · right; constructor <;> linarith [Int.self_sub_floor u]
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with q hq
    simp only [arcSplice, comp_apply]
    split_ifs with hle
    · refine hend _ _ hle ?_
      have h0 := Int.fract_nonneg q.2
      by_contra hlt
      rw [not_le, windowParam, abs_lt] at hlt
      have hfl := Int.self_sub_floor q.2
      have hb : n - 1 ≤ ⌊q.2⌋ ∧ ⌊q.2⌋ ≤ n + 1 := by
        have hbd : (n : ℝ) - 1 < q.2 ∧ q.2 < n + 1 + 1 / 256 := by
          rcases hq with hq | hq <;> constructor <;> linarith [hq.1, hq.2]
        refine ⟨Int.le_floor.2 (by push_cast; linarith), ?_⟩
        by_contra hc
        have : ((n + 2 : ℤ) : ℝ) ≤ q.2 := Int.le_floor.1 (by omega)
        push_cast at this
        linarith [hbd.2]
      obtain ⟨k, hk⟩ : ∃ k : ℤ, ⌊q.2⌋ = n + k := ⟨⌊q.2⌋ - n, by ring⟩
      have hk1 : -1 ≤ k ∧ k ≤ 1 := by omega
      rw [hk] at hfl
      push_cast at hfl
      rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl <;> push_cast at hfl <;>
        rcases hq with hq | hq <;> linarith [hq.1, hq.2, hlt.1, hlt.2]
    · rfl

theorem periodic_arcSplice {α : Type*} {γ : ℝ → α} (hγ : Periodic γ 1) (f : ℝ → α) :
    Periodic (arcSplice γ f) 1 := fun u => by
  simp only [arcSplice, windowParam, Int.fract_add_one, hγ u]

variable {W W' : SpatialFramedLink} {E : Fin W.numComponents ≃ Fin W'.numComponents}
  {i a : Fin W.numComponents} {σ : ℝ}

/-- Outside the window an arc link and the link of an exchange agree. -/
theorem arc_end_eq (h : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ) {p : ℝ → ℂ}
    (hp : IsArc p) {u : ℝ} (hu : Int.fract u ≤ 1 / 2) (hy : 31 / 16 ≤ |windowParam u|) (l : ℝ) :
    polarTube G (0, p (windowParam u)) = W.curve i u ∧
      crossField G σ l (p (windowParam u)) = W.framing i u := by
  obtain ⟨h1, h2⟩ := h.inside (Int.fract u) ⟨Int.fract_nonneg u, hu⟩
  set y := windowParam u with hy'
  have hb : bendArc 1 y = p y := by
    rw [hp.eq_line y hy, (isArc_bendArc (Or.inl rfl)).eq_line y hy]
  have hn := (uncurry_nearArc (G := G) y)
  have he : (⟨arcBend y, y⟩ : ℂ) = p y := by rw [← hb]; simp [bendArc]
  rw [he] at hn
  have hfr : ∀ {f : ℝ → E3}, Periodic f 1 → f u = f (Int.fract u) := fun {f} hf => by
    rw [show Int.fract u = u - ⌊u⌋ * (1 : ℝ) by rw [mul_one]; rfl]
    exact (hf.sub_int_mul_eq ⌊u⌋).symm
  rw [hfr (W.periodic i), hfr (W.isFraming i).periodic, h1, h2]
  refine ⟨hn.1.symm, ?_⟩
  rw [crossField_of_ge (by rw [hp.eq_line y hy]; simp; linarith),
    show nearArc (8 * Int.fract u - 2) = _ from hn.2]

/-- The curves of a link with the arc put in. -/
def arcCurve (G : ℝ → ℂ → E3) (W : SpatialFramedLink) (i : Fin W.numComponents) (p : ℝ → ℂ) :
    Fin W.numComponents → ℝ → E3 :=
  Function.update W.curve i (arcSplice (W.curve i) fun y => polarTube G (0, p y))

/-- The framings of a link with the arc put in. -/
def arcFraming (G : ℝ → ℂ → E3) (W : SpatialFramedLink) (i : Fin W.numComponents) (σ l : ℝ)
    (p : ℝ → ℂ) : Fin W.numComponents → ℝ → E3 :=
  Function.update W.framing i (arcSplice (W.framing i) fun y => crossField G σ l (p y))

theorem mem_Icc_windowParam {u : ℝ} (hu : Int.fract u ≤ 1 / 2) :
    windowParam u ∈ Icc (-2 : ℝ) 2 :=
  ⟨by simp only [windowParam]; linarith [Int.fract_nonneg u],
    by simp only [windowParam]; linarith⟩

/-- A smooth family of arcs gives smooth curves. -/
theorem contDiff_arcCurve (h : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    {p : ℝ → ℝ → ℂ} (hp : ∀ s, IsArc (p s)) (hps : ContDiff ℝ ∞ (uncurry p))
    (k : Fin W.numComponents) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => arcCurve G W i (p q.1) k q.2 := by
  rcases eq_or_ne k i with rfl | hk
  · simp only [arcCurve, Function.update_self]
    refine contDiff_arcSplice (f := fun s y => polarTube G (0, p s y)) (W.smooth k)
      (fun s y _ => ?_) fun s u hu hy => (arc_end_eq h (hp s) hu hy 0).1
    exact ContDiffAt.comp (g := polarTube G) (s, y)
      (contDiffAt_polarTube h.isFrameMap.contDiff h.isFrameMap.periodic ((hp s).ne_zero y))
      (contDiffAt_const.prodMk hps.contDiffAt)
  · simp only [arcCurve, Function.update_of_ne hk]
    exact (W.smooth k).comp contDiff_snd

/-- A smooth family of arcs gives smooth framings. -/
theorem contDiff_arcFraming (h : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    {p : ℝ → ℝ → ℂ} (hp : ∀ s, IsArc (p s)) (hps : ContDiff ℝ ∞ (uncurry p)) {l : ℝ → ℝ}
    (hl : ContDiff ℝ ∞ l) (k : Fin W.numComponents) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => arcFraming G W i σ (l q.1) (p q.1) k q.2 := by
  rcases eq_or_ne k i with rfl | hk
  · simp only [arcFraming, Function.update_self]
    refine contDiff_arcSplice (f := fun s y => crossField G σ (l s) (p s y))
      (W.isFraming k).smooth (fun s y _ => ?_) fun s u hu hy => (arc_end_eq h (hp s) hu hy (l s)).2
    have h1 : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ => (l r.1, p r.1 r.2)) (s, y) :=
      ((hl.comp contDiff_fst).prodMk hps).contDiffAt
    have h2 := contDiffAt_crossField (q := (l s, p s y)) h.isFrameMap.contDiff
      h.isFrameMap.periodic σ ((hp s).ne_zero y)
    exact ContDiffAt.comp (f := fun r : ℝ × ℝ => (l r.1, p r.1 r.2))
      (g := fun q : ℝ × ℂ => crossField G σ q.1 q.2) (s, y) h2 h1
  · simp only [arcFraming, Function.update_of_ne hk]
    exact (W.isFraming k).smooth.comp contDiff_snd

theorem periodic_arcCurve (p : ℝ → ℂ) (k : Fin W.numComponents) :
    Periodic (arcCurve G W i p k) 1 := by
  rcases eq_or_ne k i with rfl | hk
  · simp only [arcCurve, Function.update_self]
    exact periodic_arcSplice (W.periodic k) _
  · simp only [arcCurve, Function.update_of_ne hk]
    exact W.periodic k

theorem periodic_arcFraming (l : ℝ) (p : ℝ → ℂ) (k : Fin W.numComponents) :
    Periodic (arcFraming G W i σ l p k) 1 := by
  rcases eq_or_ne k i with rfl | hk
  · simp only [arcFraming, Function.update_self]
    exact periodic_arcSplice (W.isFraming k).periodic _
  · simp only [arcFraming, Function.update_of_ne hk]
    exact (W.isFraming k).periodic

/-- Where the velocity is: on the arc that of the arc, else that of the loop. -/
theorem deriv_arcCurve (h : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    {p : ℝ → ℂ} (hp : IsArc p) {u : ℝ} (hu : Int.fract u ∈ Ioo (0 : ℝ) (1 / 2)) :
    deriv (arcCurve G W i p i) u =
      (8 : ℝ) • fderiv ℝ (polarTube G) (0, p (windowParam u)) (0, deriv p (windowParam u)) := by
  set n := ⌊u⌋
  have hn : (n : ℝ) < u ∧ u < n + 1 / 2 := by
    constructor <;> linarith [hu.1, hu.2, Int.self_sub_floor u]
  have e : arcCurve G W i p i =ᶠ[𝓝 u] fun v => polarTube G (0, p (8 * (v - n) - 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show u ∈ Ioo (n : ℝ) (n + 1 / 2) from hn)] with v hv
    have hf : Int.fract v = v - n := by
      rw [Int.fract, show ⌊v⌋ = n from Int.floor_eq_iff.2 ⟨hv.1.le, by linarith [hv.2]⟩]
    simp only [arcCurve, Function.update_self, arcSplice, windowParam, hf,
      if_pos (show v - n ≤ 1 / 2 by linarith [hv.2])]
  have h2 : HasDerivAt (fun v => p (8 * (v - n) - 2)) ((8 : ℝ) • deriv p (windowParam u)) u :=
    (hp.contDiff.differentiable (by simp) _).hasDerivAt.scomp u
      (((((hasDerivAt_id u).sub_const (n : ℝ)).const_mul 8).sub_const 2).congr_deriv (by simp))
  have h4 : HasDerivAt (fun v => ((0 : ℝ), p (8 * (v - n) - 2)))
      ((0 : ℝ), (8 : ℝ) • deriv p (windowParam u)) u := (hasDerivAt_const _ _).prodMk h2
  have h5 := ((contDiffAt_polarTube h.isFrameMap.contDiff h.isFrameMap.periodic
    (q := ((0 : ℝ), p (windowParam u))) (hp.ne_zero _)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun v => ((0 : ℝ), p (8 * (v - n) - 2))) u h4
  rw [e.deriv_eq, show (fun v => polarTube G (0, p (8 * (v - n) - 2))) =
    polarTube G ∘ fun v => ((0 : ℝ), p (8 * (v - n) - 2)) from rfl, h5.deriv, ← map_smul]
  simp

/-- Outside the open window the arc link is the link of the exchange near the time. -/
theorem arcCurve_eventuallyEq (h : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    {p : ℝ → ℂ} (hp : IsArc p) {u : ℝ} (hu : Int.fract u ∉ Ioo (0 : ℝ) (1 / 2)) :
    arcCurve G W i p i =ᶠ[𝓝 u] W.curve i := by
  have hfu := Int.fract_lt_one u
  set n := ⌊u⌋
  have hnu : Int.fract u = 0 ∨ 1 / 2 ≤ Int.fract u := by
    rcases eq_or_lt_of_le (Int.fract_nonneg u) with h' | h'
    · exact .inl h'.symm
    · exact .inr (not_lt.1 fun h'' => hu ⟨h', h''⟩)
  have hnear : ∀ᶠ v in 𝓝 u, Int.fract v ≤ 1 / 2 → 31 / 16 ≤ |windowParam v| := by
    have hmem : u ∈ Ioo ((n : ℝ) - 1 / 256) (n + 1 / 256) ∪
        Ioo ((n : ℝ) + 127 / 256) (n + 1 + 1 / 256) := by
      rcases hnu with h' | h'
      · left; constructor <;> linarith [Int.self_sub_floor u]
      · right; constructor <;> linarith [Int.self_sub_floor u]
    filter_upwards [(isOpen_Ioo.union isOpen_Ioo).mem_nhds hmem] with v hv hle
    by_contra hlt
    rw [not_le, windowParam, abs_lt] at hlt
    have h0 := Int.fract_nonneg v
    have hfl := Int.self_sub_floor v
    have hbd : (n : ℝ) - 1 < v ∧ v < n + 1 + 1 / 256 := by
      rcases hv with hv | hv <;> constructor <;> linarith [hv.1, hv.2]
    have hb : n - 1 ≤ ⌊v⌋ ∧ ⌊v⌋ ≤ n + 1 := by
      refine ⟨Int.le_floor.2 (by push_cast; linarith), ?_⟩
      by_contra hc
      have : ((n + 2 : ℤ) : ℝ) ≤ v := Int.le_floor.1 (by omega)
      push_cast at this
      linarith [hbd.2]
    rcases (by omega : ⌊v⌋ = n - 1 ∨ ⌊v⌋ = n ∨ ⌊v⌋ = n + 1) with e | e | e <;>
      rw [e] at hfl <;> push_cast at hfl <;>
        rcases hv with hv | hv <;> linarith [hv.1, hv.2, hlt.1, hlt.2]
  filter_upwards [hnear] with v hv
  simp only [arcCurve, Function.update_self, arcSplice]
  split_ifs with hle
  · exact (arc_end_eq h hp hle (hv hle) 0).1
  · rfl

theorem arcCurve_deriv_ne_zero (h : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    {p : ℝ → ℂ} (hp : IsArc p) (k : Fin W.numComponents) (u : ℝ) :
    deriv (arcCurve G W i p k) u ≠ 0 := by
  rcases eq_or_ne k i with rfl | hk
  · by_cases hu : Int.fract u ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [deriv_arcCurve h hp hu]
      refine smul_ne_zero (by norm_num) fun e => ?_
      have hy := mem_Icc_windowParam hu.2.le
      have := injective_fderiv_polarTube h.embedded h.isFrameMap.contDiff h.isFrameMap.periodic
        (hp.mem_polarDomain (abs_le.2 hy) 0) (e.trans (map_zero _).symm)
      exact (hp.im_deriv_pos (windowParam u)).ne' (congrArg Complex.im (Prod.ext_iff.1 this).2)
    · rw [(arcCurve_eventuallyEq h hp hu).deriv_eq]
      exact W.deriv_ne_zero k u
  · simp only [arcCurve, Function.update_of_ne hk]
    exact W.deriv_ne_zero k u

theorem isFraming_arcFraming (h : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    {p : ℝ → ℂ} (hp : IsArc p) (l : ℝ) (k : Fin W.numComponents) :
    IsFraming (arcCurve G W i p k) (arcFraming G W i σ l p k) := by
  refine ⟨(contDiff_arcFraming h (p := fun _ => p) (fun _ => hp) (hp.contDiff.comp contDiff_snd)
    (l := fun _ => l) contDiff_const k).comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ fun u : ℝ => ((0 : ℝ), u)), periodic_arcFraming l p k, fun u c => ?_⟩
  rcases eq_or_ne k i with rfl | hk
  · by_cases hu : Int.fract u ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [deriv_arcCurve h hp hu, smul_smul]
      simp only [arcFraming, Function.update_self, arcSplice, if_pos hu.2.le]
      refine crossField_ne_smul h.embedded h.isFrameMap.contDiff h.isFrameMap.periodic ?_ l
        (hp.mem_polarDomain (abs_le.2 (mem_Icc_windowParam hu.2.le)) 0)
        (hp.im_deriv_pos _).ne' _
      rcases h.sign with rfl | rfl <;> norm_num
    · rw [(arcCurve_eventuallyEq h hp hu).deriv_eq]
      have e : arcFraming G W k σ l p k u = W.framing k u := by
        simp only [arcFraming, Function.update_self, arcSplice]
        split_ifs with hle
        · refine (arc_end_eq h hp hle ?_ l).2
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hu
          rcases hu with hu | hu
          · rw [windowParam, le_antisymm hu (Int.fract_nonneg u)]; norm_num
          · rw [windowParam, le_antisymm hle hu]; norm_num
        · rfl
      rw [e]
      exact (W.isFraming k).ne_smul_deriv u c
  · simp only [arcFraming, arcCurve, Function.update_of_ne hk]
    exact (W.isFraming k).ne_smul_deriv u c

/-- A point of the window inside lies in the coordinates within the radius two, off the circle,
and no other point of the exchange is there. -/
theorem polarTube_ne_curve (h : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    {h₀ : ℝ} {z : ℂ} (hz : z ≠ 0) (hz2 : ‖z‖ < 2)
    (hz' : ∀ y : ℝ, 31 / 16 ≤ |y| → z ≠ y * Complex.I) {k : Fin W.numComponents} {t : ℝ}
    (ht : k = i → Int.fract t ≤ 1 / 2 → 31 / 16 ≤ |windowParam t|) :
    polarTube G (h₀, z) ≠ W.curve k t := by
  intro e
  have hn : ‖‖z‖ • Canon.unitPoint h₀‖ = ‖z‖ := by rw [norm_smul_unitPoint, abs_norm]
  rcases eq_or_ne k i with rfl | hk
  · by_cases hle : Int.fract t ≤ 1 / 2
    · have hp1 := isArc_bendArc (d := 1) (Or.inl rfl)
      rw [← (arc_end_eq h hp1 hle (ht rfl hle) 0).1] at e
      obtain ⟨rfl, -⟩ := polarTube_eq_imp h.embedded
        ⟨hz, by show ‖z‖ < 3; linarith⟩
        (hp1.mem_polarDomain (abs_le.2 (mem_Icc_windowParam hle)) 0) e
      exact hz' _ (ht rfl hle) (hp1.eq_line _ (ht rfl hle))
    · refine h.outside_avoids (Int.fract t) ⟨not_le.1 hle, Int.fract_lt_one t⟩
        (z.arg / (2 * π)) (‖z‖ • Canon.unitPoint h₀) (by rwa [hn]) ?_
      rw [show Int.fract t = t - ⌊t⌋ * (1 : ℝ) by rw [mul_one]; rfl,
        (W.periodic k).sub_int_mul_eq ⌊t⌋]
      exact e.symm
  · rcases eq_or_ne k a with rfl | hka
    · rw [h.axis] at e
      obtain ⟨m, hm⟩ := h.embedded.1 (z.arg / (2 * π), ‖z‖ • Canon.unitPoint h₀)
        (by show ‖‖z‖ • Canon.unitPoint h₀‖ < 3; rw [hn]; linarith) (t, 0) (by simp) e
      have := congrArg norm (congrArg Prod.snd hm)
      simp only [Prod.snd_add, add_zero, norm_zero, hn] at this
      exact hz (norm_eq_zero.1 this.symm)
    · exact h.avoids k hk hka t _ _ (by rwa [hn]) e.symm

theorem arcCurve_eq_imp (h : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    {p : ℝ → ℂ} (hp : IsArc p) {k l : Fin W.numComponents} {s t : ℝ}
    (e : arcCurve G W i p k s = arcCurve G W i p l t) : k = l ∧ ∃ n : ℤ, t = s + n := by
  have key : ∀ {k : Fin W.numComponents} {s : ℝ},
      (k = i → Int.fract s ≤ 1 / 2 → 31 / 16 ≤ |windowParam s|) →
        arcCurve G W i p k s = W.curve k s := fun {k s} hs => by
    rcases eq_or_ne k i with rfl | hk
    · simp only [arcCurve, Function.update_self, arcSplice]
      split_ifs with hle
      · exact (arc_end_eq h hp hle (hs rfl hle) 0).1
      · rfl
    · simp only [arcCurve, Function.update_of_ne hk]
  have inner : ∀ {s : ℝ}, Int.fract s ≤ 1 / 2 → |windowParam s| < 31 / 16 →
      arcCurve G W i p i s = polarTube G (0, p (windowParam s)) := fun {s} hle _ => by
    simp only [arcCurve, Function.update_self, arcSplice, if_pos hle]
  have mixed : ∀ {s t : ℝ} {l : Fin W.numComponents}, Int.fract s ≤ 1 / 2 →
      |windowParam s| < 31 / 16 → (l = i → Int.fract t ≤ 1 / 2 → 31 / 16 ≤ |windowParam t|) →
        arcCurve G W i p i s ≠ arcCurve G W i p l t := fun {s t l} h1 h2 h3 e => by
    rw [inner h1 h2, key h3] at e
    refine polarTube_ne_curve h (hp.ne_zero _) (hp.norm_lt _ (by linarith)) (fun y hy e' => ?_) h3 e
    obtain rfl := hp.strictMono_im.injective (congrArg Complex.im (e'.trans (hp.eq_line y hy).symm))
    linarith
  by_cases hs : k = i ∧ Int.fract s ≤ 1 / 2 ∧ |windowParam s| < 31 / 16
  · obtain ⟨rfl, hs1, hs2⟩ := hs
    by_cases ht : l = k ∧ Int.fract t ≤ 1 / 2 ∧ |windowParam t| < 31 / 16
    · obtain ⟨rfl, ht1, ht2⟩ := ht
      rw [inner hs1 hs2, inner ht1 ht2] at e
      obtain ⟨hz, -⟩ := polarTube_eq_imp h.embedded (hp.mem_polarDomain (by linarith) 0)
        (hp.mem_polarDomain (by linarith) 0) e
      have hy := hp.strictMono_im.injective (congrArg Complex.im hz)
      simp only [windowParam] at hy
      refine ⟨rfl, ⌊t⌋ - ⌊s⌋, ?_⟩
      push_cast
      linarith [Int.self_sub_floor s, Int.self_sub_floor t]
    · exact absurd e (mixed hs1 hs2 fun hl hle => not_lt.1 fun hlt => ht ⟨hl, hle, hlt⟩)
  · have hks : k = i → Int.fract s ≤ 1 / 2 → 31 / 16 ≤ |windowParam s| :=
      fun hk hle => not_lt.1 fun hlt => hs ⟨hk, hle, hlt⟩
    by_cases ht : l = i ∧ Int.fract t ≤ 1 / 2 ∧ |windowParam t| < 31 / 16
    · obtain ⟨rfl, ht1, ht2⟩ := ht
      exact absurd e.symm (mixed ht1 ht2 hks)
    · rw [key hks, key fun hk hle => not_lt.1 fun hlt => ht ⟨hk, hle, hlt⟩] at e
      exact W.eq_imp k l s t e

/-- The link of an exchange with the arc `p` put in, framed as far as `l` says in the plane. -/
def arcLink (h : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ) {p : ℝ → ℂ} (hp : IsArc p)
    (l : ℝ) : SpatialFramedLink where
  numComponents := W.numComponents
  curve := arcCurve G W i p
  smooth k := (contDiff_arcCurve h (p := fun _ => p) (fun _ => hp)
    (hp.contDiff.comp contDiff_snd) k).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun u : ℝ => ((0 : ℝ), u))
  periodic := periodic_arcCurve p
  deriv_ne_zero := arcCurve_deriv_ne_zero h hp
  eq_imp _ _ _ _ e := arcCurve_eq_imp h hp e
  framing := arcFraming G W i σ l p
  isFraming := isFraming_arcFraming h hp l

/-- **Arcs on one side give isotopic links.** -/
theorem arcLink_isIsotopicVia (h : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    {p q : ℝ → ℂ} (hp : IsArc p) (hq : IsArc q) (hs : 0 < (p 0).re * (q 0).re) (l l' : ℝ) :
    (arcLink h hp l).IsIsotopicVia (arcLink h hq l') (Equiv.refl _) := by
  set st := smoothTransition
  set P : ℝ → ℝ → ℂ := fun u y => (1 - st u) • p y + st u • q y
  set L : ℝ → ℝ := fun u => (1 - st u) * l + st u * l'
  have hP : ∀ u, IsArc (P u) := fun u =>
    hp.mix hq hs ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hst : ContDiff ℝ ∞ fun r : ℝ × ℝ => st r.1 := smoothTransition.contDiff.comp contDiff_fst
  have hPs : ContDiff ℝ ∞ (uncurry P) :=
    ((contDiff_const.sub hst).smul (hp.contDiff.comp contDiff_snd)).add
      (hst.smul (hq.contDiff.comp contDiff_snd))
  have hLs : ContDiff ℝ ∞ L := ((contDiff_const.sub smoothTransition.contDiff).mul
    contDiff_const).add (smoothTransition.contDiff.mul contDiff_const)
  refine SpatialFramedLink.isIsotopicVia_of_family (F := arcLink h hp l) (G := arcLink h hq l')
    (Equiv.refl _) (H := fun k u => arcCurve G W i (P u) k)
    (W := fun k u => arcFraming G W i σ (L u) (P u) k) (contDiff_arcCurve h hP hPs)
    (contDiff_arcFraming h hP hPs hLs) (fun k u => periodic_arcCurve (W := W) (P u) k)
    (fun k u => arcCurve_deriv_ne_zero h (hP u) k)
    (fun u _ _ _ _ e => arcCurve_eq_imp h (hP u) e)
    (fun k u => isFraming_arcFraming h (hP u) (L u) k) (fun k => ?_) (fun k => ?_)
    (fun k => ?_) fun k => ?_
  · show arcCurve G W i (P 0) k = arcCurve G W i p k
    simp [P, st, smoothTransition.zero]
  · show arcFraming G W i σ (L 0) (P 0) k = arcFraming G W i σ l p k
    simp [P, L, st, smoothTransition.zero]
  · show arcCurve G W i (P 1) k = arcCurve G W i q k
    simp [P, st, smoothTransition.one]
  · show arcFraming G W i σ (L 1) (P 1) k = arcFraming G W i σ l' q k
    simp [P, L, st, smoothTransition.one]

/-- **The nearer link of an exchange** is an arc link on the right. -/
theorem isIsotopicVia_arcLink_near (h : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    {p : ℝ → ℂ} (hp : IsArc p) (hs : 0 < (p 0).re) (l : ℝ) :
    W.IsIsotopicVia (arcLink h hp l) (Equiv.refl _) := by
  have hb := isArc_bendArc (d := 1) (Or.inl rfl)
  have hfr : ∀ {f : ℝ → E3}, Periodic f 1 → ∀ u, f u = f (Int.fract u) := fun {f} hf u => by
    rw [show Int.fract u = u - ⌊u⌋ * (1 : ℝ) by rw [mul_one]; rfl]
    exact (hf.sub_int_mul_eq ⌊u⌋).symm
  have h0 : W.IsIsotopicVia (arcLink h hb 0) (Equiv.refl _) := by
    refine isIsotopicVia_of_curve_eq (U := W) (U' := arcLink h hb 0)
      (Equiv.refl (Fin W.numComponents)) (fun k => ?_) fun k => ?_
    all_goals rcases eq_or_ne k i with rfl | hk
    · funext u
      show arcCurve G W k (bendArc 1) k u = _
      simp only [arcCurve, Function.update_self, arcSplice]
      split_ifs with hle
      · rw [hfr (W.periodic k) u, (h.inside _ ⟨Int.fract_nonneg u, hle⟩).1,
          (uncurry_nearArc _).1]
        simp [bendArc, windowParam]
      · rfl
    · exact Function.update_of_ne hk _ _
    · funext u
      show arcFraming G W k σ 0 (bendArc 1) k u = _
      simp only [arcFraming, Function.update_self, arcSplice]
      split_ifs with hle
      · rw [hfr (W.isFraming k).periodic u, (h.inside _ ⟨Int.fract_nonneg u, hle⟩).2,
          crossField_zero,
          show nearArc (8 * Int.fract u - 2) = _ from (uncurry_nearArc (G := G) _).2]
        simp [bendArc, windowParam]
      · rfl
    · exact Function.update_of_ne hk _ _
  exact h0.trans (arcLink_isIsotopicVia h hb hp
    (by simpa [bendArc, Canon.arcBend_zero] using hs) 0 l)

/-- **The further link of an exchange** is an arc link on the left. -/
theorem isIsotopicVia_arcLink_far (h : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)
    {p : ℝ → ℂ} (hp : IsArc p) (hs : (p 0).re < 0) (l : ℝ) :
    W'.IsIsotopicVia (arcLink h hp l) E.symm := by
  have hb := isArc_bendArc (d := -1) (Or.inr rfl)
  have hper := h.isFrameMap.periodic
  have hfr : ∀ {f : ℝ → E3}, Periodic f 1 → ∀ u, f u = f (Int.fract u) := fun {f} hf u => by
    rw [show Int.fract u = u - ⌊u⌋ * (1 : ℝ) by rw [mul_one]; rfl]
    exact (hf.sub_int_mul_eq ⌊u⌋).symm
  have htube : ∀ y, tubeNormal G (farArc y) = tubeNormal G
      ((⟨-arcBend y, y⟩ : ℂ).arg / (2 * π), (‖(⟨-arcBend y, y⟩ : ℂ)‖ : ℂ)) := fun y => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (circleExp_farArc y)
    have hr : ((‖(⟨-arcBend y, y⟩ : ℂ)‖ : ℝ) : ℂ) = (farArc y).2 := by
      simp [farArc, Canon.arcRadius, Complex.norm_def, Complex.normSq_apply]
    rw [hr]
    set x := (⟨-arcBend y, y⟩ : ℂ).arg / (2 * π)
    have hx : farArc y = ((x, (farArc y).2) : ℝ × ℂ) + ((k : ℝ), 0) := by
      refine Prod.ext ?_ (by simp)
      simp only [Prod.fst_add, x]
      field_simp
      linarith
    conv_lhs => rw [hx]
    have hG : (fun p : ℝ × ℂ => uncurry G (p + ((k : ℝ), 0))) = uncurry G := funext fun p => by
      show G (p.1 + k) (p.2 + 0) = G p.1 p.2
      rw [add_zero, show p.1 + (k : ℝ) = p.1 + k * 1 by rw [mul_one]]
      exact (show Periodic (fun x => G x p.2) 1 from fun x => hper x _).int_mul k p.1
    rw [tubeNormal, tubeNormal, ← fderiv_comp_add_right ((k : ℝ), (0 : ℂ)), hG]
  have h0 : W'.IsIsotopicVia (arcLink h hb 0) E.symm := by
    have hc : ∀ k, arcCurve G W i (bendArc (-1)) k = W'.curve (E k) ∧
        arcFraming G W i σ 0 (bendArc (-1)) k = W'.framing (E k) := by
      intro k
      refine ⟨?_, ?_⟩
      all_goals rcases eq_or_ne k i with rfl | hk
      rotate_left
      · exact (Function.update_of_ne hk _ _).trans (h.others k hk).1.symm
      rotate_left
      · exact (Function.update_of_ne hk _ _).trans (h.others k hk).2.symm
      all_goals funext u
      · simp only [arcCurve, Function.update_self, arcSplice]
        split_ifs with hle
        · rw [hfr (W'.periodic _) u, (h.inside' _ ⟨Int.fract_nonneg u, hle⟩).1,
            uncurry_farArc hper]
          simp [bendArc, windowParam]
        · rw [hfr (W.periodic k) u, hfr (W'.periodic _) u,
            (h.outside _ ⟨(not_le.1 hle).le, (Int.fract_lt_one u).le⟩).1]
      · simp only [arcFraming, Function.update_self, arcSplice]
        split_ifs with hle
        · rw [hfr (W'.isFraming _).periodic u, (h.inside' _ ⟨Int.fract_nonneg u, hle⟩).2,
            crossField_zero, htube]
          simp [bendArc, windowParam]
        · rw [hfr (W.isFraming k).periodic u, hfr (W'.isFraming _).periodic u,
            (h.outside _ ⟨(not_le.1 hle).le, (Int.fract_lt_one u).le⟩).2]
    refine isIsotopicVia_of_curve_eq (U := W') (U' := arcLink h hb 0) E.symm (fun k => ?_)
      fun k => ?_
    · exact (hc _).1.trans (congrArg W'.curve (E.apply_symm_apply k))
    · exact (hc _).2.trans (congrArg W'.framing (E.apply_symm_apply k))
  exact h0.trans (arcLink_isIsotopicVia h hb hp
    (by simpa [bendArc, Canon.arcBend_zero] using neg_pos.2 hs) 0 l)

end HandleCalculus

end
