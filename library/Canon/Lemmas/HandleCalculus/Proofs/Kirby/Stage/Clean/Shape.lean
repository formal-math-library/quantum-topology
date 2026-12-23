/-
Crossings in position shaped into windows.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Shift

/-!
# Windows from crossings in position

Shrunk tubes with crossings in position are bent, in narrow windows and with the normal coordinate
kept in order, into lines of the charts of the ovals.  Thin neighbourhoods of the rows at small
phases then meet them only in the windows.

## Main definitions

* `HandleCalculus.Calculus.mixPoint`.

## Main results

* `HandleCalculus.Calculus.HasCrossings.exists_shaped`.
-/

noncomputable section

open Set Metric Function Module Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k d n : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}
  {η θ : ℝ} {D : CrossingData k d n} {K : Fin d → ℝ × ℂ → Y.carrier}
  {e κ phase : Fin n → ℝ}

/-- Left of the columns, near the rows, nothing moves. -/
theorem IsColumnLevel.leftStrip (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m) {w : ℂ}
    (hre : w.re ∈ Ioo (-(46 / 100) : ℝ) (-(1 / 4))) (him : |w.im| ≤ 1 / 8) :
    w ∈ planeDomain k ∧ w ∈ levelDomain k ∧ holePush β (pairCentre k) w = w := by
  have hn : ‖w‖ < 1 / 2 := by
    have h2 := Complex.sq_norm w
    rw [Complex.normSq_apply] at h2
    nlinarith [hre.1, hre.2, sq_abs w.im, abs_nonneg w.im, norm_nonneg w]
  have hpd : w ∈ planeDomain k := ⟨hn, fun i e' => by
    obtain ⟨x, l, hx, hc⟩ := pairCentre_eq i
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rw [e', hc] at hre <;> norm_num at hre⟩
  have e1 : planePush k α w = w :=
    IsColumnLevel.planePush_eq_self h.radial.eq_self (by linarith [hre.2])
  refine ⟨hpd, by simpa [e1] using h.push_mem hpd, ?_⟩
  have := h.unpush_push hpd
  rwa [e1] at this

/-- The mixture, by the weight `v`, of the shrunk normal coordinates and those of a window. -/
def mixPoint (ε ρ e κ φ y : ℝ) (v : ℝ) (q : ℝ × ℂ) : ℝ × ℂ :=
  (φ + ((1 - v) * ρ + v * (ε / 8)) * q.2.im,
    ⟨(1 - v) * (windowAbscissa + e * (ρ * q.2.re)) +
      v * (9 / 20 * squashReal (-3 + e * (q.2.re / 8))), y + e * κ * q.1⟩)

/-- The abscissa of the mixture, as a function of the real part. -/
theorem exists_deriv_mixPoint_re {ε ρ e κ φ y v t : ℝ} (hρ : 0 < ρ) (he : e = 1 ∨ e = -1)
    (hv : v ∈ Icc (0 : ℝ) 1) (r b : ℝ) : ∃ f, f ≠ 0 ∧
      HasDerivAt (fun r : ℝ => (mixPoint ε ρ e κ φ y v (t, ⟨r, b⟩)).2.re) f r := by
  set z := -3 + e * (r / 8)
  have hq := hasDerivAt_squashReal z
  have hz : HasDerivAt (fun r : ℝ => -3 + e * (r / 8)) (e * (1 / 8)) r :=
    (((hasDerivAt_id r).div_const 8).const_mul e).const_add (-3)
  refine ⟨(1 - v) * (e * (ρ * 1)) +
      v * (9 / 20 * (1 / (√(1 + z ^ 2) * (1 + z ^ 2)) * (e * (1 / 8)))),
    ?_, (((((hasDerivAt_id r).const_mul ρ).const_mul e).const_add windowAbscissa).const_mul
      (1 - v)).add
      (((hq.comp r hz).const_mul (9 / 20)).const_mul v)⟩
  have hpos : 0 < (1 - v) * ρ + v * (9 / 20 * (1 / (√(1 + z ^ 2) * (1 + z ^ 2)) * (1 / 8))) := by
    rcases eq_or_lt_of_le hv.2 with rfl | hv'
    · simp only [sub_self, zero_mul, one_mul, zero_add]
      positivity
    · have := mul_pos (sub_pos.2 hv') hρ
      have h2 : 0 ≤ v * (9 / 20 * (1 / (√(1 + z ^ 2) * (1 + z ^ 2)) * (1 / 8))) :=
        mul_nonneg hv.1 (by positivity)
      linarith
  rcases he with rfl | rfl <;> intro h0 <;> nlinarith

/-- The phase slope of the mixture is positive. -/
theorem mixWeight_pos {ε ρ v : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < (1 - v) * ρ + v * (ε / 8) := by
  rcases eq_or_lt_of_le hv.2 with rfl | hv'
  · linarith
  · nlinarith [mul_pos (sub_pos.2 hv') hρ, hv.1]

/-- The mixture is one-to-one. -/
theorem mixPoint_injective {ε ρ e κ φ y v v' : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hκ : κ ≠ 0)
    (he : e = 1 ∨ e = -1) (hv : v ∈ Icc (0 : ℝ) 1) {q q' : ℝ × ℂ} (hq : q.1 = q'.1 → v = v')
    (h : mixPoint ε ρ e κ φ y v q = mixPoint ε ρ e κ φ y v' q') : q = q' := by
  obtain ⟨t, w⟩ := q
  obtain ⟨t', w'⟩ := q'
  have hy := congrArg (fun p : ℝ × ℂ => p.2.im) h
  simp only [mixPoint, add_right_inj] at hy
  have ht : t = t' := by
    rcases he with rfl | rfl <;> simpa [hκ] using hy
  subst ht
  obtain rfl := hq rfl
  have h1 := congrArg Prod.fst h
  simp only [mixPoint, add_right_inj] at h1
  have him : w.im = w'.im := mul_left_cancel₀ (mixWeight_pos hε hρ hv).ne' h1
  have h2 := congrArg (fun p : ℝ × ℂ => p.2.re) h
  refine Prod.ext rfl (Complex.ext ?_ him)
  by_contra hne
  obtain ⟨a, b, hab, e'⟩ : ∃ a b, a < b ∧ (mixPoint ε ρ e κ φ y v (t, ⟨a, w.im⟩)).2.re =
      (mixPoint ε ρ e κ φ y v (t, ⟨b, w.im⟩)).2.re := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨_, _, hlt, by simpa [mixPoint] using h2⟩
    · exact ⟨_, _, hlt, by simpa [mixPoint] using h2.symm⟩
  choose f hf hd using fun r => exists_deriv_mixPoint_re (ε := ε) (κ := κ) (φ := φ) (y := y)
    (t := t) hρ he hv r w.im
  obtain ⟨x, -, hx⟩ := exists_hasDerivAt_eq_zero hab
    (fun x _ => (hd x).continuousAt.continuousWithinAt) e' fun x _ => hd x
  exact hf x hx

/-- The mixture is smooth in all that varies. -/
theorem contDiff_mixPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε ρ e κ φ y : ℝ) {v t : E → ℝ} {z : E → ℂ} (hv : ContDiff ℝ ∞ v) (ht : ContDiff ℝ ∞ t)
    (hz : ContDiff ℝ ∞ z) : ContDiff ℝ ∞ fun x => mixPoint ε ρ e κ φ y (v x) (t x, z x) := by
  have h1 : ContDiff ℝ ∞ fun x => φ + ((1 - v x) * ρ + v x * (ε / 8)) * (z x).im :=
    contDiff_const.add ((((contDiff_const.sub hv).mul contDiff_const).add
      (hv.mul contDiff_const)).mul (Complex.imCLM.contDiff.comp hz))
  have hr : ContDiff ℝ ∞ fun x => (z x).re := Complex.reCLM.contDiff.comp hz
  have h2 : ContDiff ℝ ∞ fun x => (1 - v x) * (windowAbscissa + e * (ρ * (z x).re)) +
      v x * (9 / 20 * squashReal (-3 + e * ((z x).re / 8))) :=
    ((contDiff_const.sub hv).mul (contDiff_const.add (contDiff_const.mul
      (contDiff_const.mul hr)))).add (hv.mul (contDiff_const.mul (contDiff_squashReal.comp
        (contDiff_const.add (contDiff_const.mul (hr.div_const 8))))))
  have h3 : ContDiff ℝ ∞ fun x => y + e * κ * t x := contDiff_const.add (contDiff_const.mul ht)
  have h4 : ContDiff ℝ ∞ fun x => (Complex.equivRealProdCLM.symm
      ((1 - v x) * (windowAbscissa + e * (ρ * (z x).re)) +
        v x * (9 / 20 * squashReal (-3 + e * ((z x).re / 8))), y + e * κ * t x)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (h2.prodMk h3)
  convert h1.prodMk h4 using 1
  funext x
  refine Prod.ext rfl ?_
  apply Complex.ext <;> simp [mixPoint, Complex.equivRealProdCLM_symm_apply]

/-- The mixture, its weight moving with the parameter, has bijective differentials. -/
theorem bijective_fderiv_mixPoint {ε ρ e κ φ y : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hκ : κ ≠ 0)
    (he : e = 1 ∨ e = -1) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg01 : ∀ t, g t ∈ Icc (0 : ℝ) 1)
    (q : ℝ × ℂ) : Bijective (fderiv ℝ (fun q => mixPoint ε ρ e κ φ y (g q.1) q) q) := by
  obtain ⟨t, w⟩ := q
  set F : ℝ × ℂ → ℝ × ℂ := fun q => mixPoint ε ρ e κ φ y (g q.1) q
  set L := fderiv ℝ F (t, w)
  have hF : HasFDerivAt F L (t, w) :=
    ((contDiff_mixPoint ε ρ e κ φ y (hg.comp contDiff_fst) contDiff_fst contDiff_snd).differentiable
      (by simp) _).hasFDerivAt
  have hi : Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
    obtain ⟨a, b⟩ := v
    set c : ℝ → ℝ × ℂ := fun r => (t, w) + r • (a, b)
    have hc : HasDerivAt c (a, b) 0 := by
      simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, b) : ℝ × ℂ)).const_add (t, w)
    have hFc : HasDerivAt (F ∘ c) 0 0 := by
      have h0 : c 0 = (t, w) := by simp [c]
      rw [← hv]
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [h0]; exact hF) hc
    have hy : HasDerivAt (fun r : ℝ => y + e * κ * (t + r * a)) 0 0 :=
      ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hFc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
          simp [F, c, mixPoint]) |>.congr_deriv (by simp)
    have hy' : HasDerivAt (fun r : ℝ => y + e * κ * (t + r * a)) (e * κ * (1 * a)) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add t).const_mul (e * κ)).const_add y
    have ha : a = 0 := by
      have := hy'.unique hy
      rcases he with rfl | rfl <;> simpa [hκ] using this
    subst ha
    have hp : HasDerivAt (fun r : ℝ => φ + ((1 - g t) * ρ + g t * (ε / 8)) * (w.im + r * b.im))
        0 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hFc)
        |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by simp [F, c, mixPoint]) |>.congr_deriv (by simp)
    have hp' : HasDerivAt (fun r : ℝ => φ + ((1 - g t) * ρ + g t * (ε / 8)) * (w.im + r * b.im))
        (((1 - g t) * ρ + g t * (ε / 8)) * (1 * b.im)) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).mul_const b.im).const_add w.im).const_mul _).const_add φ
    have hbi : b.im = 0 := by
      have := hp'.unique hp
      simpa [(mixWeight_pos hε hρ (hg01 t)).ne'] using this
    obtain ⟨f, hf, hfd⟩ := exists_deriv_mixPoint_re (ε := ε) (κ := κ) (φ := φ) (y := y) (t := t)
      hρ he (hg01 t) w.re w.im
    have hl : HasDerivAt (fun r : ℝ => w.re + r * b.re) (1 * b.re) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const b.re).const_add w.re
    have hx' : HasDerivAt ((fun r : ℝ => (mixPoint ε ρ e κ φ y (g t) (t, ⟨r, w.im⟩)).2.re) ∘
        fun r : ℝ => w.re + r * b.re) (f * (1 * b.re)) 0 :=
      (hfd.congr_of_eventuallyEq
        (f₁ := fun r : ℝ => (mixPoint ε ρ e κ φ y (g t) (t, ⟨r, w.im⟩)).2.re)
        (Filter.Eventually.of_forall fun r => rfl)).comp_of_eq 0 hl (by simp)
    have hx : HasDerivAt ((fun r : ℝ => (mixPoint ε ρ e κ φ y (g t) (t, ⟨r, w.im⟩)).2.re) ∘
        fun r : ℝ => w.re + r * b.re) 0 0 :=
      ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hFc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
          simp [F, c, mixPoint, hbi]) |>.congr_deriv (by simp)
    have hbr : b.re = 0 := by
      have := hx'.unique hx
      simpa [hf] using this
    exact Prod.ext rfl (Complex.ext hbr hbi)
  exact ⟨hi, LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩

/-- At the weight one the mixture is a line of the chart of the oval. -/
theorem windowPiece_eq_mixPoint (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)
    {ε ρ e κ φ sc : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hκ : 0 < κ) (he : e = 1 ∨ e = -1)
    (hsc : sc = ε * rowGap k / (4 * κ)) (l : Fin k) {t : ℝ} (ht : |t| < sc) (w : ℂ) :
    windowPiece k A ψ ε l e φ (fun _ => -3 * e) (unsquashReal (t / sc), w) =
      levelPoint k A ψ β (mixPoint ε ρ e κ φ (rowHeight k l) 1 (t, Cerf.squeeze w)) := by
  have hg := (rowGap_mem k).1
  have hsc0 : 0 < sc := by rw [hsc]; have := hε.1; positivity
  set u : ℂ := e • (⟨unsquashReal (t / sc), -3 * e + (Cerf.squeeze w).re / 8⟩ : ℂ)
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> ring
  have hure : squashReal u.re = e * (t / sc) := by
    have h1 : |t / sc| < 1 := by rwa [abs_div, abs_of_pos hsc0, div_lt_one hsc0]
    rcases he with rfl | rfl
    · simp [u, squashReal_unsquashReal h1]
    · have : squashReal (-unsquashReal (t / sc)) = -squashReal (unsquashReal (t / sc)) := by
        simp [squashReal, neg_div]
      simp [u, this, squashReal_unsquashReal h1]
  have huim : u.im = -3 + e * ((Cerf.squeeze w).re / 8) := by
    simp only [u, Complex.smul_im, smul_eq_mul]
    linear_combination (-3 : ℝ) * hee
  have hov : ovalPoint k ε l u = (mixPoint ε ρ e κ φ (rowHeight k l) 1 (t, Cerf.squeeze w)).2 := by
    refine Complex.ext ?_ ?_
    · simp [ovalPoint, mixPoint, huim]
    · simp only [ovalPoint, mixPoint, hure, hsc]
      field_simp [hε.1.ne']
  have hb : |(Cerf.squeeze w).re| < 2 :=
    (Complex.abs_re_le_norm _).trans_lt (Cerf.norm_squeeze_lt w)
  have hre : (ovalPoint k ε l u).re ∈ Ioo (-(46 / 100) : ℝ) (-(1 / 4)) := by
    simp only [ovalPoint]
    have h1 : u.im ≤ -(11 / 4) := by
      rw [huim]
      rcases he with rfl | rfl <;> obtain ⟨h1, h2⟩ := abs_lt.1 hb <;> linarith
    have h2 := squashReal_lt_of_le h1
    constructor <;>
      linarith [(abs_lt.1 (abs_squashReal_lt_one u.im)).1]
  have him : |(ovalPoint k ε l u).im| ≤ 1 / 8 := by
    have h1 := abs_im_ovalPoint_sub_le hε l u
    have h2 := abs_rowHeight_le l
    have h3 := abs_sub_abs_le_abs_sub (ovalPoint k ε l u).im (rowHeight k l)
    nlinarith [hε.2]
  rw [windowPiece, levelPoint]
  congr 2
  refine Prod.ext ?_ ?_
  · simp [mixPoint]
    ring
  · show ovalPoint k ε l u = _
    rw [← hov, (h.leftStrip hre him).2.2]

/-- The mixture stays in the strip left of the columns. -/
theorem mixPoint_mem_strip {ε ρ e κ φ v : ℝ} (hρ : ρ ≤ 1 / 400) (hρ0 : 0 < ρ)
    (he : e = 1 ∨ e = -1) (hv : v ∈ Icc (0 : ℝ) 1) {l : Fin k} {t : ℝ} {z : ℂ} (hz : ‖z‖ < 2)
    (ht : |κ * t| < rowGap k) :
    (mixPoint ε ρ e κ φ (rowHeight k l) v (t, z)).2.re ∈ Ioo (-(46 / 100) : ℝ) (-(1 / 4)) ∧
      |(mixPoint ε ρ e κ φ (rowHeight k l) v (t, z)).2.im| ≤ 1 / 8 := by
  obtain ⟨hz1, hz2⟩ := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  have hw := windowAbscissa_mem
  have hA : windowAbscissa + e * (ρ * z.re) ∈ Ioo (-(46 / 100) : ℝ) (-(1 / 4)) := by
    rcases he with rfl | rfl <;> constructor <;> nlinarith [hw.1, hw.2]
  have hB : 9 / 20 * squashReal (-3 + e * (z.re / 8)) ∈ Ioo (-(46 / 100) : ℝ) (-(1 / 4)) := by
    have h1 : -3 + e * (z.re / 8) ≤ -(11 / 4) := by rcases he with rfl | rfl <;> linarith
    have h2 := squashReal_lt_of_le h1
    constructor <;> linarith [(abs_lt.1 (abs_squashReal_lt_one (-3 + e * (z.re / 8)))).1]
  refine ⟨convex_Ioo (-(46 / 100) : ℝ) (-(1 / 4)) hA hB (sub_nonneg.2 hv.2) hv.1 (by ring), ?_⟩
  show |rowHeight k l + e * κ * t| ≤ 1 / 8
  have h1 : |e * κ * t| < rowGap k := by
    rcases he with rfl | rfl <;> simpa using ht
  linarith [abs_add_le (rowHeight k l) (e * κ * t), abs_rowHeight_le l]

/-- **Away from the crossings.**  Near the cores outside narrow windows small phases keep away from
the rows. -/
theorem HasCrossings.exists_clear (hK : HasCrossings k A ψ β j η D K)
    (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m) (hθ : HasMargin k j θ D K)
    (W : Windows d n) (hWc : W.comp = D.comp) (hWm : W.mid = D.mid) :
    ∃ b > (0 : ℝ), ∃ r > (0 : ℝ), ∀ i s w, W.IsOutside i s → ‖w‖ < r →
      firstCoord (j (K i (s, w))) ≠ 0 ∧ ∀ l,
        |(holePush β (pairCentre k) (secondCoord (j (K i (s, w))))).im - rowHeight k l| ≤ b →
          θ * ‖firstCoord (j (K i (s, w)))‖ < |(firstCoord (j (K i (s, w)))).im| := by
  set q : Fin d → ℝ × ℂ → ℂ := fun i p => firstCoord (j (K i p))
  set z : Fin d → ℝ × ℂ → ℝ := fun i p =>
    (holePush β (pairCentre k) (secondCoord (j (K i p)))).im
  have hKc : ∀ i, Continuous fun p => j (K i p) := fun i =>
    h.isLevelCopy.1.continuous.comp (hK.isCores.contMDiff i).continuous
  have hq : ∀ i, Continuous (q i) := fun i =>
    Kirby.Straightening.contDiff_firstCoord.continuous.comp (hKc i)
  have key : ∀ i, ∀ᶠ x : ℂ × ℝ in 𝓝 (0, 0), ∀ s ∈ Icc (0 : ℝ) (2 * π) ∩ {s | W.IsOutside i s},
      q i (s, x.1) ≠ 0 ∧ ∀ l, |z i (s, x.1) - rowHeight k l| ≤ x.2 →
        θ * ‖q i (s, x.1)‖ < |(q i (s, x.1)).im| := fun i => by
    refine (isCompact_Icc.inter_right (W.isClosed_isOutside i))
      |>.eventually_forall_of_forall_eventually fun s hs => ?_
    obtain ⟨hw, -⟩ := h.exists_levelPoint_eq (hK.firstCoord_ne_zero i s)
    set arg : (ℂ × ℝ) × ℝ → ℝ × ℂ := fun x => (x.2, x.1.1)
    have harg : Continuous arg := by fun_prop
    have hqc : ContinuousAt (fun x => q i (arg x)) (((0 : ℂ), (0 : ℝ)), s) :=
      ((hq i).comp harg).continuousAt
    have hzc : ContinuousAt (fun x => z i (arg x)) (((0 : ℂ), (0 : ℝ)), s) := by
      have hp : ContinuousAt (holePush β (pairCentre k)) (secondCoord (j (K i (s, 0)))) :=
        (contDiffAt_holePush h.radial.contDiff_inv fun a =>
          ⟨(IsColumnLevel.profile k).pos.trans (hw.2 a),
          h.radial.inv_map ▸ h.radial.strictMono_inv (hw.2 a)⟩).continuousAt
      exact Complex.continuous_im.continuousAt.comp (hp.comp_of_eq
        ((Kirby.Straightening.contDiff_secondCoord.continuous.comp
          ((hKc i).comp harg)).continuousAt) rfl)
    refine (hqc.eventually_ne (hK.firstCoord_ne_zero i s)).and (Filter.eventually_all.2 fun l => ?_)
    by_cases hl : z i (s, 0) = rowHeight k l
    · have hm : θ * ‖q i (s, 0)‖ < |(q i (s, 0)).im| := by
        have hrow : (secondCoord (j (K i (s, 0)))).im = rowHeight k l := by
          rw [← h.push_unpush hw]
          exact (h.im_planePush_eq_iff (h.unpush_mem hw) l).2 hl
        rcases hθ i s l hrow with h1 | ⟨c, z', hc, -, rfl⟩
        · exact h1
        · have := hs.2 c z' (hWc ▸ hc)
          rw [hWm, show D.mid c + z' * (2 * π) - D.mid c - z' * (2 * π) = (0 : ℝ) by ring,
            abs_zero] at this
          linarith [W.inner_pos c]
      exact ((continuousAt_const.mul hqc.norm).eventually_lt
        (Complex.continuous_im.continuousAt.comp hqc).abs hm).mono fun x hx _ => hx
    · have hlt : (0 : ℝ) < |z i (s, 0) - rowHeight k l| := abs_pos.2 (sub_ne_zero.2 hl)
      exact ((continuous_snd.comp continuous_fst).continuousAt.eventually_lt
        (hzc.sub continuousAt_const).abs hlt).mono fun x hx hle => absurd hle (not_le.2 hx)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 key)
  refine ⟨R / 2, by positivity, R / 2, by positivity, fun i s w hs hw => ?_⟩
  obtain ⟨a, ha⟩ := Cerf.exists_add_int_mem_Icc s
  have eK : K i (s + a * (2 * π), w) = K i (s, w) :=
    Cerf.apply_add_int (hK.isCores.periodic i) a s w
  have hs' : W.IsOutside i (s + a * (2 * π)) := fun c a' hc => by
    have := hs c (a' - a) hc
    rwa [show s + a * (2 * π) - W.mid c - a' * (2 * π) =
      s - W.mid c - ((a' - a : ℤ) : ℝ) * (2 * π) by push_cast; ring]
  have h1 := hball (y := (w, R / 2)) (by
    rw [Prod.dist_eq, dist_zero_right, Real.dist_eq, sub_zero, max_lt_iff, abs_of_pos (by linarith)]
    constructor <;> linarith) i (s + a * (2 * π)) ⟨ha, hs'⟩
  simp only [q, z, eK] at h1
  exact h1

/-- The middle is the only point of a straight piece on a row. -/
theorem eq_of_im_mixPoint_eq {ε ρ e κ φ v : ℝ} {l l' : Fin k} {t : ℝ} {z : ℂ} (hκ : 0 < κ)
    (he : e = 1 ∨ e = -1) (ht : |κ * t| < rowGap k / 4)
    (hl : (mixPoint ε ρ e κ φ (rowHeight k l) v (t, z)).2.im = rowHeight k l') :
    l = l' ∧ t = 0 := by
  simp only [mixPoint] at hl
  have hrow : l = l' := by
    by_contra hne
    have := rowGap_le_abs_sub hne
    rw [show rowHeight k l - rowHeight k l' = -(e * κ * t) by linarith, abs_neg] at this
    have h1 : |e * κ * t| < rowGap k / 4 := by rcases he with rfl | rfl <;> simpa using ht
    linarith [(rowGap_mem k).1]
  subst hrow
  refine ⟨rfl, ?_⟩
  have : e * κ * t = 0 := by linarith
  rcases he with rfl | rfl <;> simpa [hκ.ne'] using this

/-- A straight piece meets the neighbourhood of a row only in its window. -/
theorem window_of_im_mixPoint_eq {ε ρ e κ φ v : ℝ} {l l' : Fin k} {t : ℝ} {z u : ℂ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hκ : 0 < κ) (he : e = 1 ∨ e = -1) (ht : |κ * t| < rowGap k / 4)
    (hu : |u.re| < 16)
    (hl : (mixPoint ε ρ e κ φ (rowHeight k l) v (t, z)).2.im = (ovalPoint k ε l' u).im) :
    l = l' ∧ |t| < ε * rowGap k / (4 * κ) * squashReal 16 := by
  have hg := (rowGap_mem k).1
  have hyl := abs_im_ovalPoint_sub_le hε l' u
  simp only [mixPoint, ovalPoint] at hl
  simp only [ovalPoint, add_sub_cancel_left] at hyl
  have hrow : l = l' := by
    by_contra hne
    have := rowGap_le_abs_sub hne
    rw [show rowHeight k l - rowHeight k l' =
      ε * (rowGap k / 4) * squashReal u.re - e * κ * t by linarith] at this
    have h1 : |e * κ * t| < rowGap k / 4 := by rcases he with rfl | rfl <;> simpa using ht
    nlinarith [abs_sub (ε * (rowGap k / 4) * squashReal u.re) (e * κ * t), hε.2]
  subst hrow
  refine ⟨rfl, ?_⟩
  have habs : |squashReal u.re| < squashReal 16 := by
    have hodd : squashReal (-16) = -squashReal 16 := by simp [squashReal, neg_div]
    obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
    exact abs_lt.2 ⟨hodd ▸ strictMono_squashReal hu1, strictMono_squashReal hu2⟩
  have h1 : κ * |t| = ε * (rowGap k / 4) * |squashReal u.re| := by
    have h2 := congrArg abs (show e * κ * t = ε * (rowGap k / 4) * squashReal u.re by linarith)
    rcases he with rfl | rfl <;>
      simpa [abs_mul, abs_of_pos hκ, abs_of_pos hε.1,
        abs_of_pos (show 0 < rowGap k / 4 by linarith)] using h2
  refine lt_of_mul_lt_mul_left ?_ hκ.le
  rw [h1, show κ * (ε * rowGap k / (4 * κ) * squashReal 16) =
    ε * (rowGap k / 4) * squashReal 16 by field_simp [hκ.ne']]
  exact mul_lt_mul_of_pos_left habs (mul_pos hε.1 (by linarith))

/-- A margin keeps off the small phases. -/
theorem lt_abs_of_margin {θ r φ : ℝ} (hr : 0 < r) {z : ℂ} (hz : z = r • (Circle.exp φ : ℂ))
    (h : θ * ‖z‖ < |z.im|) : θ < |φ| := by
  rw [hz, norm_smul, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one, Complex.smul_im,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_im, smul_eq_mul, abs_mul, abs_of_pos hr,
    mul_comm θ] at h
  exact (lt_of_mul_lt_mul_left h hr.le).trans_le Real.abs_sin_le_abs

/-- The windows about the crossings. -/
def HasCrossings.windows (hK : HasCrossings k A ψ β j η D K) {η₀ : ℝ} (h₀ : 0 < η₀) (h₁ : η₀ ≤ η) :
    Windows d n where
  comp := D.comp
  mid := D.mid
  inner _ := η₀ / 2
  outer _ := η₀
  inner_pos _ := by linarith
  inner_lt _ := by linarith
  separated c c' z hc hz := hK.separated c c' z hc (by linarith)

/-- **Bent pieces.**  In the windows a shrunk map becomes, by pieces keeping off the rest, straight
pieces in the charts of the ovals. -/
theorem HasCrossings.eventually_exists_mixed (hK : HasCrossings k A ψ β j η D K)
    (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)
    (hκ : ∀ c, 0 < κ c) (he : ∀ c, e c = 1 ∨ e c = -1)
    (hpoint : ∀ c, D.point c =
      normalPoint (phase c, ⟨windowAbscissa, rowHeight k (D.row c)⟩) (e c) (κ c))
    {η₀ a b rc δ ε : ℝ} (h₀ : 0 < η₀) (h₁ : η₀ < η) (hη₀κ : ∀ c, κ c * η₀ < rowGap k / 4)
    (hclear : ∀ i s w, (hK.windows h₀ h₁.le).IsOutside i s → ‖w‖ < rc →
      firstCoord (j (K i (s, w))) ≠ 0 ∧ ∀ l,
        |(holePush β (pairCentre k) (secondCoord (j (K i (s, w))))).im - rowHeight k l| ≤ b →
          θ * ‖firstCoord (j (K i (s, w)))‖ < |(firstCoord (j (K i (s, w)))).im|)
    (hrc : 0 < rc) (ha : 0 < a) (haη : a ≤ η₀ / 2) (haκ : ∀ c, κ c * a ≤ b)
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 4)) (hδ : 0 < δ)
    (hδp : ∀ c c', c ≠ c' → δ < |phase c - phase c'|) (hδθ : ∀ c, |phase c| + δ < θ)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hεδ : 4 * ε ≤ δ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 2 * ρ < rc ∧ ∃ T₀ : Fin d → ℝ × ℂ → Y.carrier,
      Cerf.IsTubes T₀ ∧ (∀ i p, T₀ i p ∈ leftRegion j (1 / 32)) ∧
      IsLeftIsotopic k (pairCentre k) j (Cerf.shrink ρ K) T₀ ∧
      (∀ c t (z : ℤ) w, |t| < η₀ → ∃ v ∈ Icc (0 : ℝ) 1, (|t| ≤ a / 2 → v = 1) ∧
        T₀ (D.comp c) (D.mid c + t + z * (2 * π), w) = levelPoint k A ψ β
          (mixPoint ε ρ (e c) (κ c) (phase c) (rowHeight k (D.row c)) v (t, Cerf.squeeze w)) ∧
        (mixPoint ε ρ (e c) (κ c) (phase c) (rowHeight k (D.row c)) v (t, Cerf.squeeze w)).2 ∈
          levelDomain k ∧
        holePush β (pairCentre k)
          (mixPoint ε ρ (e c) (κ c) (phase c) (rowHeight k (D.row c)) v (t, Cerf.squeeze w)).2 =
          (mixPoint ε ρ (e c) (κ c) (phase c) (rowHeight k (D.row c)) v (t, Cerf.squeeze w)).2) ∧
      ∀ i s w, (hK.windows h₀ h₁.le).IsOutside i s → T₀ i (s, w) = Cerf.shrink ρ K i (s, w) := by
  set W := hK.windows h₀ h₁.le
  have hη := hK.eta_pos
  have hg := (rowGap_mem k).1
  have hκt : ∀ c t, |t| ≤ η₀ → |κ c * t| < rowGap k / 4 := fun c t ht => by
    rw [abs_mul, abs_of_pos (hκ c)]
    exact (mul_le_mul_of_nonneg_left ht (hκ c).le).trans_lt (hη₀κ c)
  set g : ℝ → ℝ := fun t => Cerf.bump (2 * t / a)
  have hg01 : ∀ t, g t ∈ Icc (0 : ℝ) 1 := fun t => Cerf.bump_mem_Icc _
  have hgc : ContDiff ℝ ∞ g :=
    Cerf.contDiff_bump.comp ((contDiff_const.mul contDiff_id).div_const a)
  have hg0 : ∀ t, 3 / 4 * a ≤ |t| → g t = 0 := fun t ht => Cerf.bump_eq_zero (by
    rw [abs_div, abs_mul, abs_two, abs_of_pos ha, le_div_iff₀ ha]
    linarith)
  have hg1 : ∀ t, |t| ≤ a / 2 → g t = 1 := fun t ht => Cerf.bump_eq_one (by
    rw [abs_div, abs_mul, abs_two, abs_of_pos ha, div_le_one ha]
    linarith)
  -- the radius
  obtain ⟨U, -, hIU, r, hr, hU⟩ := Cerf.exists_radius (K := fun _ : ℝ => K)
    (fun i => (hK.isCores.contMDiff i).comp contMDiff_snd) (fun _ => hK.isCores.periodic)
    (isCompact_singleton (x := (0 : ℝ))) fun _ _ => hK.isCores
  obtain ⟨r', hr', hL⟩ := IsColumnLevel.exists_radius_left h.isLevelCopy.1.continuous
    (K := fun _ : ℝ => K) (fun i => (hK.isCores.contMDiff i).continuous.comp continuous_snd)
    (fun _ => hK.isCores.periodic) fun _ _ => hK.mem_leftRegion
  have hpev : (0 : ℝ) < min (min r r') (min rc (min η (min δ (1 / 50)))) / 8 := by positivity
  filter_upwards [Ioo_mem_nhdsGT hpev] with ρ hρ
  have hρ0 := hρ.1
  simp only [mem_Ioo, lt_div_iff₀ (by norm_num : (0 : ℝ) < 8), lt_min_iff] at hρ
  obtain ⟨-, ⟨hρr, hρr'⟩, hρrc, hρη, hρδ, hρ50⟩ := hρ
  have hsq : ∀ w, ‖Cerf.squeezeMix 0 ρ w‖ < 2 * ρ := Cerf.norm_squeezeMix_zero_lt hρ0
  set S := Cerf.shrink ρ K
  have hS : Cerf.IsTubes S := Cerf.isTubes_squeezeMix (fun i => hK.isCores.contMDiff i)
    hK.isCores.periodic (hU 0 (hIU rfl)).1 (hU 0 (hIU rfl)).2 le_rfl hρ0.le (by linarith)
    fun w => mem_ball_zero_iff.2 ((hsq w).trans (by linarith))
  set v : ℝ → ℝ → ℝ := fun u t => smoothTransition u * g t
  have hv : ∀ u t, v u t ∈ Icc (0 : ℝ) 1 := fun u t =>
    ⟨mul_nonneg (smoothTransition.nonneg u) (hg01 t).1,
      mul_le_one₀ (smoothTransition.le_one u) (hg01 t).1 (hg01 t).2⟩
  set P : ℝ → Fin n → ℝ × ℂ → ℝ × ℂ := fun u c p =>
    mixPoint ε ρ (e c) (κ c) (phase c) (rowHeight k (D.row c)) (v u p.1) (p.1, Cerf.squeeze p.2)
  set G : ℝ → Fin n → ℝ × ℂ → Y.carrier := fun u c p => levelPoint k A ψ β (P u c p)
  have hstrip : ∀ u c t w, |t| ≤ η₀ →
      (P u c (t, w)).2.re ∈ Ioo (-(46 / 100) : ℝ) (-(1 / 4)) ∧ |(P u c (t, w)).2.im| ≤ 1 / 8 :=
    fun u c t w ht => mixPoint_mem_strip (by linarith) hρ0 (he c) (hv u t)
      (Cerf.norm_squeeze_lt w) ((hκt c t ht).trans_le (by linarith))
  have hdom : ∀ u c t w, |t| ≤ η₀ → (P u c (t, w)).2 ∈ levelDomain k := fun u c t w ht =>
    (h.leftStrip (hstrip u c t w ht).1 (hstrip u c t w ht).2).2.1
  have hfirst : ∀ u c t w, |t| ≤ η₀ → ∀ (φ : ℝ),
      φ = (P u c (t, w)).1 → |φ| < θ ∧ |φ - phase c| < δ / 2 := by
    rintro u c t w - φ rfl
    obtain ⟨h1, h2⟩ := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (Cerf.norm_squeeze_lt w))
    have hcoef : (1 - v u t) * ρ + v u t * (ε / 8) ≤ max ρ (ε / 8) := by
      nlinarith [le_max_left ρ (ε / 8), le_max_right ρ (ε / 8), (hv u t).1, (hv u t).2]
    have hcoef0 := mixWeight_pos hε.1 hρ0 (hv u t)
    have hm : max ρ (ε / 8) < δ / 4 := max_lt (by linarith) (by linarith [hε.1])
    have hdiff : |(P u c (t, w)).1 - phase c| < δ / 2 := by
      simp only [P, mixPoint, add_sub_cancel_left, abs_mul, abs_of_pos hcoef0]
      exact (mul_le_mul hcoef (abs_le.2 ⟨h1.le, h2.le⟩) (abs_nonneg _)
        (hcoef0.le.trans hcoef)).trans_lt (by linarith)
    refine ⟨?_, hdiff⟩
    linarith [abs_sub_abs_le_abs_sub (P u c (t, w)).1 (phase c), hδθ c]
  have hwall : ∀ u c t w, |t| ≤ η₀ → secondCoord (j (G u c (t, w))) = (P u c (t, w)).2 ∧
      holePush β (pairCentre k) (secondCoord (j (G u c (t, w)))) = (P u c (t, w)).2 := by
    intro u c t w ht
    have e1 := h.secondCoord_levelPoint (A := A) (hdom u c t w ht)
    exact ⟨e1, by rw [e1, (h.leftStrip (hstrip u c t w ht).1 (hstrip u c t w ht).2).2.2]⟩
  have hagree : ∀ u c t w, 3 / 4 * a ≤ |t| → |t| ≤ η₀ →
      G u c (t, w) = S (D.comp c) (D.mid c + t, w) := fun u c t w ht ht' => by
    have hbox : ((t, Cerf.squeezeMix 0 ρ w) : ℝ × ℂ) ∈ windowBox η :=
      ⟨by linarith, (hsq w).trans (by linarith)⟩
    show levelPoint k A ψ β _ = K _ (_, Cerf.squeezeMix 0 ρ w)
    rw [(hK.eq_point c _ hbox).2, hpoint]
    congr 1
    simp only [P, v, hg0 t ht, mul_zero, mixPoint, normalPoint, Cerf.squeezeMix_zero]
    refine Prod.ext ?_ (Complex.ext ?_ rfl) <;> simp
  have hφ : ContDiff ℝ ∞ Cerf.squeeze :=
    Cerf.contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contDiff_id)
  have hsm : ∀ c, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      (fun q : ℝ × ℝ × ℂ => G q.1 c q.2) {q | |q.2.1| < W.outer c} := by
    intro c q hq
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hlp := h.contMDiffOn_levelPoint.contMDiffAt
      ((isOpen_univ.prod (isOpen_levelDomain k)).mem_nhds (x := P q.1 c q.2)
        ⟨mem_univ _, hdom q.1 c q.2.1 q.2.2 (le_of_lt hq)⟩)
    refine ContMDiffAt.comp (g := levelPoint k A ψ β) (f := fun q : ℝ × ℝ × ℂ => P q.1 c q.2) q
      hlp ?_
    have hid : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
        (fun q : ℝ × ℝ × ℂ => q) :=
      contMDiff_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).prodMk_space
        (contMDiff_snd.comp contMDiff_snd))
    have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => P q.1 c q.2 :=
      contDiff_mixPoint ε ρ (e c) (κ c) (phase c) (rowHeight k (D.row c))
        ((smoothTransition.contDiff.comp contDiff_fst).mul
          (hgc.comp (contDiff_fst.comp contDiff_snd)))
        (contDiff_fst.comp contDiff_snd) (hφ.comp (contDiff_snd.comp contDiff_snd))
    exact ((hc.fst.comp_contMDiff hid).prodMk (hc.snd.comp_contMDiff hid)).contMDiffAt
  have hbij : ∀ u c t, |t| < W.outer c → ∀ w,
      MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G u c) (t, w) ∧
        Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G u c) (t, w)) := by
    intro u c t ht w
    set M : ℝ × ℂ → ℝ × ℂ := fun p => mixPoint ε ρ (e c) (κ c) (phase c)
      (rowHeight k (D.row c)) (v u p.1) p
    set N : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, Cerf.squeeze p.2)
    have hM : ContDiff ℝ ∞ M := contDiff_mixPoint ε ρ (e c) (κ c) (phase c)
      (rowHeight k (D.row c)) (contDiff_const.mul (hgc.comp contDiff_fst)) contDiff_fst contDiff_snd
    have hN : ContDiff ℝ ∞ N := contDiff_fst.prodMk (hφ.comp contDiff_snd)
    have hlp := h.contMDiffOn_levelPoint.contMDiffAt
      ((isOpen_univ.prod (isOpen_levelDomain k)).mem_nhds (x := M (N (t, w)))
        ⟨mem_univ _, hdom u c t w ht.le⟩)
    have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (M ∘ N) (t, w) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ((hM.comp hN).differentiable (by simp) _).mdifferentiableAt
    rw [show G u c = levelPoint k A ψ β ∘ (M ∘ N) from rfl]
    refine ⟨(hlp.mdifferentiableAt (by simp)).comp (g := levelPoint k A ψ β) (f := M ∘ N) _ hd, ?_⟩
    rw [mfderiv_comp (g := levelPoint k A ψ β) (f := M ∘ N) _ (hlp.mdifferentiableAt (by simp)) hd]
    refine (h.bijective_mfderiv_levelPoint (hdom u c t w ht.le)).comp ?_
    rw [Cerf.mfderiv_prod_eq_fderiv, fderiv_comp _ (hM.differentiable (by simp) _)
      (hN.differentiable (by simp) _)]
    exact (bijective_fderiv_mixPoint hε.1 hρ0 (hκ c).ne' (he c) (g := v u)
      (contDiff_const.mul hgc) (hv u) _).comp (Cerf.bijective_fderiv_normal hφ
        (Cerf.injective_fderiv_squeezeMix le_rfl zero_le_one (by norm_num)) _)
  have hGG : ∀ u c c' t t' w w', |t| ≤ η₀ → |t'| ≤ η₀ →
      G u c (t, w) = G u c' (t', w') → c = c' ∧ t = t' ∧ w = w' := by
    intro u c c' t t' w w' ht ht' ee
    obtain ⟨e2, z, e1⟩ := h.levelPoint_injective (hdom u c t w ht) (hdom u c' t' w' ht') ee
    have hy := congrArg Complex.im e2
    simp only [P, mixPoint] at hy
    have hrow : D.row c = D.row c' := by
      by_contra hne
      have := rowGap_le_abs_sub hne
      rw [show rowHeight k (D.row c) - rowHeight k (D.row c') =
        e c' * κ c' * t' - e c * κ c * t by linarith] at this
      have h1 : |e c * κ c * t| < rowGap k / 4 := by
        rcases he c with h' | h' <;> simpa [h'] using hκt c t ht
      have h2 : |e c' * κ c' * t'| < rowGap k / 4 := by
        rcases he c' with h' | h' <;> simpa [h'] using hκt c' t' ht'
      linarith [abs_sub (e c' * κ c' * t') (e c * κ c * t)]
    obtain ⟨f1, f2⟩ := hfirst u c t w ht _ rfl
    obtain ⟨f1', f2'⟩ := hfirst u c' t' w' ht' _ rfl
    have hz : z = 0 := by
      obtain ⟨l1, l2⟩ := abs_lt.1 f1
      obtain ⟨l3, l4⟩ := abs_lt.1 f1'
      have hlo : -1 < (z : ℝ) := by nlinarith [pi_gt_three, hθ.2]
      have hhi : (z : ℝ) < 1 := by nlinarith [pi_gt_three, hθ.2]
      have a1 : -1 < z := by exact_mod_cast hlo
      have a2 : z < 1 := by exact_mod_cast hhi
      omega
    subst hz
    rw [Int.cast_zero, zero_mul, add_zero] at e1
    obtain rfl : c = c' := by
      by_contra hne
      have := hδp c c' hne
      rw [e1] at f2
      linarith [abs_sub_le (phase c) (P u c' (t', w')).1 (phase c'), abs_sub_comm
        (P u c' (t', w')).1 (phase c)]
    have := mixPoint_injective (q := (t, Cerf.squeeze w)) (q' := (t', Cerf.squeeze w'))
      (v' := v u t') hε.1 hρ0 (hκ c).ne' (he c) (hv u t)
      (fun h' : t = t' => by rw [h']) (Prod.ext e1 e2)
    obtain ⟨h1, h2⟩ := Prod.mk.inj this
    exact ⟨rfl, h1, Cerf.injective_squeezeMix le_rfl zero_le_one (by norm_num) h2⟩
  have hGT : ∀ u c t i s, |t| < W.inner c → W.IsOutside i s → ∀ w w',
      G u c (t, w) ≠ S i (s, w') := by
    intro u c t i s ht hs w w' ee
    simp only [W, HasCrossings.windows] at ht
    by_cases hta : 3 / 4 * a ≤ |t|
    · rw [hagree u c t w hta (by linarith)] at ee
      obtain ⟨rfl, -, z, hz⟩ := hS.injective _ _ _ _ _ _ ee
      have := hs c (-z) rfl
      simp only [W, HasCrossings.windows, Int.cast_neg] at this
      rw [show s - D.mid c - -(z : ℝ) * (2 * π) = t by linarith] at this
      linarith
    · obtain ⟨-, hcl⟩ := hclear i s (Cerf.squeezeMix 0 ρ w') hs ((hsq w').trans (by linarith))
      have ee' : K i (s, Cerf.squeezeMix 0 ρ w') = G u c (t, w) := ee.symm
      rw [ee', (hwall u c t w (by linarith)).2] at hcl
      have h1 := hcl (D.row c) (by
        simp only [P, mixPoint, add_sub_cancel_left]
        have := mul_le_mul_of_nonneg_left (show |t| ≤ a by linarith) (hκ c).le
        rcases he c with h' | h' <;> simp [h', abs_mul, abs_of_pos (hκ c)] <;> linarith [haκ c])
      obtain ⟨r₀, hr₀, e0⟩ := h.firstCoord_levelPoint (A := A) (hdom u c t w (by linarith))
      have h2 := lt_abs_of_margin hr₀ e0 h1
      linarith [(hfirst u c t w (by linarith) _ rfl).1]
  have hagreeW : ∀ u c t w, W.inner c ≤ |t| → |t| < W.outer c →
      G u c (t, w) = S (W.comp c) (W.mid c + t, w) := fun u c t w ht ht' =>
    hagree u c t w (by simp only [W, HasCrossings.windows] at ht; linarith) ht'.le
  set H : ℝ → Fin d → ℝ × ℂ → Y.carrier := fun u => W.patch S (G u)
  have hH : ∀ u, Cerf.IsTubes (H u) := fun u =>
    { contMDiff := fun i => (W.contMDiff_patch hS.contMDiff hS.periodic hsm hagreeW i).comp
        (contMDiff_const.prodMk contMDiff_id)
      periodic := W.patch_periodic (hagreeW u) hS.periodic
      mfderiv_bijective := fun i p => W.bijective_mfderiv_patch (hagreeW u) hS.periodic
        (fun c t ht => hbij u c t ht p.2) (hS.mfderiv_bijective i p)
      injective := fun i l s t w w' ee => W.injective_patch (hagreeW u) hS.periodic (S := univ)
        (fun i l s t w _ w' _ => hS.injective i l s t w w')
        (fun c c' t t' ht ht' w _ w' _ => hGG u c c' t t' w w'
          (by simp only [W, HasCrossings.windows] at ht; linarith)
          (by simp only [W, HasCrossings.windows] at ht'; linarith))
        (fun c t i s ht ho w _ w' _ => hGT u c t i s ht ho w w') i l s t w (mem_univ _) w'
          (mem_univ _) ee }
  have hSleft : ∀ i s w, S i (s, w) ∈ leftRegion j (1 / 32) := fun i s w =>
    hL 0 (left_mem_Icc.2 zero_le_one) i s _ (mem_ball_zero_iff.2 ((hsq w).trans (by linarith)))
  have hHleft : ∀ u i p, H u i p ∈ leftRegion j (1 / 32) := by
    rintro u i ⟨s, w⟩
    rcases W.exists_or_isOutside i s with ⟨c, t, z, rfl, ht, rfl⟩ | ho
    · simp only [H, W.patch_eq c z (ht.trans (W.inner_lt c))]
      simp only [W, HasCrossings.windows] at ht
      show (secondCoord (j (G u c (t, w)))).re < -(1 / 32)
      rw [(hwall u c t w (by linarith)).1]
      linarith [(hstrip u c t w (by linarith)).1.2]
    · simp only [H, W.patch_eq_of_isOutside (hagreeW u) hS.periodic ho]
      exact hSleft i s w
  have hH0 : H 0 = S := W.patch_eq_self hS.periodic fun c t w ht => by
    have hbox : ((t, Cerf.squeezeMix 0 ρ w) : ℝ × ℂ) ∈ windowBox η :=
      ⟨by simp only [W, HasCrossings.windows] at ht; linarith, (hsq w).trans (by linarith)⟩
    show levelPoint k A ψ β _ = K (D.comp c) (D.mid c + t, Cerf.squeezeMix 0 ρ w)
    rw [(hK.eq_point c _ hbox).2, hpoint]
    congr 1
    simp only [P, v, smoothTransition.zero, zero_mul, mixPoint, normalPoint, Cerf.squeezeMix_zero]
    refine Prod.ext ?_ (Complex.ext ?_ rfl) <;> simp
  refine ⟨by linarith, H 1, hH 1, hHleft 1, ?_, fun c t z w ht => ?_, fun i s w hs => ?_⟩
  · show IsLeftIsotopic k (pairCentre k) j S (H 1)
    rw [← hH0]
    exact h.isLeftIsotopic_of_family
      (fun i => W.contMDiff_patch hS.contMDiff hS.periodic hsm hagreeW i) hH hHleft
  · refine ⟨v 1 t, hv 1 t, fun hta => by simp only [v, smoothTransition.one, hg1 t hta, mul_one],
      W.patch_eq c z ht w, hdom 1 c t w ht.le, ?_⟩
    exact (h.leftStrip (hstrip 1 c t w ht.le).1 (hstrip 1 c t w ht.le).2).2.2
  · exact W.patch_eq_of_isOutside (hagreeW 1) hS.periodic hs w

/-- **The windows.**  Shrunk tubes with crossings in position are isotopic on the left to tubes in
normal form at the left walls. -/
theorem HasCrossings.exists_shaped (hK : HasCrossings k A ψ β j η D K)
    (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)
    (hκ : ∀ c, 0 < κ c) (he : ∀ c, e c = 1 ∨ e c = -1)
    (hpoint : ∀ c, D.point c =
      normalPoint (phase c, ⟨windowAbscissa, rowHeight k (D.row c)⟩) (e c) (κ c))
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 4)) (hinj : Injective phase) (hphase : ∀ c, |phase c| < θ)
    (hmargin : HasMargin k j θ D K) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ (W : WindowData k d n) (ε θ' : ℝ) (T₀ : Fin d → ℝ × ℂ → Y.carrier),
      IsWindowed k A j ψ ε θ' W T₀ ∧
      IsLeftIsotopic k (pairCentre k) j (Cerf.shrink ρ K) T₀ := by
  have hη := hK.eta_pos
  have hg := (rowGap_mem k).1
  obtain ⟨η₀, hη₀, hη₀η, hη₀κ⟩ : ∃ η₀ > (0 : ℝ), η₀ < η ∧ ∀ c, κ c * η₀ < rowGap k / 4 := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ c, κ c * x < rowGap k / 4 :=
      Filter.eventually_all.2 fun c => by
      filter_upwards [Ioo_mem_nhdsGT (div_pos (show 0 < rowGap k / 4 by positivity) (hκ c))]
        with x hx
      have := (lt_div_iff₀ (hκ c)).1 hx.2
      linarith
    obtain ⟨x, hx, hx'⟩ := (h1.and (Ioo_mem_nhdsGT hη)).exists
    exact ⟨x, hx'.1, hx'.2, hx⟩
  have hκt : ∀ c t, |t| ≤ η₀ → |κ c * t| < rowGap k / 4 := fun c t ht => by
    rw [abs_mul, abs_of_pos (hκ c)]
    exact (mul_le_mul_of_nonneg_left ht (hκ c).le).trans_lt (hη₀κ c)
  set W := hK.windows hη₀ hη₀η.le
  obtain ⟨b, hb, rc, hrc, hclear⟩ := hK.exists_clear h hmargin W rfl rfl
  obtain ⟨a, ha, haη, haκ⟩ : ∃ a > (0 : ℝ), a ≤ η₀ / 2 ∧ ∀ c, κ c * a ≤ b := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ c, κ c * x ≤ b := Filter.eventually_all.2 fun c => by
      filter_upwards [Ioo_mem_nhdsGT (div_pos hb (hκ c))] with x hx
      rw [mul_comm]
      exact ((lt_div_iff₀ (hκ c)).1 hx.2).le
    obtain ⟨x, hx, hx'⟩ := (h1.and (Ioo_mem_nhdsGT (show 0 < η₀ / 2 by linarith))).exists
    exact ⟨x, hx'.1, hx'.2.le, hx⟩
  obtain ⟨δ, hδ, hδp, hδθ⟩ : ∃ δ > (0 : ℝ),
      (∀ c c', c ≠ c' → δ < |phase c - phase c'|) ∧ ∀ c, |phase c| + δ < θ := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), (∀ c c', c ≠ c' → x < |phase c - phase c'|) ∧
        ∀ c, |phase c| + x < θ := by
      refine Filter.Eventually.and (Filter.eventually_all.2 fun c =>
        Filter.eventually_all.2 fun c' =>
        Filter.eventually_imp_distrib_left.2 fun hc => ?_) (Filter.eventually_all.2 fun c => ?_)
      · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 fun e' => hc (hinj e')))] with x hx
        exact hx.2
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hphase c))] with x hx
        linarith [hx.2]
    obtain ⟨x, hx, hx'⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨x, hx', hx.1, hx.2⟩
  obtain ⟨ε, hε, hεθ, hεδ, hεb, hεsc⟩ : ∃ ε ∈ Ioc (0 : ℝ) 1, ε ≤ θ ∧ 4 * ε ≤ δ ∧
      ε * rowGap k / 4 ≤ b ∧ ∀ c, ε * rowGap k / (4 * κ c) ≤ min (1 / 16) (a / 2) := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ c, x * rowGap k / (4 * κ c) ≤ min (1 / 16) (a / 2) :=
      Filter.eventually_all.2 fun c => by
        have hc : Continuous fun x : ℝ => x * rowGap k / (4 * κ c) := by fun_prop
        exact nhdsWithin_le_nhds (hc.continuousAt.eventually_le_const
          (show 0 * rowGap k / (4 * κ c) < min (1 / 16) (a / 2) by
            rw [zero_mul, zero_div]; positivity))
    obtain ⟨x, hx, hx'⟩ := (h1.and (Ioo_mem_nhdsGT
      (show 0 < min (min 1 θ) (min (δ / 4) (4 * b / rowGap k)) by
        have := hθ.1; positivity))).exists
    have hxx := lt_min_iff.1 hx'.2
    refine ⟨x, ⟨hx'.1, (lt_min_iff.1 hxx.1).1.le⟩, (lt_min_iff.1 hxx.1).2.le,
      by linarith [(lt_min_iff.1 hxx.2).1], ?_, hx⟩
    have := (lt_div_iff₀ hg).1 (lt_min_iff.1 hxx.2).2
    linarith
  -- the windows
  set sc : Fin n → ℝ := fun c => ε * rowGap k / (4 * κ c)
  have hsc : ∀ c, 0 < sc c ∧ sc c ≤ 1 / 16 ∧ sc c ≤ a / 2 := fun c =>
    ⟨div_pos (mul_pos hε.1 hg) (by linarith [hκ c]), (hεsc c).trans (min_le_left _ _),
      (hεsc c).trans (min_le_right _ _)⟩
  set WD : WindowData k d n :=
    { comp := D.comp, mid := D.mid, row := D.row, sign := e, sign_eq := he, phase := phase
      scale := sc, scale_mem := fun c => ⟨(hsc c).1, (hsc c).2.1⟩
      separated := fun c c' z hc hz => hK.separated c c' z hc
        (by linarith [(hsc c).2.2, (hsc c').2.2]) }
  filter_upwards [hK.eventually_exists_mixed h hκ he hpoint hη₀ hη₀η hη₀κ hclear hrc ha haη haκ
    hθ hδ hδp hδθ hε hεδ, self_mem_nhdsWithin] with ρ hρ hρpos
  obtain ⟨hρrc, T₀, hT₀, hleft, hiso, hwin, hout⟩ := hρ
  have hρ0 : 0 < ρ := hρpos
  have hsq : ∀ w, ‖Cerf.squeezeMix 0 ρ w‖ < 2 * ρ := Cerf.norm_squeezeMix_zero_lt hρ0
  have hcore : ∀ i s, W.IsOutside i s → T₀ i (s, 0) = K i (s, 0) := fun i s hs => by
    rw [hout i s 0 hs]
    show K i (s, Cerf.squeezeMix 0 ρ 0) = K i (s, 0)
    simp [Cerf.squeezeMix]
  refine ⟨WD, ε, θ, T₀,
    { eps_mem := hε
      theta_le := by linarith [hθ.2, pi_gt_three]
      phase_le := fun c => by
        show |phase c| + ε ≤ θ
        linarith [hδθ c]
      eps_le := hεθ
      phase_apart := fun c c' _ hc => by
        show 2 * ε < |phase c - phase c'|
        linarith [hδp c c' hc]
      isTubes := hT₀
      mem_leftRegion := hleft
      eq_window := fun c t w ht => ?_
      clear := fun i s w l φ u hφ hure huim hu ee => ?_
      notMem_leftWall := fun i s l hl => ?_
      firstCoord_ne_zero := fun i s => ?_ }, hiso⟩
  · have h1 : |t| < sc c := ht.trans_le
      (mul_le_of_le_one_right (hsc c).1.le (abs_lt.1 (abs_squashReal_lt_one 16)).2.le)
    obtain ⟨v, -, hv1, e1, -⟩ := hwin c t 0 w (by linarith [(hsc c).2.2])
    rw [hv1 (by linarith [(hsc c).2.2]), Int.cast_zero, zero_mul, add_zero] at e1
    show T₀ (D.comp c) (D.mid c + t, w) = windowPiece k A ψ ε (D.row c) (e c) (phase c)
      (fun _ => -3 * e c) (unsquashReal (t / sc c), w)
    rw [windowPiece_eq_mixPoint h (ρ := ρ) hε (hκ c) (he c) rfl (D.row c) h1 w]
    exact e1
  · have hpd := ovalPoint_mem_planeDomain hε l hu
    have hy : holePush β (pairCentre k) (secondCoord (j (T₀ i (s, w)))) = ovalPoint k ε l u := by
      rw [ee, h.secondCoord_planePoint hpd, h.unpush_push hpd]
    rcases W.exists_or_isOutside i s with ⟨c, t, z, rfl, ht, rfl⟩ | ho
    · have ht' : |t| < η₀ := ht.trans (W.inner_lt c)
      obtain ⟨v, -, -, e1, e2, e3⟩ := hwin c t z w ht'
      rw [show T₀ (W.comp c) (W.mid c + t + z * (2 * π), w) = _ from e1,
        h.secondCoord_levelPoint e2, e3] at hy
      obtain ⟨hrow, hlt⟩ := window_of_im_mixPoint_eq hε (hκ c) (he c) (hκt c t ht'.le) hure
        (congrArg Complex.im hy)
      refine ⟨c, z, rfl, hrow, ?_⟩
      rw [show W.mid c + t + z * (2 * π) - WD.mid c - z * (2 * π) = t by
        simp only [W, HasCrossings.windows, WD]; ring]
      exact hlt
    · rw [hout i s w ho] at hy ee
      obtain ⟨-, hcl⟩ := hclear i s (Cerf.squeezeMix 0 ρ w) ho ((hsq w).trans hρrc)
      have h1 := hcl l (by
        rw [show K i (s, Cerf.squeezeMix 0 ρ w) = Cerf.shrink ρ K i (s, w) from rfl, hy]
        refine (abs_im_ovalPoint_sub_le hε l u).trans ?_
        linarith)
      obtain ⟨r₀, hr₀, e0⟩ := h.firstCoord_planePoint (A := A) (p := (φ, ovalPoint k ε l u)) hpd
      rw [show K i (s, Cerf.squeezeMix 0 ρ w) = ψ (planePoint A (φ, ovalPoint k ε l u)) from ee]
        at h1
      linarith [lt_abs_of_margin hr₀ e0 h1]
  · rcases W.exists_or_isOutside i s with ⟨c, t, z, rfl, ht, rfl⟩ | ho
    · have ht' : |t| < η₀ := ht.trans (W.inner_lt c)
      obtain ⟨v, -, -, e1, e2, -⟩ := hwin c t z 0 ht'
      have h1 := hl.1
      rw [show T₀ (W.comp c) (W.mid c + t + z * (2 * π), 0) = _ from e1,
        h.secondCoord_levelPoint e2] at h1
      obtain ⟨-, rfl⟩ := eq_of_im_mixPoint_eq (hκ c) (he c) (hκt c t ht'.le) h1
      refine ⟨c, z, rfl, ?_⟩
      rw [show W.mid c + 0 + z * (2 * π) - WD.mid c - z * (2 * π) = 0 by
        simp only [W, HasCrossings.windows, WD]; ring, abs_zero]
      exact WD.windows.inner_pos c
    · rw [hcore i s ho] at hl
      obtain ⟨c, z, hc, -, rfl⟩ := hK.notMem_leftWall i s l hl
      have := ho c z hc
      simp only [W, HasCrossings.windows,
        show D.mid c + z * (2 * π) - D.mid c - z * (2 * π) = (0 : ℝ) by ring, abs_zero] at this
      linarith
  · rcases W.exists_or_isOutside i s with ⟨c, t, z, rfl, ht, rfl⟩ | ho
    · obtain ⟨v, -, -, e1, e2, -⟩ := hwin c t z 0 (ht.trans (W.inner_lt c))
      obtain ⟨r₀, hr₀, e0⟩ := h.firstCoord_levelPoint (A := A) e2
      rw [show T₀ (W.comp c) (W.mid c + t + z * (2 * π), 0) = _ from e1, e0]
      exact smul_ne_zero hr₀.ne' (Circle.coe_ne_zero _)
    · rw [hcore i s ho]
      exact hK.firstCoord_ne_zero i s

end HandleCalculus.Calculus

end
