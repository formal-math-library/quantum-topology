/-
Tubes in normal form at their crossings with the left walls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Patch
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Rows

/-!
# Tubes in normal form at the left walls

In the chart of an oval, turned to a small phase, a strand crossing the left wall of the row is the
straight line below the circle.  Tubes are in normal form when they are such lines in windows of
their parameters, with phases apart, meet nothing else of a thin neighbourhood of the rows at small
phases, and cross no left wall outside the windows.

## Main definitions

* `HandleCalculus.Calculus.windowPiece`, `HandleCalculus.Calculus.ovalTube`.
* `HandleCalculus.Calculus.WindowData`, `HandleCalculus.Calculus.IsWindowed`.
-/

noncomputable section

open Set Metric Function Module Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {ε : ℝ}

/-- The inverse of `squashReal` on the interval. -/
def unsquashReal (v : ℝ) : ℝ := v / √(1 - v ^ 2)

/-- The line drawn into the interval. -/
theorem abs_squashReal_lt_one (x : ℝ) : |squashReal x| < 1 := by
  rw [squashReal, abs_div, abs_of_pos (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + x ^ 2)),
    div_lt_one (by positivity), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

/-- Drawing in and out. -/
theorem unsquashReal_squashReal (x : ℝ) : unsquashReal (squashReal x) = x := by
  have hs : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [unsquashReal, squashReal, div_pow, Real.sq_sqrt hs.le,
    show 1 - x ^ 2 / (1 + x ^ 2) = (1 + x ^ 2)⁻¹ by field_simp; ring, Real.sqrt_inv,
    div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.2 hs).ne']

/-- Drawing out and in. -/
theorem squashReal_unsquashReal {v : ℝ} (hv : |v| < 1) : squashReal (unsquashReal v) = v := by
  have h1 : 0 < 1 - v ^ 2 := by
    nlinarith [abs_nonneg v, sq_abs v]
  rw [squashReal, unsquashReal, div_pow, Real.sq_sqrt h1.le,
    show 1 + v ^ 2 / (1 - v ^ 2) = (1 - v ^ 2)⁻¹ by field_simp; ring, Real.sqrt_inv,
    div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.2 h1).ne']

/-- The slope of the drawing. -/
theorem hasDerivAt_squashReal (x : ℝ) :
    HasDerivAt squashReal (1 / (√(1 + x ^ 2) * (1 + x ^ 2))) x := by
  have hs : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hd := (hasDerivAt_id x).div
    (((hasDerivAt_pow 2 x).const_add 1).sqrt hs.ne') (Real.sqrt_pos.2 hs).ne'
  refine hd.congr_deriv ?_
  simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hq := Real.sq_sqrt hs.le
  field_simp
  linear_combination x ^ 2 * hq

/-- The drawing increases. -/
theorem strictMono_squashReal : StrictMono squashReal :=
  strictMono_of_hasDerivAt_pos hasDerivAt_squashReal fun x => by positivity

/-- Far to the left the drawing is near the end of the interval. -/
theorem squashReal_lt_of_le {x : ℝ} (hx : x ≤ -(11 / 4)) : squashReal x < -(9 / 10) := by
  refine (strictMono_squashReal.monotone hx).trans_lt ?_
  rw [squashReal, neg_div, neg_lt_neg_iff, lt_div_iff₀ (by positivity)]
  have : √(1 + (-(11 / 4) : ℝ) ^ 2) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Near the interval the drawing out is smooth. -/
theorem contDiffAt_unsquashReal {v : ℝ} (hv : |v| < 1) : ContDiffAt ℝ ∞ unsquashReal v := by
  have h1 : 0 < 1 - v ^ 2 := by nlinarith [abs_nonneg v, sq_abs v]
  exact contDiffAt_id.div ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h1.ne')
    (Real.sqrt_pos.2 h1).ne'

/-- The drawing is smooth. -/
theorem contDiff_squashReal : ContDiff ℝ ∞ squashReal :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity)
    fun x => (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + x ^ 2)).ne'

/-- The flat neighbourhoods of different rows do not meet, and the chart of each is one-to-one. -/
theorem ovalPoint_injective (hε : ε ∈ Ioc (0 : ℝ) 1) {l l' : Fin k} {u u' : ℂ}
    (e : ovalPoint k ε l u = ovalPoint k ε l' u') : l = l' ∧ u = u' := by
  obtain ⟨hg, -⟩ := rowGap_mem k
  have him := congrArg Complex.im e
  have hre := congrArg Complex.re e
  simp only [ovalPoint] at him hre
  have hb : ∀ x, |ε * (rowGap k / 4) * squashReal x| ≤ rowGap k / 4 := fun x => by
    rw [abs_mul, abs_mul, abs_of_pos hε.1, abs_of_pos (by linarith : 0 < rowGap k / 4)]
    exact (mul_le_mul (mul_le_of_le_one_left (by linarith) hε.2) (abs_squashReal_lt_one x).le
      (abs_nonneg _) (by linarith)).trans_eq (mul_one _)
  have hl : l = l' := by
    by_contra hne
    have h1 := rowGap_le_abs_sub hne
    have h2 : rowHeight k l - rowHeight k l' =
        ε * (rowGap k / 4) * squashReal u'.re - ε * (rowGap k / 4) * squashReal u.re := by
      linarith
    rw [h2] at h1
    linarith [abs_sub (ε * (rowGap k / 4) * squashReal u'.re)
      (ε * (rowGap k / 4) * squashReal u.re),
      hb u'.re, hb u.re]
  subst hl
  have h0 : ε * (rowGap k / 4) ≠ 0 := (mul_pos hε.1 (by linarith)).ne'
  exact ⟨rfl, Complex.ext (strictMono_squashReal.injective (mul_left_cancel₀ h0 (by linarith)))
    (strictMono_squashReal.injective (mul_left_cancel₀ (by norm_num) hre))⟩

/-- The flat neighbourhood stays near its row. -/
theorem abs_im_ovalPoint_sub_le (hε : ε ∈ Ioc (0 : ℝ) 1) (l : Fin k) (u : ℂ) :
    |(ovalPoint k ε l u).im - rowHeight k l| ≤ ε * (rowGap k / 4) := by
  obtain ⟨hg, -⟩ := rowGap_mem k
  simp only [ovalPoint, add_sub_cancel_left, abs_mul, abs_of_pos hε.1,
    abs_of_pos (by linarith : 0 < rowGap k / 4)]
  exact mul_le_of_le_one_right (mul_nonneg hε.1.le (by linarith)) (abs_squashReal_lt_one _).le

/-- On a row only the imaginary axis of the chart. -/
theorem im_ovalPoint_eq_iff (hε : ε ∈ Ioc (0 : ℝ) 1) {l l' : Fin k} {u : ℂ} :
    (ovalPoint k ε l u).im = rowHeight k l' ↔ l = l' ∧ u.re = 0 := by
  obtain ⟨hg, -⟩ := rowGap_mem k
  constructor
  · intro e
    have hl : l = l' := by
      by_contra hne
      have h1 := rowGap_le_abs_sub hne
      have h2 := abs_im_ovalPoint_sub_le hε l u
      rw [e, abs_sub_comm] at h2
      nlinarith [hε.2]
    subst hl
    refine ⟨rfl, strictMono_squashReal.injective ?_⟩
    simp only [ovalPoint, add_eq_left, mul_eq_zero, hε.1.ne', false_or] at e
    rcases e with h | h
    · linarith
    · simpa [squashReal] using h
  · rintro ⟨rfl, h⟩
    simp [ovalPoint, squashReal, h]

/-- Outside the circle of radius `1/2` the chart avoids the centres. -/
theorem ovalPoint_mem_planeDomain (hε : ε ∈ Ioc (0 : ℝ) 1) (l : Fin k) {u : ℂ} (hu : 1 / 2 < ‖u‖) :
    ovalPoint k ε l u ∈ planeDomain k := by
  obtain ⟨hg, hg'⟩ := rowGap_mem k
  refine ⟨?_, fun i e => ?_⟩
  · have h1 : |(ovalPoint k ε l u).re| ≤ 9 / 20 := by
      simp only [ovalPoint, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 20)]
      exact mul_le_of_le_one_right (by norm_num) (abs_squashReal_lt_one _).le
    have h2 : |(ovalPoint k ε l u).im| ≤ 1 / 8 := by
      have := abs_im_ovalPoint_sub_le hε l u
      have := abs_rowHeight_le l
      have := abs_sub_abs_le_abs_sub (ovalPoint k ε l u).im (rowHeight k l)
      nlinarith [hε.2]
    have h3 := Complex.sq_norm (ovalPoint k ε l u)
    rw [Complex.normSq_apply] at h3
    nlinarith [sq_abs (ovalPoint k ε l u).re, sq_abs (ovalPoint k ε l u).im,
      abs_nonneg (ovalPoint k ε l u).re, abs_nonneg (ovalPoint k ε l u).im,
      norm_nonneg (ovalPoint k ε l u)]
  · obtain ⟨x, l', hx, hc⟩ := pairCentre_eq i
    rw [hc] at e
    have hre0 := ((im_ovalPoint_eq_iff hε).1 (congrArg Complex.im e :)).2
    have hre := congrArg Complex.re e
    simp only [ovalPoint] at hre
    have hsq : squashReal u.im ^ 2 = (5 / 18 : ℝ) ^ 2 := by
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
        rw [show squashReal u.im = 20 / 9 * (9 / 20 * squashReal u.im) by ring, hre] <;> norm_num
    rw [squashReal, div_pow, Real.sq_sqrt (by positivity), div_eq_iff (by positivity)] at hsq
    have hn := Complex.sq_norm u
    rw [Complex.normSq_apply, hre0] at hn
    nlinarith

/-- The chart is smooth. -/
theorem contDiff_ovalPoint (ε : ℝ) (l : Fin k) : ContDiff ℝ ∞ (ovalPoint k ε l) := by
  have e : ovalPoint k ε l = fun u : ℂ => ((9 / 20 * squashReal u.im : ℝ) : ℂ) +
      ((rowHeight k l + ε * (rowGap k / 4) * squashReal u.re : ℝ) : ℂ) * Complex.I := by
    funext u
    apply Complex.ext <;> simp [ovalPoint]
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (contDiff_squashReal.comp Complex.imCLM.contDiff))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul
        (contDiff_squashReal.comp Complex.reCLM.contDiff)))).mul contDiff_const)

variable {Y : ClosedOrientedManifold 3} {d n : ℕ}

/-- A strand over the graph of `f` in the chart of the oval, turned by the sign, at the phase
`φ`, with the normal coordinate squeezed. -/
def windowPiece (k : ℕ) (A : E4 ≃ₗᵢ[ℝ] E4) (ψ : SphereThree → Y.carrier) (ε : ℝ) (l : Fin k)
    (e φ : ℝ) (f : ℝ → ℝ) (p : ℝ × ℂ) : Y.carrier :=
  ψ (planePoint A (φ + ε * ((Cerf.squeeze p.2).im / 8),
    ovalPoint k ε l (e • (⟨p.1, f p.1 + (Cerf.squeeze p.2).re / 8⟩ : ℂ))))

/-- The tube of the oval, squeezed. -/
def ovalTube (k : ℕ) (A : E4 ≃ₗᵢ[ℝ] E4) (ψ : SphereThree → Y.carrier) (ε : ℝ) (l : Fin k)
    (p : ℝ × ℂ) : Y.carrier :=
  ψ (planePoint A (ε * (Cerf.planarTube p.1 (Cerf.squeeze p.2)).2,
    ovalPoint k ε l (Cerf.planarTube p.1 (Cerf.squeeze p.2)).1))

/-- Where and how `n` strands of `d` tubes cross the left walls of `k` rows. -/
structure WindowData (k d n : ℕ) where
  /-- The tube of a crossing. -/
  comp : Fin n → Fin d
  /-- The parameter of a crossing. -/
  mid : Fin n → ℝ
  /-- The row of a crossing. -/
  row : Fin n → Fin k
  /-- The direction of a crossing. -/
  sign : Fin n → ℝ
  /-- It is up or down. -/
  sign_eq : ∀ c, sign c = 1 ∨ sign c = -1
  /-- The phase of a crossing. -/
  phase : Fin n → ℝ
  /-- The width of a window. -/
  scale : Fin n → ℝ
  /-- It is small. -/
  scale_mem : ∀ c, scale c ∈ Ioc (0 : ℝ) (1 / 16)
  /-- The windows do not meet. -/
  separated : ∀ c c' (z : ℤ), comp c = comp c' →
    |mid c - mid c' - z * (2 * π)| < scale c + scale c' → c = c' ∧ z = 0

namespace WindowData

variable (D : WindowData k d n)

/-- The windows: the strand over `|x| < 16`, the inner ones over `|x| < 15`. -/
def windows : Windows d n where
  comp := D.comp
  mid := D.mid
  inner c := D.scale c * squashReal 15
  outer c := D.scale c * squashReal 16
  inner_pos c := mul_pos (D.scale_mem c).1
    (div_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num)))
  inner_lt c := mul_lt_mul_of_pos_left (strictMono_squashReal (by norm_num)) (D.scale_mem c).1
  separated c c' z hc h := D.separated c c' z hc (h.trans_le (add_le_add
    (mul_le_of_le_one_right (D.scale_mem c).1.le ((le_abs_self _).trans
      (abs_squashReal_lt_one 16).le))
    (mul_le_of_le_one_right (D.scale_mem c').1.le ((le_abs_self _).trans
      (abs_squashReal_lt_one 16).le))))

/-- The strand over the graph of `f` in the window of a crossing. -/
def piece (A : E4 ≃ₗᵢ[ℝ] E4) (ψ : SphereThree → Y.carrier) (ε : ℝ) (f : Fin n → ℝ → ℝ)
    (c : Fin n) (p : ℝ × ℂ) : Y.carrier :=
  windowPiece k A ψ ε (D.row c) (D.sign c) (D.phase c) (f c)
    (unsquashReal (p.1 / D.scale c), p.2)

/-- The straight position. -/
def line (c : Fin n) (_ : ℝ) : ℝ := -3 * D.sign c

end WindowData

/-- The tubes are lines of the charts in the windows, meet the thin neighbourhood of each row at
the phases up to `θ` only there, and cross no left wall elsewhere. -/
structure IsWindowed (k : ℕ) (A : E4 ≃ₗᵢ[ℝ] E4) (j : Y.carrier → E4)
    (ψ : SphereThree → Y.carrier) (ε θ : ℝ) (D : WindowData k d n)
    (T : Fin d → ℝ × ℂ → Y.carrier) : Prop where
  /-- The thickness. -/
  eps_mem : ε ∈ Ioc (0 : ℝ) 1
  /-- The bound of the phases. -/
  theta_le : θ ≤ π / 2
  /-- The phases of the windows are small. -/
  phase_le : ∀ c, |D.phase c| + ε ≤ θ
  /-- The bound leaves room for the oval. -/
  eps_le : ε ≤ θ
  /-- The windows of one row have phases apart. -/
  phase_apart : ∀ c c', D.row c = D.row c' → c ≠ c' → 2 * ε < |D.phase c - D.phase c'|
  /-- The tubes. -/
  isTubes : Cerf.IsTubes T
  /-- They lie on the left. -/
  mem_leftRegion : ∀ i p, T i p ∈ leftRegion j (1 / 32)
  /-- In the windows they are lines of the charts. -/
  eq_window : ∀ c t w, |t| < D.windows.outer c →
    T (D.comp c) (D.mid c + t, w) = D.piece A ψ ε D.line c (t, w)
  /-- Only they meet the neighbourhoods of the rows. -/
  clear : ∀ i s w l φ u, |φ| ≤ θ → |u.re| < 16 → |u.im| < 16 → 1 / 2 < ‖u‖ →
    T i (s, w) = ψ (planePoint A (φ, ovalPoint k ε l u)) →
      ∃ c, ∃ z : ℤ, D.comp c = i ∧ D.row c = l ∧
        |s - D.mid c - z * (2 * π)| < D.windows.outer c
  /-- The cores cross the left walls only in the windows. -/
  notMem_leftWall : ∀ i s l, T i (s, 0) ∈ leftWall k j l →
    ∃ c, ∃ z : ℤ, D.comp c = i ∧ |s - D.mid c - z * (2 * π)| < D.windows.inner c
  /-- The cores avoid the axis. -/
  firstCoord_ne_zero : ∀ i s, firstCoord (j (T i (s, 0))) ≠ 0

end HandleCalculus.Calculus

end
