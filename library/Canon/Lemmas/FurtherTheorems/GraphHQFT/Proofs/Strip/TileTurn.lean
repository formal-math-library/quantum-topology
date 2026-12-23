/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimSolid
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Thickening
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.TileDiscs

/-!
# A turn of the tiles

The triangles of a surface less tiles have edges that run from the left to the right of a tile.  A
homeomorphism of the plane that moves only points near the tile makes them run from its back to its
front, with the parameter of the side of a slit.

## Main definitions

* `FurtherTheory.GraphHQFT.TileTurn.turn`: the homeomorphism.

## Main results

* `FurtherTheory.GraphHQFT.TileTurn.tilePlace_turn`: its values on the boundary of the tile.
-/

open Set Function Filter Topology
open DefectTQFT.SurgeryHQFT.OpenBook.Model (chord chord_ne_zero chord_nonneg norm_slitDir slitDir
  slitDir_ne_zero)
open FurtherTheorems.GraphHQFT (tilePlace)
open RibbonGraphB (outward)
open FieldTheoryResults.CutExterior (mem_square_iff norm_slitOffset slitOffset squared squareMove
  squareMove_eq_squared squareMove_lt_iff squareMove_mem_square_iff squareMove_of_le)
open FieldTheoryResults.CutOpen (edge edge_eq_one_or edge_mem edge_of_ge edge_of_le_neg)

noncomputable section

namespace FurtherTheory.GraphHQFT.TileTurn

/-- `1` up to the distance `1 / 20` and `0` from the distance `1 / 10` on. -/
def fade (r : ℝ) : ℝ :=
  max 0 (min 1 (2 - 20 * r))

theorem fade_mem (r : ℝ) : fade r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem fade_of_le {r : ℝ} (h : r ≤ 1 / 20) : fade r = 1 := by
  rw [fade, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem fade_of_ge {r : ℝ} (h : 1 / 10 ≤ r) : fade r = 0 := by
  rw [fade, min_eq_right (by linarith), max_eq_left (by linarith)]

theorem continuous_fade : Continuous fade := by
  unfold fade
  fun_prop

/-- The plane turned about `0` by the angle `β` near `0`. -/
def twist (β : ℝ) : ℂ ≃ₜ ℂ where
  toFun o := Complex.exp ((β * fade ‖o‖ : ℝ) * Complex.I) * o
  invFun o := Complex.exp ((-(β * fade ‖o‖) : ℝ) * Complex.I) * o
  left_inv o := by
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  right_inv o := by
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  continuous_toFun := by
    have := continuous_fade
    fun_prop
  continuous_invFun := by
    have := continuous_fade
    fun_prop

theorem norm_twist (β : ℝ) (o : ℂ) : ‖twist β o‖ = ‖o‖ := by
  show ‖Complex.exp _ * o‖ = _
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem twist_of_ge (β : ℝ) {o : ℂ} (h : 1 / 10 ≤ ‖o‖) : twist β o = o := by
  show Complex.exp _ * o = _
  simp [fade_of_ge h]

theorem twist_of_le (β : ℝ) {o : ℂ} (h : ‖o‖ ≤ 1 / 20) :
    twist β o = Complex.exp (β * Complex.I) * o := by
  show Complex.exp _ * o = _
  simp [fade_of_le h]

section Fan

variable {g : ℝ → ℝ}

/-- The abscissa of a point of the unit circle, changed from `x` to `g x`; it is the same on all
circles near `0`. -/
def fanX (g : ℝ → ℝ) (o : ℂ) : ℝ :=
  (1 - fade ‖o‖) * o.re + fade ‖o‖ * (‖o‖ * g (o.re / ‖o‖))

/-- The points of circles about `0` moved such that their abscissae change by `g`, on both sides of
the real axis. -/
def fan (g : ℝ → ℝ) (o : ℂ) : ℂ :=
  ⟨fanX g o, (if 0 ≤ o.im then 1 else -1) * √(‖o‖ ^ 2 - fanX g o ^ 2)⟩

theorem re_div_norm_mem (o : ℂ) : o.re / ‖o‖ ∈ Icc (-1 : ℝ) 1 := by
  refine abs_le.1 ?_
  rw [abs_div, abs_norm]
  exact div_le_one_of_le₀ (Complex.abs_re_le_norm o) (norm_nonneg o)

variable (hg : Continuous g) (hm : StrictMonoOn g (Icc (-1) 1)) (h₀ : g (-1) = -1) (h₁ : g 1 = 1)
include hg hm h₀ h₁

omit hg in
theorem abs_fanX_le (o : ℂ) : |fanX g o| ≤ ‖o‖ := by
  have h := re_div_norm_mem o
  have hl := hm.monotoneOn (by norm_num) h h.1
  have hr := hm.monotoneOn h (by norm_num) h.2
  rw [h₀] at hl
  rw [h₁] at hr
  obtain ⟨f₀, f₁⟩ := fade_mem ‖o‖
  obtain ⟨a₀, a₁⟩ := abs_le.1 (Complex.abs_re_le_norm o)
  have hn := norm_nonneg o
  rw [abs_le, fanX]
  constructor <;> nlinarith [mul_nonneg f₀ hn, mul_nonneg (sub_nonneg.2 f₁) hn]

theorem continuous_fanX : Continuous (fanX g) := by
  refine continuous_iff_continuousAt.2 fun o => ?_
  rcases eq_or_ne o 0 with rfl | h
  · rw [ContinuousAt, show fanX g 0 = 0 by simp [fanX]]
    exact squeeze_zero_norm (abs_fanX_le hm h₀ h₁) tendsto_norm_zero
  · have hf := continuous_fade
    have := norm_ne_zero_iff.2 h
    unfold fanX
    fun_prop (disch := assumption)

omit hg in
theorem norm_fan (o : ℂ) : ‖fan g o‖ = ‖o‖ := by
  have h := sq_le_sq' (abs_le.1 (abs_fanX_le hm h₀ h₁ o)).1 (abs_le.1 (abs_fanX_le hm h₀ h₁ o)).2
  rw [Complex.norm_def, Complex.normSq_apply, ← Real.sqrt_sq (norm_nonneg o)]
  congr 1
  rw [← sq, ← sq, fan, mul_pow, Real.sq_sqrt (sub_nonneg.2 (by simpa using h))]
  split_ifs <;> ring

omit hg hm in
theorem fanX_of_im {o : ℂ} (h : o.im = 0) : fanX g o = o.re := by
  have hr : ‖o‖ = |o.re| := by
    rw [Complex.norm_def, Complex.normSq_apply, h, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
  rcases lt_trichotomy o.re 0 with h | h | h
  · rw [fanX, hr, abs_of_neg h, div_neg, div_self h.ne, h₀]
    ring
  · simp [fanX, hr, h]
  · rw [fanX, hr, abs_of_pos h, div_self h.ne', h₁]
    ring

omit hg hm h₀ h₁ in
theorem fan_of_ge {o : ℂ} (h : 1 / 10 ≤ ‖o‖) : fan g o = o := by
  have hX : fanX g o = o.re := by simp [fanX, fade_of_ge h]
  refine Complex.ext hX ?_
  simp only [fan, hX]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    show o.re * o.re + o.im * o.im - o.re ^ 2 = o.im ^ 2 by ring, Real.sqrt_sq_eq_abs]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h), neg_one_mul, neg_neg]

theorem continuous_fan : Continuous (fan g) := by
  have hX := continuous_fanX hg hm h₀ h₁
  have hY : Continuous fun o : ℂ => if 0 ≤ o.im then √(‖o‖ ^ 2 - fanX g o ^ 2)
      else -√(‖o‖ ^ 2 - fanX g o ^ 2) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_const Complex.continuous_im
      fun o ho => by
        rw [fanX_of_im h₀ h₁ ho.symm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← ho]
        ring_nf
        simp
  refine (Complex.equivRealProdCLM.symm.continuous.comp (hX.prodMk hY)).congr fun o =>
    Complex.ext ?_ ?_
  · simp [fan]
  · simp only [fan, comp_apply]
    split_ifs <;> simp

omit hg h₀ h₁ in
theorem fanX_lt {o o' : ℂ} (hn : ‖o‖ = ‖o'‖) (h : o.re < o'.re) : fanX g o < fanX g o' := by
  have hp : 0 < ‖o‖ := (norm_nonneg o).lt_of_ne fun e => by
    rw [norm_eq_zero.1 e.symm, norm_eq_zero.1 (hn.symm.trans e.symm)] at h
    exact h.false
  obtain ⟨f₀, f₁⟩ := fade_mem ‖o‖
  have h₂ := hm (re_div_norm_mem o) (re_div_norm_mem o') (by
    rw [← hn]
    exact div_lt_div_of_pos_right h hp)
  rw [fanX, fanX, ← hn]
  rw [← hn] at h₂
  rcases f₀.eq_or_lt with e | e
  · rw [← e]
    simpa using h
  · nlinarith [mul_pos e hp, mul_nonneg (sub_nonneg.2 f₁) (sub_nonneg.2 h.le),
      mul_pos (mul_pos e hp) (sub_pos.2 h₂)]

omit hg in
theorem abs_fanX_lt {o : ℂ} (h : o.im ≠ 0) : |fanX g o| < ‖o‖ := by
  have hr : |o.re| < ‖o‖ := Complex.abs_re_lt_norm.2 h
  have e : ∀ s : ℝ, |s| = 1 → fanX g ((s * ‖o‖ : ℝ) : ℂ) = s * ‖o‖ := fun s _ =>
    (fanX_of_im h₀ h₁ (Complex.ofReal_im _)).trans (Complex.ofReal_re _)
  have e' : ∀ s : ℝ, |s| = 1 → ‖((s * ‖o‖ : ℝ) : ℂ)‖ = ‖o‖ := fun s hs => by
    rw [Complex.norm_real, norm_mul, Real.norm_eq_abs, hs, one_mul, norm_norm]
  have h₂ := fanX_lt hm (e' 1 (by simp)).symm (by simpa using (abs_lt.1 hr).2)
  have h₃ := fanX_lt hm (e' (-1) (by simp)) (by simpa using (abs_lt.1 hr).1)
  rw [e _ (by simp)] at h₂ h₃
  exact abs_lt.2 ⟨by linarith, by linarith⟩

omit hg in
theorem injective_fan : Injective (fan g) := fun o o' h => by
  have hn : ‖o‖ = ‖o'‖ := by rw [← norm_fan hm h₀ h₁, h, norm_fan hm h₀ h₁]
  obtain ⟨hX, hY⟩ := Complex.ext_iff.1 h
  simp only [fan] at hX hY
  have hre : o.re = o'.re := (lt_trichotomy o.re o'.re).elim
    (fun h => absurd hX (fanX_lt hm hn h).ne) fun h => h.elim id fun h =>
      absurd hX (fanX_lt hm hn.symm h).ne'
  have him : o.im ^ 2 = o'.im ^ 2 := by
    have := congrArg (· ^ 2) hn
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre] at this
    linarith
  refine Complex.ext hre ((sq_eq_sq_iff_eq_or_eq_neg.1 him).elim id fun e => ?_)
  by_cases h0 : o'.im = 0
  · rw [e, h0, neg_zero]
  have hs : 0 < √(‖o'‖ ^ 2 - fanX g o' ^ 2) := Real.sqrt_pos.2 (sub_pos.2
    (sq_lt_sq.2 (by rw [abs_norm]; exact abs_fanX_lt hm h₀ h₁ h0)))
  rw [hn, hX, mul_left_inj' hs.ne'] at hY
  rcases lt_or_gt_of_ne h0 with h' | h'
  · rw [if_pos (by linarith), if_neg (by linarith)] at hY
    norm_num at hY
  · rw [if_neg (by linarith), if_pos h'.le] at hY
    norm_num at hY

theorem surjective_fan : Surjective (fan g) := fun o => by
  let z (s t : ℝ) : ℂ := ⟨t, s * √(‖o‖ ^ 2 - t ^ 2)⟩
  have hn : ∀ t ∈ Icc (-‖o‖) ‖o‖, ∀ s : ℝ, s ^ 2 = 1 → ‖z s t‖ = ‖o‖ := fun t ht s hs => by
    have h := sub_nonneg.2 (sq_le_sq' ht.1 ht.2)
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, ← sq, ← sq, mul_pow, hs, Real.sq_sqrt h]
    ring
  have hc : Continuous fun t : ℝ => fanX g (z 1 t) :=
    (continuous_fanX hg hm h₀ h₁).comp (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk (by fun_prop)))
  have he : ∀ t, |t| = ‖o‖ → ∀ s, fanX g (z s t) = t := fun t ht s => fanX_of_im h₀ h₁ (by
    show s * √(‖o‖ ^ 2 - t ^ 2) = 0
    rw [← ht, sq_abs, sub_self, Real.sqrt_zero, mul_zero])
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (neg_le_self (norm_nonneg o)) hc.continuousOn
    (show o.re ∈ _ by
      simp only [he _ (abs_norm o), he (-‖o‖) (by simp)]
      exact abs_le.1 (Complex.abs_re_le_norm o))
  have hX : ∀ s : ℝ, s ^ 2 = 1 → fanX g (z s t) = o.re := fun s hs => by
    simp only [← e, fanX, hn t ht s hs, hn t ht 1 (one_pow 2)]
    rfl
  have hY : √(‖o‖ ^ 2 - o.re ^ 2) = |o.im| := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Real.sqrt_sq_eq_abs]
    ring_nf
  rcases le_or_gt 0 o.im with h | h
  · refine ⟨z 1 t, Complex.ext (hX 1 (one_pow 2)) ?_⟩
    simp only [fan]
    rw [hX 1 (one_pow 2), hn t ht 1 (one_pow 2), if_pos (by positivity), one_mul, hY,
      abs_of_nonneg h]
  · refine ⟨z (-1) t, Complex.ext (hX (-1) (by norm_num)) ?_⟩
    simp only [fan]
    rw [hX (-1) (by norm_num), hn t ht (-1) (by norm_num), if_neg ?_, hY, abs_of_neg h]
    · ring
    · have h' : t ^ 2 < ‖o‖ ^ 2 := (sq_le_sq' ht.1 ht.2).lt_of_ne fun h' => by
        have := he t ((sq_eq_sq₀ (abs_nonneg t) (norm_nonneg o)).1 (by rwa [sq_abs])) 1
        rw [hX 1 (one_pow 2)] at this
        rw [← this, ← sq_abs, sq_eq_sq₀ (abs_nonneg _) (norm_nonneg o)] at h'
        exact (Complex.abs_re_lt_norm.2 h.ne).ne h'
      have := Real.sqrt_pos.2 (sub_pos.2 h')
      show ¬0 ≤ -1 * √(‖o‖ ^ 2 - t ^ 2)
      linarith

/-- The map as a homeomorphism. -/
def fanHomeomorph : ℂ ≃ₜ ℂ :=
  (Equiv.ofBijective (fan g) ⟨injective_fan hm h₀ h₁,
    surjective_fan hg hm h₀ h₁⟩).toHomeomorphOfContinuousClosed (continuous_fan hg hm h₀ h₁)
      (isProperMap_iff_tendsto_cocompact.2 ⟨continuous_fan hg hm h₀ h₁, by
        rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
        exact tendsto_comap.congr fun o => (norm_fan hm h₀ h₁ o).symm⟩).isClosedMap

end Fan

/-- The distance of a point of the edge from `0`. -/
def edgeNorm (x : ℝ) : ℝ :=
  √((edge x).1 ^ 2 + (edge x).2 ^ 2)

theorem edgeNorm_pos (x : ℝ) : 0 < edgeNorm x := by
  refine Real.sqrt_pos.2 ?_
  rcases edge_eq_one_or x with h | h
  · rw [h]
    positivity
  · rw [← sq_abs (edge x).2, h]
    positivity

/-- The height of a point of the edge, seen from `0`. -/
def edgeSine (x : ℝ) : ℝ :=
  (edge x).2 / edgeNorm x

theorem continuous_edgeSine : Continuous edgeSine := by
  have h : Continuous edge := by
    unfold edge
    fun_prop
  have h' : Continuous edgeNorm := by
    unfold edgeNorm
    fun_prop
  exact h.snd.div h' fun x => (edgeNorm_pos x).ne'

theorem edgeSine_one : edgeSine 1 = 1 := by
  rw [edgeSine, edgeNorm, edge_of_ge (by norm_num)]
  norm_num

theorem edgeSine_neg_one : edgeSine (-1) = -1 := by
  rw [edgeSine, edgeNorm, edge_of_le_neg (by norm_num)]
  norm_num

theorem cosine_sq (x : ℝ) : ((edge x).1 / edgeNorm x) ^ 2 = 1 - edgeSine x ^ 2 := by
  have h : edgeNorm x ^ 2 = (edge x).1 ^ 2 + (edge x).2 ^ 2 := Real.sq_sqrt (by positivity)
  rw [edgeSine, div_pow, div_pow, eq_sub_iff_add_eq, ← add_div, ← h,
    div_self (pow_pos (edgeNorm_pos x) 2).ne']

theorem max_edge {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : max |(edge x).1| |(edge x).2| = 1 := by
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := edge_mem hx
  have := abs_le.2 h₂
  rw [abs_of_nonneg h₀]
  rcases edge_eq_one_or x with e | e
  · rw [e, max_eq_left this]
  · rw [e, max_eq_right h₁]

theorem strictMonoOn_edgeSine : StrictMonoOn edgeSine (Icc (-1) 1) := by
  refine continuous_edgeSine.continuousOn.strictMonoOn_of_injOn_Icc (by norm_num)
    (by rw [edgeSine_one, edgeSine_neg_one]; norm_num) fun x hx x' hx' h => ?_
  have hn := edgeNorm_pos x
  have hn' := edgeNorm_pos x'
  have h₁ : (edge x).1 / edgeNorm x = (edge x').1 / edgeNorm x' := by
    refine (sq_eq_sq₀ (div_nonneg (edge_mem hx).1.1 hn.le)
      (div_nonneg (edge_mem hx').1.1 hn'.le)).1 ?_
    rw [cosine_sq, cosine_sq, h]
  have h₂ : edgeNorm x = edgeNorm x' := by
    have := congrArg₂ (fun a b => max |a| |b|) h₁ h
    simp only [edgeSine, abs_div, abs_of_pos hn, abs_of_pos hn', max_div_div_right hn.le,
      max_div_div_right hn'.le, max_edge hx, max_edge hx'] at this
    rwa [one_div, one_div, inv_inj] at this
  rw [h₂, div_left_inj' hn'.ne'] at h₁
  rw [edgeSine, edgeSine, h₂, div_left_inj' hn'.ne'] at h
  exact (FieldTheoryResults.CutOpen.chord_injective hx hx' ⟨le_rfl, (edge_mem hx).1.1⟩
    ⟨le_rfl, (edge_mem hx').1.1⟩ (by
      rw [FieldTheoryResults.CutOpen.chord, FieldTheoryResults.CutOpen.chord, h₁, h])).1

/-- The rotation of the plane that makes the direction of a slit the real axis. -/
def unslit : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ slitDir⁻¹ (inv_ne_zero slitDir_ne_zero)

/-- **A quarter turn of the square of half side `1 / 8`** near its boundary. -/
def turn : ℂ ≃ₜ ℂ :=
  (((squareMove.symm.trans unslit).trans (fanHomeomorph continuous_edgeSine strictMonoOn_edgeSine
    edgeSine_neg_one edgeSine_one)).trans unslit.symm).trans
      ((twist (-Complex.I / slitDir).arg).trans squareMove)

theorem norm_unslit (o : ℂ) : ‖unslit o‖ = ‖o‖ := by
  show ‖slitDir⁻¹ * o‖ = _
  rw [norm_mul, norm_inv, norm_slitDir, inv_one, one_mul]

theorem norm_turn (o : ℂ) : ‖squareMove.symm (turn o)‖ = ‖squareMove.symm o‖ := by
  have h : ∀ o, ‖unslit.symm o‖ = ‖o‖ := fun o => by
    rw [← norm_unslit, Homeomorph.apply_symm_apply]
  simp only [turn, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, norm_twist, h]
  exact (norm_fan strictMonoOn_edgeSine edgeSine_neg_one edgeSine_one _).trans (norm_unslit _)

/-- The turn keeps the closed square. -/
theorem turn_mem_iff (o : ℂ) : (|(turn o).re| ≤ 1 / 8 ∧ |(turn o).im| ≤ 1 / 8) ↔
    |o.re| ≤ 1 / 8 ∧ |o.im| ≤ 1 / 8 := by
  rw [← mem_square_iff, ← mem_square_iff, ← squareMove.apply_symm_apply (turn o),
    squareMove_mem_square_iff, norm_turn, ← squareMove_mem_square_iff, Homeomorph.apply_symm_apply]

/-- The turn keeps the open square. -/
theorem turn_lt_iff (o : ℂ) : (|(turn o).re| < 1 / 8 ∧ |(turn o).im| < 1 / 8) ↔
    |o.re| < 1 / 8 ∧ |o.im| < 1 / 8 := by
  have h := squareMove_lt_iff (squareMove.symm (turn o))
  have h' := squareMove_lt_iff (squareMove.symm o)
  rw [Homeomorph.apply_symm_apply] at h h'
  rw [h, h', norm_turn]

theorem turn_of_ge {o : ℂ} (h : 6 / 25 ≤ ‖o‖) : turn o = o := by
  have hs := squareMove_of_le h
  have h' : 1 / 10 ≤ ‖unslit o‖ := by
    rw [norm_unslit]
    linarith
  have hf : fanHomeomorph continuous_edgeSine strictMonoOn_edgeSine edgeSine_neg_one edgeSine_one
      (unslit o) = unslit o := fan_of_ge h'
  simp only [turn, Homeomorph.trans_apply]
  rw [squareMove.symm_apply_eq.2 hs.symm, hf, Homeomorph.symm_apply_apply,
    twist_of_ge _ (by linarith), hs]

/-- **The turned sides of a tile** go from its back to its front. -/
theorem tilePlace_turn (κ : Bool) (u : stdSimplex ℝ (Fin 2)) :
    tilePlace (turn (squared (slitOffset κ u))) =
      (1 / 2 + outward κ * ((edge (u 1 - u 0)).1 / 2), (edge (u 1 - u 0)).2) := by
  set x : ℝ := u 1 - u 0 with hx
  have hu : u 0 + u 1 = 1 := (Fin.sum_univ_two _).symm.trans u.2.2
  have hxm : x ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [stdSimplex.zero_le u 1], by linarith [stdSimplex.zero_le u 0]⟩
  have h₁ : unslit (slitOffset κ u) = ⟨x / 20, bif κ then chord (x / 20) else -chord (x / 20)⟩ := by
    show slitDir⁻¹ * (slitDir * _) = _
    rw [inv_mul_cancel_left₀ slitDir_ne_zero]
  have hn := norm_slitOffset κ u
  have h₂ : fan edgeSine (unslit (slitOffset κ u)) = ⟨edgeSine x / 20,
      bif κ then chord (edgeSine x / 20) else -chord (edgeSine x / 20)⟩ := by
    have hX : fanX edgeSine (unslit (slitOffset κ u)) = edgeSine x / 20 := by
      rw [fanX, norm_unslit, hn, fade_of_le le_rfl, h₁]
      norm_num
      ring_nf
    refine Complex.ext hX ?_
    simp only [fan, hX, norm_unslit, hn]
    rw [h₁, show √((1 / 20) ^ 2 - (edgeSine x / 20) ^ 2) = chord (edgeSine x / 20) by
      rw [chord]; norm_num]
    cases κ
    · simp only [cond_false]
      rcases (chord_nonneg (x / 20)).eq_or_lt with e | e
      · have h : edgeSine x = x := by
          have h := not_lt.1 (mt chord_ne_zero.2 (not_not.2 e.symm))
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)] at h
          rcases (abs_eq zero_le_one).1 (le_antisymm (abs_le.2 hxm) (by linarith)) with h | h
          · rw [h, edgeSine_one]
          · rw [h, edgeSine_neg_one]
        rw [h, ← e]
        simp
      · rw [if_neg (by linarith), neg_one_mul]
    · simp only [cond_true]
      rw [if_pos (chord_nonneg _), one_mul]
  have hp := edgeNorm_pos x
  have ho : outward κ ^ 2 = 1 := by cases κ <;> norm_num [outward]
  have h₃ : chord (edgeSine x / 20) = (edge x).1 / edgeNorm x / 20 := by
    rw [chord, show 1 / 400 - (edgeSine x / 20) ^ 2 = ((edge x).1 / edgeNorm x / 20) ^ 2 by
      linear_combination (-1 / 400) * cosine_sq x,
      Real.sqrt_sq (div_nonneg (div_nonneg (edge_mem hxm).1.1 hp.le) (by norm_num))]
  have h₄ : turn (squared (slitOffset κ u)) =
      squared ⟨outward κ * ((edge x).1 / edgeNorm x / 20), -(edgeSine x / 20)⟩ := by
    have hw : fanHomeomorph continuous_edgeSine strictMonoOn_edgeSine edgeSine_neg_one edgeSine_one
        (unslit (slitOffset κ u)) = ⟨edgeSine x / 20,
          outward κ * ((edge x).1 / edgeNorm x / 20)⟩ := by
      refine h₂.trans (Complex.ext rfl ?_)
      rw [h₃]
      cases κ <;> simp [outward]
    have hn' : ‖unslit.symm (⟨edgeSine x / 20,
        outward κ * ((edge x).1 / edgeNorm x / 20)⟩ : ℂ)‖ = 1 / 20 := by
      rw [← norm_unslit, Homeomorph.apply_symm_apply, ← hw]
      exact (norm_fan strictMonoOn_edgeSine edgeSine_neg_one edgeSine_one _).trans
        ((norm_unslit _).trans hn)
    have hi : ‖-Complex.I / slitDir‖ = 1 := by
      rw [norm_div, norm_neg, Complex.norm_I, norm_slitDir, div_one]
    have he : Complex.exp ((-Complex.I / slitDir).arg * Complex.I) = -Complex.I / slitDir := by
      have := Complex.norm_mul_exp_arg_mul_I (-Complex.I / slitDir)
      rwa [hi, Complex.ofReal_one, one_mul] at this
    have hs : unslit.symm (⟨edgeSine x / 20, outward κ * ((edge x).1 / edgeNorm x / 20)⟩ : ℂ) =
        slitDir * ⟨edgeSine x / 20, outward κ * ((edge x).1 / edgeNorm x / 20)⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact (inv_mul_cancel_left₀ slitDir_ne_zero _).symm
    simp only [turn, Homeomorph.trans_apply]
    rw [← squareMove_eq_squared hn, Homeomorph.symm_apply_apply, hw, twist_of_le _ hn'.le, he, hs,
      ← squareMove_eq_squared]
    · congr 1
      rw [← mul_assoc, div_mul_cancel₀ _ slitDir_ne_zero]
      refine Complex.ext ?_ ?_ <;> simp
    · refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      linear_combination (1 / 400) * cosine_sq x + ((edge x).1 / edgeNorm x / 20) ^ 2 * ho
  have hm : max |outward κ * ((edge x).1 / edgeNorm x / 20)| |-(edgeSine x / 20)| =
      1 / edgeNorm x / 20 := by
    rw [abs_mul, show |outward κ| = 1 by cases κ <;> norm_num [outward], one_mul, abs_neg, edgeSine,
      abs_div, abs_div, abs_div, abs_div, max_div_div_right (abs_nonneg _),
      max_div_div_right (abs_nonneg _), max_edge hxm, abs_of_pos hp,
      abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  rw [h₄, squared, hm]
  simp only [tilePlace, edgeSine]
  refine Prod.ext ?_ ?_
  · simp
    field_simp
    ring
  · simp
    field_simp

end FurtherTheory.GraphHQFT.TileTurn

end
