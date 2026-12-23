/-
Changes of the time that carry the strip of a rectangle to that of another height.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedChartFamilies
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandZeros

/-!
# Moves of the height

A move from the height `h` to the height `H` is an increasing change of the time that fixes the
times up to `1/20`, is the translation by `H - h` near `h` and a translation late on.  The
translations in the band and the stretches are moves, and moves compose, invert and form convex
sets.  Deep at the punctures a move is a translation, so it changes the weight of
the cylindrical measure by a bounded factor.

## Main definitions

* `FloerTheory.RectangleSigns.IsHeightMove`: moves.
* `FloerTheory.RectangleSigns.movePoint`: the map of the strip.

## Main results

* `FloerTheory.RectangleSigns.IsHeightMove.comp`, `FloerTheory.RectangleSigns.IsHeightMove.inverse`,
  `FloerTheory.RectangleSigns.IsHeightMove.combination`: the algebra of moves.
* `FloerTheory.RectangleSigns.isHeightMove_band`: the band.
* `FloerTheory.RectangleSigns.IsHeightMove.density_le`: the weight.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open FloerAnalysis FloerAnalysis.Punctured
open Complex (equivRealProdCLM)
open scoped Real ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A move from the height `h` to the height `H`. -/
structure IsHeightMove (h H : ℝ) (g : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  speed : ∃ m > 0, ∀ t, m ≤ deriv g t
  low : ∀ t ≤ 1 / 20, g t = t
  high : ∀ t, |t - h| ≤ 1 / 40 → g t = t + (H - h)
  far : ∃ T c : ℝ, ∀ t, T ≤ t → g t = t + c

/-- The map of the strip of a change of the time. -/
def movePoint (g : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1, g x.2)

namespace IsHeightMove

variable {h H L : ℝ} {f g g' : ℝ → ℝ}

/-- The identity is a move. -/
theorem refl (h : ℝ) : IsHeightMove h h id :=
  ⟨contDiff_id, ⟨1, one_pos, fun t => by simp⟩, fun _ _ => rfl, fun t _ => by simp,
    ⟨0, 0, fun t _ => by simp⟩⟩

variable (hg : IsHeightMove h H g)
include hg

/-- A move is differentiable. -/
theorem hasDerivAt (t : ℝ) : HasDerivAt g (deriv g t) t :=
  (hg.contDiff.differentiable (by simp) t).hasDerivAt

/-- The speed is positive. -/
theorem deriv_pos (t : ℝ) : 0 < deriv g t :=
  let ⟨_, hm, hle⟩ := hg.speed
  hm.trans_le (hle t)

/-- A move increases. -/
theorem strictMono : StrictMono g :=
  strictMono_of_deriv_pos hg.deriv_pos

/-- A move is onto the line. -/
theorem surjective : Function.Surjective g := by
  obtain ⟨T, c, hc⟩ := hg.far
  refine hg.contDiff.continuous.surjective ?_ ?_
  · exact (tendsto_atTop_add_const_right atTop c tendsto_id).congr'
      ((eventually_ge_atTop T).mono fun t ht => (hc t ht).symm)
  · exact tendsto_id.congr' ((eventually_le_atBot (1 / 20)).mono fun t ht => (hg.low t ht).symm)

/-- The inverse change of the time undoes a move. -/
theorem invFun_apply (t : ℝ) : Function.invFun g (g t) = t :=
  Function.leftInverse_invFun hg.strictMono.injective t

/-- A move undoes the inverse change of the time. -/
theorem apply_invFun (t : ℝ) : g (Function.invFun g t) = t :=
  Function.rightInverse_invFun hg.surjective t

/-- The speed is bounded. -/
theorem exists_deriv_le : ∃ M, ∀ t, deriv g t ≤ M := by
  obtain ⟨T, c, hc⟩ := hg.far
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 20 : ℝ)) (b := max T (1 / 20))).exists_bound_of_continuousOn
    (hg.contDiff.continuous_deriv (by simp)).continuousOn
  refine ⟨max M 1, fun t => ?_⟩
  rcases lt_or_ge t (1 / 20) with ht | ht
  · rw [EventuallyEq.deriv_eq (f := id) ((eventually_lt_nhds ht).mono fun s hs => hg.low s hs.le),
      deriv_id]
    exact le_max_right _ _
  rcases le_or_gt t (max T (1 / 20)) with ht' | ht'
  · exact ((le_abs_self _).trans (hM t ⟨ht, ht'⟩)).trans (le_max_left _ _)
  · rw [EventuallyEq.deriv_eq (f := fun s => s + c)
      ((eventually_gt_nhds ((le_max_left _ _).trans_lt ht')).mono fun s hs => hc s hs.le),
      deriv_add_const, deriv_id'']
    exact le_max_right _ _

/-- A point is at the origin as soon as its image is. -/
theorem eq_zero {t : ℝ} (ht : g t = 0) : t = 0 :=
  hg.strictMono.injective (ht.trans (hg.low 0 (by norm_num)).symm)

/-- A point is at the height `h` as soon as its image is at `H`. -/
theorem eq_height {t : ℝ} (ht : g t = H) : t = h :=
  hg.strictMono.injective (ht.trans (by rw [hg.high h (by simp)]; ring))

/-- Moves compose. -/
theorem comp (hf : IsHeightMove H L f) : IsHeightMove h L fun t => f (g t) := by
  refine ⟨hf.contDiff.comp hg.contDiff, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨m, hm, hle⟩ := hg.speed
    obtain ⟨n, hn, hle'⟩ := hf.speed
    refine ⟨n * m, mul_pos hn hm, fun t => ?_⟩
    rw [show deriv (fun t => f (g t)) t = deriv f (g t) * deriv g t from
      ((hf.hasDerivAt (g t)).comp t (hg.hasDerivAt t)).deriv]
    exact mul_le_mul (hle' _) (hle t) hm.le (hf.deriv_pos _).le
  · rw [hg.low t ht, hf.low t ht]
  · rw [hg.high t ht, hf.high _ (by rwa [show t + (H - h) - H = t - h by ring])]
    ring
  · obtain ⟨T, c, hc⟩ := hg.far
    obtain ⟨T', c', hc'⟩ := hf.far
    refine ⟨max T (T' - c), c + c', fun t ht => ?_⟩
    rw [hc t ((le_max_left _ _).trans ht), hc' _ (by linarith [(le_max_right T (T' - c)).trans ht])]
    ring

/-- The inverse of a move is a move. -/
theorem inverse : IsHeightMove H h (Function.invFun g) := by
  let e := hg.strictMono.orderIsoOfSurjective g hg.surjective
  let E := e.toHomeomorph
  have hE : ⇑E.symm = Function.invFun g := funext fun t =>
    hg.strictMono.injective ((E.apply_symm_apply t).trans (hg.apply_invFun t).symm)
  have hd : ∀ t, HasDerivAt E.symm (deriv g (E.symm t))⁻¹ t := fun t =>
    HasDerivAt.of_local_left_inverse E.symm.continuous.continuousAt (hg.hasDerivAt _)
      (hg.deriv_pos _).ne' (Eventually.of_forall E.apply_symm_apply)
  have hinj := hg.strictMono.injective
  refine ⟨hE ▸ E.contDiff_symm_deriv (fun t => (hg.deriv_pos t).ne') hg.hasDerivAt hg.contDiff,
    ?_, fun t ht => hinj ?_, fun t ht => hinj ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hg.exists_deriv_le
    have hMpos : 0 < M := (hg.deriv_pos 0).trans_le (hM 0)
    refine ⟨M⁻¹, inv_pos.2 hMpos, fun t => ?_⟩
    rw [← hE, (hd t).deriv]
    exact inv_anti₀ (hg.deriv_pos _) (hM _)
  · rw [hg.apply_invFun, hg.low t ht]
  · rw [hg.apply_invFun, hg.high _ (by rwa [show t + (h - H) - h = t - H by ring])]
    ring
  · obtain ⟨T, c, hc⟩ := hg.far
    refine ⟨T + c, -c, fun t ht => hinj ?_⟩
    rw [hg.apply_invFun, hc _ (by linarith)]
    ring

/-- **Moves from one height form a convex set.** -/
theorem combination (hg' : IsHeightMove h L g') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsHeightMove h (a * H + b * L) fun t => a * g t + b * g' t := by
  obtain rfl : b = 1 - a := by linarith
  refine ⟨(contDiff_const.mul hg.contDiff).add (contDiff_const.mul hg'.contDiff), ?_,
    fun t ht => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨m, hm, hle⟩ := hg.speed
    obtain ⟨n, hn, hle'⟩ := hg'.speed
    refine ⟨min m n, lt_min hm hn, fun t => ?_⟩
    rw [(((hg.hasDerivAt t).const_mul a).fun_add ((hg'.hasDerivAt t).const_mul (1 - a))).deriv]
    nlinarith [hle t, hle' t, min_le_left m n, min_le_right m n]
  · rw [hg.low t ht, hg'.low t ht]
    ring
  · rw [hg.high t ht, hg'.high t ht]
    ring
  · obtain ⟨T, c, hc⟩ := hg.far
    obtain ⟨T', c', hc'⟩ := hg'.far
    refine ⟨max T T', a * c + (1 - a) * c', fun t ht => ?_⟩
    rw [hc t ((le_max_left _ _).trans ht), hc' t ((le_max_right _ _).trans ht)]
    ring

end IsHeightMove

/-- **The translation in the band is a move.** -/
theorem isHeightMove_band {h δ : ℝ} (hh : 1 / 5 ≤ h) (hδ : |δ| < bandRadius h) :
    IsHeightMove h (h + δ) fun t => t + δ * rectangleBandWeight h t := by
  have h0 : 0 < h := by linarith
  have hd : ∀ t, deriv (fun t => t + δ * rectangleBandWeight h t) t = bandSpeed h δ t := fun t =>
    ((hasDerivAt_id t).add (((contDiff_bandWeight (h := h)).differentiable (by simp)
      t).hasDerivAt.const_mul δ)).deriv
  refine ⟨contDiff_id.add (contDiff_const.mul contDiff_bandWeight),
    ⟨1 / 2, one_half_pos, fun t => (half_le_bandSpeed h0 hδ t).trans_eq (hd t).symm⟩,
    fun t ht => ?_, fun t ht => ?_, 3 * h, 0, fun t ht => ?_⟩
  · simp [bandWeight_eq_zero h0 (Or.inl (by linarith : t ≤ h / 4))]
  · rw [abs_le] at ht
    rw [bandWeight_eq_one h0 ⟨by linarith, by linarith⟩]
    ring
  · simp [bandWeight_eq_zero h0 (Or.inr ht)]

/-- Stretching moves the least height to every greater one. -/
theorem isHeightMove_stretch {H : ℝ} (hH : 1 / 5 ≤ H) :
    IsHeightMove (1 / 5) H fun t =>
      t + (H - 1 / 5) * Real.smoothTransition (20 * t - 1) := by
  have hχ : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (20 * t - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hmono : Monotone fun t : ℝ => Real.smoothTransition (20 * t - 1) :=
    fun s t hst => Real.smoothTransition.monotone (by linarith)
  refine ⟨contDiff_id.add (contDiff_const.mul hχ), ⟨1, one_pos, fun t => ?_⟩, fun t ht => ?_,
    fun t ht => ?_, 1, H - 1 / 5, fun t ht => ?_⟩
  · rw [show deriv (fun t => t + (H - 1 / 5) * Real.smoothTransition (20 * t - 1)) t =
        1 + (H - 1 / 5) * deriv (fun t => Real.smoothTransition (20 * t - 1)) t from
      ((hasDerivAt_id t).add
        ((hχ.differentiable (by simp) t).hasDerivAt.const_mul (H - 1 / 5))).deriv]
    nlinarith [hmono.deriv_nonneg (x := t)]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rw [abs_le] at ht
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring

/-- Away from the time of a puncture the modulus at it is bounded below. -/
theorem cornerSize_lower {c : ℝ} {x : ℝ × ℝ} (hx : 1 / 40 ≤ |x.2 - c|) :
    (1 / 20 : ℝ) ^ 2 ≤ cornerSize c (equivRealProdCLM.symm x) := by
  have hn : ‖cornerExp c (equivRealProdCLM.symm x)‖ = Real.exp (-(π * (x.2 - c))) := by
    rw [cornerExp, Complex.norm_exp]
    simp [Complex.equivRealProdCLM_symm_apply]
  have key : 1 / 20 ≤ |Real.exp (-(π * (x.2 - c))) - 1| := by
    rcases le_abs.1 hx with h | h
    · refine le_trans ?_ (neg_le_abs _)
      set a := π * (x.2 - c) with ha
      have h1 : 3 / 40 ≤ a := by rw [ha]; nlinarith [Real.pi_gt_three]
      have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.add_one_le_exp a, Real.exp_pos (-a)]
    · refine le_trans ?_ (le_abs_self _)
      nlinarith [Real.add_one_le_exp (-(π * (x.2 - c))), Real.pi_gt_three]
  rw [cornerSize, Complex.normSq_eq_norm_sq]
  refine pow_le_pow_left₀ (by norm_num) (key.trans ?_) 2
  rw [← hn]
  have := abs_norm_sub_norm_le (cornerExp c (equivRealProdCLM.symm x)) 1
  rwa [norm_one] at this

/-- A small modulus at a puncture puts a point near its time. -/
theorem abs_sub_le_of_cornerSize {c : ℝ} {x : ℝ × ℝ}
    (hx : cornerSize c (equivRealProdCLM.symm x) < (1 / 20 : ℝ) ^ 2) : |x.2 - c| ≤ 1 / 40 :=
  (not_le.1 fun h => (cornerSize_lower h).not_gt hx).le

/-- Away from the time of a puncture its part of the weight is bounded. -/
theorem norm_cornerDeriv_le_away {c : ℝ} {x : ℝ × ℝ} (hx : 1 / 40 ≤ |x.2 - c|) :
    ‖cornerDeriv c (equivRealProdCLM.symm x)‖ ≤ 21 :=
  (norm_cornerDeriv_le (by norm_num) (cornerSize_lower hx)).trans_eq (by norm_num)

/-- The part of the weight at a puncture is moved with it. -/
theorem cornerDeriv_translate (c e : ℝ) (x : ℝ × ℝ) :
    cornerDeriv (c + e) (equivRealProdCLM.symm (x.1, x.2 + e)) =
      cornerDeriv c (equivRealProdCLM.symm x) := by
  have h : ((x.1 : ℂ) + ((x.2 : ℂ) + e) * Complex.I - ((c : ℂ) + e) * Complex.I) =
      x.1 + x.2 * Complex.I - c * Complex.I := by ring
  simp [cornerDeriv, cornerExp, Complex.equivRealProdCLM_symm_apply, h]

/-- A point of the strip is off a puncture unless it is that puncture. -/
theorem mem_puncturedStrip_iff {C : Finset ℝ} {x : ℝ × ℝ} :
    x ∈ puncturedStrip C ↔ x ∈ strip ∧ ∀ c ∈ C, x ≠ (0, c) := by
  refine and_congr_right fun hx => forall₂_congr fun c _ => not_congr ?_
  rw [cornerSize_eq_zero_iff (by simpa [Complex.equivRealProdCLM_symm_apply, strip] using hx.1)]
  simp [Complex.equivRealProdCLM_symm_apply, Complex.ext_iff, Prod.ext_iff]

namespace IsHeightMove

variable {h H : ℝ} {g : ℝ → ℝ} (hg : IsHeightMove h H g)
include hg

/-- The map of the strip is continuous. -/
theorem continuous_movePoint : Continuous (movePoint g) :=
  continuous_fst.prodMk (hg.contDiff.continuous.comp continuous_snd)

/-- A move carries the strip without the punctures into the other. -/
theorem mapsTo_puncturedStrip :
    MapsTo (movePoint g) (puncturedStrip ({0, h} : Finset ℝ))
      (puncturedStrip ({0, H} : Finset ℝ)) := by
  intro x hx
  rw [mem_puncturedStrip_iff] at hx ⊢
  refine ⟨⟨hx.1.1, trivial⟩, fun c hc he => ?_⟩
  simp only [movePoint, Prod.ext_iff] at he
  rcases Finset.mem_insert.1 hc with rfl | hc
  · exact hx.2 0 (by simp) (Prod.ext he.1 (hg.eq_zero he.2))
  · rw [Finset.mem_singleton] at hc
    exact hx.2 h (by simp) (Prod.ext he.1 (hg.eq_height (he.2.trans hc)))

/-- Outside its window at a puncture a point is moved outside the window at the image. -/
theorem window {c : ℝ} {t : ℝ} (hc : ∀ s, |s - c| ≤ 1 / 40 → g s = s + (g c - c))
    (ht : 1 / 40 ≤ |t - c|) : 1 / 40 ≤ |g t - g c| := by
  rcases le_abs.1 ht with h | h
  · refine le_trans ?_ (le_abs_self _)
    have := hg.strictMono.monotone (show c + 1 / 40 ≤ t by linarith)
    rw [hc (c + 1 / 40) (by rw [abs_le]; constructor <;> linarith)] at this
    linarith
  · refine le_trans ?_ (neg_le_abs _)
    have := hg.strictMono.monotone (show t ≤ c - 1 / 40 by linarith)
    rw [hc (c - 1 / 40) (by rw [abs_le]; constructor <;> linarith)] at this
    linarith

/-- The part of the weight at a puncture changes by a bounded amount. -/
theorem sq_norm_cornerDeriv_le {c : ℝ} (hc : ∀ s, |s - c| ≤ 1 / 40 → g s = s + (g c - c))
    (x : ℝ × ℝ) :
    ‖cornerDeriv (g c) (equivRealProdCLM.symm (movePoint g x))‖ ^ 2 ≤
      ‖cornerDeriv c (equivRealProdCLM.symm x)‖ ^ 2 + 21 ^ 2 := by
  by_cases hx : |x.2 - c| ≤ 1 / 40
  · have h' := cornerDeriv_translate c (g c - c) x
    rw [add_sub_cancel] at h'
    rw [movePoint, hc _ hx, h']
    exact le_add_of_nonneg_right (by norm_num)
  · exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _)
      (norm_cornerDeriv_le_away (hg.window hc (not_le.1 hx).le)) 2)

/-- **The weight changes by a bounded factor.** -/
theorem density_le (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H) (x : ℝ × ℝ) :
    puncturedDensity ({0, H} : Finset ℝ) (movePoint g x) ≤
      883 * puncturedDensity ({0, h} : Finset ℝ) x := by
  have h0 : g 0 = 0 := hg.low 0 (by norm_num)
  have hhH : g h = H := by rw [hg.high h (by simp)]; ring
  have k0 := hg.sq_norm_cornerDeriv_le (c := 0)
    (fun s hs => by rw [hg.low s (by linarith [(abs_le.1 hs).2]), h0]; ring) x
  have k1 := hg.sq_norm_cornerDeriv_le (c := h)
    (fun s hs => by rw [hhH]; exact hg.high s hs) x
  rw [h0] at k0
  rw [hhH] at k1
  simp only [puncturedDensity]
  rw [Finset.sum_pair (show (0 : ℝ) ≠ H by linarith), Finset.sum_pair (show (0 : ℝ) ≠ h by linarith)]
  nlinarith [sq_nonneg ‖cornerDeriv 0 (equivRealProdCLM.symm x)‖,
    sq_nonneg ‖cornerDeriv h (equivRealProdCLM.symm x)‖]

/-- The ratio of the scales is bounded. -/
theorem scale_mul_unscale_le (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H) (x : ℝ × ℝ) :
    scale ({0, h} : Finset ℝ) x * unscale ({0, H} : Finset ℝ) (movePoint g x) ≤ 30 := by
  have hpos : (0 : ℝ) < puncturedDensity ({0, h} : Finset ℝ) x :=
    zero_lt_one.trans_le (one_le_puncturedDensity _ _)
  rw [scale, unscale, unscale, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.2 hpos)]
  refine (Real.sqrt_le_sqrt (hg.density_le hh hH x)).trans ?_
  rw [Real.sqrt_mul (by norm_num)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  norm_num

omit hg in
/-- Deep at a puncture a move is the translation to the image. -/
theorem movePoint_cornerInv {c : ℝ} (hc : ∀ s, |s - c| ≤ 1 / 40 → g s = s + (g c - c))
    {y : ℝ × ℝ} (hy : y.1 ∈ Icc (0 : ℝ) 1) (hy' : Real.exp (2 * π * y.2) < (1 / 20 : ℝ) ^ 2) :
    movePoint g (holoMap (cornerInv c) y) = holoMap (cornerInv (g c)) y := by
  have ht : y.2 < 0 := by
    have h1 := hy'.trans (by norm_num : (1 / 20 : ℝ) ^ 2 < 1)
    rw [Real.exp_lt_one_iff] at h1
    nlinarith [Real.pi_pos]
  have hsz := (cornerInv_below c hy ht).2.2.1
  rw [movePoint, hc _ (abs_sub_le_of_cornerSize (hsz ▸ hy')), holoMap_cornerInv_eq c,
    holoMap_cornerInv_eq (g c)]
  ext <;> simp [add_assoc]

end IsHeightMove

end FloerTheory.RectangleSigns
