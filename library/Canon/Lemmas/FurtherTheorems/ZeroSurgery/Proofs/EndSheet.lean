/-
The sheet in the layer at the end of the levels of a pair of sheets.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LayerMap
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.RiseWindow

/-!
# The sheet in an end layer

Below the level `1/2` of two transversal sheets the map of the layer sheets is chosen such that its
fibre is the first sheet as far as the lift is negative, and is bent into the level near the
crossings at which the lift is zero.  So it is a copy of the part of the first sheet where the lift
is not positive.

## Main definitions

* `FurtherTheorems.ZeroSurgery.endBend`, `FurtherTheorems.ZeroSurgery.endSheet`

## Main results

* `FurtherTheorems.ZeroSurgery.exists_homeomorph_endSheet`
-/

noncomputable section

open Set Metric Filter Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- A half for `t ≤ -1/2`, rising to three quarters at `1/2`. -/
def endBend (t : ℝ) : ℝ := 1 / 2 + Real.smoothTransition (t + 1 / 2) / 4

section Plane

variable {w a b t : ℝ}

theorem contDiff_endBend : ContDiff ℝ ∞ endBend :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_id.add contDiff_const)).div_const 4)

theorem endBend_mem (t : ℝ) : endBend t ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
  have h0 := Real.smoothTransition.nonneg (t + 1 / 2)
  have h1 := Real.smoothTransition.le_one (t + 1 / 2)
  constructor <;> rw [endBend] <;> linarith

theorem endBend_of_le (ht : t ≤ -(1 / 2)) : endBend t = 1 / 2 := by
  rw [endBend, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div, add_zero]

theorem endBend_half : endBend (1 / 2) = 3 / 4 := by
  rw [endBend, Real.smoothTransition.one_of_one_le (by norm_num)]
  norm_num

theorem hasDerivAt_endBend (t : ℝ) :
    HasDerivAt endBend (deriv Real.smoothTransition (t + 1 / 2) / 4) t :=
  (((hasDerivAt_smoothTransition (t + 1 / 2)).comp_add_const t (1 / 2)).div_const 4).const_add
    (1 / 2)

theorem deriv_endBend_of_le (ht : t ≤ -(1 / 2)) : deriv endBend t = 0 := by
  rw [(hasDerivAt_endBend t).deriv, deriv_smoothTransition_eq_zero (.inl (by linarith)), zero_div]

theorem strictAnti_endBend_sub : StrictAnti fun t => endBend t - t := by
  refine strictAnti_of_deriv_neg fun t => ?_
  rw [show (fun t => endBend t - t) = endBend - id from rfl,
    ((hasDerivAt_endBend t).sub (hasDerivAt_id t)).deriv]
  linarith [deriv_smoothTransition_le_two (t + 1 / 2)]

/-- The bent curve in the square of the turns. -/
theorem bend_cases (hw : 0 < w) (h : riseWindow w a - riseWindow w b ≤ 1 / 2)
    (h' : riseWindow w a = endBend (riseWindow w a - riseWindow w b)) :
    1 / 4 ≤ riseWindow w b ∧ |a| < w ∧ (w ≤ b → a = 0) := by
  have hm := endBend_mem (riseWindow w a - riseWindow w b)
  rw [← h'] at hm
  refine ⟨?_, ?_, fun hb => ?_⟩
  · have := strictAnti_endBend_sub.antitone h
    simp only [endBend_half, ← h'] at this
    linarith
  · rw [abs_lt]
    constructor <;> by_contra! hn
    · rw [riseWindow_of_le hw hn] at hm
      linarith [hm.1]
    · rw [riseWindow_of_ge hw hn] at hm
      linarith [hm.2]
  · rw [riseWindow_of_ge hw hb] at h'
    have h1 : riseWindow w a - 1 = -(1 / 2) := strictAnti_endBend_sub.injective (by
      simp only [endBend_of_le le_rfl, ← h']
      ring)
    exact eq_zero_of_riseWindow_eq_half hw (by linarith)

/-- Over each point of the second axis there is at most one point of the bent curve. -/
theorem bend_unique (hw : 0 < w) {a' : ℝ}
    (h : riseWindow w a = endBend (riseWindow w a - riseWindow w b))
    (h' : riseWindow w a' = endBend (riseWindow w a' - riseWindow w b)) : a = a' := by
  have h1 : riseWindow w a - riseWindow w b = riseWindow w a' - riseWindow w b :=
    strictAnti_endBend_sub.injective (by simp only [← h, ← h']; ring)
  have hm := endBend_mem (riseWindow w a - riseWindow w b)
  rw [← h] at hm
  exact eq_of_riseWindow_eq hw (by linarith) ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- Over the points of the second axis at which the rise is at least a quarter there is one. -/
theorem exists_bend (hw : 0 < w) (hb : 1 / 4 ≤ riseWindow w b) :
    ∃ a, riseWindow w a - riseWindow w b ≤ 1 / 2 ∧
      riseWindow w a = endBend (riseWindow w a - riseWindow w b) := by
  have hc : Continuous fun t => endBend t - t := contDiff_endBend.continuous.sub continuous_id
  obtain ⟨u, ⟨-, hu⟩, hus⟩ := intermediate_value_Icc' (show -(1 / 2) ≤ (1 / 2 : ℝ) by norm_num)
    hc.continuousOn (show riseWindow w b ∈ Icc _ _ from
      ⟨by rw [endBend_half]; linarith, by
        rw [endBend_of_le le_rfl]; linarith [(riseWindow_mem_Icc (w := w) b).2]⟩)
  have hm := endBend_mem u
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc hw.le
    (contDiff_riseWindow (w := w)).continuous.continuousOn (show endBend u ∈ Icc _ _ from
      ⟨by rw [riseWindow_zero]; exact hm.1, by rw [riseWindow_of_ge hw le_rfl]; linarith [hm.2]⟩)
  have hab : riseWindow w a - riseWindow w b = u := by
    simp only at hus
    linarith
  exact ⟨a, by rw [hab]; exact hu, by rw [hab, ha]⟩

/-- A push of the line that moves a negative number to zero and nothing from `w` on. -/
theorem exists_push {b₀ : ℝ} (hb₀ : b₀ < 0) (hw : 0 < w) :
    ∃ β : ℝ → ℝ, Continuous β ∧ StrictMonoOn β (Ici b₀) ∧ β b₀ = 0 ∧ (∀ b, 0 ≤ β b) ∧
      (∀ b ≤ w, β b ≤ w) ∧ ∀ b, w ≤ b → β b = b := by
  set l : ℝ → ℝ := fun b => w * ((b - b₀) / (w - b₀))
  have hp : 0 < w - b₀ := by linarith
  have hl : StrictMono l := fun x y hxy =>
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) hp) hw
  have h0 : l b₀ = 0 := by simp [l]
  have h1 : l w = w := by simp [l, div_self hp.ne']
  have hle : ∀ b, w ≤ b → l b ≤ b := fun b hb => by
    show w * ((b - b₀) / (w - b₀)) ≤ b
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith
  refine ⟨fun b => max 0 (max b (l b)), by fun_prop, fun x hx y hy hxy => ?_, ?_,
    fun b => le_max_left _ _, fun b hb => ?_, fun b hb => ?_⟩
  · have h2 : 0 ≤ l x := h0 ▸ hl.monotone hx
    have h3 : 0 ≤ l y := h0 ▸ hl.monotone hy
    simp only [max_eq_right (h2.trans (le_max_right x _)),
      max_eq_right (h3.trans (le_max_right y _))]
    exact max_lt_max hxy (hl hxy)
  · simp [h0, hb₀.le]
  · exact max_le hw.le (max_le hb ((hl.monotone hb).trans h1.le))
  · simp only [max_eq_left (hle b hb), max_eq_right (hw.le.trans hb)]

end Plane

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {v : N → ℝ} {V : Set N} {w : ℝ} {x : N}

/-- The fibre of the map of the layer sheets in the layer below the level `1/2`. -/
def endSheet (P : Piece N) (w : ℝ) (φ : N → ℂ) (U : N → ℝ) : Set N :=
  {x | 0 ≤ P.height x ∧ U x ≤ 1 / 2 ∧ layerMap w endBend φ U x = 1}

theorem mem_endSheet_iff (hd : P.IsLiftedPair φ ψ v V) (hw : 0 < w) (hw4 : w ≤ 1 / 4) {U : N → ℝ}
    (hx : 0 ≤ P.height x) :
    x ∈ endSheet P w φ U ↔ U x ≤ 1 / 2 ∧ riseWindow w (turn (φ x)) = endBend (U x) := by
  have hm := endBend_mem (U x)
  rw [← layerMap_eq_one_iff hw hw4 (hd.isSheet_left.norm_eq_one x hx)
    ⟨by linarith [hm.1], by linarith [hm.2]⟩]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- Away from the crossings at which the lift is zero the sheet of the end layer is the part of the
first sheet where the lift is not positive, on lower levels. -/
theorem mem_endSheet_iff_of_notMem {r : ℝ} (hd : P.IsLiftedPair φ ψ v V) (hw : 0 < w) (hwr : w ≤ r)
    (hr : r ≤ 1 / 4) (hx : 0 ≤ P.height x) (hO : ¬ (x ∈ P.crossBox φ ψ r ∧ |v x| < 1 / 2)) :
    (x ∈ endSheet P w φ (levelFun w v φ ψ) ↔ φ x = 1 ∧ v x ≤ 0) ∧
      (φ x = 1 → v x ≤ 0 → levelFun w v φ ψ x ≤ -(1 / 2) ∧ v x ≠ 0) := by
  have hw4 : w ≤ 1 / 4 := hwr.trans hr
  have hn := hd.isSheet_left.norm_eq_one x hx
  obtain ⟨m, hv, hU⟩ := exists_lift_eq hd hw hw4 hx
  rw [mem_endSheet_iff hd hw hw4 hx]
  set U := levelFun w v φ ψ
  have hφ : φ x = 1 ↔ turn (φ x) = 0 :=
    ⟨fun h => by simp [h, Canon.turn], eq_one_of_turn_eq_zero hn⟩
  obtain ⟨hb1, hb2⟩ := turn_mem_Ioc (ψ x)
  have hm (hm : m = 0) : r ≤ |turn (φ x)| ∨ r ≤ |turn (ψ x)| := by
    by_contra! h
    refine hO ⟨⟨hx, h⟩, ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 h.1
    obtain ⟨h3, h4⟩ := abs_lt.1 h.2
    rw [hv, hm, Int.cast_zero, zero_add, abs_lt]
    constructor <;> linarith
  rw [hφ]
  set a := turn (φ x)
  set b := turn (ψ x)
  have hR := riseWindow_mem_Icc (w := w) b
  have h2 : a = 0 → v x ≤ 0 → U x ≤ -(1 / 2) ∧ v x ≠ 0 := fun ha hv0 => by
    rw [ha] at hv hU
    rw [riseWindow_zero] at hU
    have : (m : ℝ) < 1 := by linarith
    have : m < 1 := by exact_mod_cast this
    rcases (show m ≤ -1 ∨ m = 0 by omega) with h | h
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast h
      exact ⟨by linarith [hR.1], by intro h0; linarith⟩
    · have h3 := (hm h).resolve_left (by rw [ha, abs_zero]; linarith)
      rw [h, Int.cast_zero] at hv hU
      rw [abs_of_nonneg (by linarith)] at h3
      rw [riseWindow_of_ge hw (by linarith)] at hU
      exact ⟨by linarith, by intro h0; linarith⟩
  refine ⟨⟨fun ⟨h1, h3⟩ => ?_, fun ⟨ha, hv0⟩ => ?_⟩, h2⟩
  · rcases lt_trichotomy m 0 with h | h | h
    · have h4 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      have h5 : U x ≤ -(1 / 2) := strictAnti_endBend_sub.le_iff_ge.1 (by
        simp only [endBend_of_le le_rfl, ← h3]
        linarith [hR.1])
      rw [endBend_of_le h5] at h3
      have ha := eq_zero_of_riseWindow_eq_half hw h3
      exact ⟨ha, by rw [hv, ha]; linarith⟩
    · rw [h, Int.cast_zero, zero_add] at hv hU
      rw [hU] at h1 h3
      obtain ⟨h4, h5, h6⟩ := bend_cases hw h1 h3
      have h7 := (hm h).resolve_left (by linarith)
      have h8 : w ≤ b := by
        rcases le_abs.1 h7 with h' | h'
        · linarith
        · rw [riseWindow_of_le hw (by linarith)] at h4
          linarith
      exact ⟨h6 h8, by rw [hv, h6 h8]; linarith⟩
    · have h4 : (1 : ℝ) ≤ m := by exact_mod_cast h
      have := strictAnti_endBend_sub.antitone h1
      simp only [endBend_half, ← h3] at this
      linarith [hR.2]
  · rw [ha, riseWindow_zero, endBend_of_le (h2 ha hv0).1]
    exact ⟨by linarith [(h2 ha hv0).1], rfl⟩

/-- **The end sheet.** For narrow windows the fibre in the layer below the level `1/2` is a copy of
the part of the first sheet where the lift is not positive.  The copy keeps the edge, takes the
level `1/2` to the crossings and does not change the sign of a function that is not zero at the
crossings on the edge. -/
theorem exists_homeomorph_endSheet [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hd : P.IsLiftedPair φ ψ v V) (hp : P.IsTransversePair φ ψ) {S : N → ℝ} (hS : Continuous S)
    (hS0 : ∀ x ∈ P.rim φ ∩ P.rim ψ, S x ≠ 0) :
    ∃ w₀ > (0 : ℝ), w₀ ≤ 1 / 4 ∧ ∀ w ∈ Ioo 0 w₀,
      ∃ F : endSheet P w φ (levelFun w v φ ψ) ≃ₜ ↥{x ∈ P.sheet φ | v x ≤ 0}, ∀ x,
        (P.height (F x) = 0 ↔ P.height x = 0) ∧ (v (F x) = 0 ↔ levelFun w v φ ψ x = 1 / 2) ∧
        (P.height x = 0 → SignType.sign (S (F x)) = SignType.sign (S x)) := by
  obtain ⟨r₁, hr₁, hr₁4, hbox⟩ := hp.exists_crossBox
  obtain ⟨r₂, hr₂, hoff⟩ := exists_turn_of_disjoint hp.isSheet_left hp.isSheet_right
    (K := {x ∈ P.edge | S x = 0}) (P.isCompact_edge.inter_right (isClosed_eq hS continuous_const))
    (fun x hx => edge_subset_side hx.1) fun x hx h1 h2 => hS0 x ⟨⟨hx.1, h1⟩, hx.1, h2⟩ hx.2
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hr₁ hr₂)
  obtain ⟨hrr₁, hrr₂⟩ := lt_min_iff.1 hr'
  obtain ⟨-, e, he⟩ := hbox r ⟨hr, hrr₁.le⟩
  have hr4 : r ≤ 1 / 4 := hrr₁.le.trans hr₁4
  refine ⟨r, hr, hr4, fun w ⟨hw, hwr⟩ => ?_⟩
  have hw4 : w ≤ 1 / 4 := hwr.le.trans hr4
  set U := levelFun w v φ ψ
  have hUc := (hd.contMDiff_levelFun hw hw4).continuous
  have hvc := hd.contMDiff.continuous
  -- the push in the box
  obtain ⟨b₀, hb₀, hb₀R⟩ : ∃ b₀ < 0, riseWindow w b₀ = 1 / 4 := by
    obtain ⟨b₀, hb, hb'⟩ := intermediate_value_Icc (show -w ≤ 0 by linarith)
      (contDiff_riseWindow (w := w)).continuous.continuousOn
      (show (1 / 4 : ℝ) ∈ Icc _ _ from ⟨by rw [riseWindow_of_le hw le_rfl]; norm_num,
        by rw [riseWindow_zero]; norm_num⟩)
    refine ⟨b₀, hb.2.lt_of_ne fun h => ?_, hb'⟩
    rw [h, riseWindow_zero] at hb'
    norm_num at hb'
  have hb₀iff (b : ℝ) : 1 / 4 ≤ riseWindow w b ↔ b₀ ≤ b := by
    refine ⟨fun h => ?_, fun h => hb₀R ▸ monotone_riseWindow hw h⟩
    by_contra! hlt
    have h1 := monotone_riseWindow hw hlt.le
    rw [hb₀R] at h1
    exact hlt.ne (eq_of_riseWindow_eq hw ((le_antisymm h1 h).trans hb₀R.symm)
      ⟨by linarith, by linarith⟩)
  have hb₀w : -w < b₀ := by
    by_contra! hn
    rw [riseWindow_of_le hw hn] at hb₀R
    norm_num at hb₀R
  obtain ⟨β, hβ, hβm, hβ0, hβn, hβw, hβi⟩ := exists_push hb₀ hw
  have hβr : ∀ b < r, |β b| < r := fun b hb => by
    rw [abs_of_nonneg (hβn b)]
    rcases le_total b w with h | h
    exacts [(hβw b h).trans_lt hwr, (hβi b h).trans_lt hb]
  have hball : ∀ {q : ℝ × ℝ}, q ∈ ball (0 : ℝ × ℝ) r ↔ |q.1| < r ∧ |q.2| < r := fun {q} => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  set g : ball (0 : ℝ × ℝ) r → ball (0 : ℝ × ℝ) r := fun q => ⟨(0, β q.1.2),
    hball.2 ⟨by simpa using hr, hβr _ (lt_of_abs_lt (hball.1 q.2).2)⟩⟩
  have hg : Continuous g := by fun_prop
  set Θ : P.crossBox φ ψ r → P.crossBox φ ψ r := fun x => e.symm ((e x).1, g (e x).2)
  have hΘ : Continuous Θ := by fun_prop
  have hev (x : P.crossBox φ ψ r) : ((e x).2 : ℝ × ℝ) = (turn (φ x.1), turn (ψ x.1)) := (he x).1
  have hΘt (x : P.crossBox φ ψ r) :
      turn (φ (Θ x).1) = 0 ∧ turn (ψ (Θ x).1) = β (turn (ψ x.1)) := by
    have h1 := (hev (Θ x)).symm
    rw [show (e (Θ x)).2 = g (e x).2 by rw [e.apply_symm_apply]] at h1
    have h2 : ((g (e x).2 : ball (0 : ℝ × ℝ) r) : ℝ × ℝ) = (0, β (turn (ψ x.1))) := by
      show ((0 : ℝ), β ((e x).2 : ℝ × ℝ).2) = _
      rw [hev x]
    rw [h2] at h1
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  -- the part of the box where the lift is near zero
  set O : Set N := {x | x ∈ P.crossBox φ ψ r ∧ |v x| < 1 / 2}
  have hlift (x : P.crossBox φ ψ r) : |v x| ≠ 1 / 2 ∧ (|v x| < 1 / 2 →
      v x = turn (φ x.1) - turn (ψ x.1) ∧
        U x = riseWindow w (turn (φ x.1)) - riseWindow w (turn (ψ x.1))) := by
    obtain ⟨m, hm, hm'⟩ := exists_lift_eq hd hw hw4 x.2.1
    obtain ⟨h1, h2⟩ := abs_lt.1 x.2.2.1
    obtain ⟨h3, h4⟩ := abs_lt.1 x.2.2.2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases (abs_eq (by norm_num)).1 h with h | h
      · have h5 : (0 : ℝ) < m := by linarith
        have h6 : (m : ℝ) < 1 := by linarith
        norm_cast at h5 h6
        omega
      · have h5 : (m : ℝ) < 0 := by linarith
        have h6 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
        norm_cast at h5 h6
        omega
    · obtain ⟨h7, h8⟩ := abs_lt.1 h
      have h5 : (m : ℝ) < 1 := by linarith
      have h6 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
      norm_cast at h5 h6
      obtain rfl : m = 0 := by omega
      rw [Int.cast_zero, zero_add] at hm hm'
      exact ⟨hm, hm'⟩
  have hfib (x : P.crossBox φ ψ r) : (P.height (Θ x).1 = 0 ↔ P.height x = 0) ∧
      (|v (Θ x)| < 1 / 2 ↔ |v x| < 1 / 2) ∧
      (P.height x = 0 → SignType.sign (S (Θ x)) = SignType.sign (S x)) := by
    have : PreconnectedSpace (ball (0 : ℝ × ℝ) r) :=
      Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
    set f : ball (0 : ℝ × ℝ) r → N := fun q => (e.symm ((e x).1, q)).1
    have hf : Continuous f := by fun_prop
    have hfx : f (e x).2 = x := congrArg Subtype.val (e.symm_apply_apply x)
    have hheight (q) : P.height (f q) = 0 ↔ P.height x = 0 := by
      rw [(he _).2, (he x).2, e.apply_symm_apply]
    refine ⟨hheight _, ?_, fun h0 => ?_⟩
    · have hD : IsClopen {q | |v (f q)| < 1 / 2} := by
        refine ⟨?_, isOpen_lt (hvc.comp hf).abs continuous_const⟩
        convert! isClosed_le (hvc.comp hf).abs (continuous_const (y := 1 / 2)) using 1
        ext q
        exact ⟨fun h => (show |v (f q)| < 1 / 2 from h).le,
          fun h => lt_of_le_of_ne h (hlift (e.symm ((e x).1, q))).1⟩
      rcases isClopen_iff.1 hD with h | h
      · have h1 := eq_empty_iff_forall_notMem.1 h
        refine ⟨fun h' => (h1 _ h').elim, fun h' => (h1 (e x).2 ?_).elim⟩
        rwa [mem_ofPred_eq, hfx]
      · refine ⟨fun _ => ?_, fun _ => h.ge (mem_univ (g (e x).2))⟩
        have := h.ge (mem_univ (e x).2)
        rwa [mem_ofPred_eq, hfx] at this
    · have hc : Continuous fun q => SignType.sign (S (f q)) :=
        continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (f := fun q => S (f q))
          (continuousAt_sign_of_ne_zero fun hz => hoff r ⟨hr, hrr₂⟩ (f q)
            ⟨(hheight q).2 h0, hz⟩ (e.symm ((e x).1, q)).2.2.1
              (e.symm ((e x).1, q)).2.2.2) (hS.comp hf).continuousAt
      have := PreconnectedSpace.constant ‹_› hc (x := g (e x).2) (y := (e x).2)
      rwa [hfx] at this
  set L := endSheet P w φ U
  set A : Set N := {x ∈ P.sheet φ | v x ≤ 0}
  have hLO (x : N) (hx : x ∈ O) : x ∈ L ↔
      riseWindow w (turn (φ x)) - riseWindow w (turn (ψ x)) ≤ 1 / 2 ∧
      riseWindow w (turn (φ x)) =
        endBend (riseWindow w (turn (φ x)) - riseWindow w (turn (ψ x))) := by
    rw [mem_endSheet_iff hd hw hw4 hx.1.1, ((hlift ⟨x, hx.1⟩).2 hx.2).2]
  have hoffO (x : N) (hx : 0 ≤ P.height x) (hO : x ∉ O) :=
    mem_endSheet_iff_of_notMem hd hw hwr.le hr4 hx hO
  classical
  set G : L → N := fun x => if h : x.1 ∈ O then (Θ ⟨x.1, h.1⟩).1 else x.1
  have hGO (x : L) (h : x.1 ∈ O) : G x = (Θ ⟨x.1, h.1⟩).1 := dif_pos h
  have hGO' (x : L) (h : x.1 ∉ O) : G x = x.1 := dif_neg h
  have hΘO (x : N) (h : x ∈ O) : (Θ ⟨x, h.1⟩).1 ∈ O :=
    ⟨(Θ ⟨x, h.1⟩).2, (hfib ⟨x, h.1⟩).2.1.2 h.2⟩
  have hGA (x : L) : G x ∈ A := by
    by_cases h : x.1 ∈ O
    · rw [hGO x h]
      obtain ⟨h1, h2⟩ := hΘt ⟨x.1, h.1⟩
      have h3 := (Θ ⟨x.1, h.1⟩).2.1
      have h4 := ((hlift (Θ ⟨x.1, h.1⟩)).2 (hΘO x.1 h).2).1
      refine ⟨⟨h3, eq_one_of_turn_eq_zero (hp.isSheet_left.norm_eq_one _ h3) h1⟩, ?_⟩
      rw [h4, h1, h2]
      linarith [hβn (turn (ψ x.1))]
    · rw [hGO' x h]
      have h1 := (hoffO x.1 x.2.1 h).1.1 x.2
      exact ⟨⟨x.2.1, h1.1⟩, h1.2⟩
  have hLb (x : N) (hx : x ∈ O) (hxL : x ∈ L) : b₀ ≤ turn (ψ x) ∧ |turn (φ x)| < w ∧
      (w ≤ turn (ψ x) → turn (φ x) = 0) := by
    obtain ⟨h1, h2⟩ := (hLO x hx).1 hxL
    obtain ⟨h3, h4⟩ := bend_cases hw h1 h2
    exact ⟨(hb₀iff _).1 h3, h4⟩
  have hGi : Injective G := by
    have hmix (x y : L) (h : x.1 ∈ O) (h' : y.1 ∉ O) : G x ≠ G y := fun hxy => by
      rw [hGO x h, hGO' y h'] at hxy
      exact h' (hxy ▸ hΘO x.1 h)
    intro x y hxy
    by_cases h : x.1 ∈ O <;> by_cases h' : y.1 ∈ O
    · rw [hGO x h, hGO y h'] at hxy
      replace hxy := Subtype.ext hxy
      have h1 := congrArg (fun z => (e z).1) hxy
      simp only [Θ, e.apply_symm_apply] at h1
      have h2 := (hΘt ⟨x.1, h.1⟩).2.symm.trans ((congrArg (fun z : P.crossBox φ ψ r =>
        turn (ψ z.1)) hxy).trans (hΘt ⟨y.1, h'.1⟩).2)
      have h3 : turn (ψ x.1) = turn (ψ y.1) :=
        hβm.injOn (hLb x.1 h x.2).1 (hLb y.1 h' y.2).1 h2
      have h4 := ((hLO x.1 h).1 x.2).2
      rw [h3] at h4
      have h5 := bend_unique hw h4 ((hLO y.1 h').1 y.2).2
      have h6 : (⟨x.1, h.1⟩ : P.crossBox φ ψ r) = ⟨y.1, h'.1⟩ :=
        e.injective (Prod.ext h1 (Subtype.ext (by rw [hev, hev, h3, h5])))
      exact Subtype.ext (Subtype.mk.inj h6)
    · exact absurd hxy (hmix x y h h')
    · exact absurd hxy.symm (hmix y x h' h)
    · rw [hGO' x h, hGO' y h'] at hxy
      exact Subtype.ext hxy
  have hGs (y : A) : ∃ x, G x = y := by
    by_cases h : y.1 ∈ O
    · have hy0 : turn (φ y.1) = 0 := by rw [y.2.1.2]; simp [Canon.turn]
      have hyv := ((hlift ⟨y.1, h.1⟩).2 h.2).1
      have hv0 : v y.1 ≤ 0 := y.2.2
      have hb' : 0 ≤ turn (ψ y.1) := by
        rw [hyv] at hv0
        linarith
      obtain ⟨-, hbr⟩ := abs_lt.1 h.1.2.2
      obtain ⟨b, ⟨hb1, hb2⟩, hb3⟩ := intermediate_value_Icc
        (show b₀ ≤ max (Canon.turn (ψ y.1)) w from hb₀.le.trans (hw.le.trans (le_max_right _ _)))
        hβ.continuousOn ⟨hβ0.le.trans hb', (le_max_left _ _).trans (hβi _ (le_max_right _ _)).ge⟩
      obtain ⟨a, ha1, ha2⟩ := exists_bend hw ((hb₀iff b).2 hb1)
      obtain ⟨-, ha3, -⟩ := bend_cases hw ha1 ha2
      have hab : (a, b) ∈ ball (0 : ℝ × ℝ) r := hball.2 ⟨ha3.trans hwr,
        abs_lt.2 ⟨by linarith, hb2.trans_lt (max_lt hbr hwr)⟩⟩
      set x := e.symm ((e ⟨y.1, h.1⟩).1, ⟨(a, b), hab⟩)
      have hxt : (turn (φ x.1), turn (ψ x.1)) = (a, b) := by
        rw [← hev x, e.apply_symm_apply]
      have hxa : turn (φ x.1) = a := congrArg Prod.fst hxt
      have hxb : turn (ψ x.1) = b := congrArg Prod.snd hxt
      have hxy : Θ x = ⟨y.1, h.1⟩ := by
        refine e.injective ?_
        rw [e.apply_symm_apply]
        refine Prod.ext (by rw [e.apply_symm_apply]) (Subtype.ext ?_)
        show ((0 : ℝ), β ((e x).2 : ℝ × ℝ).2) = _
        rw [hev x, hev, hxb, hb3, hy0]
      have hxO : x.1 ∈ O := ⟨x.2, (hfib x).2.1.1 (by rw [hxy]; exact h.2)⟩
      refine ⟨⟨x.1, (hLO x.1 hxO).2 (by rw [hxa, hxb]; exact ⟨ha1, ha2⟩)⟩, ?_⟩
      rw [hGO _ hxO]
      exact congrArg Subtype.val hxy
    · exact ⟨⟨y.1, (hoffO y.1 y.2.1.1 h).1.2 ⟨y.2.1.2, y.2.2⟩⟩, hGO' _ h⟩
  have hGc : Continuous G := by
    obtain ⟨U₁, U₂, hU₁, hU₂, hU₁₂⟩ := exists_isOpen_turns hp.isSheet_left hp.isSheet_right hw.le
      hwr (hr4.trans (by norm_num))
    have h1 : IsOpen {x : L | x.1 ∈ O} := by
      convert! (hU₁.inter (isOpen_lt hvc.abs (continuous_const (y := 1 / 2)))).preimage
        (continuous_subtype_val (p := L)) using 1
      ext x
      exact ⟨fun h => ⟨(hU₁₂ x.1 x.2.1).1.2 h.1.2, h.2⟩,
        fun h => ⟨⟨x.2.1, (hU₁₂ x.1 x.2.1).1.1 h.1⟩, h.2⟩⟩
    have h2 : IsOpen {x : L | x.1 ∈ U₂ ∨ 1 / 2 < |v x.1|} :=
      (hU₂.union (isOpen_lt continuous_const hvc.abs)).preimage continuous_subtype_val
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases h : x.1 ∈ O
    · refine ContinuousOn.continuousAt (s := {x : L | x.1 ∈ O}) ?_ (h1.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have h3 : Continuous fun x : {x : L | x.1 ∈ O} => (Θ ⟨x.1.1, x.2.1⟩).1 := by fun_prop
      exact h3.congr fun x => (hGO x.1 x.2).symm
    · refine (continuous_subtype_val.continuousAt (x := x)).congr ?_
      have h3 : x.1 ∈ U₂ ∨ 1 / 2 < |v x.1| := by
        by_cases hx : |turn (φ x.1)| ≤ w ∧ |turn (ψ x.1)| ≤ w
        · have hxb : x.1 ∈ P.crossBox φ ψ r := ⟨x.2.1, hx.1.trans_lt hwr, hx.2.trans_lt hwr⟩
          exact .inr (lt_of_le_of_ne (not_lt.1 fun h' => h ⟨hxb, h'⟩) (hlift ⟨x.1, hxb⟩).1.symm)
        · exact .inl ((hU₁₂ x.1 x.2.1).2.2 hx)
      filter_upwards [h2.mem_nhds h3] with y hy
      by_cases hyO : y.1 ∈ O
      · have hy' := (hU₁₂ y.1 y.2.1).2.1 (hy.resolve_right hyO.2.not_gt)
        obtain ⟨hy1, hy2, hy3⟩ := hLb y.1 hyO y.2
        have hy4 : w < turn (ψ y.1) := by
          have := lt_of_not_ge fun h => hy' ⟨hy2.le, h⟩
          rcases lt_abs.1 this with h | h
          · exact h
          · linarith
        rw [hGO y hyO]
        refine (congrArg Subtype.val (e.injective (a₁ := Θ ⟨y.1, hyO.1⟩) (a₂ := ⟨y.1, hyO.1⟩)
          ?_)).symm
        rw [e.apply_symm_apply]
        refine Prod.ext rfl (Subtype.ext ?_)
        show ((0 : ℝ), β ((e ⟨y.1, hyO.1⟩).2 : ℝ × ℝ).2) = _
        rw [hev, hβi _ hy4.le, hy3 hy4.le]
      · exact (hGO' y hyO).symm
  have hLc : CompactSpace L := isCompact_iff_compactSpace.1
    (P.isCompact_side.of_isClosed_subset ((isClosed_le continuous_const P.continuous_height).inter
      ((isClosed_le hUc continuous_const).inter (isClosed_eq (contMDiff_layerMap hw hw4
        hp.isSheet_left.contMDiff contDiff_endBend (hd.contMDiff_levelFun hw hw4)).continuous
          continuous_const))) fun x hx => hx.1)
  let F₀ : L → A := fun x => ⟨G x, hGA x⟩
  have hF₀ : Bijective F₀ := ⟨fun x y hxy => hGi (congrArg Subtype.val hxy), fun y => by
    obtain ⟨x, hx⟩ := hGs y
    exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F₀ hF₀)
    (hGc.subtype_mk hGA), fun x => ?_⟩
  show (P.height (G x) = 0 ↔ P.height x = 0) ∧ (v (G x) = 0 ↔ U x = 1 / 2) ∧
    (P.height x = 0 → SignType.sign (S (G x)) = SignType.sign (S x))
  by_cases h : x.1 ∈ O
  · rw [hGO x h]
    refine ⟨(hfib ⟨x.1, h.1⟩).1, ?_, (hfib ⟨x.1, h.1⟩).2.2⟩
    obtain ⟨h1, h2⟩ := hΘt ⟨x.1, h.1⟩
    have h3 := ((hlift ⟨x.1, h.1⟩).2 h.2).2
    have h4 := (hLO x.1 h).1 x.2
    rw [((hlift (Θ ⟨x.1, h.1⟩)).2 (hΘO x.1 h).2).1, h1, h2, zero_sub, neg_eq_zero, ← hβ0,
      hβm.injOn.eq_iff (hLb x.1 h x.2).1 self_mem_Ici, h3]
    refine ⟨fun hb => strictAnti_endBend_sub.injective ?_, fun hu => ?_⟩
    · simp only [endBend_half]
      rw [← h4.2, hb, hb₀R]
      ring
    · rw [hu, endBend_half] at h4
      refine eq_of_riseWindow_eq hw ?_ ⟨?_, ?_⟩ <;> linarith [h4.2]
  · rw [hGO' x h]
    have h1 := (hoffO x.1 x.2.1 h).1.1 x.2
    obtain ⟨h2, h3⟩ := (hoffO x.1 x.2.1 h).2 h1.1 h1.2
    exact ⟨Iff.rfl, ⟨fun h' => absurd h' h3, fun h' => by linarith⟩, fun _ => rfl⟩

end FurtherTheorems.ZeroSurgery

end
