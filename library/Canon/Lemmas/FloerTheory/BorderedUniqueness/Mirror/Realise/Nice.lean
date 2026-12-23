/-
The diagram of a realisable code is nice.
-/
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Triangle

/-!
# The diagram of a realisable code is nice

Its crossings are those of the code, its regions the faces; a face away from the base point
without corner at the extra point is a bigon or a square, one with a corner there a rectangle at
the puncture.

## Main results

* `FloerTheory.BorderedUniqueness.Realise.mem_crossings_iff`: the crossings.
* `FloerTheory.BorderedUniqueness.Realise.exists_region_eq`: the regions.
* `FloerTheory.BorderedUniqueness.Realise.isNiceBordered_diagram`: the diagram is nice.
-/

noncomputable section

open Set Function Equiv Metric Complex BorderedFloer BorderedFloer.CodeGluing
  BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest HeegaardFloer Manifold3
open scoped Real

namespace FloerTheory.BorderedUniqueness.Realise

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  (h : IsRealisableCode p₀ edge low up P) (ρ : Perm (Fin m × ZMod 4))

/-- The point of a crossing of the code. -/
def codePoint (p : Fin m) : (slitSquares h ρ).Space :=
  bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) (p, 0) 0

/-- The chart of a crossing of the code, on the surface taken as a subset of itself. -/
def codeChart (p : Fin m) :
    OpenPartialHomeomorph (univ : Set (slitSquares h ρ).Space) ℂ :=
  FloerAnalysis.CornerChart.onUniv
    (crossingChart h.involutive_edge (facePerm edge h.involutive_edge * ρ) p)

variable {h ρ}

theorem codeChart_symm (p : Fin m) (z : ℂ) :
    (((codeChart h ρ p).symm z : (univ : Set (slitSquares h ρ).Space)) : (slitSquares h ρ).Space) =
      (crossingChart h.involutive_edge (facePerm edge h.involutive_edge * ρ) p).symm z :=
  rfl

theorem codeChart_zero (p : Fin m) :
    (((codeChart h ρ p).symm 0 : (univ : Set (slitSquares h ρ).Space)) : (slitSquares h ρ).Space) =
      codePoint h ρ p :=
  symm_zero p

theorem isAlphaEnd_iff_of_ne {p : Fin m} (hp : p ≠ p₀) :
    IsAlphaEnd p₀ (p, 0) ∧ ¬IsAlphaEnd p₀ (p, 1) := by
  simp +decide [IsAlphaEnd, hp]

theorem isAlphaEnd_add_two (d : Fin m × ZMod 4) :
    IsAlphaEnd p₀ (d.1, d.2 + 2) ↔ IsAlphaEnd p₀ d := by
  obtain ⟨p, j⟩ := d
  rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;> simp +decide [IsAlphaEnd]

theorem mem_beta_closed (h : IsRealisableCode p₀ edge low up P) {d : Fin m × ZMod 4}
    (hd : ¬IsAlphaEnd p₀ d) : ¬IsAlphaEnd p₀ (edge d) :=
  fun e => hd (h.edge_edge d ▸ h.isAlphaEnd_edge _ e)

variable (h) (hρ : IsSlit (facePerm edge h.involutive_edge) ρ P (P.image (faceOf edge)).card)

/-- The curves of one family in the chart at a crossing. -/
theorem symm_mem_sets_iff (p : Fin m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (((codeChart h ρ p).symm z : (univ : Set (slitSquares h ρ).Space)) : (slitSquares h ρ).Space) ∈
        (diagram h ρ hρ).alphaSet ↔
      ((z.im = 0 ∧ IsAlphaEnd p₀ (p, 0)) ∨ (z.re = 0 ∧ IsAlphaEnd p₀ (p, 1))) := by
  rw [alphaSet_diagram, codeChart_symm]
  exact symm_mem_curveSet_iff (D := {d | IsAlphaEnd p₀ d}) h.isAlphaEnd_edge
    (fun d hd => (isAlphaEnd_add_two d).2 hd) hz

/-- The β-circles in the chart at a crossing. -/
theorem symm_mem_beta_iff (p : Fin m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (((codeChart h ρ p).symm z : (univ : Set (slitSquares h ρ).Space)) : (slitSquares h ρ).Space) ∈
        (diagram h ρ hρ).betaSet ↔
      ((z.im = 0 ∧ ¬IsAlphaEnd p₀ (p, 0)) ∨ (z.re = 0 ∧ ¬IsAlphaEnd p₀ (p, 1))) := by
  rw [betaSet_diagram, codeChart_symm]
  exact symm_mem_curveSet_iff (D := {d | ¬IsAlphaEnd p₀ d}) (fun d hd => mem_beta_closed h hd)
    (fun d hd e => hd ((isAlphaEnd_add_two d).1 e)) hz

/-- The charts at the crossings other than the extra point are crossing charts. -/
theorem isCrossingChart_codeChart {p : Fin m} (hp : p ≠ p₀) :
    IsCrossingChart univ (diagram h ρ hρ).alphaSet (diagram h ρ hρ).betaSet (codePoint h ρ p)
      (codeChart h ρ p) := by
  refine ⟨?_, codeChart_zero p, fun z hz => ?_⟩
  · rw [codeChart, FloerAnalysis.CornerChart.onUniv]
    simp [(crossingChart_spec h.involutive_edge (facePerm edge h.involutive_edge * ρ) p).2.1]
  · rw [symm_mem_sets_iff h hρ p hz, symm_mem_beta_iff h hρ p hz]
    obtain ⟨h0, h1⟩ := isAlphaEnd_iff_of_ne (p₀ := p₀) hp
    simp [h0, h1]

/-- **The crossings of the diagram are those of the code.** -/
theorem mem_crossings_iff (x : (slitSquares h ρ).Space) :
    x ∈ (diagram h ρ hρ).alphaSet ∩ (diagram h ρ hρ).betaSet ↔
      ∃ p, p ≠ p₀ ∧ x = codePoint h ρ p := by
  rw [mem_inter_iff, alphaSet_diagram, betaSet_diagram]
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨a, ha', hxa⟩ := mem_iUnion₂.1 ha
    obtain ⟨b, hb', hxb⟩ := mem_iUnion₂.1 hb
    obtain ⟨d, hd, hd', rfl⟩ := exists_crossing_of_mem h
      (c := Sum.inl (alphaLabel p₀ low a)) (c' := Sum.inr (up b.1)) (by simp)
      (mem_iUnion₂.2 ⟨a, mem_endsOf_inl.2 ⟨ha', rfl⟩, hxa⟩)
      (mem_iUnion₂.2 ⟨b, mem_endsOf_inr.2 ⟨hb', rfl⟩, hxb⟩)
    exact ⟨d.1, fun e => (mem_endsOf_inr.1 hd').1 (Or.inl e), bigPt_zero d.1 d.2⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h0, h1⟩ := isAlphaEnd_iff_of_ne (p₀ := p₀) hp
    exact ⟨bigPt_zero_mem_curveSet (d := (p, 0)) h0, bigPt_zero_mem_curveSet (d := (p, 1)) h1⟩

include hρ in
/-- The corners of the charts in the faces. -/
theorem cornerSet_subset_regionSet_iff (d e : Fin m × ZMod 4) :
    cornerSet (codeChart h ρ d.1) d.2 ⊆ regionSet h.involutive_edge ρ P e ↔
      faceKey edge P d = faceKey edge P e := by
  rw [codeChart, cornerSet_crossingChart, image_subset_iff]
  refine ⟨fun hs => ?_, fun hk w hw => ?_⟩
  · have hw : ((1 + I) / 2 : ℂ) ∈ {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ ‖w‖ < 1} := by
      refine ⟨by simp, by simp, ?_⟩
      rw [norm_div, Complex.norm_ofNat, div_lt_one (by norm_num), Complex.norm_def,
        Real.sqrt_lt' (by norm_num)]
      norm_num [Complex.normSq_apply]
    exact ((mem_regionSet_iff h hρ
      (quarter_mem_bigSquare hw.1.le hw.2.1.le hw.2.2)).1 (hs hw)).1
  · obtain ⟨h1, h2, h3⟩ := hw
    refine (mem_regionSet_iff h hρ (quarter_mem_bigSquare h1.le h2.le h3)).2 ⟨hk, ?_, ?_⟩ <;>
      simp <;> linarith

/-- **The regions of the diagram are those of the faces.** -/
theorem exists_region_eq {x : (slitSquares h ρ).Space}
    (hx : x ∉ (diagram h ρ hρ).alphaSet ∪ (diagram h ρ hρ).betaSet) :
    ∃ d, x ∈ regionSet h.involutive_edge ρ P d ∧
      region univ ((diagram h ρ hρ).alphaSet ∪ (diagram h ρ hρ).betaSet) x =
        regionSet h.involutive_edge ρ P d := by
  rw [alphaSet_union_betaSet_diagram] at hx ⊢
  obtain ⟨d, hd⟩ := exists_regionSet h hρ hx
  exact ⟨d, hd, region_eq h hρ hd⟩

include hρ in
theorem regionSet_nonempty (d : Fin m × ZMod 4) :
    bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) d (2 + 2 * I) ∈
      regionSet h.involutive_edge ρ P d :=
  (mem_regionSet_iff h hρ (by simp [bigSquare])).2 ⟨rfl, by simp, by simp⟩

/-- The region of a corner is a component off the curves. -/
theorem regionSet_eq_component (d : Fin m × ZMod 4) :
    ∃ y, regionSet h.involutive_edge ρ P d =
      connectedComponentIn (univ \ ((diagram h ρ hρ).alphaSet ∪ (diagram h ρ hρ).betaSet)) y := by
  refine ⟨bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) d
    (2 + 2 * I), ?_⟩
  rw [alphaSet_union_betaSet_diagram]
  exact (region_eq h hρ (regionSet_nonempty h hρ d)).symm

/-- A face away from the base point and the corners with its key. -/
theorem faceKey_eq_iff_mem (he : Involutive edge) (hclosed : ∀ d, faceNext edge d ∈ P ↔ d ∈ P)
    {e : Fin m × ZMod 4} (heP : e ∉ P) (d : Fin m × ZMod 4) :
    faceKey edge P d = faceKey edge P e ↔ d ∈ faceOf edge e := by
  constructor
  · intro hk
    by_cases hd : d ∈ P
    · simp [faceKey, hd, heP] at hk
    · simp only [faceKey, hd, heP, if_false, Option.some.injEq] at hk
      exact hk ▸ FloerAnalysis.CodeDarts.mem_faceOf_self he d
  · intro hd
    have hdP : d ∉ P := fun hp => by
      obtain ⟨i, rfl⟩ := (mem_faceOf_iff he).1 hd
      exact heP ((iterate_mem_iff hclosed i e).1 hp)
    simp [faceKey, hdP, heP, FloerAnalysis.CodeDarts.faceOf_eq_of_mem he hd]

/-- **The corners of the region of a face** are its corners off the extra point. -/
theorem hasCorners_regionSet {e : Fin m × ZMod 4} (heP : e ∉ P) :
    HasCorners (diagram h ρ hρ).alphaSet (diagram h ρ hρ).betaSet
      ((faceOf edge e).filter fun d => d.1 ≠ p₀).card (regionSet h.involutive_edge ρ P e) := by
  classical
  intro c hc
  have hex : ∀ q : ((diagram h ρ hρ).alphaSet ∩ (diagram h ρ hρ).betaSet :
      Set (diagram h ρ hρ).Surface), ∃ p, p ≠ p₀ ∧ (q : (slitSquares h ρ).Space) = codePoint h ρ p :=
    fun q => (mem_crossings_iff h hρ _).1 q.2
  choose idx hidx hpt using hex
  have hc' : ∀ q : ((diagram h ρ hρ).alphaSet ∩ (diagram h ρ hρ).betaSet :
      Set (diagram h ρ hρ).Surface), IsCrossingChart univ (diagram h ρ hρ).alphaSet (diagram h ρ hρ).betaSet
      (q : (slitSquares h ρ).Space) (codeChart h ρ (idx q)) := fun q => by
    rw [hpt q]
    exact isCrossingChart_codeChart h hρ (hidx q)
  rw [encard_corner_eq (regionSet_eq_component h hρ e) hc hc']
  let ψ : ((diagram h ρ hρ).alphaSet ∩ (diagram h ρ hρ).betaSet :
      Set (diagram h ρ hρ).Surface) × ZMod 4 → Fin m × ZMod 4 := fun x => (idx x.1, x.2)
  have hψ : Injective ψ := fun x y hxy => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    refine Prod.ext (Subtype.ext ?_) h2
    rw [hpt, hpt]
    exact congrArg _ h1
  rw [← hψ.encard_image, ← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext d
  simp only [mem_image, mem_ofPred_eq, Finset.coe_filter]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [cornerSet_subset_regionSet_iff h hρ (idx x.1, x.2),
      faceKey_eq_iff_mem h.involutive_edge h.faceNext_mem heP] at hx
    exact ⟨hx, hidx x.1⟩
  · rintro ⟨hd, hp⟩
    have hmem := (mem_crossings_iff h hρ (codePoint h ρ d.1)).2 ⟨d.1, hp, rfl⟩
    have hid : idx ⟨_, hmem⟩ = d.1 := bigPt_zero_injective (hpt ⟨_, hmem⟩).symm
    refine ⟨(⟨_, hmem⟩, d.2), ?_, Prod.ext hid rfl⟩
    simp only [hid]
    rw [cornerSet_subset_regionSet_iff h hρ d,
      faceKey_eq_iff_mem h.involutive_edge h.faceNext_mem heP]
    exact hd

/-- The direction of the base point is in the corner `0` at the extra point. -/
theorem baseRay_subset_cornerSet :
    (diagram h ρ hρ).baseRay ⊆ cornerSet (codeChart h ρ p₀) 0 := by
  rintro _ ⟨r, hr, rfl⟩
  rw [codeChart, cornerSet_crossingChart]
  have hc : 0 < Real.cos (π / 4) ∧ 0 < Real.sin (π / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact ⟨by positivity, by positivity⟩
  set w : ℂ := (r : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * I)
  have hre : 0 < w.re := by
    simp only [w, re_ofReal_mul, exp_ofReal_mul_I_re]; exact mul_pos hr.1 hc.1
  have him : 0 < w.im := by
    simp only [w, im_ofReal_mul, exp_ofReal_mul_I_im]; exact mul_pos hr.1 hc.2
  have hn : ‖w‖ < 1 := by
    simp only [w, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  refine ⟨w, ⟨hre, him, hn⟩, ?_⟩
  have hw : eighthTurn.symm (r : ℂ) = turn 0 * w := by
    rw [turn_zero, one_mul, Homeomorph.symm_apply_eq]
    show (r : ℂ) = Complex.exp _ * w
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast
    rw [show -((π : ℂ) / 4) * I + (π : ℂ) / 4 * I = 0 by ring, Complex.exp_zero, mul_one]
  show _ = (endChartOf h ρ).symm (r : ℂ)
  rw [endChartOf_symm, hw, symm_turn_mul p₀ 0 hre.le him.le hn]

/-- The direction of the base point is in the region of the base point. -/
theorem baseRay_subset_regionSet :
    (diagram h ρ hρ).baseRay ⊆ regionSet h.involutive_edge ρ P (p₀, 0) :=
  (baseRay_subset_cornerSet h hρ).trans ((cornerSet_subset_regionSet_iff h hρ (p₀, 0) (p₀, 0)).2 rfl)

/-- The end of an arc at the start of a sector, read in the chart at the puncture. -/
theorem eighthTurn_turn_mul (q q' : Fin (4 * 1)) (hq : q'.val = q.val + 1) (j : ZMod 4)
    (hj : j.val + q.val = 3) (s t : ℝ) :
    eighthTurn (turn j * ((t : ℂ) * Complex.exp ((((1 - s) * (π / 2) : ℝ) : ℂ) * I))) =
      (t : ℂ) * Complex.exp ((((1 - s) * endAngle q + s * endAngle q' : ℝ) : ℂ) * I) := by
  have e1 : turn j = Complex.exp (((j.val * (π / 2) : ℝ) : ℂ) * I) := by
    rw [show (((j.val * (π / 2) : ℝ)) : ℂ) * I = (j.val : ℂ) * ((π : ℂ) / 2 * I) by
      push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
    rfl
  show Complex.exp _ * _ = _
  rw [mul_left_comm (turn j), mul_left_comm, e1, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  refine exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
  have hq' : ((q' : ℕ) : ℝ) = (q : ℕ) + 1 := by exact_mod_cast hq
  have hj' : (j.val : ℝ) = 3 - (q : ℕ) := by
    have : (j.val : ℝ) + (q : ℕ) = 3 := by exact_mod_cast hj
    linarith
  simp only [endAngle, hq', hj']
  push_cast
  ring

/-- A triangle at the extra point is a rectangle at the puncture. -/
theorem isEndRectangle_regionSet {j : ZMod 4} (hjP : (p₀, j) ∉ P)
    (hcard : (faceOf edge (p₀, j)).card = 3)
    (huniq : ∀ d ∈ faceOf edge (p₀, j), d.1 = p₀ → d = (p₀, j)) :
    ∃ q q' : Fin (4 * 1), q'.val = q.val + 1 ∧
      IsEndRectangle (diagram h ρ hρ) q q' (regionSet h.involutive_edge ρ P (p₀, j)) := by
  obtain ⟨H, hHc, hHi, hHimg, hpol⟩ := exists_polar_square h hρ hjP hcard
  have hj0 : j ≠ 0 := fun e => hjP (e ▸ h.base_mem)
  have hjv : 1 ≤ j.val ∧ j.val ≤ 3 := ⟨Nat.one_le_iff_ne_zero.2 fun e => hj0 ((ZMod.val_eq_zero j).1 e),
    Nat.le_of_lt_succ (ZMod.val_lt j)⟩
  refine ⟨⟨3 - j.val, by omega⟩, ⟨4 - j.val, by omega⟩, by simp only; omega, H, hHc, hHi, hHimg,
    fun s hs t ht => ⟨fun h' => ?_, fun h' hmem => ?_⟩⟩
  · set v : ℂ := (t : ℂ) * Complex.exp ((((1 - s) * (π / 2) : ℝ) : ℂ) * I)
    obtain ⟨hc, hsn⟩ := angle_pos hs
    have hre : 0 ≤ v.re := by
      simp only [v, re_ofReal_mul, exp_ofReal_mul_I_re]; exact mul_nonneg ht.1.le hc.le
    have him : 0 ≤ v.im := by
      simp only [v, im_ofReal_mul, exp_ofReal_mul_I_im]; exact mul_nonneg ht.1.le hsn.le
    have hn : ‖v‖ < 1 := by
      simp only [v, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg ht.1.le]
      exact ht.2
    rw [(hpol s hs t ht).1 h', ← symm_turn_mul p₀ j hre him hn]
    show _ = (endChartOf h ρ).symm ((t : ℂ) * _)
    rw [endChartOf_symm]
    refine congrArg _ (Eq.symm ?_)
    rw [Homeomorph.symm_apply_eq]
    exact (eighthTurn_turn_mul _ _ (by simp only; omega) j (by simp only; omega) s t).symm
  · obtain ⟨z, hz, hzH⟩ := hmem
    rw [mem_closedBall_zero_iff] at hz
    obtain ⟨k, w, hre, him, hn, hw⟩ := exists_quadrant (eighthTurn.symm z)
    rw [norm_eighthTurn_symm] at hn
    have hw1 : ‖w‖ < 1 := by linarith
    have hzH' : H (s, t) = bigPt (facePerm edge h.involutive_edge)
        (facePerm edge h.involutive_edge * ρ) (p₀, k) (w / 4) := by
      rw [← hzH, ← symm_turn_mul p₀ k hre him hw1, ← hw]
      rfl
    have hR : H (s, t) ∈ regionSet h.involutive_edge ρ P (p₀, j) :=
      hHimg ▸ mem_image_of_mem H (show (s, t) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 from ⟨hs, ht⟩)
    rw [hzH'] at hR
    obtain ⟨hk, -⟩ := (mem_regionSet_iff h hρ (quarter_mem_bigSquare hre him hw1)).1 hR
    have hkj : k = j := congrArg Prod.snd
      (huniq _ ((faceKey_eq_iff_mem h.involutive_edge h.faceNext_mem hjP _).1 hk) rfl)
    subst hkj
    exact (hpol s hs t ht).2 h' w hre him (by linarith) hzH'

/-- **The diagram of a realisable code is nice.** -/
theorem isNiceBordered_diagram : IsNiceBordered (diagram h ρ hρ) := by
  classical
  refine ⟨fun x hx => ?_, fun x hx hdisj => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (mem_crossings_iff h hρ x).1 hx
    exact ⟨_, isCrossingChart_codeChart h hρ hp⟩
  obtain ⟨d, -, hreg⟩ := exists_region_eq h hρ hx
  rw [region, ← compl_eq_univ_sdiff] at hreg
  rw [hreg] at hdisj ⊢
  have hdP : d ∉ P := fun hd => by
    have e : regionSet h.involutive_edge ρ P d = regionSet h.involutive_edge ρ P (p₀, 0) := by
      simp only [regionSet, faceKey, hd, h.base_mem, if_true]
    refine disjoint_left.1 hdisj ?_ ⟨1 / 2, by norm_num, rfl⟩
    rw [e]
    exact baseRay_subset_regionSet h hρ ⟨1 / 2, by norm_num, rfl⟩
  have hsf := h.hasSmallFaces d hdP
  have hcount := hasCorners_regionSet h hρ hdP
  split_ifs at hsf with hp
  · obtain ⟨⟨q, j⟩, hj, hfst⟩ := Finset.mem_image.1 hp
    obtain rfl : q = p₀ := hfst
    have hkey := (faceKey_eq_iff_mem h.involutive_edge h.faceNext_mem hdP (q, j)).2 hj
    have hjP : (q, j) ∉ P := fun hh => by simp [faceKey, hh, hdP] at hkey
    have hR : regionSet h.involutive_edge ρ P (q, j) = regionSet h.involutive_edge ρ P d := by
      simp only [regionSet, hkey]
    have hface := FloerAnalysis.CodeDarts.faceOf_eq_of_mem h.involutive_edge hj
    obtain ⟨a, b, hab, hrect⟩ := isEndRectangle_regionSet h hρ hjP (hface ▸ hsf.1) fun e he hep =>
      Finset.card_le_one.1 hsf.2.le e (Finset.mem_filter.2 ⟨hface ▸ he, hep⟩) (q, j)
        (Finset.mem_filter.2 ⟨hj, rfl⟩)
    refine Or.inr ⟨a, b, hab, hR ▸ hrect, ?_⟩
    have h2 := Finset.card_filter_add_card_filter_not (s := faceOf edge d) fun e => e.1 = q
    rwa [show ((faceOf edge d).filter fun e => e.1 ≠ q).card = 2 by simp only [ne_eq]; omega]
      at hcount
  · refine Or.inl ⟨disjoint_right.2 fun y hy hyR => ?_,
      nonempty_regionSet_homeomorph h hρ hdP, ?_⟩
    · obtain ⟨k, w, hre, him, hw, rfl, -⟩ := exists_of_mem_source
        (show y ∈ (crossingChart h.involutive_edge (facePerm edge h.involutive_edge * ρ) p₀).source
          from hy)
      have hk := ((mem_regionSet_iff h hρ (quarter_mem_bigSquare hre him hw)).1 hyR).1
      exact hp (Finset.mem_image.2
        ⟨_, (faceKey_eq_iff_mem h.involutive_edge h.faceNext_mem hdP _).1 hk, rfl⟩)
    · have hall : (faceOf edge d).filter (fun e => e.1 ≠ p₀) = faceOf edge d :=
        Finset.filter_true_of_mem fun e he hep => hp (Finset.mem_image.2 ⟨e, he, hep⟩)
      rw [hall] at hcount
      rcases hsf with e | e <;> rw [e] at hcount
      exacts [Or.inl hcount, Or.inr hcount]

end FloerTheory.BorderedUniqueness.Realise

end
