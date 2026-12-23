import Canon.Lemmas.GaussDiagram.Goussarov.FingerDrawing

/-!
# A finger move keeps the value of a drawing

For every resolution of the chords the slide is an isotopy of long knots: the sliding strand is
kept far above or far below the arc and the second strand, according to the arrow it carries.
So the drawing after the slide has the value of the drawing before it.

## Main results

* `GaussWord.Drawing.exists_finger`: the move at the left end of a chord keeps the value.
-/

open scoped ContDiff Topology
open Set Filter Diagram Knot

namespace GaussWord.Drawing

/-- A smooth function with bounded support with prescribed constant values near the parameters
of a drawing, zero away from them. -/
theorem exists_plateaus (d : Drawing) {η : ℝ} (hη : 0 < η)
    (hgap : ∀ w ∈ d.pts, ∀ w' ∈ d.pts, w.1 ≠ w'.1 → 4 * η ≤ |w.1 - w'.1|) (c : ℝ × Pt → ℝ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ w ∈ d.pts, ∀ t, |t - w.1| ≤ η → h t = c w) ∧
      (∀ t, (∀ w ∈ d.pts, c w ≠ 0 → 2 * η ≤ |t - w.1|) → h t = 0) ∧
      ∃ R, ∀ t, R ≤ |t| → h t = 0 := by
  classical
  let B : ℝ × Pt → ContDiffBump (0 : ℝ) := fun _ => ⟨η, 2 * η, hη, by linarith⟩
  let h : ℝ → ℝ := fun t => ∑ w ∈ d.pts.toFinset, c w * B w (t - w.1)
  have hzero : ∀ w t, 2 * η ≤ |t - w.1| → B w (t - w.1) = 0 := fun w t ht =>
    (B w).zero_of_le_dist (by simpa [B, Real.dist_eq] using ht)
  have hout : ∀ t, (∀ w ∈ d.pts, c w ≠ 0 → 2 * η ≤ |t - w.1|) → h t = 0 := fun t ht =>
    Finset.sum_eq_zero fun w hw => by
      by_cases hc : c w = 0
      · simp [hc]
      · simp [hzero w t (ht w (List.mem_toFinset.1 hw) hc)]
  refine ⟨h, ?_, fun w hw t ht => ?_, hout,
    (∑ w ∈ d.pts.toFinset, |w.1|) + 2 * η, fun t ht => hout t fun w hw _ => ?_⟩
  · exact ContDiff.sum fun w _ =>
      contDiff_const.mul ((B w).contDiff.comp (contDiff_id.sub contDiff_const))
  · simp only [h]
    rw [Finset.sum_eq_single_of_mem w (List.mem_toFinset.2 hw)]
    · rw [(B w).one_of_mem_closedBall (by simpa [B, Real.dist_eq] using ht), mul_one]
    · intro w' hw' hne
      have hg := hgap w hw w' (List.mem_toFinset.1 hw') fun e =>
        hne (eq_of_fst_eq hw (List.mem_toFinset.1 hw') e).symm
      have := abs_sub_le w.1 t w'.1
      rw [abs_sub_comm w.1 t] at this
      rw [hzero w' t (by linarith), mul_zero]
  · have h1 : |w.1| ≤ ∑ z ∈ d.pts.toFinset, |z.1| :=
      Finset.single_le_sum (f := fun z : ℝ × Pt => |z.1|) (fun _ _ => abs_nonneg _)
        (List.mem_toFinset.2 hw)
    linarith [abs_sub_abs_le_abs_sub t w.1]

/-- In a drawing the sign kept for a chord is the sign of its points. -/
theorem getD_sign {d : Drawing} {z : Pt} (hz : z ∈ d.word) :
    (((d.word.find? fun x => x.name = z.name).map Pt.sign).getD 1 : ℤˣ) = z.sign := by
  cases h : d.word.find? (fun x => x.name = z.name) with
  | none => exact absurd (List.find?_eq_none.1 h z hz) (by simp)
  | some u =>
    simpa using d.isValid.sign_eq (List.mem_of_find?_eq_some h) hz
      (of_decide_eq_true (List.find?_some h :))

namespace SlideData

variable {d : Drawing} {x y : Pt} {pre post : List Pt} (D : SlideData d x y pre post)

open scoped Classical in
/-- The height near a parameter: the sliding strand is far above or below, the second strand
above or below the arc, and every other upper branch above. -/
noncomputable def level (ov : ℕ → Bool) (w : ℝ × Pt) : ℝ :=
  if w.1 = D.site.q then (if x.kind = some true then 5 else -5)
  else if w.1 = D.site.r then (if ov y.name then -1 else 1)
  else if w.1 = D.site.s ∨ w.1 = D.site.p then 0
  else if ∃ w' ∈ d.pts, w.2.name = w'.2.name ∧ w.1 < w'.1 then (if ov w.2.name then 1 else -1)
  else 0

/-- The levels separate the two branches at every crossing that stays. -/
theorem level_lt {ov : ℕ → Bool} {w w' : ℝ × Pt} (hw : w ∈ d.pts) (hw' : w' ∈ d.pts)
    (hn : w.2.name = w'.2.name) (hlt : w.1 < w'.1) (hx : w.2.name ≠ x.name) :
    if ov w.2.name then D.level ov w' < D.level ov w else D.level ov w < D.level ov w' := by
  have hxs : ∀ {u : ℝ × Pt}, u ∈ d.pts → u.2.name ≠ x.name →
      u.1 ≠ D.site.s ∧ u.1 ≠ D.site.q := fun {u} hu h =>
    ⟨fun e => h (by rw [eq_of_fst_eq hu D.mem_s e]),
      fun e => h (by rw [eq_of_fst_eq hu D.mem_q e]; exact D.name_x')⟩
  obtain ⟨ws, wq⟩ := hxs hw hx
  obtain ⟨ws', wq'⟩ := hxs hw' (hn ▸ hx)
  by_cases hy : w.2.name = y.name
  · have h1 : w = (D.site.p, y) := by
      rcases D.eq_of_name_y hw hy with rfl | rfl
      · rfl
      · rcases D.eq_of_name_y hw' (hn ▸ hy) with rfl | rfl
        · linarith [D.lt_r]
        · exact absurd hlt (lt_irrefl _)
    have h2 : w' = (D.site.r, D.y') := by
      subst h1
      rcases D.eq_of_name_y hw' (hn ▸ hy) with rfl | rfl
      · exact absurd hlt (lt_irrefl _)
      · rfl
    subst h1 h2
    simp only [level, wq, wq', if_false, if_true, D.r_ne_p.symm, or_true]
    cases ov y.name <;> simp
  · have hr : ∀ {u : ℝ × Pt}, u ∈ d.pts → u.2.name ≠ y.name →
        u.1 ≠ D.site.r ∧ u.1 ≠ D.site.p := fun {u} hu h =>
      ⟨fun e => h (by rw [eq_of_fst_eq hu D.mem_r e]; exact D.name_y'),
        fun e => h (by rw [eq_of_fst_eq hu D.mem_p e])⟩
    obtain ⟨wr, wp⟩ := hr hw hy
    obtain ⟨wr', wp'⟩ := hr hw' (hn ▸ hy)
    have hsec : ¬ ∃ u ∈ d.pts, w'.2.name = u.2.name ∧ w'.1 < u.1 := by
      rintro ⟨u, hu, hnu, hlu⟩
      rcases eq_of_name hw hw' hu hlt.ne hn (hn.trans hnu) with rfl | rfl <;> linarith
    have hfst : ∃ u ∈ d.pts, w.2.name = u.2.name ∧ w.1 < u.1 := ⟨w', hw', hn, hlt⟩
    simp only [level, wq, wq', wr, wr', ws, ws', wp, wp', or_self, if_false, if_pos hfst,
      if_neg hsec]
    cases ov w.2.name <;> simp

/-- The level on the sliding strand. -/
theorem level_q (ov : ℕ → Bool) :
    D.level ov (D.site.q, D.x') = if x.kind = some true then 5 else -5 := by
  simp [level]

/-- A resolution has a height along the whole slide. -/
theorem exists_height (ov : ℕ → Bool) : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
    (∀ w ∈ d.pts, ∀ t, |t - w.1| ≤ D.site.η → h t = D.level ov w) ∧
    (∀ t, |t - D.site.q| ≤ D.site.η → h t = if x.kind = some true then 5 else -5) ∧
    (∀ t ∈ Icc (D.site.s - D.site.η) (D.site.p + D.site.η), h t = 0) ∧
    ∃ R, ∀ t, R ≤ |t| → h t = 0 := by
  obtain ⟨h, hh, hval, hzero, hR⟩ := d.exists_plateaus D.site.pos D.gap (D.level ov)
  refine ⟨h, hh, hval, fun t ht => (hval _ D.mem_q t ht).trans (D.level_q ov),
    fun t ht => hzero t fun w hw hc => ?_, hR⟩
  rcases D.between w hw with e | e | e | e
  · refine absurd ?_ hc
    simp [level, e, D.q_ne_s.symm,
      show D.site.s ≠ D.site.r from (lt_trans D.site.lt D.lt_r).ne]
  · refine absurd ?_ hc
    have hqp : D.site.p ≠ D.site.q := fun e => D.site.q_notMem
      ⟨by linarith [D.site.lt, D.site.pos], by linarith [D.site.pos]⟩
    simp [level, e, hqp, D.r_ne_p.symm]
  · rw [abs_of_pos (by linarith [ht.1, D.site.pos])]
    linarith [ht.1, D.site.pos]
  · rw [abs_of_neg (by linarith [ht.2, D.site.pos])]
    linarith [ht.2, D.site.pos]

variable {ov : ℕ → Bool} {h : ℝ → ℝ}

/-- During the slide no two branches are at one height. -/
theorem height_ne (hval : ∀ w ∈ d.pts, ∀ t, |t - w.1| ≤ D.site.η → h t = D.level ov w)
    (hq : ∀ t, |t - D.site.q| ≤ D.site.η → h t = if x.kind = some true then 5 else -5)
    (harc : ∀ t ∈ Icc (D.site.s - D.site.η) (D.site.p + D.site.η), h t = 0)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ} (hst : s ≠ t)
    (he : D.shape.curve u s = D.shape.curve u t) : h s ≠ h t := by
  have moving : ∀ {s t}, s ≠ t → |s - D.site.q| < D.shape.a →
      D.shape.curve u s = D.shape.curve u t → h s ≠ h t := by
    intro s t hne hs he
    rw [hq s (hs.le.trans D.shape.lt_η.le)]
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := (D.shape.curve_meet hu hs hne).1 he
    · obtain ⟨h1, h2⟩ := D.shape.tipParam_mem hu
      rw [harc _ ⟨by linarith [D.site.pos], h2⟩]
      split_ifs <;> norm_num
    · rw [hval _ D.mem_r _ ?_]
      · have hrq : D.site.r ≠ D.site.q := fun e => by
          have := D.shape.q_far_r
          rw [e, sub_self, abs_zero] at this
          linarith [D.site.pos]
        simp only [level, hrq, if_false, if_true]
        split_ifs <;> norm_num
      · simp only [add_sub_cancel_left, abs_mul, abs_units_real, one_mul, D.shape.abs_offset]
        linarith [D.shape.lt_η]
  rcases lt_or_ge |s - D.site.q| D.shape.a with hs | hs
  · exact moving hst hs he
  rcases lt_or_ge |t - D.site.q| D.shape.a with ht | ht
  · exact (moving hst.symm ht he.symm).symm
  rw [D.shape.curve_of_le hs, D.shape.curve_of_le ht] at he
  obtain ⟨w, hw, w', hw', rfl, rfl, hn⟩ := (d.meet s t hst).1 he
  have hwq : w.1 ≠ D.site.q := fun e => by simp [e, D.shape.pos.not_ge] at hs
  have hwq' : w'.1 ≠ D.site.q := fun e => by simp [e, D.shape.pos.not_ge] at ht
  rw [hval w hw w.1 (by simpa using D.site.pos.le),
    hval w' hw' w'.1 (by simpa using D.site.pos.le)]
  have hx : w.2.name ≠ x.name := fun e => by
    rcases D.eq_of_name_x hw e with rfl | rfl
    · rcases D.eq_of_name_x hw' (hn ▸ e) with rfl | rfl
      · exact hst rfl
      · exact hwq' rfl
    · exact hwq rfl
  rcases lt_or_gt_of_ne hst with hl | hl
  · have := D.level_lt (ov := ov) hw hw' hn hl hx
    split_ifs at this
    exacts [this.ne', this.ne]
  · have := D.level_lt (ov := ov) hw' hw hn.symm hl (hn ▸ hx)
    split_ifs at this
    exacts [this.ne, this.ne']

variable {b₁ b₂ : ℕ}

/-- The lifts before and after the slide are isotopic. -/
theorem exists_isotopic (h₁ : b₁ ∉ names d.word) (h₂ : b₂ ∉ names d.word) (hb : b₁ ≠ b₂)
    {J : Finset ℕ} (hJ : J ⊆ chd d.word) :
    ∃ K K' : LongKnot, d.IsLift (resolveOver d J) K ∧
      (D.drawing h₁ h₂ hb).IsLift (resolveOver (D.drawing h₁ h₂ hb) J) K' ∧ K.Isotopic K' := by
  set d' := D.drawing h₁ h₂ hb with hd'
  set ov := resolveOver d J with hov
  obtain ⟨h, hh, hval, hq, harc, R₀, hR₀⟩ := D.exists_height ov
  obtain ⟨R, hR⟩ := D.shape.curve_eq_line
  have hτ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t =>
    !₂[D.shape.curve (Real.smoothTransition u) t 0, D.shape.curve (Real.smoothTransition u) t 1,
      h t]
  have hC : ContDiff ℝ ∞ fun v : ℝ × ℝ => D.shape.curve (Real.smoothTransition v.1) v.2 :=
    ContDiff.comp (g := fun v : ℝ × ℝ => D.shape.curve v.1 v.2)
      (f := fun v : ℝ × ℝ => (Real.smoothTransition v.1, v.2)) D.shape.contDiff_curve
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hf : ContDiff ℝ ∞ fun v : ℝ × ℝ => f v.1 v.2 := by
    refine contDiff_euclidean.2 fun i => ?_
    have h0 := contDiff_euclidean.1 hC
    fin_cases i
    · simpa [f] using h0 0
    · simpa [f] using h0 1
    · simpa [f, Function.comp_def] using (hh.comp contDiff_snd : ContDiff ℝ ∞ fun v : ℝ × ℝ => h v.2)
  have hft : ∀ u, ContDiff ℝ ∞ (f u) := fun u =>
    ContDiff.comp (g := fun v : ℝ × ℝ => f v.1 v.2) (f := fun t : ℝ => (u, t)) hf
      (contDiff_const.prodMk contDiff_id)
  have hproj : ∀ u t, vertProj (f u t) = D.shape.curve (Real.smoothTransition u) t := fun u t => by
    ext i; fin_cases i <;> simp [f, vertProj]
  have hder : ∀ u t, deriv (f u) t ≠ 0 := fun u t h0 => by
    have h' := vertProjL.hasFDerivAt.comp_hasDerivAt t
      (((hft u).differentiable (by simp)) t).hasDerivAt
    have e : vertProjL ∘ f u = D.shape.curve (Real.smoothTransition u) := funext (hproj u)
    rw [e, h0, map_zero] at h'
    exact D.shape.deriv_curve_ne_zero (hτ u) t h'.deriv
  have hinj : ∀ u, Function.Injective (f u) := fun u s t e => by
    by_contra hne
    refine D.height_ne hval hq harc (hτ u) hne ?_ (by simpa [f] using congrArg (fun z => z 2) e)
    rw [← hproj, ← hproj, e]
  have hline : ∀ u t, max R R₀ ≤ |t| → f u t = LongKnot.line t := fun u t ht => by
    have h0 := hR (Real.smoothTransition u) t ((le_max_left _ _).trans ht)
    ext i
    fin_cases i <;> simp [f, LongKnot.line, h0, hR₀ t ((le_max_right _ _).trans ht)]
  let F : ℝ → LongKnot := fun u =>
    ⟨f u, hft u, hder u, hinj u, max R R₀, hline u⟩
  have hat : ∀ {w : ℝ × Pt}, w ∈ d.pts → h w.1 = D.level ov w :=
    fun {w} hw => hval w hw w.1 (by simpa using D.site.pos.le)
  have hht : ∀ u t, (F u) t 2 = h t := fun u t => by simp [F, f]
  have hhq : h D.site.q = if x.kind = some true then 5 else -5 :=
    hq _ (by simpa using D.site.pos.le)
  have hk : x.kind = some true ∨ x.kind = some false := by
    cases e : x.kind with
    | none => exact absurd e D.kind_x
    | some b => cases b <;> simp
  have hwd : IsValid d.word := d.isValid
  have hJ' : ∀ {d₀ : Drawing} {a : ℕ}, a ∉ J → resolveOver d₀ J a = d₀.stdOver a :=
    fun {d₀ a} ha => by simp [resolveOver, ha]
  have hxJ : x.name ∉ J := fun hx => by
    obtain ⟨z, hz, hzk, hzn⟩ := mem_chd.1 (hJ hx)
    exact D.kind_x ((hwd.kind_none_iff (List.mem_map_of_mem D.mem_s) hz hzn.symm).2 hzk)
  have hxJ' : D.x'.name ∉ J := D.name_x' ▸ hxJ
  have hold : ∀ {w w' : ℝ × Pt}, w ∈ d.pts → w' ∈ d.pts → w.2.name = w'.2.name → w.1 < w'.1 →
      w.2.name ≠ x.name →
      if ov w.2.name then h w'.1 < h w.1 else h w.1 < h w'.1 := by
    intro w w' hw hw' hn hl hx
    rw [hat hw, hat hw']
    exact D.level_lt hw hw' hn hl hx
  refine ⟨F 0, F 1, ⟨fun t => ?_, fun w hw w' hw' hn hl => ?_⟩,
    ⟨fun t => ?_, fun w hw w' hw' hn hl => ?_⟩, F, hf, ⟨max R R₀, hline⟩, rfl, rfl⟩
  · rw [LongKnot.proj, show (F 0) t = f 0 t from rfl, hproj, Real.smoothTransition.zero,
      D.shape.curve_zero]
  · rw [hht, hht]
    by_cases hx : w.2.name = x.name
    · have hs0 : h D.site.s = 0 :=
        harc _ ⟨by linarith [D.site.pos], by linarith [D.site.lt, D.site.pos]⟩
      rcases D.eq_of_name_x hw hx with rfl | rfl <;>
        rcases D.eq_of_name_x hw' (hn ▸ hx) with rfl | rfl
      · exact absurd hl (lt_irrefl _)
      · rw [hov, hJ' hxJ, stdOver_eq hw hw' hn hl]
        rcases hk with hk | hk <;> simp [hk, hs0, hhq]
      · rw [hov, hJ' hxJ', stdOver_eq hw hw' hn hl]
        rcases hk with hk | hk <;> simp [hk, hs0, hhq, D.kind_x']
      · exact absurd hl (lt_irrefl _)
    · exact hold hw hw' hn hl hx
  · rw [LongKnot.proj, show (F 1) t = f 1 t from rfl, hproj, Real.smoothTransition.one]
    rfl
  · rw [hht, hht]
    have hstd := stdOver_eq hw hw' hn hl
    have hnewJ : ∀ i, newName b₁ b₂ i ∉ J := fun i hi => by
      obtain ⟨z, hz, -, hzn⟩ := mem_chd.1 (hJ hi)
      rcases Int.units_eq_one_or i with rfl | rfl <;> simp [newName] at hzn
      · exact h₁ (hzn ▸ name_mem_names hz)
      · exact h₂ (hzn ▸ name_mem_names hz)
    have htip : h (D.shape.tipParam 1) = 0 := by
      obtain ⟨h1, h2⟩ := D.shape.tipParam_mem (u := 1) ⟨zero_le_one, le_rfl⟩
      exact harc _ ⟨by linarith [D.site.pos], h2⟩
    have hR : ∀ i, h (D.shape.crossPartner i) = if ov y.name then -1 else 1 := by
      intro i
      have hrq : D.site.r ≠ D.site.q := fun e => by
        have := D.shape.q_far_r
        rw [e, sub_self, abs_zero] at this
        linarith [D.site.pos]
      rw [D.shape.crossPartner_eq, hval _ D.mem_r]
      · simp [level, hrq]
      · simp only [add_sub_cancel_left, abs_mul, abs_units_real, one_mul, D.shape.abs_offset]
        linarith [D.shape.abs_cross_lt i, D.shape.lt_η]
    have hQ : ∀ i, h (D.shape.cross i) = if x.kind = some true then 5 else -5 := fun i =>
      hq _ ((D.shape.abs_cross_lt i).le.trans D.shape.lt_η.le)
    have hpts : ∀ {z : ℝ × Pt}, z ∈ d'.pts ↔ z ∈ D.pts b₁ b₂ := Iff.rfl
    rcases D.pair_cases h₁ h₂ hb (hpts.1 hw) (hpts.1 hw') hn hl.ne with
      ⟨hw0, hw0', hx⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · have e : resolveOver d' J w.2.name = ov w.2.name := by
        rw [hov, resolveOver, resolveOver, hstd, stdOver_eq hw0 hw0' hn hl]
      rw [e]
      exact hold hw0 hw0' hn hl hx
    · rw [hJ' hxJ', hstd]
      rcases hk with hk | hk <;> simp [tipPt, hk, D.kind_x', hhq, htip]
    · rw [hJ' (show D.tipPt.2.name ∉ J from hxJ), hstd]
      rcases hk with hk | hk <;> simp [tipPt, hk, hhq, htip]
    · rw [hJ' (show (D.newQ b₁ b₂ i).2.name ∉ J from hnewJ i), hstd]
      rcases hk with hk | hk <;> cases h' : ov y.name <;> simp [newQ, newR, hk, hQ, hR, h'] <;>
        norm_num
    · rw [hJ' (show (D.newR b₁ b₂ i).2.name ∉ J from hnewJ i), hstd]
      rcases hk with hk | hk <;> cases h' : ov y.name <;> simp [newQ, newR, hk, hQ, hR, h'] <;>
        norm_num

end SlideData

/-- **The finger move.**  The strand through the end of an arrow in front of the left end of a
chord can be slid past the double point: the word changes by `finger`, the value stays. -/
theorem exists_finger {A : Type*} [AddCommGroup A] {v : LongKnot → A}
    (hv : ∀ K K' : LongKnot, K.Isotopic K' → v K = v K') (d : Drawing) {pre post : List Pt}
    {x y : Pt} (e : d.word = pre ++ x :: y :: post) (hx : x.kind ≠ none) (hy : y.kind = none)
    (hn : y.name ∉ names pre) {b₁ b₂ : ℕ} (h₁ : b₁ ∉ names d.word) (h₂ : b₂ ∉ names d.word)
    (hb : b₁ ≠ b₂) :
    ∃ d' : Drawing, d'.word = finger b₁ b₂ (pre, x, y, post) ∧ d'.value v = d.value v := by
  classical
  obtain ⟨D⟩ := exists_slideData d e hx hy hn
  refine ⟨D.drawing h₁ h₂ hb, D.word_drawing h₁ h₂ hb, ?_⟩
  set d' := D.drawing h₁ h₂ hb with hd'
  have hchd : chd d'.word = chd d.word := by
    rw [D.word_drawing, chd_finger hx, ← e]
  have hsign : chordSign d' = chordSign d := by
    rw [chordSign, chordSign, hchd]
    refine Finset.prod_congr rfl fun a ha => ?_
    obtain ⟨z, hz, hzk, rfl⟩ := mem_chd.1 ha
    have hz' : z ∈ d'.word := by
      rw [D.word_drawing]
      rw [e] at hz
      simp only [finger, List.mem_append, List.mem_cons, List.mem_flatMap] at hz ⊢
      rcases hz with h | rfl | rfl | h
      exacts [.inl ⟨z, h, self_mem_expand z⟩, .inr (.inr (.inl rfl)), .inr (.inl rfl),
        .inr (.inr (.inr ⟨z, h, self_mem_expand z⟩))]
    rw [getD_sign hz, getD_sign hz']
  have key : ∀ J, ∃ K K' : LongKnot, J ⊆ chd d.word →
      d.IsLift (resolveOver d J) K ∧ d'.IsLift (resolveOver d' J) K' ∧ K.Isotopic K' := fun J => by
    by_cases hJ : J ⊆ chd d.word
    · obtain ⟨K, K', h⟩ := D.exists_isotopic h₁ h₂ hb hJ
      exact ⟨K, K', fun _ => h⟩
    · obtain ⟨K, -⟩ := d.exists_isLift fun _ => true
      exact ⟨K, K, fun h => absurd h hJ⟩
  choose K K' hK using key
  rw [value_eq_of_isLift hv K' fun J hJ => (hK J (hchd ▸ hJ)).2.1,
    value_eq_of_isLift hv K fun J hJ => (hK J hJ).1, hsign, hchd]
  exact congrArg _ (Finset.sum_congr rfl fun J hJ => by
    rw [hv _ _ (hK J (Finset.mem_powerset.1 hJ)).2.2])

end GaussWord.Drawing
