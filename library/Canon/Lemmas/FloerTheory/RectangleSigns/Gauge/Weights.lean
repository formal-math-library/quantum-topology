/-
Cut-offs of the four edges of a rectangle that see only the abscissa in the ends.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Setting
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFrame

/-!
# Weights of the edges

Each edge has a smooth weight that is one on it and zero on the others, and a smooth map of the
rectangle onto it that moves a point of it only inside an end.  Deep in each end the weight
depends only on the abscissa and, unless it is zero, so does the class of the image.

## Main results

* `FloerTheory.RectangleSigns.exists_edge_weights`: the weights and the maps.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open scoped ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A point moved smoothly below `c`, kept before `c - δ`. -/
def edgeClamp (c δ t : ℝ) : ℝ :=
  t + Real.smoothTransition ((t - (c - δ)) / (δ / 2)) * (c - δ / 2 - t)

/-- The moved point is smooth, below `c`, the point itself before `c - δ`, and after it stays
after it. -/
theorem edgeClamp_spec {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    ContDiff ℝ ∞ (edgeClamp c δ) ∧
      ∀ t, edgeClamp c δ t < c ∧ (t ≤ c - δ → edgeClamp c δ t = t) ∧
        (c - δ ≤ t → c - δ ≤ edgeClamp c δ t) := by
  refine ⟨contDiff_id.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_const.sub contDiff_id)),
    fun t => ?_⟩
  have h1 : t ≤ c - δ → edgeClamp c δ t = t := fun ht => by
    rw [edgeClamp, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul, add_zero]
  have hb := Real.smoothTransition.nonneg ((t - (c - δ)) / (δ / 2))
  have hb' := Real.smoothTransition.le_one ((t - (c - δ)) / (δ / 2))
  refine ⟨?_, h1, fun ht => ?_⟩
  · rcases le_total t (c - δ) with ht | ht
    · rw [h1 ht]
      linarith
    rcases le_total t (c - δ / 2) with ht' | ht'
    · unfold edgeClamp
      nlinarith
    · rw [edgeClamp, Real.smoothTransition.one_of_one_le
        ((one_le_div (by linarith)).2 (by linarith))]
      linarith
  · rcases le_total t (c - δ / 2) with ht' | ht'
    · unfold edgeClamp
      nlinarith
    · rw [edgeClamp, Real.smoothTransition.one_of_one_le
        ((one_le_div (by linarith)).2 (by linarith))]
      linarith

/-- **The weights of the edges**, with maps onto the edges. -/
theorem exists_edge_weights {h : ℝ} (hh : 0 < h) (T : ℝ) :
    ∃ (T' : ℝ) (χ : Fin 4 → ℝ × ℝ → ℝ) (ν : Fin 4 → ℝ × ℝ → ℝ × ℝ),
      T ≤ T' ∧ h + 1 ≤ T' ∧
      (∀ i, ContDiffOn ℝ ∞ (χ i) (rectangleStrip h) ∧ ContDiff ℝ ∞ (ν i)) ∧
      (∀ i p, χ i p ∈ Icc (0 : ℝ) 1 ∧ IsRectangleEdge h i (ν i p)) ∧
      (∀ i p, IsRectangleEdge h i p → χ i p = 1 ∧
        (ν i p = p ∨ RectangleEndEquiv h T (ν i p) p) ∧ ∀ i', i' ≠ i → χ i' p = 0) ∧
      ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T' p p' → ∀ i,
        χ i p = χ i p' ∧ (χ i p = 0 ∨ RectangleEndEquiv h T (ν i p) (ν i p')) := by
  set pt : Fin 4 → ℝ → ℝ × ℝ := ![fun t => (1, t), fun t => (0, t), fun t => (0, t),
    fun t => (0, t)] with hpt
  have hpts : ∀ i, ContDiff ℝ ∞ (pt i) := fun i => by
    fin_cases i <;> exact contDiff_const.prodMk contDiff_id
  obtain ⟨δ₁, hδ₁, hdeep'⟩ := exists_deep_at (h := h) T
  set a := min (h / 16) (1 / 16) with ha
  have ha0 : 0 < a := lt_min (by linarith) (by norm_num)
  have hah : a ≤ h / 16 := min_le_left _ _
  have ha1 : a ≤ 1 / 16 := min_le_right _ _
  set δ := min (δ₁ / 2) a with hδdef
  have hδ : 0 < δ := lt_min (by linarith) ha0
  have hδa : δ ≤ a := min_le_right _ _
  obtain ⟨η₀, hη₀s, hη₀0, hη₀1, hη₀I⟩ := exists_puncture_cut 0 (show 0 < 2 * a by linarith)
  obtain ⟨η₁, hη₁s, hη₁0, hη₁1, hη₁I⟩ := exists_puncture_cut h (show 0 < 2 * a by linarith)
  obtain ⟨w0I, w0near, w0low, w0high, w0l, w0u⟩ := leftWeight_spec ha0 hη₀0
    (fun p hp => hη₀1 p (by linarith)) hη₀I
  obtain ⟨w1I, w1near, w1low, w1high, w1l, w1u⟩ := leftWeight_spec ha0 hη₁0
    (fun p hp => hη₁1 p (by linarith)) hη₁I
  set σ := Real.smoothTransition with hσ
  have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hσ2 : σ 2 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hσn : σ (-2) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hσ24 : σ (2 - 4) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  set u₀ := leftWeight 0 a η₀ with hu₀
  set u₁ := leftWeight h a η₁ with hu₁
  set χ : Fin 4 → ℝ × ℝ → ℝ := ![fun p => σ (4 * p.1 - 2), fun p => σ (2 - 4 * p.1) * u₀ p,
    fun p => σ (2 - 4 * p.1) * (1 - u₀ p) * u₁ p,
    fun p => σ (2 - 4 * p.1) * (1 - u₀ p) * (1 - u₁ p)] with hχ
  set P : Fin 4 → ℝ → ℝ := ![id, edgeClamp 0 δ,
    fun t => -edgeClamp 0 δ (-edgeClamp h δ t), fun t => -edgeClamp (-h) δ (-t)] with hP
  have hus : ∀ {c : ℝ} {η : ℝ × ℝ → ℝ}, c = 0 ∨ c = h → ContDiff ℝ ∞ η →
      ContDiffOn ℝ ∞ (leftWeight c a η) (rectangleStrip h) := fun {c η} hc hη => by
    have hcc : ContDiffOn ℝ ∞ (cornerCoordAt c) (rectangleStrip h) := by
      rcases hc with rfl | rfl
      · exact contDiffOn_cornerCoord_rectangle.1.congr fun p _ => cornerCoordAt_zero p
      · exact contDiffOn_cornerCoord_rectangle.2
    exact (hη.contDiffOn.mul (Real.smoothTransition.contDiff.comp_contDiffOn hcc.fst)).add
      ((contDiffOn_const.sub hη.contDiffOn).mul (Real.smoothTransition.contDiff.comp
        (((contDiff_const.sub contDiff_snd).div_const _).add contDiff_const)).contDiffOn)
  have hu₀s := hus (Or.inl rfl) hη₀s
  have hu₁s := hus (Or.inr rfl) hη₁s
  have hχs : ∀ i, ContDiffOn ℝ ∞ (χ i) (rectangleStrip h) := fun i => by
    have hκ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => σ (2 - 4 * p.1)) (rectangleStrip h) :=
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul contDiff_fst))).contDiffOn
    fin_cases i
    · exact (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).contDiffOn
    · exact hκ.mul hu₀s
    · exact (hκ.mul (contDiffOn_const.sub hu₀s)).mul hu₁s
    · exact (hκ.mul (contDiffOn_const.sub hu₀s)).mul (contDiffOn_const.sub hu₁s)
  have hχI : ∀ i p, χ i p ∈ Icc (0 : ℝ) 1 := fun i p => by
    obtain ⟨a0, a1⟩ := hσI (2 - 4 * p.1)
    obtain ⟨b0, b1⟩ := w0I p
    obtain ⟨c0, c1⟩ := w1I p
    have hb2 : u₀ p ∈ Icc (0 : ℝ) 1 := ⟨b0, b1⟩
    have hc2 : u₁ p ∈ Icc (0 : ℝ) 1 := ⟨c0, c1⟩
    fin_cases i
    · exact hσI _
    · exact unitInterval.mul_mem ⟨a0, a1⟩ hb2
    · exact unitInterval.mul_mem (unitInterval.mul_mem ⟨a0, a1⟩
        (Icc.mem_iff_one_sub_mem.1 hb2)) hc2
    · exact unitInterval.mul_mem (unitInterval.mul_mem ⟨a0, a1⟩
        (Icc.mem_iff_one_sub_mem.1 hb2)) (Icc.mem_iff_one_sub_mem.1 hc2)
  have hcl := edgeClamp_spec hδ
  have hPs : ∀ i, ContDiff ℝ ∞ (P i) := fun i => by
    fin_cases i
    · exact contDiff_id
    · exact (hcl 0).1
    · exact ((hcl 0).1.comp (hcl h).1.neg).neg
    · exact ((hcl (-h)).1.comp contDiff_neg).neg
  have hPm : ∀ i t, IsRectangleEdge h i (pt i (P i t)) := fun i t => by
    fin_cases i
    · exact rfl
    · exact ⟨rfl, ((hcl 0).2 t).1⟩
    · refine ⟨rfl, ?_, ?_⟩
      · show (0 : ℝ) < -edgeClamp 0 δ (-edgeClamp h δ t)
        linarith [((hcl 0).2 (-edgeClamp h δ t)).1]
      show -edgeClamp 0 δ (-edgeClamp h δ t) < h
      obtain ⟨e1, e2, e3⟩ := (hcl 0).2 (-edgeClamp h δ t)
      rcases le_total (-edgeClamp h δ t) (0 - δ) with e | e
      · rw [e2 e, neg_neg]
        exact ((hcl h).2 t).1
      · linarith [e3 e]
    · refine ⟨rfl, ?_⟩
      show h < -edgeClamp (-h) δ (-t)
      linarith [((hcl (-h)).2 (-t)).1]
  have hneg : ∀ t : ℝ, t ∈ Ico (-δ) 0 → ((0, t) : ℝ × ℝ) ∈ rectangleStrip h ∧
      (cornerCoord (0, t)).2 ≤ -T := fun t ht => by
    have hi : IsRectangleEdge h 1 ((0, t) : ℝ × ℝ) := ⟨rfl, ht.2⟩
    refine ⟨(hi.mem hh).1, ((hdeep' _ (hi.mem hh).1).1 ?_).le⟩
    simp [Prod.norm_def, hδ₁, abs_of_neg ht.2]
    linarith [ht.1, min_le_left (δ₁ / 2) a]
  have hpos : ∀ t : ℝ, t ∈ Ioc 0 δ → ((0, t) : ℝ × ℝ) ∈ rectangleStrip h ∧
      (cornerCoord (0, t)).2 ≤ -T := fun t ht => by
    have hi : IsRectangleEdge h 2 ((0, t) : ℝ × ℝ) := ⟨rfl, ht.1, by linarith [ht.2]⟩
    refine ⟨(hi.mem hh).1, ((hdeep' _ (hi.mem hh).1).1 ?_).le⟩
    simp [Prod.norm_def, hδ₁, abs_of_pos ht.1]
    linarith [ht.2, min_le_left (δ₁ / 2) a]
  have hath : ∀ t : ℝ, |t - h| ≤ δ → t ≠ h → ((0, t) : ℝ × ℝ) ∈ rectangleStrip h ∧
      (cornerCoordAt h (0, t)).2 ≤ -T := fun t ht hne => by
    have hm : ((0, t) : ℝ × ℝ) ∈ rectangleStrip h := mem_rectangleStrip.2
      ⟨left_mem_Icc.2 zero_le_one, fun _ => ⟨fun e => by
        rw [e, zero_sub, abs_neg, abs_of_pos hh] at ht; linarith, hne⟩⟩
    refine ⟨hm, ((hdeep' _ hm).2 ?_).le⟩
    simp [Prod.norm_def, ← sub_eq_add_neg]
    linarith [min_le_left (δ₁ / 2) a]
  have hlow1 : ∀ t : ℝ, t < h → (cornerCoordAt h ((0, t) : ℝ × ℝ)).1 = 1 := fun t ht => by
    simp only [cornerCoordAt, Prod.mk_add_mk, add_zero]
    exact cornerCoord_fst_lower (by linarith)
  have hup1 : ∀ t : ℝ, h < t → (cornerCoordAt h ((0, t) : ℝ × ℝ)).1 = 0 := fun t ht => by
    simp only [cornerCoordAt, Prod.mk_add_mk, add_zero]
    exact cornerCoord_fst_upper (by linarith)
  obtain ⟨R₁, hR₁, -, -, hclose'⟩ := exists_rectangleEndPoint hh (ε := δ) hδ
  set T' := max T (max R₁ (h + 1)) with hT'
  have hT'T : T ≤ T' := le_max_left _ _
  have hT'R : R₁ ≤ T' := (le_max_left _ _).trans (le_max_right _ _)
  have hT'h : h + 1 ≤ T' := (le_max_right _ _).trans (le_max_right _ _)
  have hstat : ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T' p p' →
      ∀ i, χ i p = χ i p' ∧
        (χ i p = 0 ∨ RectangleEndEquiv h T (pt i (P i p.2)) (pt i (P i p'.2))) := by
    intro p hp p' hp' he i
    obtain ⟨j, h1, h2, h3⟩ := rectangleEndEquiv_iff.1 he
    have hP1 : ∀ {q : ℝ}, q ≤ -δ → P 1 q = q := fun {q} hq => by
      simp [hP, ((hcl 0).2 q).2.1 (by linarith)]
    have hP3 : ∀ {q : ℝ}, h + δ ≤ q → P 3 q = q := fun {q} hq => by
      simp [hP, ((hcl (-h)).2 (-q)).2.1 (by linarith)]
    fin_cases j <;> simp [rectangleEndCoord] at h1 h2 h3
    · have key : ∀ q : ℝ × ℝ, q.2 ≤ -T' → u₀ q = 1 ∧ u₁ q = 1 := fun q hq =>
        ⟨w0low q (by linarith), w1low q (by linarith)⟩
      obtain ⟨a0, a1⟩ := key p h1
      obtain ⟨b0, b1⟩ := key p' h2
      refine ⟨by fin_cases i <;> simp [hχ, a0, a1, b0, b1, h3], ?_⟩
      fin_cases i
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨by simp [hpt, hP]; linarith,
          by simp [hpt, hP]; linarith, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨
          by show P 1 p.2 ≤ -T; rw [hP1 (by linarith)]; linarith,
          by show P 1 p'.2 ≤ -T; rw [hP1 (by linarith)]; linarith, rfl⟩)))
      all_goals exact Or.inl (by simp [hχ, a0])
    · have key : ∀ q ∈ rectangleStrip h, (cornerCoord q).2 ≤ -T' →
          ‖q‖ < δ ∧ u₀ q = σ (cornerCoord q).1 ∧ u₁ q = 1 ∧ σ (4 * q.1 - 2) = 0 ∧
            σ (2 - 4 * q.1) = 1 := fun q hq hd => by
        have hn := (hclose' q hq).1 (by simp [rectangleEndCoord]; linarith)
        have hq1 := abs_le.1 ((norm_fst_le q).trans hn.le)
        have hq2 := abs_le.1 ((norm_snd_le q).trans hn.le)
        refine ⟨hn, ?_, w1low q (by linarith), Real.smoothTransition.zero_of_nonpos
          (by linarith [min_le_right (h / 16) (1 / 16 : ℝ)]),
          Real.smoothTransition.one_of_one_le (by linarith [min_le_right (h / 16) (1 / 16 : ℝ)])⟩
        rw [← cornerCoordAt_zero q]
        exact w0near q (by rw [Prod.mk_zero_zero, dist_zero_right]; linarith)
      obtain ⟨n0, a0, a1, a2, a3⟩ := key p hp h1
      obtain ⟨n1, b0, b1, b2, b3⟩ := key p' hp' h2
      refine ⟨by fin_cases i <;> simp [hχ, a0, a1, a2, a3, b0, b1, b2, b3, h3], ?_⟩
      have hin : ∀ q : ℝ × ℝ, ‖q‖ < δ → P 1 q.2 ∈ Ico (-δ) 0 ∧ P 2 q.2 ∈ Ioc 0 δ := fun q hn => by
        have hq2 := abs_le.1 ((norm_snd_le q).trans hn.le)
        obtain ⟨e1, -, e3⟩ := (hcl 0).2 q.2
        refine ⟨⟨by simpa [hP] using e3 (by linarith), by simpa [hP] using e1⟩, ?_⟩
        obtain ⟨f1, -, f3⟩ := (hcl 0).2 (-q.2)
        simp only [hP, Matrix.cons_val,
          ((hcl h).2 q.2).2.1 (by linarith)]
        exact ⟨by linarith, by linarith [f3 (by linarith)]⟩
      fin_cases i
      · exact Or.inl (by simp [hχ, a2])
      · refine Or.inr (Or.inl (Or.inr (Or.inr ⟨(hneg _ (hin p n0).1).2, (hneg _ (hin p' n1).1).2,
          ?_⟩)))
        show (cornerCoord (0, P 1 p.2)).1 = (cornerCoord (0, P 1 p'.2)).1
        rw [cornerCoord_fst_lower (hin p n0).1.2, cornerCoord_fst_lower (hin p' n1).1.2]
      · refine Or.inr (Or.inl (Or.inr (Or.inr ⟨(hpos _ (hin p n0).2).2, (hpos _ (hin p' n1).2).2,
          ?_⟩)))
        show (cornerCoord (0, P 2 p.2)).1 = (cornerCoord (0, P 2 p'.2)).1
        rw [cornerCoord_fst_upper (hin p n0).2.1, cornerCoord_fst_upper (hin p' n1).2.1]
      · exact Or.inl (by simp [hχ, a1])
    · have key : ∀ q ∈ rectangleStrip h, (cornerCoordAt h q).2 ≤ -T' →
          |q.2 - h| ≤ δ ∧ u₀ q = 0 ∧ u₁ q = σ (cornerCoordAt h q).1 ∧ σ (4 * q.1 - 2) = 0 ∧
            σ (2 - 4 * q.1) = 1 := fun q hq hd => by
        have hn := (hclose' q hq).2 (by simp [rectangleEndCoord]; linarith)
        have hd' : dist q (0, h) < δ := by
          rwa [dist_eq_norm, show q - (0, h) = q + (0, -h) by ext <;> simp [sub_eq_add_neg]]
        obtain ⟨q1, q2⟩ := abs_le_dist_puncture h q
        have hq1 := abs_le.1 (q1.trans hd'.le)
        have hq2 := abs_le.1 (q2.trans hd'.le)
        exact ⟨q2.trans hd'.le, w0high q (by linarith), w1near q (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith [min_le_right (h / 16) (1 / 16 : ℝ)]),
          Real.smoothTransition.one_of_one_le (by linarith [min_le_right (h / 16) (1 / 16 : ℝ)])⟩
      obtain ⟨n0, a0, a1, a2, a3⟩ := key p hp h1
      obtain ⟨n1, b0, b1, b2, b3⟩ := key p' hp' h2
      refine ⟨by fin_cases i <;> simp [hχ, a0, a1, a2, a3, b0, b1, b2, b3, h3], ?_⟩
      have hin : ∀ q : ℝ × ℝ, |q.2 - h| ≤ δ →
          P 2 q.2 ∈ Ico (h - δ) h ∧ P 3 q.2 ∈ Ioc h (h + δ) := fun q hn => by
        rw [abs_le] at hn
        obtain ⟨e1, -, e3⟩ := (hcl h).2 q.2
        obtain ⟨f1, -, f3⟩ := (hcl (-h)).2 (-q.2)
        refine ⟨?_, by simp [hP]; exact ⟨by linarith, by linarith [f3 (by linarith)]⟩⟩
        simp only [hP, Matrix.cons_val,
          ((hcl 0).2 (-edgeClamp h δ q.2)).2.1 (by linarith [e3 (by linarith)]), neg_neg]
        exact ⟨e3 (by linarith), e1⟩
      fin_cases i
      · exact Or.inl (by simp [hχ, a2])
      · exact Or.inl (by simp [hχ, a0])
      · obtain ⟨⟨x1, x2⟩, -⟩ := hin p n0
        obtain ⟨⟨y1, y2⟩, -⟩ := hin p' n1
        refine Or.inr (Or.inr ⟨(hath _ (by rw [abs_le]; constructor <;> linarith) x2.ne).2,
          (hath _ (by rw [abs_le]; constructor <;> linarith) y2.ne).2, ?_⟩)
        show (cornerCoordAt h (0, P 2 p.2)).1 = (cornerCoordAt h (0, P 2 p'.2)).1
        rw [hlow1 _ x2, hlow1 _ y2]
      · obtain ⟨-, x1, x2⟩ := hin p n0
        obtain ⟨-, y1, y2⟩ := hin p' n1
        refine Or.inr (Or.inr ⟨(hath _ (by rw [abs_le]; constructor <;> linarith) x1.ne').2,
          (hath _ (by rw [abs_le]; constructor <;> linarith) y1.ne').2, ?_⟩)
        show (cornerCoordAt h (0, P 3 p.2)).1 = (cornerCoordAt h (0, P 3 p'.2)).1
        rw [hup1 _ x1, hup1 _ y1]
    · have key : ∀ q : ℝ × ℝ, T' ≤ q.2 → u₀ q = 0 ∧ u₁ q = 0 := fun q hq =>
        ⟨w0high q (by linarith), w1high q (by linarith)⟩
      obtain ⟨a0, a1⟩ := key p h1
      obtain ⟨b0, b1⟩ := key p' h2
      refine ⟨by fin_cases i <;> simp [hχ, a0, a1, b0, b1, h3], ?_⟩
      fin_cases i
      · exact Or.inr (Or.inl (Or.inl ⟨by simp [hpt, hP]; linarith, by simp [hpt, hP]; linarith,
          rfl⟩))
      · exact Or.inl (by simp [hχ, a0])
      · exact Or.inl (by simp [hχ, a1])
      · exact Or.inr (Or.inl (Or.inl ⟨
          by show T ≤ P 3 p.2; rw [hP3 (by linarith)]; linarith,
          by show T ≤ P 3 p'.2; rw [hP3 (by linarith)]; linarith, rfl⟩))
  refine ⟨T', χ, fun i p => pt i (P i p.2), hT'T, hT'h,
    fun i => ⟨hχs i, (hpts i).comp ((hPs i).comp contDiff_snd)⟩,
    fun i p => ⟨hχI i p, hPm i p.2⟩, fun i p hi => ⟨?_, ?_, fun i' hne => ?_⟩, hstat⟩
  · obtain ⟨s, t⟩ := p
    fin_cases i <;> simp [IsRectangleEdge] at hi
    · subst hi
      simp [hχ]
      exact Real.smoothTransition.one_of_one_le (by norm_num)
    all_goals
      obtain ⟨rfl, ht⟩ := hi
      simp [hχ, hσ2]
    · exact w0l t ht
    · rw [show u₀ (0, t) = 0 from w0u t ht.1, show u₁ (0, t) = 1 from w1l t ht.2]
      norm_num
    · rw [show u₀ (0, t) = 0 from w0u t (hh.trans ht), show u₁ (0, t) = 0 from w1u t ht]
      norm_num
  · obtain ⟨s, t⟩ := p
    fin_cases i <;> simp [IsRectangleEdge] at hi
    · subst hi; exact Or.inl rfl
    all_goals obtain ⟨rfl, ht⟩ := hi
    · rcases le_total t (-δ) with e | e
      · exact Or.inl (by simp [hpt, hP, ((hcl 0).2 t).2.1 (by linarith)])
      obtain ⟨x1, -, x3⟩ := (hcl 0).2 t
      refine Or.inr (Or.inl (Or.inr (Or.inr ⟨(hneg _ ⟨by linarith [x3 (by linarith)], x1⟩).2,
        (hneg _ ⟨e, ht⟩).2, ?_⟩)))
      show (cornerCoord (0, edgeClamp 0 δ t)).1 = (cornerCoord (0, t)).1
      rw [cornerCoord_fst_lower x1, cornerCoord_fst_lower ht]
    · obtain ⟨x1, x2, x3⟩ := (hcl h).2 t
      obtain ⟨y1, y2, y3⟩ := (hcl 0).2 (-edgeClamp h δ t)
      rcases le_total t δ with e | e
      · rw [show edgeClamp h δ t = t from x2 (by linarith)] at y1 y3
        refine Or.inr (Or.inl (Or.inr (Or.inr ⟨?_, (hpos _ ⟨ht.1, e⟩).2, ?_⟩)))
        · have hz : P 2 t = -edgeClamp 0 δ (-t) := by
            show -edgeClamp 0 δ (-edgeClamp h δ t) = _
            rw [x2 (by linarith)]
          show (cornerCoord (0, P 2 t)).2 ≤ -T
          rw [hz]
          exact (hpos _ ⟨by linarith, by linarith [y3 (by linarith)]⟩).2
        · have hp2 : 0 < P 2 t := (hPm 2 t).2.1
          show (cornerCoord (0, P 2 t)).1 = (cornerCoord (0, t)).1
          rw [cornerCoord_fst_upper hp2, cornerCoord_fst_upper ht.1]
      rcases le_total t (h - δ) with e' | e'
      · exact Or.inl (by simp [hpt, hP, x2 e', ((hcl 0).2 (-t)).2.1 (by linarith)])
      have z1 : P 2 t = edgeClamp h δ t := by
        simp [hP, y2 (by linarith [x3 e'])]
      refine Or.inr (Or.inr ⟨?_, (hath t (abs_le.2 ⟨by linarith, by linarith⟩) ht.2.ne).2, ?_⟩)
      · show (cornerCoordAt h (0, P 2 t)).2 ≤ -T
        rw [z1]
        exact (hath _ (abs_le.2 ⟨by linarith [x3 e'], by linarith⟩) x1.ne).2
      · show (cornerCoordAt h (0, P 2 t)).1 = (cornerCoordAt h (0, t)).1
        rw [z1, hlow1 _ x1, hlow1 _ ht.2]
    · obtain ⟨x1, x2, x3⟩ := (hcl (-h)).2 (-t)
      rcases le_total (h + δ) t with e | e
      · exact Or.inl (by simp [hpt, hP, x2 (by linarith)])
      refine Or.inr (Or.inr ⟨?_, (hath t (abs_le.2 ⟨by linarith, by linarith⟩) ht.ne').2, ?_⟩)
      · exact (hath _ (abs_le.2 ⟨by simp [hP]; linarith,
          by simp [hP]; linarith [x3 (by linarith)]⟩) (by simp [hP]; linarith)).2
      · show (cornerCoordAt h (0, P 3 t)).1 = (cornerCoordAt h (0, t)).1
        have hp3 : h < P 3 t := (hPm 3 t).2
        rw [hup1 _ hp3, hup1 _ ht]
  · obtain ⟨s, t⟩ := p
    fin_cases i <;> simp [IsRectangleEdge] at hi
    · subst hi
      fin_cases i' <;> simp at hne
      all_goals simp [hχ, hσ24]
    all_goals obtain ⟨rfl, ht⟩ := hi
    · have a0 : u₀ (0, t) = 1 := w0l t ht
      fin_cases i' <;> simp at hne
      · simp [hχ, hσn]
      all_goals simp [hχ, a0]
    · have a0 : u₀ (0, t) = 0 := w0u t ht.1
      have a1 : u₁ (0, t) = 1 := w1l t ht.2
      fin_cases i' <;> simp at hne
      · simp [hχ, hσn]
      all_goals simp [hχ, a0, a1]
    · have a0 : u₀ (0, t) = 0 := w0u t (hh.trans ht)
      have a1 : u₁ (0, t) = 0 := w1u t ht
      fin_cases i' <;> simp at hne
      · simp [hχ, hσn]
      all_goals simp [hχ, a0, a1]

end FloerTheory.RectangleSigns

end
