/-
Pushes along arcs at a point of a triple line.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.Pairs
import Canon.Lemmas.HandleCalculus.LineField.SidePush

/-!
# Pushes at a point of a triple line

Pairs given in a chart by pushes along two distinct families of side arcs, one on either side, are
pushes off the sheet in the sense of line fields at every point of the line in the chart: bending
the chart keeps their normal coordinates off zero.

## Main definitions

* `HandleCalculus.LineField.AreDistinctArcs`: the pushes along the two families differ.

## Main results

* `HandleCalculus.LineField.pushOff_of_chart`: pairs read in one chart.
* `HandleCalculus.LineField.pushOff_of_arcs`: pairs along arcs.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex Function

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {W X : Set E}
  {C B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {P : (Fin k → ℝ) → ℝ → Sym2 E} {y : Fin k → ℝ}

/-- At every moment the arcs of the first family differ from those of the second reflected, either
in the arc or in the shift along the line. -/
def AreDistinctArcs (c : ℝ × ℝ → ℝ) (ω : ℝ × ℝ → Fin 3 → ℝ) (c' : ℝ × ℝ → ℝ)
    (ω' : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t, ∀ σ ∈ Ioc (0 : ℝ) 1,
    c (t, σ) ≠ c' (t, σ) ∨ ω (t, σ) ≠ ![ω' (t, σ) 0, -ω' (t, σ) 1, ω' (t, σ) 2]

/-- Pushes along distinct families of arcs differ. -/
theorem AreDistinctArcs.arcPush_ne {c c' : ℝ × ℝ → ℝ} {ω ω' : ℝ × ℝ → Fin 3 → ℝ}
    (h : AreDistinctArcs c ω c' ω') {q : Fin 4 → ℝ} (hq : 0 ≤ q 0) {s : ℝ} (hs : 0 < s) :
    arcPush c ω q s ≠ sideFlip (arcPush c' ω' q s) := by
  intro e
  have hrs : q 0 + s ≠ 0 := by linarith
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  have e3 := congrFun e 3
  simp [arcPush, sideFlip, hrs, ← mul_neg] at e0 e1 e2 e3
  rcases h (q 1) (s / (q 0 + s))
    ⟨div_pos hs (by linarith), (arcParam_mem hq hs.le).2⟩ with h' | h'
  · exact h' e1
  · refine h' (funext fun i => ?_)
    fin_cases i <;> simp [e0, e2, e3]

/-- Two continuous pushes read in one two-sided chart give a push off the sheet. -/
theorem pushOff_of_chart (hXW : X ⊆ W) (hy : y ∈ C) (hB : IsClosed B)
    {g : (Fin 4 → ℝ) → E} {N : Set (Fin k → ℝ)} (hg : IsAdaptedChart W X C f y g N)
    (h2 : y ∈ B → IsTwoSided X g) (hfX : MapsTo f N X) {ε : ℝ} (hε : 0 < ε)
    {U V : (Fin k → ℝ) × ℝ → E} (hU : ContinuousOn U (N ×ˢ Icc 0 ε))
    (hV : ContinuousOn V (N ×ˢ Icc 0 ε)) (h0 : ∀ z ∈ N, U (z, 0) = f z ∧ V (z, 0) = f z)
    (hW : ∀ z ∈ N, ∀ s ∈ Ioc 0 ε,
      U (z, s) ∈ W ∧ V (z, s) ∈ W ∧ P z s = s(U (z, s), V (z, s)))
    (hoff : ∀ z ∈ N, z ∉ B → ∀ s ∈ Ioc 0 ε, U (z, s) ∉ X ∧ V (z, s) ∉ X ∧ U (z, s) ≠ V (z, s))
    (hne : ∀ z ∈ N, ∀ s ∈ Ioc 0 ε, ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1,
      g q = U (z, s) ∨ g q = V (z, s) → normalCoord q ≠ 0)
    (hsides : ∀ z ∈ N, z ∈ B → ∀ s ∈ Ioc 0 ε, U (z, s) ∈ X ∧ V (z, s) ∈ X ∧
      ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1,
        g p = U (z, s) → g q = V (z, s) → p 2 * q 2 < 0) :
    IsPushOffAt W X C B f P y ∧ ∀ᶠ z in 𝓝[C] y, z ∉ B → HasPairs W X f C P z := by
  obtain ⟨hpl, hgW, hgn, hgy, hNC, hNn, hinj, hplane, hq3⟩ := hg
  set k' := invFunOn g (Icc (-1 : Fin 4 → ℝ) 1)
  have hk' : ContinuousOn k' (g '' Icc (-1) 1) := hpl.continuousOn_invFunOn isCompact_Icc
  have hyN : y ∈ N := mem_of_mem_nhdsWithin hy hNn
  have hall : ∀ z ∈ N, ∀ s ∈ Icc 0 ε, U (z, s) ∈ W ∧ V (z, s) ∈ W := fun z hz s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [(h0 z hz).1, (h0 z hz).2]
      exact ⟨hXW (hfX hz), hXW (hfX hz)⟩
    · exact ⟨(hW z hz s ⟨hs0, hs.2⟩).1, (hW z hz s ⟨hs0, hs.2⟩).2.1⟩
  have hev : ∀ u : (Fin k → ℝ) × ℝ → E, ContinuousOn u (N ×ˢ Icc 0 ε) → u (y, 0) = f y →
      (∀ z ∈ N, ∀ s ∈ Icc 0 ε, u (z, s) ∈ W) →
        ∀ᶠ p in 𝓝[N ×ˢ Icc 0 ε] (y, (0 : ℝ)), u p ∈ g '' Icc (-1) 1 := by
    intro u hu hu0 huW
    refine (tendsto_nhdsWithin_iff.2 ⟨hu (y, 0) ⟨hyN, le_rfl, hε.le⟩,
      eventually_nhdsWithin_of_forall fun p hp ↦ huW _ hp.1 _ hp.2⟩) ?_
    rw [hu0]
    exact hgn
  have hboth := (hev U hU (h0 y hyN).1 fun z hz s hs ↦ (hall z hz s hs).1).and
    (hev V hV (h0 y hyN).2 fun z hz s hs ↦ (hall z hz s hs).2)
  rw [nhdsWithin_prod_eq, eventually_prod_iff] at hboth
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hboth
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhdsWithin_iff.1 hpb
  set ε' := min ε (δ / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by linarith)
  have hε'ε : ε' ≤ ε := min_le_left _ _
  set N' := N ∩ {z | pa z}
  have hN' : N' ∈ 𝓝[C] y := inter_mem hNn (nhdsWithin_le_of_mem hNn hpa)
  have himg : ∀ z ∈ N', ∀ s ∈ Icc 0 ε',
      U (z, s) ∈ g '' Icc (-1) 1 ∧ V (z, s) ∈ g '' Icc (-1) 1 := fun z hz s hs ↦ by
    refine hab hz.2 (hδb ⟨?_, hs.1, hs.2.trans hε'ε⟩)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2.trans (min_le_right ε (δ / 2))]
  have hinv : ∀ e ∈ g '' Icc (-1 : Fin 4 → ℝ) 1,
      k' e ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧ g (k' e) = e := fun e he ↦
    ⟨invFunOn_mem he, invFunOn_eq he⟩
  refine ⟨⟨g, N', ε', fun z s ↦ k' (U (z, s)), fun z s ↦ k' (V (z, s)),
    ⟨hpl, hgW, hgn, hgy, inter_subset_left.trans hNC, hN', hinj.mono inter_subset_left,
      fun z hz ↦ hplane z hz.1, hq3⟩, h2, hε'0, ?_, fun z hz ↦ ?_, fun z hz s hs ↦ ?_⟩, ?_⟩
  · have hsub : N' ×ˢ Icc 0 ε' ⊆ N ×ˢ Icc 0 ε :=
      prod_mono inter_subset_left (Icc_subset_Icc le_rfl hε'ε)
    exact (hk'.comp (hU.mono hsub) fun p hp ↦ (himg p.1 hp.1 p.2 hp.2).1).prodMk
      (hk'.comp (hV.mono hsub) fun p hp ↦ (himg p.1 hp.1 p.2 hp.2).2)
  · obtain ⟨e1, e2⟩ := himg z hz 0 ⟨le_rfl, hε'0.le⟩
    exact ⟨(hinv _ e1).1, (hinv _ e2).1, (hinv _ e1).2.trans (h0 z hz.1).1,
      (hinv _ e2).2.trans (h0 z hz.1).2⟩
  · obtain ⟨e1, e2⟩ := himg z hz s (Ioc_subset_Icc_self hs)
    have hs' : s ∈ Ioc 0 ε := ⟨hs.1, hs.2.trans hε'ε⟩
    refine ⟨(hinv _ e1).1, (hinv _ e2).1, by rw [(hinv _ e1).2, (hinv _ e2).2, (hW z hz.1 s hs').2.2],
      hne z hz.1 s hs' _ (hinv _ e1).1 (.inl (hinv _ e1).2),
      hne z hz.1 s hs' _ (hinv _ e2).1 (.inr (hinv _ e2).2), fun hzB ↦ ?_, fun hzB ↦ ?_⟩
    · obtain ⟨x1, x2, x3⟩ := hsides z hz.1 hzB s hs'
      exact ⟨(hinv _ e1).2.symm ▸ x1, (hinv _ e2).2.symm ▸ x2,
        x3 _ (hinv _ e1).1 _ (hinv _ e2).1 (hinv _ e1).2 (hinv _ e2).2⟩
    · obtain ⟨x1, x2, x3⟩ := hoff z hz.1 hzB s hs'
      exact ⟨by rwa [(hinv _ e1).2], by rwa [(hinv _ e2).2],
        fun e ↦ x3 ((hinv _ e1).2.symm.trans ((congrArg g e).trans (hinv _ e2).2))⟩
  · filter_upwards [eventually_mem_nhdsWithin, eventually_eventually_nhdsWithin.2 hN']
      with z hzC hz hzB
    refine ⟨N ∩ Bᶜ, inter_mem (mem_of_superset hz inter_subset_left)
      (mem_nhdsWithin_of_mem_nhds (hB.isOpen_compl.mem_nhds hzB)), ε, hε,
      fun p ↦ (U p, V p), (hU.prodMk hV).mono (prod_mono inter_subset_left Subset.rfl),
      fun w hw ↦ Prod.ext (h0 w hw.1).1 (h0 w hw.1).2, fun w hw s hs ↦ ?_⟩
    obtain ⟨w1, w2, w3⟩ := hW w hw.1 s hs
    obtain ⟨o1, o2, o3⟩ := hoff w hw.1 hw.2 s hs
    exact ⟨⟨w1, o1⟩, ⟨w2, o2⟩, w3, o3⟩

/-- The reflection moves nothing on the first two axes. -/
theorem sideFlip_eq_self {q : Fin 4 → ℝ} (h2 : q 2 = 0) : sideFlip q = q := by
  ext i
  fin_cases i <;> simp [sideFlip, h2]

/-- The model is invariant under translations along the line and positive stretchings. -/
theorem smul_add_mem_lineModel {q₀ : Fin 4 → ℝ} (h0 : q₀ 0 = 0) (h2 : q₀ 2 = 0) (h3 : q₀ 3 = 0)
    {ρ : ℝ} (hρ : 0 < ρ) {p : Fin 4 → ℝ} : q₀ + ρ • p ∈ lineModel ↔ p ∈ lineModel := by
  have : min 0 (ρ * p 0) = ρ * min 0 (p 0) := by rw [mul_min_of_nonneg _ _ hρ.le, mul_zero]
  simp only [lineModel, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, h2, h3,
    zero_add, this, abs_mul, abs_of_pos hρ, mul_eq_zero, hρ.ne', false_or]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ mul_left_cancel₀ hρ.ne' (by linarith), fun h ↦ ?_⟩
  rw [h]; ring

/-- The closed ray on a vector whose first coordinate is `-1`. -/
theorem isClosed_ray (a b : ℝ) :
    IsClosed {x : Fin 3 → ℝ | ∃ c : ℝ, 0 ≤ c ∧ x = c • ![-1, a, b]} := by
  have : {x : Fin 3 → ℝ | ∃ c : ℝ, 0 ≤ c ∧ x = c • ![-1, a, b]} =
      {x | x 0 ≤ 0} ∩ {x | x 1 = -x 0 * a} ∩ {x | x 2 = -x 0 * b} := by
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      simp [hc]
    · rintro ⟨⟨h0, h1⟩, h2⟩
      simp only [mem_ofPred_eq] at h0 h1 h2
      exact ⟨-x 0, neg_nonneg.2 h0, by ext i; fin_cases i <;> simp [h1, h2]⟩
  rw [this]
  exact ((isClosed_le (continuous_apply 0) continuous_const).inter
    (isClosed_eq (continuous_apply 1) ((continuous_apply 0).neg.mul continuous_const))).inter
    (isClosed_eq (continuous_apply 2) ((continuous_apply 0).neg.mul continuous_const))

/-- A family of arcs missing a closed set at one moment misses it at all nearby ones. -/
theorem eventually_arc_notMem {ω : ℝ × ℝ → Fin 3 → ℝ} (hω : ContinuousOn ω (univ ×ˢ Icc 0 1))
    {R : Set (Fin 3 → ℝ)} (hR : IsClosed R) {t₀ : ℝ}
    (h : ∀ σ ∈ Icc (0 : ℝ) 1, ω (t₀, σ) ∉ R) :
    ∀ᶠ t in 𝓝 t₀, ∀ σ ∈ Icc (0 : ℝ) 1, ω (t, σ) ∉ R := by
  let ω' : ℝ × ℝ → Fin 3 → ℝ := fun x ↦ ω (x.1, projIcc 0 1 zero_le_one x.2)
  have hω' : Continuous ω' := hω.comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
    fun x ↦ ⟨mem_univ _, Subtype.coe_prop _⟩
  have := isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun t σ ↦ ω' (t, σ) ∉ R) (x₀ := t₀) (K := Icc (0 : ℝ) 1) fun σ hσ ↦ by
      refine (hR.isOpen_compl.preimage hω').mem_nhds ?_
      show ω' (t₀, σ) ∉ R
      simpa [ω', projIcc_of_mem _ hσ] using h σ hσ
  filter_upwards [this] with t ht σ hσ
  simpa [ω', projIcc_of_mem _ hσ] using ht σ hσ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A chart in which the polyhedron is the model has one convex sheet on either side. -/
theorem isTwoSided_of_lineModel {G : (Fin 4 → ℝ) → E}
    (h : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, G p ∈ X ↔ p ∈ lineModel) : IsTwoSided X G := by
  have key : ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      IsPreconnected {q | ‖q‖ ≤ δ ∧ G q ∈ X ∧ 0 < σ * q 2} := by
    intro δ hδ σ hσ
    have hset : {q | ‖q‖ ≤ δ ∧ G q ∈ X ∧ 0 < σ * q 2} =
        {q | ‖q‖ ≤ δ ∧ q 3 = 0 ∧ σ * q 2 = -2 * q 0 ∧ 0 < σ * q 2} := by
      ext q
      simp only [mem_ofPred_eq]
      refine and_congr_right fun hn ↦ ?_
      rw [h q (mem_cube_of_norm_le (hn.trans hδ.2.le))]
      constructor
      · rintro ⟨⟨h3, h2⟩, hpos⟩
        have habs : |q 2| = σ * q 2 := by
          rcases hσ with rfl | rfl
          · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
          · rw [neg_one_mul] at hpos ⊢; exact abs_of_neg (by linarith)
        refine ⟨h3, ?_, hpos⟩
        rcases le_total 0 (q 0) with hq | hq
        · rw [min_eq_left hq] at h2; linarith
        · rw [min_eq_right hq] at h2; linarith
      · rintro ⟨h3, h2, hpos⟩
        refine ⟨⟨h3, ?_⟩, hpos⟩
        rw [min_eq_right (by linarith)]
        rcases hσ with rfl | rfl
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
    rw [hset]
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    obtain ⟨hxn, hx3, hx2, hxp⟩ := hx
    obtain ⟨hyn, hy3, hy2, hyp⟩ := hy
    refine ⟨(norm_add_le _ _).trans ?_, by simp [hx3, hy3], ?_, ?_⟩
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      calc a * ‖x‖ + b * ‖y‖ ≤ a * δ + b * δ := by gcongr
        _ = δ := by rw [← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination a * hx2 + b * hy2
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab; subst hab; simpa using hyp
      · nlinarith [mul_pos ha' hxp, mul_nonneg hb hyp.le]
  refine mem_of_superset (Ioo_mem_nhdsGT one_pos) fun δ hδ ↦ ⟨?_, ?_⟩
  · simpa using key δ hδ 1 (.inl rfl)
  · simpa using key δ hδ (-1) (.inr rfl)

/-- A small bend keeps the closed cube within twice the cube. -/
theorem norm_bend_le {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1 / 4) {p : Fin 4 → ℝ}
    (hp : p ∈ Icc (-1 : Fin 4 → ℝ) 1) : ‖bend v p‖ ≤ 2 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i ↦ ?_
  have hp' : ∀ i, |p i| ≤ 1 := fun i ↦ abs_le.2 ⟨hp.1 i, hp.2 i⟩
  have hh : |bendHeight p| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ bendHeight p from le_max_left _ _)]
    refine max_le zero_le_one ?_
    linarith [abs_nonneg (p 2), abs_nonneg (p 3), (abs_le.1 (hp' 0)).1]
  have h1 : |bendHeight p * v.1| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hh (abs_nonneg _) (((norm_fst_le v).trans hv).trans (by norm_num))
  have h1' : |bendHeight p * v.2| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hh (abs_nonneg _) (((norm_snd_le v).trans hv).trans (by norm_num))
  fin_cases i
  · simpa [bend] using (hp' 0).trans one_le_two
  · simpa [bend] using (hp' 1).trans one_le_two
  · simpa [bend] using (abs_add_le _ _).trans (by linarith [hp' 2])
  · simpa [bend] using (abs_add_le _ _).trans (by linarith [hp' 3])

/-- In the bent chart a pushed point never has both normal coordinates zero. -/
theorem ne_arcPush_of_bend {c : ℝ × ℝ → ℝ} {ω : ℝ × ℝ → Fin 3 → ℝ} (h : IsArcFamily c ω)
    {q₀ : Fin 4 → ℝ} (h0 : q₀ 0 = 0) (h2 : q₀ 2 = 0) (h3 : q₀ 3 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    {w : ℝ × ℝ} {q : Fin 4 → ℝ} (hq : 0 ≤ q 0) (hgood : ∀ σ ∈ Icc (0 : ℝ) 1,
      ω (q 1, σ) ∉ {x | ∃ c : ℝ, 0 ≤ c ∧ x = c • ![-1, w.1, w.2]}) {s : ℝ} (hs : 0 < s)
    (p : Fin 4 → ℝ) :
    q₀ + ρ • ![p 0, p 1, max 0 (-p 0) * w.1, max 0 (-p 0) * w.2] ≠ arcPush c ω q s := by
  intro e
  have hrs : 0 < q 0 + s := by linarith
  rcases le_or_gt 0 (p 0) with hp0 | hp0
  · rw [max_eq_left (by linarith)] at e
    simp only [zero_mul] at e
    obtain ⟨hline, hoff⟩ := arcPush_spec h hq hs
    have hmem : arcPush c ω q s ∈ lineModel ∧ arcPush c ω q s 2 = 0 := by
      rw [← e, smul_add_mem_lineModel h0 h2 h3 hρ]
      refine ⟨⟨rfl, ?_⟩, by simp [h2]⟩
      show |(0 : ℝ)| = -(2 * min 0 (p 0))
      simp [hp0]
    rcases eq_or_ne (q 0) 0 with hq0 | hq0
    · linarith [(hline hq0).2, hmem.2]
    · exact hoff hq0 hmem.1
  · rw [max_eq_right (by linarith)] at e
    refine hgood _ (arcParam_mem hq hs.le)
      ⟨ρ * -p 0 / (q 0 + s), div_nonneg (mul_nonneg hρ.le (by linarith)) hrs.le, ?_⟩
    have e0 := congrFun e 0
    have e2 := congrFun e 2
    have e3 := congrFun e 3
    simp [arcPush, h0, h2, h3] at e0 e2 e3
    ext i
    fin_cases i <;> simp <;> field_simp <;> linarith

/-- Pairs along two families of arcs in a chart are pushes at the points of its line. -/
theorem pushOff_of_arcs (hXW : X ⊆ W) (hy : y ∈ C) (hB : IsClosed B)
    (hfc : ContinuousOn f C) (hfX : MapsTo f C X)
    {g : (Fin 4 → ℝ) → E} (hg : IsPLEmbeddingOn (Icc (-1) 1) g) (hgW : g '' Icc (-1) 1 ⊆ W)
    {q₀ : Fin 4 → ℝ} (h0 : q₀ 0 = 0) (h2 : q₀ 2 = 0) (h3 : q₀ 3 = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hmod : ∀ q, ‖q - q₀‖ ≤ 2 * ρ → q ∈ Icc (-1) 1 ∧ (g q ∈ X ↔ q ∈ lineModel))
    (hq₀ : g q₀ = f y) (hgn : g '' Icc (-1) 1 ∈ 𝓝[W] f y) {N : Set (Fin k → ℝ)}
    (hNC : N ⊆ C) (hN : N ∈ 𝓝[C] y) (hinj : InjOn f N)
    (hsheet : ∀ z ∈ N, ∃ r t : ℝ, 0 ≤ r ∧ ![r, t, 0, 0] ∈ Icc (-1 : Fin 4 → ℝ) 1 ∧
      g ![r, t, 0, 0] = f z ∧ (z ∈ B ↔ r = 0))
    {c c' : ℝ × ℝ → ℝ} {ω ω' : ℝ × ℝ → Fin 3 → ℝ} (hω : IsArcFamily c ω)
    (hω' : IsArcFamily c' ω') (hd : AreDistinctArcs c ω c' ω') {ε : ℝ} (hε : 0 < ε)
    (hP : ∀ z ∈ N, ∀ s ∈ Ioc 0 ε, P z s =
      s(g (arcPush c ω (invFunOn g (Icc (-1) 1) (f z)) s),
        g (sideFlip (arcPush c' ω' (invFunOn g (Icc (-1) 1) (f z)) s)))) :
    IsPushOffAt W X C B f P y ∧ ∀ᶠ z in 𝓝[C] y, z ∉ B → HasPairs W X f C P z := by
  set k' := invFunOn g (Icc (-1 : Fin 4 → ℝ) 1) with hk
  have hf : ContinuousWithinAt f C y := hfc y hy
  obtain ⟨v, hv, hva, hvb⟩ := exists_bend (hω.isSideArc (q₀ 1)) (hω'.isSideArc (q₀ 1))
  let φ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun p ↦ q₀ + ρ • bend v p
  have hbnorm : ∀ p, p ∈ Icc (-1 : Fin 4 → ℝ) 1 → ‖bend v p‖ ≤ 2 := fun p hp ↦ norm_bend_le hv hp
  have hφball : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, ‖φ p - q₀‖ ≤ 2 * ρ := fun p hp ↦ by
    simp only [φ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    nlinarith [hbnorm p hp, norm_nonneg (bend v p)]
  have hφPL : IsPLEmbeddingOn (Icc (-1) 1) φ := by
    let A : (Fin 4 → ℝ) →ᵃ[ℝ] Fin 4 → ℝ :=
      AffineMap.const ℝ _ q₀ + (ρ • LinearMap.id (R := ℝ) (M := Fin 4 → ℝ)).toAffineMap
    have hA : IsPLEmbeddingOn (Icc (fun _ ↦ -2) fun _ ↦ 2) A :=
      isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) A fun a _ b _ e ↦ by
        simpa [A, hρ.ne'] using e
    have := hA.comp (isPLEmbeddingOn_bend hv (-1) 1) fun p hp ↦
      ⟨fun i ↦ (abs_le.1 ((norm_le_pi_norm _ i).trans (hbnorm p hp))).1,
        fun i ↦ (abs_le.1 ((norm_le_pi_norm _ i).trans (hbnorm p hp))).2⟩
    exact this
  set G := g ∘ φ with hG
  have hGPL : IsPLEmbeddingOn (Icc (-1) 1) G :=
    hg.comp hφPL fun p hp ↦ (hmod _ (hφball p hp)).1
  have hmemX : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, G p ∈ X ↔ p ∈ lineModel := fun p hp ↦ by
    rw [← bend_mem_lineModel hv, ← smul_add_mem_lineModel h0 h2 h3 hρ]
    exact (hmod _ (hφball p hp)).2
  have hbend0 : bend v 0 = 0 := bend_eq_self ⟨rfl, by simp⟩
  have hG0 : G 0 = f y := by simp [G, φ, hbend0, hq₀]
  have hkf : k' (f y) = q₀ := by
    rw [← hq₀]
    exact hg.1.leftInvOn_invFunOn (hmod q₀ (by simp [hρ.le])).1
  have hinvc : ContinuousOn k' (g '' Icc (-1) 1) := hg.continuousOn_invFunOn isCompact_Icc
  have hGn : G '' Icc (-1) 1 ∈ 𝓝[W] f y := by
    have hint : φ '' Icc (-1) 1 ∈ 𝓝 q₀ := by
      rw [← mem_interior_iff_mem_nhds]
      simpa [φ, hbend0] using mem_interior_image_cube (by simp) hφPL
    have hpre : k' ⁻¹' (φ '' Icc (-1) 1) ∈ 𝓝[g '' Icc (-1) 1] (f y) :=
      hinvc (f y) ⟨q₀, (hmod q₀ (by simp [hρ.le])).1, hq₀⟩ (by rwa [hkf])
    refine mem_of_superset (inter_mem hgn (nhdsWithin_le_of_mem hgn hpre)) ?_
    rintro e ⟨he, p, hp, hpe⟩
    refine ⟨p, hp, ?_⟩
    show g (φ p) = e
    rw [hpe]
    exact invFunOn_eq he
  -- coordinates of the sheet near the point
  have hfgood : ∀ᶠ z in 𝓝[C] y, f z ∈ g '' Icc (-1) 1 ∧ ‖k' (f z) - q₀‖ < ρ := by
    have hpre : k' ⁻¹' Metric.ball q₀ ρ ∈ 𝓝[g '' Icc (-1) 1] (f y) :=
      hinvc (f y) ⟨q₀, (hmod q₀ (by simp [hρ.le])).1, hq₀⟩
        (by rw [hkf]; exact Metric.ball_mem_nhds _ hρ)
    filter_upwards [tendsto_nhdsWithin_iff.2 ⟨hf, eventually_nhdsWithin_of_forall fun z hz ↦
      hXW (hfX hz)⟩ (inter_mem hgn (nhdsWithin_le_of_mem hgn hpre))] with z hz
    exact ⟨hz.1, by simpa [dist_eq_norm] using hz.2⟩
  obtain ⟨T, hT, hTa⟩ : ∃ T > 0, ∀ t, |t - q₀ 1| < T → (∀ σ ∈ Icc (0 : ℝ) 1,
      ω (t, σ) ∉ {x | ∃ c : ℝ, 0 ≤ c ∧ x = c • ![-1, v.1, v.2]}) ∧ ∀ σ ∈ Icc (0 : ℝ) 1,
      ω' (t, σ) ∉ {x | ∃ c : ℝ, 0 ≤ c ∧ x = c • ![-1, -v.1, v.2]} :=
    Metric.eventually_nhds_iff.1 ((eventually_arc_notMem hω.continuousOn_arc (isClosed_ray _ _)
      fun σ hσ ⟨c, hc, e⟩ ↦ hva σ hσ c hc e).and (eventually_arc_notMem hω'.continuousOn_arc
        (isClosed_ray _ _) fun σ hσ ⟨c, hc, e⟩ ↦ hvb σ hσ c hc e))
  let U : (Fin k → ℝ) × ℝ → E := fun p ↦ g (arcPush c ω (k' (f p.1)) p.2)
  let V : (Fin k → ℝ) × ℝ → E := fun p ↦ g (sideFlip (arcPush c' ω' (k' (f p.1)) p.2))
  -- the coordinates are those of the sheet
  have hcoord : ∀ z ∈ N, k' (f z) 2 = 0 ∧ k' (f z) 3 = 0 ∧ 0 ≤ k' (f z) 0 ∧
      (z ∈ B ↔ k' (f z) 0 = 0) ∧ g (k' (f z)) = f z := fun z hz ↦ by
    obtain ⟨r, t, hr, hmem, e, hBz⟩ := hsheet z hz
    rw [show k' (f z) = ![r, t, 0, 0] from e ▸ hg.1.leftInvOn_invFunOn hmem]
    exact ⟨rfl, rfl, by simpa using hr, by simpa using hBz, e⟩
  have hyN : y ∈ N := mem_of_mem_nhdsWithin hy hN
  have hsmall : ∀ᶠ p in 𝓝[N ×ˢ Ici 0] (y, (0 : ℝ)),
      ‖arcPush c ω (k' (f p.1)) p.2 - q₀‖ < 2 * ρ ∧
        ‖sideFlip (arcPush c' ω' (k' (f p.1)) p.2) - q₀‖ < 2 * ρ := by
    have hkc : ContinuousWithinAt (fun p : (Fin k → ℝ) × ℝ ↦ (k' (f p.1), p.2))
        (N ×ˢ Ici 0) (y, 0) := by
      refine ContinuousWithinAt.prodMk ?_ continuous_snd.continuousWithinAt
      refine ContinuousWithinAt.comp (g := fun z ↦ k' (f z)) (t := N) ?_
        continuous_fst.continuousWithinAt fun p hp ↦ hp.1
      exact (hinvc (f y) ⟨q₀, (hmod q₀ (by simp [hρ.le])).1, hq₀⟩).comp (hf.mono hNC)
        fun z hz ↦ by
          obtain ⟨r, t, -, hmem, e, -⟩ := hsheet z hz
          exact ⟨_, hmem, e⟩
    have key : ∀ (c : ℝ × ℝ → ℝ) (ω : ℝ × ℝ → Fin 3 → ℝ), IsArcFamily c ω →
        ContinuousWithinAt (fun p : (Fin k → ℝ) × ℝ ↦ arcPush c ω (k' (f p.1)) p.2)
          (N ×ˢ Ici 0) (y, 0) := fun c ω h ↦
      ContinuousWithinAt.comp (g := fun q : (Fin 4 → ℝ) × ℝ ↦ arcPush c ω q.1 q.2)
        (f := fun p : (Fin k → ℝ) × ℝ ↦ (k' (f p.1), p.2)) (x := (y, (0 : ℝ)))
        (continuousOn_arcPush h (k' (f y), 0) ⟨(hcoord y hyN).2.2.1, self_mem_Ici⟩)
        hkc fun p hp ↦ ⟨(hcoord p.1 hp.1).2.2.1, hp.2⟩
    have e1 : arcPush c ω (k' (f y)) 0 = q₀ := by rw [hkf]; exact arcPush_zero hω h2 h3
    have e2 : sideFlip (arcPush c' ω' (k' (f y)) 0) = q₀ := by
      rw [hkf, arcPush_zero hω' h2 h3, sideFlip_eq_self h2]
    have h2ρ : 0 < 2 * ρ := by linarith
    refine ((key c ω hω).eventually_mem (s := Metric.ball q₀ (2 * ρ)) ?_).and
      ((continuous_sideFlip.continuousAt.comp_continuousWithinAt (key c' ω' hω')).eventually_mem
        (s := Metric.ball q₀ (2 * ρ)) ?_) |>.mono fun p hp ↦ ?_
    · exact e1 ▸ Metric.ball_mem_nhds _ h2ρ
    · exact e2 ▸ Metric.ball_mem_nhds _ h2ρ
    · simpa [Metric.mem_ball, dist_eq_norm] using hp
  rw [nhdsWithin_prod_eq, eventually_prod_iff] at hsmall
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hsmall
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhdsWithin_iff.1 hpb
  set ε' := min ε (δ / 2)
  have hε' : 0 < ε' := lt_min hε (by linarith)
  have hpaC : {z | pa z} ∈ 𝓝[C] y := nhdsWithin_le_of_mem hN hpa
  set N' := N ∩ ({z | pa z} ∩ {z | ‖k' (f z) - q₀‖ < ρ ∧ |k' (f z) 1 - q₀ 1| < T})
  have hN'n : N' ∈ 𝓝[C] y := by
    refine inter_mem hN (inter_mem hpaC ?_)
    have hc : ContinuousWithinAt (fun z ↦ k' (f z) 1) N y :=
      (continuous_apply 1).continuousAt.comp_continuousWithinAt
        ((hinvc (f y) ⟨q₀, (hmod q₀ (by simp [hρ.le])).1, hq₀⟩).comp (hf.mono hNC) fun z hz ↦ by
          obtain ⟨r, t, -, hmem, e, -⟩ := hsheet z hz
          exact ⟨_, hmem, e⟩)
    have := nhdsWithin_le_of_mem hN (hc.eventually_mem
      (s := Metric.ball (q₀ 1) T) (by simp only [hkf]; exact Metric.ball_mem_nhds _ hT))
    filter_upwards [hfgood, this] with z hz hz'
    exact ⟨hz.2, by simpa [Real.dist_eq] using hz'⟩
  have hbox : ∀ z ∈ N', ∀ s ∈ Icc 0 ε', ‖arcPush c ω (k' (f z)) s - q₀‖ < 2 * ρ ∧
      ‖sideFlip (arcPush c' ω' (k' (f z)) s) - q₀‖ < 2 * ρ := fun z hz s hs ↦ by
    refine hab hz.2.1 (hδb ⟨?_, hs.1⟩)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2.trans (min_le_right ε (δ / 2))]
  -- the coordinates of the sheet are continuous near the point
  have hKc : ContinuousOn (fun p : (Fin k → ℝ) × ℝ ↦ (k' (f p.1), p.2)) (N' ×ˢ Icc 0 ε') :=
    ((hinvc.comp (hfc.mono (inter_subset_left.trans hNC)) fun z hz ↦ by
      obtain ⟨r, t, -, hmem, e, -⟩ := hsheet z hz.1
      exact ⟨_, hmem, e⟩).comp continuous_fst.continuousOn fun p hp ↦ hp.1).prodMk
      continuous_snd.continuousOn
  refine pushOff_of_chart hXW hy hB (g := G) (N := N') ⟨hGPL, ?_, hGn, hG0,
    inter_subset_left.trans hNC, hN'n, hinj.mono inter_subset_left, fun z hz ↦ ?_,
    fun p hp hpX ↦ ((hmemX p hp).1 hpX).1⟩ (fun _ ↦ ?_) (fun z hz ↦ hfX (hNC hz.1)) hε' (U := U)
    (V := V) ?_ ?_ (fun z hz ↦ ?_) (fun z hz s hs ↦ ?_) (fun z hz hzB s hs ↦ ?_)
    (fun z hz s hs p hp hpe ↦ ?_) fun z hz hzB s hs ↦ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact hgW (mem_image_of_mem g (hmod _ (hφball p hp)).1)
  · obtain ⟨c2, c3, c0, -, ce⟩ := hcoord z hz.1
    set q := k' (f z)
    set p := ρ⁻¹ • (q - q₀)
    have hpn : ‖p‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
      exact inv_mul_le_one_of_le₀ hz.2.2.1.le hρ.le
    have hpm : p ∈ lineModel := ⟨by simp [p, c3, h3], by
      have : 0 ≤ p 0 := by simp [p, h0]; positivity
      rw [min_eq_left this]
      simp [p, c2, h2]⟩
    refine ⟨p, mem_cube_of_norm_le hpn, by simp [normalCoord, p, c2, c3, h2, h3]; rfl, ?_⟩
    show g (φ p) = f z
    simp [φ, bend_eq_self hpm, p, hρ.ne', ce]
  · exact isTwoSided_of_lineModel hmemX
  · exact hg.continuousOn.comp ((continuousOn_arcPush hω).comp
      (g := fun q : (Fin 4 → ℝ) × ℝ ↦ arcPush c ω q.1 q.2) hKc
      fun p hp ↦ ⟨(hcoord p.1 hp.1.1).2.2.1, hp.2.1⟩) fun p hp ↦
      (hmod _ (hbox p.1 hp.1 p.2 hp.2).1.le).1
  · exact hg.continuousOn.comp (continuous_sideFlip.comp_continuousOn
      ((continuousOn_arcPush hω').comp
        (g := fun q : (Fin 4 → ℝ) × ℝ ↦ arcPush c' ω' q.1 q.2) hKc
        fun p hp ↦ ⟨(hcoord p.1 hp.1.1).2.2.1, hp.2.1⟩)) fun p hp ↦
      (hmod _ (hbox p.1 hp.1 p.2 hp.2).2.le).1
  · obtain ⟨c2, c3, -, -, ce⟩ := hcoord z hz.1
    constructor
    · show g (arcPush c ω (k' (f z)) 0) = f z
      rw [arcPush_zero hω c2 c3, ce]
    · show g (sideFlip (arcPush c' ω' (k' (f z)) 0)) = f z
      rw [arcPush_zero hω' c2 c3, sideFlip_eq_self c2, ce]
  · obtain ⟨b1, b2⟩ := hbox z hz s (Ioc_subset_Icc_self hs)
    exact ⟨hgW (mem_image_of_mem g (hmod _ b1.le).1), hgW (mem_image_of_mem g (hmod _ b2.le).1),
      hP z hz.1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
  · obtain ⟨-, -, c0, cB, -⟩ := hcoord z hz.1
    obtain ⟨b1, b2⟩ := hbox z hz s (Ioc_subset_Icc_self hs)
    have hne : k' (f z) 0 ≠ 0 := fun h ↦ hzB (cB.2 h)
    exact ⟨fun h ↦ (arcPush_spec hω c0 hs.1).2 hne ((hmod _ b1.le).2.1 h), fun h ↦
      (arcPush_spec hω' c0 hs.1).2 hne (sideFlip_mem_lineModel.1 ((hmod _ b2.le).2.1 h)),
      fun e ↦ hd.arcPush_ne c0 hs.1 (hg.1 (hmod _ b1.le).1 (hmod _ b2.le).1 e)⟩
  · obtain ⟨-, -, c0, -, -⟩ := hcoord z hz.1
    obtain ⟨b1, b2⟩ := hbox z hz s (Ioc_subset_Icc_self hs)
    obtain ⟨g1, g2⟩ := hTa (k' (f z) 1) (by simpa [Real.dist_eq] using hz.2.2.2)
    intro hzero
    have hp2 : p 2 = 0 := by simpa [normalCoord] using congrArg Complex.re hzero
    have hp3 : p 3 = 0 := by simpa [normalCoord] using congrArg Complex.im hzero
    rcases hpe with hpe | hpe
    · have := hg.1 (hmod _ (hφball p hp)).1 (hmod _ b1.le).1 hpe
      simp only [φ, bend_plane hp2 hp3] at this
      exact ne_arcPush_of_bend hω h0 h2 h3 hρ c0 g1 hs.1 p this
    · have := hg.1 (hmod _ (hφball p hp)).1 (hmod _ b2.le).1 hpe
      simp only [φ, bend_plane hp2 hp3] at this
      refine ne_arcPush_of_bend hω' h0 h2 h3 hρ (w := (-v.1, v.2)) c0 g2 hs.1 p ?_
      have e := congrArg sideFlip this
      rw [show ∀ q, sideFlip (sideFlip q) = q from fun q ↦ by
        ext i; fin_cases i <;> simp [sideFlip]] at e
      rw [← e]
      ext i
      fin_cases i <;> simp [sideFlip, h2]
  · obtain ⟨-, -, c0, cB, -⟩ := hcoord z hz.1
    obtain ⟨b1, b2⟩ := hbox z hz s (Ioc_subset_Icc_self hs)
    obtain ⟨m1, s1⟩ := (arcPush_spec hω c0 hs.1).1 (cB.1 hzB)
    obtain ⟨m2, s2⟩ := (arcPush_spec hω' c0 hs.1).1 (cB.1 hzB)
    have hX1 := (hmod _ b1.le).2.2 m1
    have hX2 := (hmod _ b2.le).2.2 (sideFlip_mem_lineModel.2 m2)
    refine ⟨hX1, hX2, fun p hp q hq hpe hqe ↦ ?_⟩
    have e1 := hg.1 (hmod _ (hφball p hp)).1 (hmod _ b1.le).1 hpe
    have e2 := hg.1 (hmod _ (hφball q hq)).1 (hmod _ b2.le).1 hqe
    have hpm : p ∈ lineModel := (hmemX p hp).1 (hpe ▸ hX1)
    have hqm : q ∈ lineModel := (hmemX q hq).1 (hqe ▸ hX2)
    simp only [φ, bend_eq_self hpm] at e1
    simp only [φ, bend_eq_self hqm] at e2
    have p2 := congrFun e1 2
    have q2 := congrFun e2 2
    simp [h2, sideFlip] at p2 q2
    refine neg_of_mul_neg_right ?_ (mul_pos hρ hρ).le
    nlinarith [mul_pos s1 s2]

end HandleCalculus.LineField

end
