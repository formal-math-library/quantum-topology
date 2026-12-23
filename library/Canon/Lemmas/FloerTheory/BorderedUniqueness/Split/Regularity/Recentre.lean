/-
Chart families along a triangle recentred at the triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts

/-!
# Recentring chart families along a triangle

A triangle read by a chart family along it with values inside the radius tends to zero in it at
the three vertices.  Shifted along the fibres by the reading, cut off near the vertices and
extended to the plane, the chart family has any small radius, its values on the strip stay close
to the triangle and so in a given open set around it, and it reads the triangle small.

## Main results

* `FloerTheory.BorderedUniqueness.exists_recentred_chart`: the shifted chart family.
-/

open Set Filter Metric Complex
open scoped Manifold ContDiff Topology
open HeegaardFloer
open FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R r : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}

/-- A triangle read inside the radius tends to zero at the vertices in the chart family. -/
theorem exists_small_reading (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) {η : ℝ} (hη : 0 < η) :
    ∃ M > R, ∃ a ∈ Ioo (0 : ℝ) 1, ∀ q ∈ triangleStrip, ‖q‖ ≤ a ∨ M ≤ |q.2| →
      ‖Ψ (q, stripForm u q)‖ ≤ η := by
  obtain ⟨ε, hε, hinv⟩ := h.exists_dist_inverse_le h.radius_pos hη
  obtain ⟨Mx, hMx⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu.isWhitneyDisk_union
    (ball_mem_nhds x hε)
  obtain ⟨Mv, hMv⟩ := StripDisc.exists_mapsTo_halfStrip_top hu.isWhitneyDisk_union
    (ball_mem_nhds v hε)
  have h0 : stripForm u 0 = y := by
    rw [StripDisc.stripForm_eq, map_zero, stripMap_zero_eq,
      StripDisc.diskExtension_apply (by simp : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1)]
    exact hu.2.1 _ rfl
  obtain ⟨a₁, ha₁, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((StripDisc.continuousOn_stripForm u 0 ⟨by simp, mem_univ _⟩).preimage_mem_nhdsWithin
      (show ball y ε ∈ 𝓝 (stripForm u 0) by rw [h0]; exact ball_mem_nhds y hε))
  obtain ⟨δ, hδ, -, hdeep⟩ := exists_cornerCoord_lt R
  refine ⟨max (max Mx Mv) R + 1, (le_max_right _ _).trans_lt (lt_add_one _),
    min (min a₁ δ) 1 / 2, ⟨by positivity, by linarith [min_le_right (min a₁ δ) 1]⟩,
    fun q hq hfar => ?_⟩
  have key : ∀ z, dist (stripForm u q) z < ε → Φ (q, 0) = z →
      ‖Ψ (q, stripForm u q)‖ ≤ η := fun z hz hΦ => by
    have := (hinv q hq 0 (mem_closedBall_self le_rfl) _ (hΦ.symm ▸ hz.le)).2
    rwa [dist_zero_right] at this
  rcases hfar with hn | hn
  · have hlt : ‖q‖ < a₁ ∧ ‖q‖ ≤ δ := by
      constructor <;>
        linarith [min_le_left (min a₁ δ) 1, min_le_left a₁ δ, min_le_right a₁ δ,
          lt_min (lt_min ha₁ hδ) one_pos]
    exact key y (hball ⟨mem_ball_zero_iff.2 hlt.1, hq.1⟩)
      (h.zero_corner q hq (hdeep q hq hlt.2))
  · have hM := le_max_left Mx Mv
    have hM' := le_max_right Mx Mv
    have hR := le_max_right (max Mx Mv) R
    have hMR := le_max_left (max Mx Mv) R
    rcases le_abs.1 hn with ht | ht
    · exact key v (hMv (x := q) ⟨hq.1.1, show Mv ≤ q.2 by linarith⟩)
        (h.zero_pos q (h.zero_mem hq) (by linarith))
    · exact key x (by simpa using hMx (x := (q.1, -q.2)) ⟨hq.1.1, show Mx ≤ -q.2 by linarith⟩)
        (h.zero_neg q (h.zero_mem hq) (by linarith))

/-- **Recentring.**  A chart family that reads a triangle inside its radius can be shifted to one
of any small radius that reads it small, with values close to the triangle and in a given open set
around it. -/
theorem exists_recentred_chart (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) puncturedTriangle)
    (hr : r < ρ)
    (hread : ∀ q ∈ triangleStrip, (q, stripForm u q) ∈ W ∧ ‖Ψ (q, stripForm u q)‖ ≤ r)
    {N : Set X} (hN : IsOpen N) (hNu : ∀ z, u z ∈ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ ρ' ∈ Ioc 0 ρ₀, ∃ Φ' Ψ' V' W' R',
      IsTriangleChart Tα Tβ Tγ x y v Φ' Ψ' V' W' ρ' R' ∧ (∀ q ∈ V', Φ' q ∈ N) ∧
      (∀ q ∈ triangleStrip, ∀ w ∈ ball (0 : Fin d → ℂ) ρ',
        dist (Φ' (q, w)) (stripForm u q) ≤ ε) ∧
      ∀ q ∈ triangleStrip, (q, stripForm u q) ∈ W' ∧ ‖Ψ' (q, stripForm u q)‖ ≤ ρ' / 4 := by
  classical
  have hdu : ∀ q, stripForm u q ∈ range u := fun q => by
    simp only [stripForm, diskExtension]
    split_ifs <;> exact mem_range_self _
  obtain ⟨θN, hθN, hsubN⟩ := (isCompact_range u.continuous).exists_thickening_subset_open hN
    (range_subset_iff.2 hNu)
  set r₁ := (max r 0 + ρ) / 2
  have hr₁ : max r 0 < r₁ ∧ r₁ < ρ := by
    have := max_lt hr h.radius_pos
    constructor <;> simp only [r₁] <;> linarith
  obtain ⟨δ, hδ, hdist⟩ := h.exists_dist_chart_le hr₁.2 (lt_min hε (half_pos hθN))
  refine ⟨min (δ / 3) ((r₁ - max r 0) / 2), lt_min (by linarith) (by linarith [hr₁.1]),
    fun ρ' hρ' => ?_⟩
  have hρ0 : 0 < ρ' := hρ'.1
  have hρδ : ρ' ≤ δ / 3 := hρ'.2.trans (min_le_left _ _)
  have hρr : ρ' ≤ (r₁ - max r 0) / 2 := hρ'.2.trans (min_le_right _ _)
  obtain ⟨M, hM, a, ha, hsmall⟩ := exists_small_reading h hu (show 0 < ρ' / 4 by linarith)
  obtain ⟨Rc, hRc, hcorner⟩ := exists_corner_small (show 0 < a / 4 by linarith [ha.1])
  -- the reading, cut off near the vertices and extended
  set f : ℝ × ℝ → Fin d → ℂ := fun q => Ψ (q, stripForm u q)
  have hab : (a / 2) ^ 2 < 4 * (a / 2) ^ 2 := by nlinarith [ha.1]
  set θ : ℝ × ℝ → ℝ := fun q => profile ((a / 2) ^ 2) (4 * (a / 2) ^ 2) (q.1 ^ 2 + q.2 ^ 2)
  have hθs : ContDiff ℝ ∞ θ :=
    (contDiff_profile _ _).comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
  have hfs : ContDiffOn ℝ ∞ f triangleStrip := contMDiffOn_iff_contDiffOn.1
    (h.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk (contMDiffOn_stripForm_triangle hsm))
      fun q hq => (hread q hq).1)
  set f₀ : ℝ × ℝ → Fin d → ℂ := fun q => if q = 0 then 0 else (1 - θ q) • f q
  have hf₀ : ContDiffOn ℝ ∞ f₀ (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro q hq
    by_cases h0 : q = 0
    · subst h0
      refine (contDiffWithinAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq_of_mem ?_ hq
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [((continuous_fst.pow 2).add (continuous_snd.pow 2)).tendsto (0 : ℝ × ℝ)
        |>.eventually (eventually_lt_nhds (show ((0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2) <
          (a / 2) ^ 2 by simp [sq_pos_iff, ha.1.ne']))] with w hw
      simp only [Pi.add_apply, Pi.pow_apply] at hw
      simp [f₀, θ, profile_of_le hab hw.le]
    · refine ((((contDiff_const (c := (1 : ℝ))).sub hθs).contDiffWithinAt.smul
        (hfs q ⟨hq, h0⟩)).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)))).congr_of_eventuallyEq_of_mem ?_ hq
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with w hw
      simp [f₀, show w ≠ 0 from hw]
  obtain ⟨H, hH, hHe⟩ := TR.exists_extension_strip hf₀
  set Mc := max M (max Rc 0)
  set R' := Mc + 1
  have hMc : M ≤ Mc ∧ Rc ≤ Mc ∧ 0 ≤ Mc :=
    ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hR : R < R' := by linarith [hMc.1]
  let β : ContDiffBump (0 : ℝ) := ⟨Mc + 1 / 2, R', by linarith [hMc.2.2], by linarith⟩
  set η : ℝ × ℝ → Fin d → ℂ := fun q => β q.2 • H q
  have hηs : ContDiff ℝ ∞ η := (β.contDiff.comp contDiff_snd).smul hH
  have hη0 : ∀ q : ℝ × ℝ, R' < |q.2| → η q = 0 := fun q hq => by
    simp [η, β.zero_of_le_dist (show R' ≤ dist q.2 0 by simpa [Real.dist_eq] using hq.le)]
  have hηe : ∀ q ∈ triangleStrip, η q = (β q.2 * (1 - θ q)) • f q := fun q hq => by
    simp [η, (hHe q hq.1).1, f₀, show q ≠ 0 from hq.2, smul_smul]
  have hclose : ∀ q ∈ triangleStrip, ‖η q - f q‖ ≤ ρ' / 4 := fun q hq => by
    rw [hηe q hq]
    by_cases hfar : ‖q‖ ≤ a ∨ M ≤ |q.2|
    · obtain ⟨h0, h1⟩ := profile_mem_Icc ((a / 2) ^ 2) (4 * (a / 2) ^ 2) (q.1 ^ 2 + q.2 ^ 2)
      have hc : |β q.2 * (1 - θ q) - 1| ≤ 1 := abs_le.2
        ⟨by nlinarith [β.nonneg' q.2, β.le_one (x := q.2)],
          by nlinarith [β.nonneg' q.2, β.le_one (x := q.2)]⟩
      rw [show (β q.2 * (1 - θ q)) • f q - f q = (β q.2 * (1 - θ q) - 1) • f q by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hsmall q hq hfar)
    · simp only [not_or, not_le] at hfar
      have hsq : 4 * (a / 2) ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by
        have h1 := hfar.1
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h1
        rcases lt_max_iff.1 h1 with h1 | h1 <;>
          nlinarith [ha.1, sq_abs q.1, sq_abs q.2, sq_nonneg q.1, sq_nonneg q.2]
      rw [β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (show |q.2| ≤ Mc + 1 / 2 by
        linarith [hMc.1])), show θ q = 0 from profile_of_ge hab hsq]
      simp only [sub_zero, mul_one, one_smul, sub_self, norm_zero]
      linarith
  have hdeep : ∀ q ∈ triangleStrip, (cornerCoord q).2 < -R' → η q = 0 := fun q hq hlt => by
    have hn := hcorner q hq (hlt.trans_le (neg_le_neg (by linarith [hMc.2.1])))
    rw [hηe q hq, show θ q = 1 from profile_of_le hab (by
      nlinarith [sq_abs q.1, sq_abs q.2, abs_nonneg q.1, abs_nonneg q.2, norm_fst_le q,
        norm_snd_le q, Real.norm_eq_abs q.1, Real.norm_eq_abs q.2]), sub_self, mul_zero,
      zero_smul]
  have hreal : ∀ j, ∀ q ∈ openEdge j, η q ∈ realVectors d := fun j q hq => by
    have hqs := (openEdge_subset j hq).2
    obtain ⟨hW, hle⟩ := hread q hqs
    have hmem := stripForm_mem_openEdge hu j hq
    rw [← show Φ (q, f q) = stripForm u q from (h.right_inv _ hW).2] at hmem
    have hb : f q ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 (hle.trans_lt hr)
    rw [hηe q hqs]
    refine (CR.realSubspace d).smul_mem _ ?_
    obtain ⟨s, t⟩ := q
    fin_cases j <;> simp [openEdge] at hq
    · obtain rfl := hq
      exact (h.edge_one t _ hb).1 hmem
    · obtain ⟨rfl, ht⟩ := hq
      exact (h.edge_lower t ht _ hb).1 hmem
    · obtain ⟨rfl, ht⟩ := hq
      exact (h.edge_upper t ht _ hb).1 hmem
  -- the shifted family
  set τ : (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun q => (q.1, q.2 + η q.1)
  have hτ : ContDiff ℝ ∞ τ := contDiff_fst.prodMk (contDiff_snd.add (hηs.comp contDiff_fst))
  set V' : Set ((ℝ × ℝ) × (Fin d → ℂ)) := τ ⁻¹' (V ∩ Φ ⁻¹' N)
  have hV' : IsOpen V' := (h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source
    hN).preimage hτ.continuous
  set W' : Set ((ℝ × ℝ) × X) := W ∩ Prod.snd ⁻¹' N
  have hin : ∀ q ∈ triangleStrip, ∀ w ∈ ball (0 : Fin d → ℂ) ρ',
      (q, w) ∈ V' ∧ ‖w + η q‖ < ρ ∧ dist (Φ (q, w + η q)) (stripForm u q) ≤ ε := by
    intro q hq w hw
    have h1 := hclose q hq
    have h2 := mem_ball_zero_iff.1 hw
    have h3 := (hread q hq).2
    have hd : dist (w + η q) (f q) < δ := by
      rw [dist_eq_norm, add_sub_assoc]
      linarith [norm_add_le w (η q - f q)]
    have hn : ‖w + η q‖ ≤ r₁ := by
      linarith [norm_add_le w (η q), norm_le_norm_add_norm_sub' (η q) (f q), le_max_left r 0,
        (show ‖η q‖ ≤ ‖f q‖ + ‖η q - f q‖ from norm_le_norm_add_norm_sub' _ _)]
    have hfr : f q ∈ closedBall (0 : Fin d → ℂ) r₁ :=
      mem_closedBall_zero_iff.2 (h3.trans ((le_max_left r 0).trans hr₁.1.le))
    have hdd := hdist q hq _ (mem_closedBall_zero_iff.2 hn) _ hfr hd
    rw [show Φ (q, f q) = stripForm u q from (h.right_inv _ (hread q hq).1).2] at hdd
    exact ⟨⟨h.subset_source ⟨hq, mem_ball_zero_iff.2 (hn.trans_lt hr₁.2)⟩,
      hsubN (mem_thickening_iff.2 ⟨_, hdu q,
        (hdd.trans (min_le_right _ _)).trans_lt (half_lt_self hθN)⟩)⟩,
      hn.trans_lt hr₁.2, hdd.trans (min_le_left _ _)⟩
  have hΦ' : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (fun q => Φ (τ q)) V' :=
    h.contMDiffOn.comp hτ.contMDiff.contMDiffOn fun q hq => hq.1
  have hΨ' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q => Ψ q - η q.1) W' :=
    (h.contMDiffOn_inverse.mono inter_subset_left).sub
      (hηs.contMDiff.comp contMDiff_fst).contMDiffOn
  have hleft : ∀ q ∈ V', (q.1, Φ (τ q)) ∈ W' ∧ Ψ (q.1, Φ (τ q)) - η q.1 = q.2 := fun q hq => by
    obtain ⟨h1, h2⟩ := h.left_inv _ hq.1
    exact ⟨⟨h1, hq.2⟩, by rw [show Ψ (q.1, Φ (τ q)) = q.2 + η q.1 from h2, add_sub_cancel_right]⟩
  have hW'o : IsOpen W' := h.isOpen_target.inter (hN.preimage continuous_snd)
  have hRneg : ∀ {t : ℝ}, t < -R' → R' < |t| := fun ht => lt_abs.2 (Or.inr (by linarith))
  refine ⟨fun q => Φ (τ q), fun q => Ψ q - η q.1, V', W', R',
    { radius_pos := hρ0
      time_nonneg := by linarith [hMc.2.2]
      isOpen_source := hV'
      isOpen_target := hW'o
      subset_source := fun q hq => (hin q.1 hq.1 q.2 hq.2).1
      contMDiffOn := hΦ'
      isInvertible := fun q hq => ?_
      contMDiffOn_inverse := hΨ'
      left_inv := hleft
      right_inv := fun q hq => ?_
      static_pos := fun q t hq h1 h2 => ?_
      static_neg := fun q t hq h1 h2 => ?_
      static_corner := fun q w hq hqs hws h1 h2 he => ?_
      zero_pos := fun q hq h1 => ?_
      zero_neg := fun q hq h1 => ?_
      zero_corner := fun q hq h1 => ?_
      edge_one := fun t w hw => ?_
      edge_lower := fun t ht w hw => ?_
      edge_upper := fun t ht w hw => ?_ },
    fun q hq => hq.2, fun q hq w hw => (hin q hq w hw).2.2,
    fun q hq => ⟨⟨(hread q hq).1, hsubN (mem_thickening_iff.2 ⟨_, hdu q, by simpa using hθN⟩)⟩,
      by rw [norm_sub_rev]; exact hclose q hq⟩⟩
  · refine GLUA.isInvertible_fibreDeriv hW'o hΨ'
      ((hΦ'.contMDiffAt (hV'.mem_nhds hq)).mdifferentiableAt (by simp)) (hleft q hq).1 ?_
    filter_upwards [(Continuous.prodMk_right q.1).continuousAt.preimage_mem_nhds
      (hV'.mem_nhds hq)] with w hw
    exact (hleft _ hw).2
  · obtain ⟨h1, h2⟩ := h.right_inv q hq.1
    have e : τ (q.1, Ψ q - η q.1) = (q.1, Ψ q) := by simp [τ]
    exact ⟨⟨e.symm ▸ h1, by rw [mem_preimage, e, h2]; exact hq.2⟩, by rw [e]; exact h2⟩
  · have e : η q.1 = 0 ∧ η (q.1.1, t) = 0 :=
      ⟨hη0 _ (h1.trans_le (le_abs_self _)), hη0 _ (h2.trans_le (le_abs_self _))⟩
    obtain ⟨h3, h4⟩ := h.static_pos _ t hq.1 (hR.trans h1) (hR.trans h2)
    simp only [V', τ, mem_preimage, e.1, e.2, add_zero] at *
    exact ⟨⟨h3, by rw [mem_preimage, ← h4]; exact hq.2⟩, h4⟩
  · have e : η q.1 = 0 ∧ η (q.1.1, t) = 0 := ⟨hη0 _ (hRneg h1), hη0 _ (hRneg h2)⟩
    obtain ⟨h3, h4⟩ := h.static_neg _ t hq.1 (h1.trans (neg_lt_neg hR)) (h2.trans (neg_lt_neg hR))
    simp only [V', τ, mem_preimage, e.1, e.2, add_zero] at *
    exact ⟨⟨h3, by rw [mem_preimage, ← h4]; exact hq.2⟩, h4⟩
  · have e : η q.1 = 0 ∧ η w = 0 := ⟨hdeep _ hqs h1, hdeep _ hws h2⟩
    obtain ⟨h3, h4⟩ := h.static_corner _ w hq.1 hqs hws (h1.trans (neg_lt_neg hR))
      (h2.trans (neg_lt_neg hR)) he
    simp only [V', τ, mem_preimage, e.1, e.2, add_zero] at *
    exact ⟨⟨h3, by rw [mem_preimage, ← h4]; exact hq.2⟩, h4⟩
  · have e := hη0 _ (h1.trans_le (le_abs_self q.2))
    simp only [V', τ, mem_preimage, e, add_zero] at *
    exact h.zero_pos q hq.1 (hR.trans h1)
  · have e := hη0 _ (hRneg h1)
    simp only [V', τ, mem_preimage, e, add_zero] at *
    exact h.zero_neg q hq.1 (h1.trans (neg_lt_neg hR))
  · simp only [τ, hdeep q hq h1, add_zero]
    exact h.zero_corner q hq (h1.trans (neg_lt_neg hR))
  all_goals
    first
    | (have hp : ((1, t) : ℝ × ℝ) ∈ openEdge 0 := by simp [openEdge]
       refine (h.edge_one t _ (mem_ball_zero_iff.2
         (hin _ (openEdge_subset 0 hp).2 w hw).2.1)).trans ?_
       exact forall_congr' fun k => by simp [hreal 0 _ hp k])
    | (have hp : ((0, t) : ℝ × ℝ) ∈ openEdge 1 := by simp [openEdge, ht]
       refine (h.edge_lower t ht _ (mem_ball_zero_iff.2
         (hin _ (openEdge_subset 1 hp).2 w hw).2.1)).trans ?_
       exact forall_congr' fun k => by simp [hreal 1 _ hp k])
    | (have hp : ((0, t) : ℝ × ℝ) ∈ openEdge 2 := by simp [openEdge, ht]
       refine (h.edge_upper t ht _ (mem_ball_zero_iff.2
         (hin _ (openEdge_subset 2 hp).2 w hw).2.1)).trans ?_
       exact forall_congr' fun k => by simp [hreal 2 _ hp k])

end FloerTheory.BorderedUniqueness

end
