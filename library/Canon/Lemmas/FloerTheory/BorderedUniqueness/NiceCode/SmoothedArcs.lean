/-
The two arcs of a torus diagram smoothed at the puncture into one circle.
-/
import Canon.Lemmas.Analysis.MorseModel
import Canon.Lemmas.BorderedFloer.Gluing.PeriodicCircle
import Canon.Lemmas.BorderedFloer.Gluing.Curves
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.Joins

/-!
# The smoothed arcs

Inside the disc of radius `1/4` about the puncture the four ends are joined in pairs of
neighbours, so the two interleaved loops become one smoothly embedded circle, which agrees with
them outside that disc and misses a small disc about the puncture.

## Main results

* `FloerTheory.BorderedUniqueness.NiceCode.exists_smoothedArcs`: the circle.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer BorderedFloer.AnalyticDiagramTest
  BorderedFloer.Gluing
open scoped Real Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.NiceCode

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The closed disc of radius `ρ` about the puncture. -/
def disc (ρ : ℝ) : Set H.Surface := H.endChart.symm '' closedBall 0 ρ

theorem mem_disc_iff {ρ : ℝ} (hρ : ρ < 1) {x : H.Surface} :
    x ∈ disc H ρ ↔ x ∈ H.endChart.source ∧ ‖H.endChart x‖ ≤ ρ := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := mem_endChart_target H ((mem_closedBall_zero_iff.1 hz).trans_lt hρ)
    exact ⟨H.endChart.map_target hz', by
      rw [H.endChart.right_inv hz']; exact mem_closedBall_zero_iff.1 hz⟩
  · rintro ⟨hs, hn⟩
    exact ⟨_, mem_closedBall_zero_iff.2 hn, H.endChart.left_inv hs⟩

/-- A point of the chart is in the disc when its coordinate is. -/
theorem symm_mem_disc_iff {ρ : ℝ} (hρ : ρ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    H.endChart.symm z ∈ disc H ρ ↔ ‖z‖ ≤ ρ := by
  rw [mem_disc_iff H hρ, H.endChart.right_inv (mem_endChart_target H hz)]
  exact and_iff_right (H.endChart.map_target (mem_endChart_target H hz))

theorem disc_subset_source {ρ : ℝ} (hρ : ρ < 1) : disc H ρ ⊆ H.endChart.source :=
  fun _ hx => ((mem_disc_iff H hρ).1 hx).1

theorem disc_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : disc H ρ ⊆ disc H ρ' :=
  image_mono (closedBall_subset_closedBall h)

theorem isClosed_disc {ρ : ℝ} (hρ : ρ < 1) : IsClosed (disc H ρ) :=
  ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
    (H.endChart.continuousOn_symm.mono fun _ hz =>
      mem_endChart_target H ((mem_closedBall_zero_iff.1 hz).trans_lt hρ))).isClosed

theorem puncture_mem_disc {ρ : ℝ} (hρ : 0 ≤ ρ) : H.puncture ∈ disc H ρ :=
  ⟨0, mem_closedBall_self hρ, by
    rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]⟩

/-- A regular curve in the chart at the puncture gives one in the surface. -/
theorem symm_regular {γ : ℝ → ℂ} {t : ℝ} (hγ : ContDiffAt ℝ ∞ γ t)
    (hd : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ≠ 0) (hn : ‖γ t‖ < 1) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun u => H.endChart.symm (γ u)) t ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u => H.endChart.symm (γ u)) t ≠ 0 := by
  have := SmoothEmbedding.isManifold_real H.Surface
  have hmem := mem_endChart_target H hn
  obtain ⟨he, he'⟩ := contMDiffOn_endChart H
  have hsym := he'.contMDiffAt (H.endChart.open_target.mem_nhds hmem)
  exact ⟨hsym.comp t hγ.contMDiffAt,
    SmoothEmbedding.mfderiv_comp_ne_zero_of_injective (hsym.mdifferentiableAt (by simp))
      (hγ.contMDiffAt.mdifferentiableAt (by simp))
      ((OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
        (e := H.endChart.symm)
        ⟨he'.mdifferentiableOn (by simp), he.mdifferentiableOn (by simp)⟩) hmem).1 hd⟩

/-- The points of an arc short of the half disc, off the quarter disc, are on rays. -/
theorem exists_ray_of_mem_arc {i : Fin (2 * k)} {x : H.Surface} (hx : x ∈ range (H.arc i))
    (hd : x ∈ H.endChart.symm '' ball 0 (1 / 2)) (hq : x ∉ disc H (1 / 4)) :
    ∃ q, Z.matching q = i ∧ ∃ r ∈ Ioo (1 / 4 : ℝ) (1 / 2), x = rayPoint H q r := by
  have h2 : x ∈ disc H (1 / 2) := image_mono ball_subset_closedBall hd
  obtain ⟨hs, -⟩ := (mem_disc_iff H (by norm_num)).1 h2
  have hne : x ≠ H.puncture := fun e => hq (e ▸ puncture_mem_disc H (by norm_num))
  obtain ⟨q, hqi, -, hxe⟩ := exists_rayPoint H hx hs hne
  refine ⟨q, hqi, _, ⟨lt_of_not_ge fun h => hq ((mem_disc_iff H (by norm_num)).2 ⟨hs, h⟩), ?_⟩,
    hxe⟩
  obtain ⟨z, hz, rfl⟩ := hd
  rw [H.endChart.right_inv (mem_endChart_target H ((mem_ball_zero_iff.1 hz).trans (by norm_num)))]
  exact mem_ball_zero_iff.1 hz

/-- **The smoothed arcs**: one smoothly embedded circle that is the two arcs off the disc of radius
`1/4` about the puncture and misses that of radius `1/16`. -/
theorem exists_smoothedArcs (H : AnalyticBorderedDiagram torusCircle) :
    ∃ c : Circle → H.Surface, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
      Disjoint (range c) (disc H (1 / 16)) ∧
      ∀ x ∉ disc H (1 / 4), x ∈ range c ↔ ∃ i, x ∈ range (H.arc i) := by
  have := SmoothEmbedding.isManifold_real H.Surface
  have hp0 : torusCircle.partner 0 = 2 := by decide
  have hp3 : torusCircle.partner 3 = 1 := by decide
  obtain ⟨δ, b, r₀, r₁, hb⟩ := exists_arcBody H 0 (ρ := 1 / 2) (by norm_num)
  obtain ⟨ε, b', s₀, s₁, hb'⟩ := exists_arcBody H 3 (ρ := 1 / 2) (by norm_num)
  have h2 : ∀ᶠ t in 𝓝 (2 : ℝ), s₀ (t - 2) ∈ Ioo (0 : ℝ) 1 ∧
      b' (t - 2) = rayPoint H 3 (s₀ (t - 2)) ∧ ContDiffAt ℝ ∞ s₀ (t - 2) ∧
      0 < deriv s₀ (t - 2) :=
    ((continuous_sub_right (2 : ℝ)).tendsto' (2 : ℝ) 0 (by norm_num)).eventually hb'.start
  have h3 : ∀ᶠ t in 𝓝 (3 : ℝ), s₁ (t - 2) ∈ Ioo (0 : ℝ) 1 ∧
      b' (t - 2) = rayPoint H 1 (s₁ (t - 2)) ∧ ContDiffAt ℝ ∞ s₁ (t - 2) ∧
      deriv s₁ (t - 2) < 0 := by
    filter_upwards [((continuous_sub_right (2 : ℝ)).tendsto' (3 : ℝ) 1
      (by norm_num)).eventually hb'.finish] with t ht
    rwa [hp3] at ht
  have h4 : ∀ᶠ t in 𝓝 (4 : ℝ), r₀ (t - 4) ∈ Ioo (0 : ℝ) 1 ∧
      b (t - 4) = rayPoint H 0 (r₀ (t - 4)) ∧ ContDiffAt ℝ ∞ r₀ (t - 4) ∧
      0 < deriv r₀ (t - 4) :=
    ((continuous_sub_right (4 : ℝ)).tendsto' (4 : ℝ) 0 (by norm_num)).eventually hb.start
  have hshift : ∀ {f : ℝ → ℝ} {c t : ℝ}, ContDiffAt ℝ ∞ f (t - c) →
      ContDiffAt ℝ ∞ (fun u => f (u - c)) t ∧ deriv (fun u => f (u - c)) t = deriv f (t - c) :=
    fun {f c t} hf => ⟨hf.comp (f := fun u : ℝ => u - c) t (contDiffAt_id.sub contDiffAt_const),
      ((hf.differentiableAt (by simp)).hasDerivAt.comp_sub_const t c).deriv⟩
  -- the signed radii in the joins
  obtain ⟨κ, hκs, hκd, hκ1, hκ2⟩ := MorseModel.exists_contDiff_deriv_pos_eventuallyEq
    (κ₁ := fun t => -r₁ t) (κ₂ := fun t => s₀ (t - 2)) (one_lt_two : (1 : ℝ) < 2)
    (by filter_upwards [hb.finish] with t ⟨_, _, hc, hd⟩
        exact ⟨hc.neg, by rw [deriv.fun_neg]; linarith⟩)
    (by filter_upwards [h2] with t ⟨_, _, hc, hd⟩
        exact ⟨(hshift hc).1, (hshift hc).2.symm ▸ hd⟩)
    (by simp only [show (2 : ℝ) - 2 = 0 by norm_num, hb.finish_eq, hb'.start_eq]; norm_num)
  obtain ⟨η, hηs, hηd, hη1, hη2⟩ := MorseModel.exists_contDiff_deriv_pos_eventuallyEq
    (κ₁ := fun t => -s₁ (t - 2)) (κ₂ := fun t => r₀ (t - 4)) (by norm_num : (3 : ℝ) < 4)
    (by filter_upwards [h3] with t ⟨_, _, hc, hd⟩
        refine ⟨(hshift hc).1.neg, ?_⟩
        rw [deriv.fun_neg, (hshift hc).2]
        linarith)
    (by filter_upwards [h4] with t ⟨_, _, hc, hd⟩
        exact ⟨(hshift hc).1, (hshift hc).2.symm ▸ hd⟩)
    (by simp only [show (3 : ℝ) - 2 = 1 by norm_num, show (4 : ℝ) - 4 = 0 by norm_num,
          hb.start_eq, hb'.finish_eq]; norm_num)
  have hκv : κ 1 = -(1 / 2) ∧ κ 2 = 1 / 2 := by
    refine ⟨?_, ?_⟩
    · rw [hκ1.self_of_nhds]; simp only [hb.finish_eq]
    · rw [hκ2.self_of_nhds]; simp only [show (2 : ℝ) - 2 = 0 by norm_num, hb'.start_eq]
  have hηv : η 3 = -(1 / 2) ∧ η 4 = 1 / 2 := by
    refine ⟨?_, ?_⟩
    · rw [hη1.self_of_nhds]; simp only [show (3 : ℝ) - 2 = 1 by norm_num, hb'.finish_eq]
    · rw [hη2.self_of_nhds]; simp only [show (4 : ℝ) - 4 = 0 by norm_num, hb.start_eq]
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  have hηm : StrictMono η := strictMono_of_deriv_pos hηd
  have hκI : ∀ t ∈ Ioo (1 : ℝ) 2, |κ t| < 1 / 2 := fun t ht =>
    abs_lt.2 ⟨by linarith [hκm ht.1, hκv.1], by linarith [hκm ht.2, hκv.2]⟩
  have hηI : ∀ t ∈ Ioo (3 : ℝ) 4, |η t| < 1 / 2 := fun t ht =>
    abs_lt.2 ⟨by linarith [hηm ht.1, hηv.1], by linarith [hηm ht.2, hηv.2]⟩
  -- the two joins
  set J : ℝ → H.Surface := fun u => H.endChart.symm (joinPath (H.angle 2) (H.angle 3) u)
  set K : ℝ → H.Surface := fun u => H.endChart.symm (joinPath (H.angle 1) (H.angle 0) u)
  have hJl : ∀ u ≤ -(1 / 4 : ℝ), J u = rayPoint H 2 (-u) := fun u hu => by
    simp only [J, joinPath_of_le _ _ hu]; rfl
  have hJr : ∀ u, (1 / 4 : ℝ) ≤ u → J u = rayPoint H 3 u := fun u hu => by
    simp only [J, joinPath_of_ge _ _ hu]; rfl
  have hKl : ∀ u ≤ -(1 / 4 : ℝ), K u = rayPoint H 1 (-u) := fun u hu => by
    simp only [K, joinPath_of_le _ _ hu]; rfl
  have hKr : ∀ u, (1 / 4 : ℝ) ≤ u → K u = rayPoint H 0 u := fun u hu => by
    simp only [K, joinPath_of_ge _ _ hu]; rfl
  set g : ℝ → H.Surface := fun t =>
    if t ≤ 1 then b t else if t < 2 then J (κ t) else if t ≤ 3 then b' (t - 2) else K (η t) with hg
  -- the germs at the junctions
  have j1 : ∀ᶠ t in 𝓝 (1 : ℝ), J (κ t) = b t := by
    filter_upwards [hκ1, hb.finish, (hκs.continuous.tendsto' (1 : ℝ) (-(1 / 2))
      hκv.1).eventually (Iio_mem_nhds (show (-(1 / 2) : ℝ) < -(1 / 4) by norm_num))]
      with t hκt ⟨_, hbt, _, _⟩ hlt
    rw [hp0] at hbt
    rw [hJl _ (le_of_lt (show κ t < -(1 / 4) from hlt)), hκt, neg_neg, hbt]
  have j2 : ∀ᶠ t in 𝓝 (2 : ℝ), J (κ t) = b' (t - 2) := by
    filter_upwards [hκ2, h2, (hκs.continuous.tendsto' (2 : ℝ) (1 / 2)
      hκv.2).eventually (Ioi_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num))]
      with t hκt ⟨_, hbt, _, _⟩ hlt
    rw [hJr _ (le_of_lt (show 1 / 4 < κ t from hlt)), hκt, hbt]
  have j3 : ∀ᶠ t in 𝓝 (3 : ℝ), K (η t) = b' (t - 2) := by
    filter_upwards [hη1, h3, (hηs.continuous.tendsto' (3 : ℝ) (-(1 / 2))
      hηv.1).eventually (Iio_mem_nhds (show (-(1 / 2) : ℝ) < -(1 / 4) by norm_num))]
      with t hηt ⟨_, hbt, _, _⟩ hlt
    rw [hKl _ (le_of_lt (show η t < -(1 / 4) from hlt)), hηt, neg_neg, hbt]
  have j4 : ∀ᶠ t in 𝓝 (4 : ℝ), K (η t) = b (t - 4) := by
    filter_upwards [hη2, h4, (hηs.continuous.tendsto' (4 : ℝ) (1 / 2)
      hηv.2).eventually (Ioi_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num))]
      with t hηt ⟨_, hbt, _, _⟩ hlt
    rw [hKr _ (le_of_lt (show 1 / 4 < η t from hlt)), hηt, hbt]
  -- where the parts lie
  have hout : ∀ t ∈ Icc (0 : ℝ) 1,
      b t ∈ range (H.arc 0) ∧ b t ∉ H.endChart.symm '' ball 0 (1 / 2) := fun t ht =>
    hb.image_eq.subset ⟨t, ht, rfl⟩
  have hout' : ∀ t ∈ Icc (0 : ℝ) 1,
      b' t ∈ range (H.arc 1) ∧ b' t ∉ H.endChart.symm '' ball 0 (1 / 2) := fun t ht =>
    hb'.image_eq.subset ⟨t, ht, rfl⟩
  have hin : ∀ (a c : ℝ) {u : ℝ}, |u| < 1 / 2 →
      H.endChart.symm (joinPath a c u) ∈ H.endChart.symm '' ball 0 (1 / 2) := fun a c u hu =>
    ⟨_, mem_ball_zero_iff.2 (norm_joinPath_lt a c (by norm_num) hu), rfl⟩
  have hsmall : ∀ (a c : ℝ) {u : ℝ}, |u| ≤ 1 / 4 →
      H.endChart.symm (joinPath a c u) ∈ disc H (1 / 4) := fun a c u hu =>
    ⟨_, mem_closedBall_zero_iff.2 (norm_joinPath a c u ▸ (joinRadius_bounds u).2 hu), rfl⟩
  have hbig : ∀ (a c : ℝ) {u : ℝ}, |u| < 1 →
      H.endChart.symm (joinPath a c u) ∉ disc H (1 / 16) := fun a c u hu h => by
    rw [symm_mem_disc_iff H (by norm_num) (norm_joinPath_lt a c (by norm_num) hu),
      norm_joinPath] at h
    linarith [(joinRadius_bounds u).1]
  have hang := H.angle_spec.2
  have hlt : H.angle 3 < H.angle 2 ∧ H.angle 2 < H.angle 1 ∧ H.angle 1 < H.angle 0 :=
    ⟨H.angle_spec.1 (by decide), H.angle_spec.1 (by decide), H.angle_spec.1 (by decide)⟩
  have hJK : ∀ {u v : ℝ}, |u| < 1 → |v| < 1 → J u ≠ K v := by
    intro u v hu hv h
    have ht : ∀ (a c : ℝ) {w : ℝ}, |w| < 1 → joinPath a c w ∈ H.endChart.target := fun a c w hw =>
      mem_endChart_target H (norm_joinPath_lt a c (by norm_num) hw)
    obtain ⟨-, hA⟩ := eq_of_polar_eq (joinRadius_pos u) (joinRadius_pos v)
      (uIcc_subset_turn (hang 2) (hang 3) (joinAngle_mem _ _ u))
      (uIcc_subset_turn (hang 1) (hang 0) (joinAngle_mem _ _ v))
      (H.endChart.symm.injOn (ht _ _ hu) (ht _ _ hv) h)
    have hu' := joinAngle_mem (H.angle 2) (H.angle 3) u
    have hv' := joinAngle_mem (H.angle 1) (H.angle 0) v
    rw [uIcc_of_ge hlt.1.le] at hu'
    rw [uIcc_of_le hlt.2.2.le] at hv'
    linarith [hu'.2, hv'.1, hlt.2.1]
  have hJi : ∀ {u v : ℝ}, |u| < 1 → |v| < 1 → J u = J v → u = v := fun hu hv h =>
    joinPath_injective (hang 2) (hang 3) hlt.1.ne' (H.endChart.symm.injOn
      (mem_endChart_target H (norm_joinPath_lt _ _ (by norm_num) hu))
      (mem_endChart_target H (norm_joinPath_lt _ _ (by norm_num) hv)) h)
  have hKi : ∀ {u v : ℝ}, |u| < 1 → |v| < 1 → K u = K v → u = v := fun hu hv h =>
    joinPath_injective (hang 1) (hang 0) hlt.2.2.ne (H.endChart.symm.injOn
      (mem_endChart_target H (norm_joinPath_lt _ _ (by norm_num) hu))
      (mem_endChart_target H (norm_joinPath_lt _ _ (by norm_num) hv)) h)
  refine (exists_circle_of_period (E := ℂ) (g := g) (by norm_num : (0 : ℝ) < 4) ?regular ?periodic
    ?injective).elim fun c hc => ⟨c, hc.1, ?disjoint, fun x hx => ⟨?sub, ?sup⟩⟩
  case disjoint =>
    rw [hc.2, disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    have hmono : disc H (1 / 16) ⊆ H.endChart.symm '' ball 0 (1 / 2) :=
      image_mono (closedBall_subset_ball (by norm_num))
    simp only [hg]
    split_ifs with e1 e2 e3
    · exact fun h => (hout t ⟨ht.1, e1⟩).2 (hmono h)
    · exact hbig _ _ ((hκI t ⟨not_le.1 e1, e2⟩).trans (by norm_num))
    · exact fun h => (hout' (t - 2) ⟨by linarith [not_lt.1 e2], by linarith⟩).2 (hmono h)
    · exact hbig _ _ ((hηI t ⟨not_le.1 e3, ht.2⟩).trans (by norm_num))
  case sub =>
    rw [hc.2]
    rintro ⟨t, ht, rfl⟩
    have hray : ∀ (q : Fin (4 * 1)) {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 →
        ∃ i, rayPoint H q r ∈ range (H.arc i) := fun q r hr =>
      ⟨_, (rayPoint_spec H q hr).2.2.2⟩
    simp only [hg] at hx ⊢
    split_ifs at hx ⊢ with e1 e2 e3
    · exact ⟨0, (hout t ⟨ht.1, e1⟩).1⟩
    · have hu := hκI t ⟨not_le.1 e1, e2⟩
      rcases le_or_gt |κ t| (1 / 4) with h | h
      · exact absurd (hsmall _ _ h) hx
      rcases lt_abs.1 h with h | h
      · exact hJr (κ t) h.le ▸ hray 3 ⟨by linarith, by linarith [(abs_lt.1 hu).2]⟩
      · exact hJl (κ t) (by linarith) ▸ hray 2 ⟨by linarith, by linarith [(abs_lt.1 hu).1]⟩
    · exact ⟨1, (hout' (t - 2) ⟨by linarith [not_lt.1 e2], by linarith⟩).1⟩
    · have hu := hηI t ⟨not_le.1 e3, ht.2⟩
      rcases le_or_gt |η t| (1 / 4) with h | h
      · exact absurd (hsmall _ _ h) hx
      rcases lt_abs.1 h with h | h
      · exact hKr (η t) h.le ▸ hray 0 ⟨by linarith, by linarith [(abs_lt.1 hu).2]⟩
      · exact hKl (η t) (by linarith) ▸ hray 1 ⟨by linarith, by linarith [(abs_lt.1 hu).1]⟩
  case sup =>
    rw [hc.2]
    rintro ⟨i, hi⟩
    by_cases hd : x ∈ H.endChart.symm '' ball 0 (1 / 2)
    · obtain ⟨q, -, r, hr, rfl⟩ := exists_ray_of_mem_arc H hi hd hx
      have hm : ∀ {f : ℝ → ℝ} {a : ℝ}, Continuous f → f a = -(1 / 2) → f (a + 1) = 1 / 2 →
          ∀ {w : ℝ}, |w| < 1 / 2 → ∃ t ∈ Ioo a (a + 1), f t = w := by
        intro f a hf ha ha' w hw
        exact intermediate_value_Ioo (by linarith) hf.continuousOn
          (show w ∈ Ioo (f a) (f (a + 1)) by rw [ha, ha']; exact abs_lt.1 hw)
      have hmJ : ∀ {w : ℝ}, |w| < 1 / 2 → J w ∈ g '' Ico 0 4 := fun {w} hw => by
        obtain ⟨t, ht, rfl⟩ := hm hκs.continuous hκv.1 (by norm_num [hκv.2]) hw
        refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        simp only [hg, if_neg (not_le.2 ht.1), if_pos (show t < 2 by linarith [ht.2])]
      have hmK : ∀ {w : ℝ}, |w| < 1 / 2 → K w ∈ g '' Ico 0 4 := fun {w} hw => by
        obtain ⟨t, ht, rfl⟩ := hm hηs.continuous hηv.1 (by norm_num [hηv.2]) hw
        refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        simp only [hg, if_neg (show ¬ t ≤ 1 by linarith [ht.1]),
          if_neg (show ¬ t < 2 by linarith [ht.1]), if_neg (not_le.2 ht.1)]
      have hp : |r| < 1 / 2 := by rw [abs_of_pos (by linarith [hr.1])]; exact hr.2
      have hn : |(-r)| < 1 / 2 := by rwa [abs_neg]
      obtain rfl | rfl | rfl | rfl :=
        (by decide : ∀ a : Fin (4 * 1), a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) q
      · exact hKr r hr.1.le ▸ hmK hp
      · have := hKl (-r) (by linarith [hr.1]) ▸ hmK hn
        rwa [neg_neg] at this
      · have := hJl (-r) (by linarith [hr.1]) ▸ hmJ hn
        rwa [neg_neg] at this
      · exact hJr r hr.1.le ▸ hmJ hp
    obtain rfl | rfl := (by decide : ∀ a : Fin (2 * 1), a = 0 ∨ a = 1) i
    · obtain ⟨t, ht, rfl⟩ := hb.image_eq.symm.subset ⟨hi, hd⟩
      exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩, by simp only [hg, if_pos ht.2]⟩
    · obtain ⟨t, ht, rfl⟩ := hb'.image_eq.symm.subset ⟨hi, hd⟩
      refine ⟨t + 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      simp only [hg, if_neg (show ¬ t + 2 ≤ 1 by linarith [ht.1]),
        if_neg (show ¬ t + 2 < 2 by linarith [ht.1]), if_pos (show t + 2 ≤ 3 by linarith [ht.2]),
        add_sub_cancel_right]
  case periodic =>
    have hT : Tendsto (fun t : ℝ => t + 4) (𝓝 0) (𝓝 4) :=
      (continuous_add_const 4).tendsto' 0 4 (by norm_num)
    filter_upwards [hT.eventually j4, hT.eventually (Ioi_mem_nhds (show (3 : ℝ) < 4 by norm_num)),
      Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t hj ht1 ht2
    simp only [hg, if_pos (le_of_lt (show t < 1 from ht2)),
      if_neg (show ¬ t + 4 ≤ 1 by linarith [show 3 < t + 4 from ht1]),
      if_neg (show ¬ t + 4 < 2 by linarith [show 3 < t + 4 from ht1]),
      if_neg (show ¬ t + 4 ≤ 3 by linarith [show 3 < t + 4 from ht1]), hj, add_sub_cancel_right]
  case regular =>
    have hleft : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ b t ∧
        mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) b t ≠ 0 := fun t ht =>
      have hI : t ∈ Ioo (-δ) (1 + δ) := ⟨by linarith [ht.1, hb.pos], by linarith [ht.2, hb.pos]⟩
      ⟨hb.contMDiffOn.contMDiffAt (Ioo_mem_nhds hI.1 hI.2), hb.mfderiv_ne_zero t hI⟩
    have hright : ∀ t ∈ Icc (2 : ℝ) 3, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun u => b' (u - 2)) t ∧
        mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u => b' (u - 2)) t ≠ 0 := fun t ht =>
      have hI : t - 2 ∈ Ioo (-ε) (1 + ε) :=
        ⟨by linarith [ht.1, hb'.pos], by linarith [ht.2, hb'.pos]⟩
      regular_comp_sub (hb'.contMDiffOn.contMDiffAt (Ioo_mem_nhds hI.1 hI.2))
        (hb'.mfderiv_ne_zero _ hI)
    have hmid : ∀ (a c : ℝ), a ≠ c → ∀ {f : ℝ → ℝ} {t : ℝ}, ContDiff ℝ ∞ f → 0 < deriv f t →
        |f t| < 1 / 2 →
        ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun u => H.endChart.symm (joinPath a c (f u))) t ∧
          mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u => H.endChart.symm (joinPath a c (f u))) t ≠ 0 := by
      intro a c hac f t hf hd hft
      obtain ⟨h1, h2⟩ := joinPath_regular hac (f t)
      refine symm_regular H (γ := fun u => joinPath a c (f u))
        (h1.comp t hf.contDiffAt) (fun h0 => h2 ?_)
        ((norm_joinPath_lt a c (by norm_num) hft).trans (by norm_num))
      have hcomp : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun u => joinPath a c (f u)) t =
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (joinPath a c) (f t)).comp (mfderiv 𝓘(ℝ) 𝓘(ℝ) f t) :=
        mfderiv_comp t (h1.contMDiffAt.mdifferentiableAt (by simp))
          (hf.contMDiff.mdifferentiable (by simp) t)
      rw [h0] at hcomp
      refine eq_zero_of_comp_toSpanSingleton hd.ne' _ ?_
      have hF : (mfderiv 𝓘(ℝ) 𝓘(ℝ) f t : ℝ →L[ℝ] ℝ) =
          ContinuousLinearMap.toSpanSingleton ℝ (deriv f t) := by
        rw [mfderiv_eq_fderiv]
        exact ((hf.differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv
      rw [← hF]
      exact hcomp.symm
    intro t ht
    suffices ∃ f : ℝ → H.Surface, g =ᶠ[𝓝 t] f ∧
        ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ f t ∧ mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) f t ≠ 0 by
      obtain ⟨f, he, h1, h2⟩ := this
      refine ⟨h1.congr_of_eventuallyEq he, ?_⟩
      rw [he.mfderiv_eq]
      exact h2
    rcases lt_or_ge t 1 with h | h
    · refine ⟨_, ?_, hleft t ⟨ht.1, h.le⟩⟩
      filter_upwards [Iio_mem_nhds h] with u hu
      simp [hg, le_of_lt (show u < 1 from hu)]
    rcases h.eq_or_lt with rfl | h
    · refine ⟨_, ?_, hleft 1 ⟨zero_le_one, le_rfl⟩⟩
      filter_upwards [j1, Iio_mem_nhds (one_lt_two : (1 : ℝ) < 2)] with u hj hu
      simp only [hg, if_pos (show u < 2 from hu)]
      split_ifs
      exacts [rfl, hj]
    rcases lt_or_ge t 2 with h' | h'
    · refine ⟨_, ?_, hmid _ _ hlt.1.ne' hκs (hκd t) (hκI t ⟨h, h'⟩)⟩
      filter_upwards [Ioo_mem_nhds h h'] with u hu
      simp only [hg, if_neg (not_le.2 hu.1), if_pos hu.2]
      rfl
    rcases h'.eq_or_lt with rfl | h'
    · refine ⟨_, ?_, hright 2 ⟨le_rfl, by norm_num⟩⟩
      filter_upwards [j2, Ioo_mem_nhds (show (1 : ℝ) < 2 by norm_num)
        (show (2 : ℝ) < 3 by norm_num)] with u hj hu
      simp only [hg, if_neg (not_le.2 hu.1), if_pos hu.2.le]
      split_ifs
      exacts [hj, rfl]
    rcases lt_or_ge t 3 with h'' | h''
    · refine ⟨_, ?_, hright t ⟨h'.le, h''.le⟩⟩
      filter_upwards [Ioo_mem_nhds h' h''] with u hu
      simp only [hg, if_neg (show ¬ u ≤ 1 by linarith [hu.1]), if_neg (not_lt.2 hu.1.le),
        if_pos hu.2.le]
    rcases h''.eq_or_lt with rfl | h''
    · refine ⟨_, ?_, hright 3 ⟨by norm_num, le_rfl⟩⟩
      filter_upwards [j3, Ioi_mem_nhds (show (2 : ℝ) < 3 by norm_num)] with u hj hu
      simp only [hg, if_neg (show ¬ u ≤ 1 by linarith [show (2 : ℝ) < u from hu]),
        if_neg (not_lt.2 (le_of_lt (show (2 : ℝ) < u from hu)))]
      split_ifs
      exacts [rfl, hj]
    · refine ⟨_, ?_, hmid _ _ hlt.2.2.ne hηs (hηd t) (hηI t ⟨h'', ht.2⟩)⟩
      filter_upwards [Ioi_mem_nhds h''] with u hu
      simp only [hg, if_neg (show ¬ u ≤ 1 by linarith [show (3 : ℝ) < u from hu]),
        if_neg (show ¬ u < 2 by linarith [show (3 : ℝ) < u from hu]),
        if_neg (not_le.2 (show (3 : ℝ) < u from hu))]
      rfl
  case injective =>
    have hP : ∀ {x : H.Surface}, x ∈ range (H.arc 0) → x ∈ range (H.arc 1) →
        x ∈ H.endChart.symm '' ball 0 (1 / 2) := fun {x} h0 h1 => by
      have := (H.arc_spec.2 0 1 (by decide)).le ⟨h0, h1⟩
      rw [mem_singleton_iff.1 this]
      exact puncture_mem H (by norm_num)
    intro t ht t' ht' he
    by_contra hne
    wlog hlt' : t < t' generalizing t t' with H'
    · exact H' ht' ht he.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt') (Ne.symm hne))
    simp only [hg] at he
    have hIb : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → u ∈ Ioo (-δ) (1 + δ) := fun hu hu' =>
      ⟨by linarith [hb.pos], by linarith [hb.pos]⟩
    have hIb' : ∀ {u : ℝ}, 2 ≤ u → u ≤ 3 → u - 2 ∈ Ioo (-ε) (1 + ε) := fun hu hu' =>
      ⟨by linarith [hb'.pos], by linarith [hb'.pos]⟩
    split_ifs at he with a1 c1 c2 c3 a2 c1 c2 c3 a3 c1 c2 c3 c1 c2 c3
    · exact hne (hb.injOn (hIb ht.1 a1) (hIb ht'.1 c1) he)
    · exact (hout t ⟨ht.1, a1⟩).2 (he ▸ hin _ _ (hκI t' ⟨not_le.1 c1, c2⟩))
    · have h1 := hout t ⟨ht.1, a1⟩
      exact h1.2 (hP h1.1 (he.symm ▸ (hout' (t' - 2)
        ⟨by linarith [not_lt.1 c2], by linarith⟩).1))
    · exact (hout t ⟨ht.1, a1⟩).2 (he ▸ hin _ _ (hηI t' ⟨not_le.1 c3, ht'.2⟩))
    all_goals first
      | linarith
      | skip
    · exact hne (hκm.injective (hJi ((hκI t ⟨not_le.1 a1, a2⟩).trans (by norm_num))
        ((hκI t' ⟨not_le.1 c1, c2⟩).trans (by norm_num)) he))
    · exact (hout' (t' - 2) ⟨by linarith [not_lt.1 c2], by linarith⟩).2
        (he ▸ hin _ _ (hκI t ⟨not_le.1 a1, a2⟩))
    · exact hJK ((hκI t ⟨not_le.1 a1, a2⟩).trans (by norm_num))
        ((hηI t' ⟨not_le.1 c3, ht'.2⟩).trans (by norm_num)) he
    · exact hne (sub_left_inj.1 (hb'.injOn (hIb' (not_lt.1 a2) a3)
        (hIb' (not_lt.1 c2) c3) he))
    · exact (hout' (t - 2) ⟨by linarith [not_lt.1 a2], by linarith⟩).2
        (he ▸ hin _ _ (hηI t' ⟨not_le.1 c3, ht'.2⟩))
    · exact hne (hηm.injective (hKi ((hηI t ⟨not_le.1 a3, ht.2⟩).trans (by norm_num))
        ((hηI t' ⟨not_le.1 c3, ht'.2⟩).trans (by norm_num)) he))

end FloerTheory.BorderedUniqueness.NiceCode
