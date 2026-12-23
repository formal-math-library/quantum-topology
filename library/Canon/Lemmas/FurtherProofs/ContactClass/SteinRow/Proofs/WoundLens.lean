/-
The lens between a wound longitude and the last lower circle that it meets.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.StepLens
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Generators

/-!
# The lens of a wound longitude

In the band of the meridian a longitude that winds once forth and back passes every lower circle
twice.  Beyond the last one that it meets there is no other, so this circle and the longitude bound
a lens: a window of coordinates in which the circle is the axis and the longitude a graph.

## Main definitions

* `FurtherProofs.ContactClass.besideRadius`: the coordinates beside a radius of the band.

## Main results

* `FurtherProofs.ContactClass.exists_lensWindow_wound`: the window of the lens.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Manifold3 HeegaardFloer FloerAnalysis
open FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.ContactClass

/-- Between the two heights with given turns there are more turns. -/
theorem lt_bumpTurns {n : ℕ} {v t : ℝ} (hv : v ∈ Ioo (0 : ℝ) n)
    (ht : t ∈ Ioo (fallHeight n v) (returnHeight n v)) : v < bumpTurns n t := by
  obtain ⟨h1, h2⟩ := fallHeight_spec hv
  obtain ⟨h3, h4⟩ := returnHeight_spec hv
  have hn : 0 < n := by exact_mod_cast hv.1.trans hv.2
  rcases le_total t (1 / 2) with h | h
  · exact h2.symm.trans_lt (strictMonoOn_bumpTurns hn (Ioo_subset_Icc_self h1)
      ⟨(h1.1.trans ht.1).le, h⟩ ht.1)
  · exact h4.symm.trans_lt (strictAntiOn_bumpTurns hn ⟨h, (ht.2.trans h3.2).le⟩
      (Ioo_subset_Icc_self h3) ht.2)

/-- The heights with fewer turns are outside. -/
theorem heights_lt {n : ℕ} {w v : ℝ} (hw : w ∈ Ioo (0 : ℝ) n) (hv : v ∈ Ioo (0 : ℝ) n)
    (h : w < v) : fallHeight n w < fallHeight n v ∧ returnHeight n v < returnHeight n w := by
  have hn : 0 < n := by exact_mod_cast hv.1.trans hv.2
  constructor
  · rw [← (strictMonoOn_bumpTurns hn).lt_iff_lt (Ioo_subset_Icc_self (fallHeight_spec hw).1)
      (Ioo_subset_Icc_self (fallHeight_spec hv).1), (fallHeight_spec hw).2, (fallHeight_spec hv).2]
    exact h
  · rw [← (strictAntiOn_bumpTurns hn).lt_iff_gt (Ioo_subset_Icc_self (returnHeight_spec hw).1)
      (Ioo_subset_Icc_self (returnHeight_spec hv).1), (returnHeight_spec hw).2,
      (returnHeight_spec hv).2]
    exact h

/-- The coordinates beside the radius `s`: the point `(t, e)` has the height `t`, and its angle
falls from `s` as `e` grows, to all smaller angles as `e` tends to one. -/
def besideRadius (s β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (s + Real.log (1 - p.2) / β, p.1)

/-- The second coordinate of the points at the angle `r`. -/
def besideHeight (s β r : ℝ) : ℝ :=
  1 - Real.exp (β * (r - s))

section Coordinates

variable {s β : ℝ} (hβ : 0 < β)
include hβ

/-- The angles and the second coordinates. -/
theorem besideRadius_fst_eq_iff {p : ℝ × ℝ} (hp : p.2 < 1) {r : ℝ} :
    (besideRadius s β p).1 = r ↔ p.2 = besideHeight s β r := by
  have h : 0 < 1 - p.2 := sub_pos.2 hp
  rw [besideRadius, besideHeight, ← eq_sub_iff_add_eq', div_eq_iff hβ.ne', mul_comm,
    ← Real.exp_eq_exp, Real.exp_log h]
  constructor <;> intro h <;> linarith

/-- Larger angles have smaller second coordinates. -/
theorem besideHeight_lt_iff {r r' : ℝ} : besideHeight s β r < besideHeight s β r' ↔ r' < r := by
  rw [besideHeight, besideHeight, sub_lt_sub_iff_left, Real.exp_lt_exp,
    mul_lt_mul_iff_right₀ hβ, sub_lt_sub_iff_right]

/-- The coordinates are positive local coordinates of the band. -/
theorem besideRadius_coordinates {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} (F : WindingFrame S d) {p : ℝ × ℝ} (h1 : |p.1| < 1)
    (h2 : p.2 < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (F.band F.μ ∘ besideRadius s β) p ∧
      0 < HS.bandArea (F.band F.μ ∘ besideRadius s β) (F.band F.μ (besideRadius s β p)) p := by
  have hc : 0 < 1 / (1 - p.2) / β := div_pos (one_div_pos.2 (sub_pos.2 h2)) hβ
  set c := 1 / (1 - p.2) / β with hcd
  have hlog : HasDerivAt (fun e => s + Real.log (1 - e) / β) (-c) p.2 :=
    (((((hasDerivAt_id' p.2).const_sub 1).log (sub_pos.2 h2).ne').div_const β).const_add
      s).congr_deriv (by rw [hcd]; ring)
  have hd : HasFDerivAt (besideRadius s β) ((-c • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    (hlog.comp_hasFDerivAt p hasFDerivAt_snd).prodMk hasFDerivAt_fst
  have hsm : ∀ᶠ y : ℝ × ℝ in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (besideRadius s β) y := by
    filter_upwards [(continuous_snd.tendsto p).eventually (Iio_mem_nhds h2)] with y hy
    exact (((contDiffAt_const.add (((contDiffAt_const.sub contDiffAt_snd).log
      (sub_pos.2 hy).ne').div_const β)).prodMk contDiffAt_fst)).contMDiffAt
  refine ⟨IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (by simp) BoundarylessManifold.isInteriorPoint hsm ?_)
      ((F.isBand F.μ).isLocalDiffeomorphAt _ h1), ?_⟩
  · rw [mfderiv_eq_fderiv, hd.fderiv]
    refine ⟨fun v w h => ?_, fun v => ⟨(v.2, -v.1 / c), ?_⟩⟩
    · exact Prod.ext (congrArg Prod.snd h)
        (mul_left_cancel₀ (neg_ne_zero.2 hc.ne') (congrArg Prod.fst h))
    · refine Prod.ext ?_ rfl
      show -c * (-v.1 / c) = v.1
      field_simp
  · set Γ : ℝ × ℝ → ℂ := fun r => chartAt ℂ (F.band F.μ (besideRadius s β p)) (F.band F.μ r)
    have hD : HasFDerivAt Γ (fderiv ℝ Γ (besideRadius s β p)) (besideRadius s β p) :=
      ((HS.contDiffAt_chart_band (F.isBand F.μ) (mem_chart_source ℂ _)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hpos := F.band_pos F.μ (besideRadius s β p) h1
    have hm := (((F.isBand F.μ).contMDiff (besideRadius s β p)).mdifferentiableAt (by simp)).mfderiv
    simp only [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ, chartAt_self_eq, mfld_simps] at hm
    rw [hm] at hpos
    rw [HS.bandArea, show (fun r => chartAt ℂ (F.band F.μ (besideRadius s β p))
      ((F.band F.μ ∘ besideRadius s β) r)) = Γ ∘ besideRadius s β from rfl, (hD.comp _ hd).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Isotopy.signedArea_map]
    refine mul_pos ?_ hpos
    show 0 < -c * 0 * 0 - 1 * (-c * 1)
    linarith

end Coordinates

/-- **Room beside the last radius.**  With no lower circle at the angles between `s₀ - 2 π` and the
radius `s₁`, there is none other than `s₁` in a slightly larger interval. -/
theorem exists_free_angles {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {d : ℕ}
    (F : WindingFrame S d) {s₁ : ℝ} (hs₁ : s₁ < F.s₀)
    (hfree : ∀ i, ∀ s ∈ Ioo (F.s₀ - 2 * π) s₁, s ∉ F.level F.μ i) :
    ∃ ε > 0, 2 * ε < F.s₀ - s₁ ∧ ∀ i, ∀ s ∈ Ioo (F.s₀ - 2 * π - ε) (s₁ + ε),
      s ∈ F.level F.μ i → s = s₁ := by
  have hoff : ∀ i, ∀ x ∉ F.level F.μ i, ∀ᶠ y in 𝓝 x, y ∉ F.level F.μ i := fun i x hx => by
    have hmem : ∀ y, F.band F.μ (y, 0) ∈ range (F.lower i) ↔ y ∈ F.level F.μ i := fun y =>
      (F.isRadial F.μ).mem_iff i (y, 0) (by simp)
    have hcl : IsClosed (range (F.lower i)) :=
      (isCompact_range (F.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed
    have hc : Continuous fun y : ℝ => F.band F.μ (y, 0) :=
      (F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)
    filter_upwards [hc.continuousAt.eventually (hcl.isOpen_compl.mem_nhds
      (mt (hmem x).1 hx))] with y hy h
    exact hy ((hmem y).2 h)
  have h₁ : ∀ᶠ y in 𝓝 s₁, ∀ i, y ∈ F.level F.μ i → y = s₁ := eventually_all.2 fun i => by
    by_cases h : s₁ ∈ F.level F.μ i
    · exact (F.isRadial F.μ).discrete i s₁ h
    · exact (hoff i s₁ h).mono fun y hy h' => absurd h' hy
  have h₂ : ∀ᶠ y in 𝓝 (F.s₀ - 2 * π), ∀ i, y ∉ F.level F.μ i := eventually_all.2 fun i =>
    hoff i _ fun h => F.level_ne i h (-2) (by push_cast; ring)
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff.1 h₁
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.eventually_nhds_iff.1 h₂
  refine ⟨min (min ε₁ ε₂) ((F.s₀ - s₁) / 3), by positivity [sub_pos.2 hs₁], ?_, ?_⟩
  · linarith [min_le_right (min ε₁ ε₂) ((F.s₀ - s₁) / 3)]
  · intro i s hs h
    have e₁ := (min_le_left (min ε₁ ε₂) ((F.s₀ - s₁) / 3)).trans (min_le_left _ _)
    have e₂ := (min_le_left (min ε₁ ε₂) ((F.s₀ - s₁) / 3)).trans (min_le_right _ _)
    rcases lt_or_ge s s₁ with hlt | hge
    · rcases lt_or_ge (F.s₀ - 2 * π) s with hlt' | hge'
      · exact absurd h (hfree i s ⟨hlt', hlt⟩)
      · refine absurd h (h₂ ?_ i)
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith⟩
    · refine h₁ ?_ i h
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [hs.2]⟩

/-- **The lens of a wound longitude.**  If no lower circle meets the band of the meridian between
the angles `s₀ - 2 π` and `s₁`, then the lower circle at `s₁` and the longitude that winds once
forth and back bound a lens, which holds all these angles at the height `1 / 2`. -/
theorem exists_lensWindow_wound {D : PointedDiagram} {F : WindingFrame D.Surface D.d}
    (hl : D.lower = F.lower) (hu : D.upper = F.wound (bumpShift 1)) {i₀ : Fin D.d} {s₁ : ℝ}
    (hs₁ : s₁ ∈ Ioo (F.s₀ - 2 * π) F.s₀) (hlev : s₁ ∈ F.level F.μ i₀)
    (hfree : ∀ i, ∀ s ∈ Ioo (F.s₀ - 2 * π) s₁, s ∉ F.level F.μ i) :
    ∃ (G : ℝ × ℝ → D.Surface) (lo hi ρ : ℝ) (h : ℝ → ℝ),
      IsLensWindow D G lo hi ρ (fallHeight 1 ((F.s₀ - s₁) / (2 * π)))
        (returnHeight 1 ((F.s₀ - s₁) / (2 * π))) h i₀ F.μ ∧
      (∀ t, G (t, 0) = F.band F.μ (s₁, t)) ∧
      ∀ r ∈ Ioo (F.s₀ - 2 * π) s₁, F.band F.μ (r, 1 / 2) ∈ G ''
        lensSet (fallHeight 1 ((F.s₀ - s₁) / (2 * π)))
          (returnHeight 1 ((F.s₀ - s₁) / (2 * π))) h := by
  have hπ := Real.two_pi_pos
  obtain ⟨ε, hε, hε', hlevel⟩ := exists_free_angles F hs₁.2 hfree
  obtain ⟨v, hv⟩ : ∃ v, v = (F.s₀ - s₁) / (2 * π) := ⟨_, rfl⟩
  have hvs : 2 * π * v = F.s₀ - s₁ := by rw [hv]; field_simp
  obtain ⟨w, hw⟩ : ∃ w, w = (F.s₀ - s₁ - ε) / (2 * π) := ⟨_, rfl⟩
  have hws : 2 * π * w = F.s₀ - s₁ - ε := by rw [hw]; field_simp
  have hv0 : v ∈ Ioo (0 : ℝ) (1 : ℕ) := by
    constructor <;> [nlinarith [hs₁.2]; (push_cast; nlinarith [hs₁.1])]
  have hw0 : w ∈ Ioo (0 : ℝ) (1 : ℕ) := by
    constructor <;> [nlinarith [hs₁.2]; (push_cast; nlinarith [hs₁.1])]
  have hwv : w < v := by nlinarith
  rw [← hv]
  obtain ⟨f1, f2⟩ := fallHeight_spec hv0
  obtain ⟨r1, r2⟩ := returnHeight_spec hv0
  obtain ⟨hlo, hhi⟩ := heights_lt hw0 hv0 hwv
  have hlo0 := (fallHeight_spec hw0).1.1
  have hhi0 := (returnHeight_spec hw0).1.2
  have hβ : 0 < Real.log 2 / ε := div_pos (Real.log_pos one_lt_two) hε
  set β := Real.log 2 / ε with hβd
  set ρ := besideHeight s₁ β (F.s₀ - 2 * π - ε) with hρ
  -- the angle of the longitude
  have hang : ∀ t, F.s₀ + bumpShift 1 t = F.s₀ - 2 * π * bumpTurns 1 t := fun t => by
    rw [bumpShift, ← sub_eq_add_neg]
  have hone : besideHeight s₁ β (s₁ + ε) = -1 := by
    rw [besideHeight, add_sub_cancel_left, hβd, div_mul_cancel₀ _ hε.ne', Real.exp_log two_pos]
    norm_num
  have hzero : besideHeight s₁ β s₁ = 0 := by simp [besideHeight]
  have hρ1 : ρ < 1 := sub_lt_self _ (Real.exp_pos _)
  have haxis : ∀ t, besideRadius s₁ β (t, 0) = (s₁, t) := fun t => by simp [besideRadius]
  have hgraph : ∀ t r, besideRadius s₁ β (t, besideHeight s₁ β r) = (r, t) := fun t r =>
    Prod.ext ((besideRadius_fst_eq_iff hβ (sub_lt_self _ (Real.exp_pos _))).2 rfl) rfl
  -- the angles in the window
  have hwin : ∀ p : ℝ × ℝ, p.2 ∈ Ioo (-ρ) ρ → p.2 < 1 ∧
      (besideRadius s₁ β p).1 ∈ Ioo (F.s₀ - 2 * π - ε) (s₁ + ε) := fun p hp => by
    have h1 := hp.2.trans hρ1
    have h2 := (besideRadius_fst_eq_iff hβ (s := s₁) h1).1 rfl
    refine ⟨h1, (besideHeight_lt_iff hβ (s := s₁)).1 (h2 ▸ hp.2),
      (besideHeight_lt_iff hβ (s := s₁)).1 ?_⟩
    rw [hone, ← h2]
    linarith [hp.1]
  have hband : ∀ t ∈ Ioo (fallHeight 1 w) (returnHeight 1 w), |t| < 1 := fun t ht =>
    abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem : ∀ t ∈ Icc (fallHeight 1 v) (returnHeight 1 v),
      t ∈ Ioo (fallHeight 1 w) (returnHeight 1 w) := fun t ht =>
    ⟨hlo.trans_le ht.1, ht.2.trans_lt hhi⟩
  have hturn : ∀ k : ℤ, -(2 * π) < k * (2 * π) → k * (2 * π) < 2 * π → k = 0 := fun k h1 h2 => by
    have h3 : (-1 : ℝ) < k := by nlinarith
    have h4 : (k : ℝ) < 1 := by nlinarith
    have h5 : -1 < k := by exact_mod_cast h3
    have h6 : k < 1 := by exact_mod_cast h4
    omega
  have hderiv : ∀ t, HasDerivAt (fun t => besideHeight s₁ β (F.s₀ + bumpShift 1 t))
      (Real.exp (β * (F.s₀ + bumpShift 1 t - s₁)) * β * (2 * π) * deriv (bumpTurns 1) t) t :=
    fun t => by
    have h1 := ((isShift_bumpShift 1).contDiff.differentiable (by simp) t).hasDerivAt
    rw [deriv_bumpShift] at h1
    exact (((((h1.const_add F.s₀).sub_const s₁).const_mul β).exp).const_sub 1).congr_deriv
      (by ring)
  refine ⟨F.band F.μ ∘ besideRadius s₁ β, fallHeight 1 w, returnHeight 1 w, ρ,
    fun t => besideHeight s₁ β (F.s₀ + bumpShift 1 t),
    { loc := fun p hp => (besideRadius_coordinates hβ F (hband _ hp.1) (hwin p hp.2).1).1
      inj := fun p hp q hq h => ?_
      pos := fun p hp => (besideRadius_coordinates hβ F (hband _ hp.1) (hwin p hp.2).1).2
      lo_lt := hlo
      lt := f1.2.trans r1.1
      lt_hi := hhi
      smooth := ?_
      zero_left := ?_
      zero_right := ?_
      rise := ?_
      fall := ?_
      sign := fun t ht => ?_
      small := fun t ht => ?_
      lower := fun p hp => ?_
      upper := fun p hp => ?_
      axis := fun t ht => ?_
      graph := fun t ht => ?_ }, fun t => congrArg _ (haxis t), fun r hr => ?_⟩
  · obtain ⟨e, k, hk⟩ := (F.isBand F.μ).injective _ _ (hband _ hp.1) (hband _ hq.1) h
    obtain ⟨hp1, hp2⟩ := hwin p hp.2
    obtain ⟨hq1, hq2⟩ := hwin q hq.2
    obtain rfl := hturn k (by linarith [hp2.1, hq2.2]) (by linarith [hp2.2, hq2.1])
    rw [Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact Prod.ext e (((besideRadius_fst_eq_iff hβ hp1).1 hk).trans
      ((besideRadius_fst_eq_iff hβ hq1).1 rfl).symm)
  · exact contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul
      ((contDiff_const.add (isShift_bumpShift 1).contDiff).sub contDiff_const)))
  · rw [hang, f2, hvs, sub_sub_cancel, hzero]
  · rw [hang, r2, hvs, sub_sub_cancel, hzero]
  · rw [(hderiv _).deriv]
    have := deriv_bumpTurns_pos one_pos f1
    positivity
  · rw [(hderiv _).deriv]
    exact mul_neg_of_pos_of_neg (by positivity) (deriv_bumpTurns_neg one_pos r1)
  · rw [← hzero, besideHeight_lt_iff hβ, hang]
    nlinarith [lt_bumpTurns hv0 ht]
  · rw [hρ, besideHeight_lt_iff hβ, hang]
    have := (bumpTurns_mem 1 t).2
    push_cast at this
    nlinarith
  · obtain ⟨hp1, hp2⟩ := hwin p hp.2
    have hiff := fun i => (F.isRadial F.μ).mem_iff i (besideRadius s₁ β p) (hband _ hp.1)
    rw [hl, ← hzero, ← besideRadius_fst_eq_iff hβ hp1]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hlevel i _ hp2 ((hiff i).1 hi)
    · exact fun h => mem_iUnion.2 ⟨i₀, (hiff i₀).2 (by rwa [h])⟩
  · obtain ⟨hp1, hp2⟩ := hwin p hp.2
    have h1 := lt_bumpTurns hw0 hp.1
    have h2 := (bumpTurns_mem 1 p.1).2
    push_cast at h2
    rw [hu, ← besideRadius_fst_eq_iff hβ hp1]
    refine (F.band_mem_wound_iff (isShift_bumpShift 1) (hband _ hp.1)).trans
      ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨0, by rwa [Int.cast_zero, zero_mul, add_zero]⟩⟩
    have hk' : (besideRadius s₁ β p).1 - (F.s₀ - 2 * π * bumpTurns 1 p.1) = k * (2 * π) := by
      rw [hk, ← hang]
      exact add_sub_cancel_left _ _
    obtain rfl := hturn k (by nlinarith [hp2.1]) (by nlinarith [hp2.2])
    rwa [Int.cast_zero, zero_mul, add_zero] at hk
  · show F.band F.μ (besideRadius s₁ β (t, 0)) ∈ _
    rw [haxis, hl]
    exact ((F.isRadial F.μ).mem_iff i₀ _ (hband t (hmem t ht))).2 hlev
  · show F.band F.μ (besideRadius s₁ β (t, _)) ∈ _
    rw [hgraph, hu]
    exact ⟨Circle.exp t, F.wound_self_exp _ (hband t (hmem t ht))⟩
  · refine ⟨(1 / 2, besideHeight s₁ β r), ⟨⟨f1.2, r1.1⟩, ?_, ?_⟩, congrArg _ (hgraph _ _)⟩
    · exact hzero ▸ (besideHeight_lt_iff hβ).2 hr.2
    · refine (besideHeight_lt_iff hβ).2 ?_
      rw [hang, bumpTurns_half]
      push_cast
      linarith [hr.1]

end FurtherProofs.ContactClass

end
