/-
The points of a piece are joined below the next level of a sheet of class zero to a part of the
edge.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CutGermFar
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.NullSheetChild

/-!
# Down the turns of a sheet to the edge

A sheet of class zero turns with a continuous function.  When the children have points of `R₋` and
the turns do not rise from `R₋` to a part of the edge, every point is joined to that part below each
level just above the point.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_joinedIn_edge_of_turns`
-/

noncomputable section

open Set Filter Function Topology Real Canon Canon.Sutured Canon.Sutured.Piece
open FarFloer.FibredDetection
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- Low points of a piece are joined in it to the edge with a small change of a given function. -/
theorem exists_joinedIn_edge {E : Type*} [PseudoMetricSpace E] (P : Piece N) {F : N → E}
    (hF : Continuous F) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ κ > (0 : ℝ), ∀ z ∈ P.side, P.height z < κ →
      ∃ y ∈ P.edge, JoinedIn {w | w ∈ P.side ∧ dist (F w) (F z) < ζ} z y := by
  obtain ⟨ε, r, c, U, hε, hU, hEU, -, hrm, -, hc, -, hct, hcr⟩ := exists_collar P
  have : CompactSpace P.edge := isCompact_iff_compactSpace.1 P.isCompact_edge
  -- along the short fibres of the collar
  have hg : ∀ y : P.edge, ContinuousAt (fun q : ℝ × P.edge => c (q.2, q.1)) (0, y) := fun y => by
    have h1 : ContinuousOn (fun q : ℝ × P.edge => c (q.2, q.1)) (Ioo (-ε) ε ×ˢ univ) :=
      hc.comp (by fun_prop) fun q hq => ⟨q.2.2, hq.1⟩
    exact h1.continuousAt (prod_mem_nhds (Ioo_mem_nhds (by linarith) hε) univ_mem)
  obtain ⟨κ₁, hκ₁, h₁⟩ : ∃ κ > (0 : ℝ), ∀ y : P.edge, ∀ τ, |τ| < κ → ∀ τ', |τ'| < κ →
      dist (F (c (y, τ))) (F (c (y, τ'))) < ζ := by
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ∀ y ∈ (univ : Set P.edge),
        dist (F (c (y, p.1))) (F (c (y, p.2))) < ζ := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      have h3 : ContinuousAt (fun q : (ℝ × ℝ) × P.edge =>
          dist (F (c (q.2, q.1.1))) (F (c (q.2, q.1.2)))) ((0, 0), y) := by
        refine Tendsto.dist (hF.continuousAt.comp ?_) (hF.continuousAt.comp ?_)
        · exact ContinuousAt.comp (x := ((0, 0), y))
            (f := fun q : (ℝ × ℝ) × P.edge => (q.1.1, q.2)) (hg y) (by fun_prop)
        · exact ContinuousAt.comp (x := ((0, 0), y))
            (f := fun q : (ℝ × ℝ) × P.edge => (q.1.2, q.2)) (hg y) (by fun_prop)
      exact h3.eventually_lt continuousAt_const (by simpa using hζ)
    obtain ⟨κ, hκ, h⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨κ, hκ, fun y τ hτ τ' hτ' => h (y := (τ, τ'))
      (by simpa [Prod.dist_eq] using ⟨hτ, hτ'⟩) y (mem_univ y)⟩
  -- low points lie in the collar
  obtain ⟨κ₂, hκ₂, h₂⟩ := (P.isCompact_side.diff hU).exists_forall_le' (a := 0)
    P.continuous_height.continuousOn fun x hx =>
      lt_of_le_of_ne (show 0 ≤ P.height x from hx.1) fun h => hx.2 (hEU h.symm)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun z hz hzκ => ?_⟩
  obtain ⟨h3, h4⟩ := lt_min_iff.1 hzκ
  have hzU : z ∈ U := by
    by_contra h
    exact (h₂ z ⟨hz, h⟩).not_gt h4
  have hz0 : 0 ≤ P.height z := hz
  obtain ⟨h5, h6⟩ := hcr z hzU
  have hmem : ∀ s ∈ I, (1 - s) * P.height z ∈ Icc 0 (P.height z) := fun s hs =>
    ⟨mul_nonneg (by linarith [hs.2]) hz0, by nlinarith [hs.1]⟩
  have hioo : ∀ s ∈ I, (1 - s) * P.height z ∈ Ioo (-ε) ε := fun s hs =>
    ⟨by linarith [(hmem s hs).1], (hmem s hs).2.trans_lt h5.2⟩
  refine ⟨c (r z, 0), ((hct _ (hrm hzU) 0 ⟨by linarith, hε⟩).1 : P.height _ = 0),
    JoinedIn.ofLine (f := fun s => c (r z, (1 - s) * P.height z)) ?_ (by simpa using h6)
      (by simp) ?_⟩
  · exact hc.comp (by fun_prop) fun s hs => ⟨hrm hzU, hioo s hs⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, ?_⟩
    · show 0 ≤ P.height _
      rw [(hct _ (hrm hzU) _ (hioo s hs)).1]
      exact (hmem s hs).1
    · have h7 := h₁ ⟨r z, hrm hzU⟩ ((1 - s) * P.height z)
        (by rw [abs_of_nonneg (hmem s hs).1]; exact (hmem s hs).2.trans_lt h3) (P.height z)
        (by rwa [abs_of_nonneg hz0])
      simpa only [h6] using h7

/-- The points of a piece are joined close by to points off its edge. -/
theorem exists_joinedIn_openSide (P : Piece N) {W : Set N} (hW : IsOpen W) {x : N}
    (hx : x ∈ P.side) (hxW : x ∈ W) : ∃ y, 0 < P.height y ∧ JoinedIn (P.side ∩ W) x y := by
  rcases (show 0 ≤ P.height x from hx).lt_or_eq with h | h
  · exact ⟨x, h, JoinedIn.refl ⟨hx, hxW⟩⟩
  obtain ⟨ε, r, c, U, hε, -, -, -, -, -, hc, hc0, hct, -⟩ := exists_collar P
  have hxe : x ∈ P.edge := h.symm
  have hcx : ContinuousOn (fun τ => c (x, τ)) (Ioo (-ε) ε) :=
    hc.comp (by fun_prop) fun τ hτ => ⟨hxe, hτ⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), c (x, τ) ∈ W :=
    (hcx.continuousAt (Ioo_mem_nhds h0.1 h0.2)).eventually
      (hW.mem_nhds (by simpa only [hc0 x hxe] using hxW))
  obtain ⟨η, hη, hηW⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨τ, hτ, hτm⟩ := exists_between (lt_min hε hη)
  obtain ⟨hτε, hτη⟩ := lt_min_iff.1 hτm
  have hmem : ∀ s ∈ I, s * τ ∈ Icc 0 τ := fun s hs =>
    ⟨mul_nonneg hs.1 hτ.le, mul_le_of_le_one_left hτ.le hs.2⟩
  have hioo : ∀ s ∈ I, s * τ ∈ Ioo (-ε) ε := fun s hs =>
    ⟨by linarith [(hmem s hs).1], (hmem s hs).2.trans_lt hτε⟩
  refine ⟨c (x, τ), (hct x hxe τ ⟨by linarith, hτε⟩).1.symm ▸ hτ,
    JoinedIn.ofLine (f := fun s => c (x, s * τ)) ?_ (by simpa using hc0 x hxe) (by simp) ?_⟩
  · exact hcx.comp (by fun_prop) hioo
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, hηW ?_⟩
    · show 0 ≤ P.height _
      rw [(hct x hxe _ (hioo s hs)).1]
      exact (hmem s hs).1
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg (hmem s hs).1]
      exact (hmem s hs).2.trans_lt hτη

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Just below a level of the turns the sheet is near. -/
private theorem cutGauge_le_of_turns {t : N → ℝ}
    (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x) {x : N} (hx : 0 ≤ P.height x)
    (k : ℤ) : cutGauge φ x ≤ (2 * π * (t x - k)) ^ 2 := by
  obtain ⟨hre, him⟩ := re_im_of_turns ht hx k
  have h1 := one_sub_sq_div_two_le_cos (x := 2 * π * (t x - k))
  have h2 := sin_sq_add_cos_sq (2 * π * (t x - k))
  rw [cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him, Complex.one_re,
    Complex.one_im]
  nlinarith

/-- **Down the turns to the edge.**  If the children have points of `R₋` and the turns do not rise
from `R₋` to a part of the edge, every point is joined to that part below each level above the point
and below each line just above a level. -/
theorem exists_joinedIn_edge_of_turns (hφ : P.IsSheet φ) {t : N → ℝ} (htc : Continuous t)
    (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x) {K : Set N}
    (hK : ∀ y ∈ P.edge, P.sign y < 0 → ∃ w ∈ K, JoinedIn {z | z ∈ P.side ∧ t z ≤ t y} y w)
    (hne : ∀ P', P.IsChild φ P' → ∃ y ∈ P'.edge, P'.sign y < 0) :
    ∃ a₀ > (0 : ℝ), ∀ a ∈ Ico 0 a₀, ∀ k : ℤ, ∀ x ∈ P.side, t x < k + a →
      ∃ w ∈ K, JoinedIn {z | z ∈ P.side ∧ t z < k + a} x w := by
  have hπ := pi_pos
  obtain ⟨e, he, hbelow⟩ := exists_joinedIn_below hφ htc ht
  obtain ⟨m, hm, δ₀, hδ₀, hfar⟩ := exists_joinedIn_cutGerm_far hφ
  obtain ⟨a₀, ha₀, ha₀4, ha₀e⟩ : ∃ a₀ > (0 : ℝ), a₀ < 1 / 4 ∧ 2 * π * a₀ ≤ e := by
    refine ⟨min (1 / 8) (e / (2 * π)), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have := min_le_right (1 / 8) (e / (2 * π))
    rwa [le_div_iff₀ two_pi_pos, mul_comm] at this
  have hbelow : ∀ a ∈ Ioc 0 a₀, ∀ (k : ℤ) (x : N), 0 < P.height x → (k : ℝ) ≤ t x → t x < k + a →
      ∃ y, t y < k ∧ JoinedIn {z | 0 < P.height z ∧ t z < k + a} x y := fun a ha =>
    hbelow a ⟨ha.1, ha.2.trans_lt ha₀4⟩ ((sin_le (mul_pos two_pi_pos ha.1).le).trans
      ((mul_le_mul_of_nonneg_left ha.2 two_pi_pos.le).trans ha₀e))
  have hs0 : 0 < sin (2 * π * a₀) := sin_pos_of_pos_of_lt_pi (mul_pos two_pi_pos ha₀)
    (by nlinarith)
  obtain ⟨b₀, hb₀, hhigh₀⟩ := exists_im_mem_of_le_height hφ hm hs0
  -- to the edge with a small change of the turns
  obtain ⟨ζ, hζ, hζm, hζ2⟩ : ∃ ζ > (0 : ℝ), ζ < m ∧ (2 * π * ζ) ^ 2 < m := by
    refine ⟨min (m / 2) (√m / (4 * π)), by positivity,
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    have h1 := min_le_right (m / 2) (√m / (4 * π))
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 < min (m / 2) (√m / (4 * π)) := by positivity
    have h3 := sq_sqrt hm.le
    have h4 : 0 < √m := sqrt_pos.2 hm
    have h5 : 0 < 2 * π * min (m / 2) (√m / (4 * π)) := by positivity
    nlinarith
  obtain ⟨κ, hκ, hedge⟩ := exists_joinedIn_edge P (htc.prodMk P.continuous_sign) hζ
  set U := {z | ∃ k : ℤ, t z ∈ Ioo (k : ℝ) (k + 1) ∧
    ∃ w ∈ K, JoinedIn {v | v ∈ P.side ∧ t v < k + 1} z w}
  have hJ := exists_joinedIn_of_turns (U := U) htc ha₀ (by linarith)
    (hbelow a₀ ⟨ha₀, le_rfl⟩) fun k x hx h1 h2 => by
      obtain ⟨y, hy, hxy⟩ := exists_joinedIn_cutGerm_of_children hφ hne hδ₀
        (mem_cutInterior_of_turns ht hx h1 h2)
      obtain ⟨z, hyz, hz, hz'⟩ := hfar δ₀ ⟨hδ₀, le_rfl⟩ (min b₀ (m * κ)) (by positivity) y hy
      have hxz := hxy.trans (hyz.mono (cutGerm_subset_cutInterior δ₀))
      have hk : ∀ u, t (hxz.somePath u) ∈ Ioo (k : ℝ) (k + 1) :=
        mem_Ioo_of_path_cutInterior htc ht _ hxz.somePath_mem ⟨h1, h2⟩
      have hzk : t z ∈ Ioo (k : ℝ) (k + 1) := by simpa using hk 1
      refine ⟨z, ?_, hxz.somePath, fun u => ⟨(hxz.somePath_mem u).1, (hk u).2⟩⟩
      have hzc := hyz.target_mem
      have hz0 := hxz.target_mem.1
      rcases hz' with hz' | ⟨hz', hz''⟩
      · obtain ⟨h3, h4⟩ := hhigh₀ z ⟨hzc.1.1, hz.trans_le (min_le_left _ _)⟩ hzc.2.le hz'
        exact .inr (lt_add_of_mem_collarAbove ht ⟨ha₀, ha₀4⟩ ⟨hz0, h3, h4⟩ hzk)
      · have h3 : P.height z < κ := lt_of_mul_lt_mul_left
          ((mul_le_mul_of_nonneg_right hz'' hz0.le).trans_lt (hz.trans_le (min_le_right _ _))) hm.le
        obtain ⟨y', hy', hzy⟩ := hedge z hz0.le h3
        have h4 : ∀ {v}, dist (t v, P.sign v) (t z, P.sign z) < ζ →
            |t v - t z| < ζ ∧ |P.sign v - P.sign z| < ζ := fun h => by
          rwa [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
        have h5 := (abs_lt.1 (h4 hzy.target_mem.2).2).2
        have h6 : JoinedIn {v | v ∈ P.side ∧ t v < k + 1} z y' := hzy.mono fun v hv => by
          refine ⟨hv.1, ?_⟩
          by_contra! hle
          have h7 := cutGauge_le_of_turns ht hz0.le (k + 1)
          have h8 := (abs_lt.1 (h4 hv.2).1).2
          push_cast at h7
          have h9 : |2 * π * (t z - (k + 1))| ≤ |2 * π * ζ| := by
            rw [abs_mul (2 * π), abs_mul (2 * π), abs_of_pos hζ,
              abs_of_nonpos (a := t z - (k + 1)) (by linarith [hzk.2])]
            exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          linarith [sq_le_sq.2 h9]
        obtain ⟨w, hw, hyw⟩ := hK y' hy' (by linarith)
        exact .inl ⟨k, hzk, w, hw, h6.trans (hyw.mono fun v hv =>
          ⟨hv.1, hv.2.trans_lt h6.target_mem.2⟩)⟩
  -- below a level
  have hlow : ∀ {a : ℝ}, 0 ≤ a → ∀ k : ℤ, ∀ x, 0 < P.height x → t x < k →
      ∃ w ∈ K, JoinedIn {z | z ∈ P.side ∧ t z < k + a} x w := fun {a} ha k x hx hxk => by
    obtain ⟨z, ⟨i, hi, w, hw, hzw⟩, hxz⟩ := hJ k x hx hxk
    have hik : (i : ℝ) + 1 ≤ k := by
      exact_mod_cast Int.add_one_le_iff.2 (Int.cast_lt.1 (hi.1.trans hxz.target_mem.2))
    refine ⟨w, hw, JoinedIn.trans (hxz.mono ?_) (hzw.mono ?_)⟩
    · exact fun v hv => ⟨hv.1.le, by linarith [hv.2]⟩
    · exact fun v hv => ⟨hv.1, by linarith [hv.2]⟩
  refine ⟨a₀, ha₀, fun a ha k x hx hxk => ?_⟩
  obtain ⟨y, hy, hxy⟩ := exists_joinedIn_openSide P (isOpen_lt htc continuous_const) hx hxk
  have hyk : t y < k + a := hxy.target_mem.2
  rcases lt_or_ge (t y) k with h | h
  · obtain ⟨w, hw, hyw⟩ := hlow ha.1 k y hy h
    exact ⟨w, hw, hxy.trans hyw⟩
  · obtain ⟨z, hz, hyz⟩ := hbelow a ⟨by linarith, ha.2.le⟩ k y hy h hyk
    obtain ⟨w, hw, hzw⟩ := hlow ha.1 k z hyz.target_mem.1 hz
    exact ⟨w, hw, hxy.trans (JoinedIn.trans (hyz.mono fun v hv => ⟨hv.1.le, hv.2⟩) hzw)⟩

end FurtherTheorems.ZeroSurgery

end
