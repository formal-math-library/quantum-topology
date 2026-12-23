/-
The germs of a closed manifold cut along a level from the collars of the level.
-/
import Canon.KnotFloer.Proofs.Fibred.CutGermChildren
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.LevelGerm

/-!
# The germs of a closed manifold cut along a level

A closed manifold is a piece without edge.  If both collars of the level `1` of a map to the circle
are onto in the complement of the level, the germs of the rounded cut along the level are onto.

## Main results

* `FurtherTheorems.ZeroSurgery.isGermOnto_of_collars`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open FarFloer.FibredDetection
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N]

/-- Near the edge without sutures of a compact side the germ is the part where another function
with the signs of the suture function on the edge is negative. -/
theorem eventually_sideGerm_eq {h s σ : N → ℝ} (hh : Continuous h) (hs : Continuous s)
    (hσ : Continuous σ) (hc : IsCompact {x | 0 ≤ h x})
    (hsσ : ∀ x, h x = 0 → (s x < 0 ∧ σ x < 0) ∨ (0 < s x ∧ 0 < σ x)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), sideGerm h s η = {x | h x ∈ Ioo 0 η ∧ σ x < 0} := by
  set O : Set N := {x | s x < 0 ∧ σ x < 0} ∪ {x | 0 < s x ∧ 0 < σ x}
  have hO : IsOpen O :=
    ((isOpen_lt hs continuous_const).inter (isOpen_lt hσ continuous_const)).union
      ((isOpen_lt continuous_const hs).inter (isOpen_lt continuous_const hσ))
  obtain ⟨e, he, heO⟩ := exists_pos_subset hO hc hh fun x hx hx0 =>
    hsσ x (le_antisymm hx0 hx)
  have hK : IsCompact {x | 0 ≤ h x ∧ h x ≤ e} :=
    hc.of_isClosed_subset ((isClosed_le continuous_const hh).inter
      (isClosed_le hh continuous_const)) fun x hx => hx.1
  obtain ⟨m, hm, hmK⟩ : ∃ m > (0 : ℝ), ∀ x, 0 ≤ h x → h x ≤ e → m ≤ |s x| := by
    rcases {x | 0 ≤ h x ∧ h x ≤ e}.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun x h1 h2 => (h0.le ⟨h1, h2⟩).elim⟩
    obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hs.abs.continuousOn
    refine ⟨|s z|, abs_pos.2 ?_, fun x h1 h2 => hmin ⟨h1, h2⟩⟩
    rcases heO z hz.1 hz.2 with h' | h'
    exacts [h'.1.ne, h'.1.ne']
  filter_upwards [Ioo_mem_nhdsGT (lt_min he hm)] with η hη
  ext x
  have hηe : η < e := hη.2.trans_le (min_le_left _ _)
  have hηm : η < m := hη.2.trans_le (min_le_right _ _)
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rcases heO x h1.le (h2.trans hηe).le with h' | h'
    · exact h'.2
    · have := hmK x h1.le (h2.trans hηe).le
      rw [abs_of_pos h'.1] at this
      linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, ?_⟩
    rcases heO x h1.le (h2.trans hηe).le with h' | h'
    · exact h'.1.trans hη.1
    · exact absurd h3 h'.2.not_gt

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] {P Q : Piece N} {φ : N → ℂ} {ε : ℝ}

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [SigmaCompactSpace N] in
/-- The gauge of the cut at a point of the circle. -/
theorem cutGauge_eq_of_eq_exp {h : N → Circle} (hφh : ∀ x, φ x = h x) {x : N} {t : ℝ}
    (ht : h x = Circle.exp t) : cutGauge φ x = 2 - 2 * Real.cos t ∧ (φ x).im = Real.sin t := by
  have h1 : φ x = Complex.exp (t * Complex.I) := by rw [hφh, ht, Circle.coe_exp]
  rw [cutGauge, h1, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  refine ⟨?_, rfl⟩
  simp only [Complex.one_re, Complex.one_im]
  linear_combination Real.sin_sq_add_cos_sq t

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The suture function of the cuts has no zeros at low levels. -/
theorem cutSign_ne_zero (hq : ∀ x, 1 / 4 ≤ P.height x) (hs : ∀ x, P.sign x = 0) {h : N → Circle}
    (hφh : ∀ x, φ x = h x) {x : N} (h0 : 0 < cutGauge φ x * P.height x)
    (h1 : cutGauge φ x * P.height x < 1) : P.cutSign φ x ≠ 0 := by
  intro hx
  obtain ⟨hg, him⟩ := cutGauge_eq_of_eq_exp hφh (Circle.exp_arg (h x)).symm
  rw [cutSign, hs, mul_zero, zero_sub, neg_eq_zero,
    mul_eq_zero_iff_left (by linarith [hq x]), him] at hx
  rw [hg] at h0 h1
  rcases Real.sin_eq_zero_iff_cos_eq.1 hx with h2 | h2 <;> rw [h2] at h0 h1 <;>
    linarith [hq x]

/-- The germ on one side of the level, just above the cut. -/
private theorem eventually_isGroupoidOnto_levelGerm_of_collar (hφ : P.IsSheet φ)
    (hq : ∀ x, 1 / 4 ≤ P.height x) (hs : ∀ x, P.sign x = 0) (hε : P.IsAdmissibleWidth φ ε)
    (hε1 : ε < 1) (h : C(N, Circle)) (hφh : ∀ x, φ x = h x) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (hcol : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsGroupoidOnto {x | ∃ t ∈ Ioo 0 δ, h x = Circle.exp (κ * t)} {x | h x ≠ 1}) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsGroupoidOnto
      {x | cutGauge φ x * P.height x ∈ Ioo ε (ε + η) ∧ κ * P.cutSign φ x < 0}
      {x | ε < cutGauge φ x * P.height x} := by
  set G : N → ℝ := fun x => cutGauge φ x * P.height x
  have hG : Continuous G := (contMDiff_cutGauge_mul_height hφ).continuous
  have hpos : ∀ x, 0 < P.height x := fun x => lt_of_lt_of_le (by norm_num) (hq x)
  have hκκ : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have hS : ∀ x, P.cutSign φ x = -(P.height x * (φ x).im) := fun x => by simp [cutSign, hs]
  have harg : ∀ x, h x = Circle.exp (Complex.arg (h x)) := fun x => (Circle.exp_arg _).symm
  have hV : cutInterior P φ = {x | h x ≠ 1} := by
    ext x
    refine ⟨fun hx h1 => hx.2 (by rw [hφh, h1, Circle.coe_one]),
      fun hx => ⟨hpos x, fun h1 => hx ?_⟩⟩
    exact Subtype.ext ((hφh x).symm.trans h1)
  have hVG : {x | h x ≠ 1} = {x | 0 < G x} := hV.symm.trans cutInterior_eq
  have hS0 := fun x => cutSign_ne_zero (P := P) (x := x) hq hs hφh
  -- the flow from level to level
  have hflow : ∀ a > 0, HasLevelFlow G {x | κ * P.cutSign φ x < 0} ε a := by
    intro a ha
    obtain ⟨η₀, hη₀, Φ, hΦ, h0, hΦG⟩ := exists_levelFlow hφ hε ha
    refine ⟨min η₀ ((1 - ε) / 2), lt_min hη₀ (by linarith), Φ, hΦ, h0, fun x r hx hr => ?_⟩
    have h1 : min η₀ ((1 - ε) / 2) ≤ η₀ := min_le_left _ _
    have h2 : min η₀ ((1 - ε) / 2) ≤ (1 - ε) / 2 := min_le_right _ _
    obtain ⟨e1, e2⟩ := hΦG x r ⟨hx.1, hx.2.trans (by linarith)⟩ ⟨hr.1, hr.2.trans (by linarith)⟩
    refine ⟨e1, ?_⟩
    rcases hκ with rfl | rfl
    · simpa using e2
    have h3 := hS0 x (ha.trans_le hx.1) (hx.2.trans_lt (by linarith))
    have h4 := hS0 (Φ r x) ((ha.trans_le hr.1).trans_eq e1.symm)
      (e1.trans_lt (hr.2.trans_lt (by linarith)))
    have h5 : ∀ {s : ℝ}, s ≠ 0 → (-1 * s < 0 ↔ ¬ s < 0) := fun {s} hs0 => by
      rw [neg_one_mul, neg_lt_zero, not_lt]
      exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' hs0.symm⟩
    exact (h5 h4).trans ((not_congr e2).trans (h5 h3).symm)
  -- the heights are bounded
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, P.height x ≤ M := by
    obtain ⟨M, hM⟩ := P.isCompact_side.bddAbove_image P.continuous_height.continuousOn
    exact ⟨M, fun x => hM ⟨x, (hpos x).le, rfl⟩⟩
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ^ 2 * M < ε := by
    have h1 : Continuous fun δ : ℝ => δ ^ 2 * M := by fun_prop
    exact (h1.continuousAt.eventually_lt continuousAt_const (by simpa using hε.1)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ, ⟨hδ, hδM⟩, hδπ⟩ := ((hcol.and hsmall).and
    (Ioo_mem_nhdsGT Real.pi_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 π)).exists
  rw [hVG] at hδ
  have hε' := isGroupoidEquiv_levelSup hφ hε
  rw [hV, hVG] at hε'
  have hcosδ : Real.cos δ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδπ.2.le hδπ.1
  refine eventually_isGroupoidOnto_levelGerm hG hflow hε' hδ ?_
    (a := (1 - Real.cos δ) / 4) (by linarith) ?_
  · rintro x ⟨t, ht, hx⟩
    obtain ⟨hg, him⟩ := cutGauge_eq_of_eq_exp hφh hx
    have hκt : Real.cos (κ * t) = Real.cos t ∧ Real.sin (κ * t) = κ * Real.sin t := by
      rcases hκ with rfl | rfl <;> simp
    rw [hκt.1] at hg
    rw [hκt.2] at him
    refine ⟨?_, ?_⟩
    · show cutGauge φ x * P.height x ≤ ε
      have h1 : cutGauge φ x ≤ δ ^ 2 := by
        rw [hg]
        nlinarith [Real.one_sub_sq_div_two_le_cos (x := t), ht.1, ht.2]
      exact (mul_le_mul h1 (hM x) (hpos x).le (sq_nonneg δ)).trans hδM.le
    · show κ * P.cutSign φ x < 0
      rw [hS, him, show κ * -(P.height x * (κ * Real.sin t)) = -(κ * κ * (P.height x * Real.sin t))
        by ring, hκκ, one_mul, neg_lt_zero]
      exact mul_pos (hpos x) (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hδπ.2))
  · intro x (hx : κ * P.cutSign φ x < 0) h0 (h1 : cutGauge φ x * P.height x ≤ _)
    obtain ⟨hg, him⟩ := cutGauge_eq_of_eq_exp hφh (harg x)
    set θ := Complex.arg (h x)
    have hκt : Real.cos (κ * θ) = Real.cos θ ∧ Real.sin (κ * θ) = κ * Real.sin θ := by
      rcases hκ with rfl | rfl <;> simp
    have hθ : |κ * θ| ≤ π := by
      have := Complex.abs_arg_le_pi (h x)
      rcases hκ with rfl | rfl <;> simpa using this
    have hsin : 0 < Real.sin (κ * θ) := by
      rw [hS, him] at hx
      rw [hκt.2]
      by_contra hc
      nlinarith [hpos x, mul_nonneg (hpos x).le (sub_nonneg.2 (not_lt.1 hc))]
    have ht0 : 0 < κ * θ := by
      by_contra hc
      exact hsin.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hc) (abs_le.1 hθ).1)
    refine ⟨κ * θ, ⟨ht0, ?_⟩, ?_⟩
    · by_contra hc
      have h2 := Real.cos_le_cos_of_nonneg_of_le_pi hδπ.1.le (abs_le.1 hθ).2 (not_lt.1 hc)
      rw [hκt.1] at h2
      rw [hg] at h1
      nlinarith [hq x]
    · rw [← mul_assoc, hκκ, one_mul]
      exact harg x

/-- **The germs of a closed manifold cut along a level** are onto if the collars of the level are
onto in its complement. -/
theorem isGermOnto_of_collars (hφ : P.IsSheet φ) (hq : ∀ x, 1 / 4 ≤ P.height x)
    (hs : ∀ x, P.sign x = 0) (hε : P.IsAdmissibleWidth φ ε) (hε1 : ε < 1)
    (hQ : P.IsChildOfWidth φ ε Q) (hside : Q.side = {x | 0 ≤ P.cutHeight φ ε x})
    (h : C(N, Circle)) (hφh : ∀ x, φ x = h x)
    (hcol : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsGroupoidOnto {x | ∃ t ∈ Ioo 0 δ, h x = Circle.exp t} {x | h x ≠ 1} ∧
      IsGroupoidOnto {x | ∃ t ∈ Ioo (-δ) 0, h x = Circle.exp t} {x | h x ≠ 1}) :
    IsGermOnto Q.height Q.sign := by
  set G : N → ℝ := fun x => cutGauge φ x * P.height x
  have hpos : ∀ x, 0 < P.height x := fun x => lt_of_lt_of_le (by norm_num) (hq x)
  have hσ : Continuous (P.cutSign φ) := (contMDiff_cutSign (P := P) hφ.contMDiff).continuous
  have hmem : ∀ x, 0 < Q.height x ↔ ε < G x := fun x => by
    constructor
    · intro hx
      rw [hQ.height_eq (show x ∈ Q.side from hx.le)] at hx
      exact sub_pos.1 hx
    · intro hx
      rw [hQ.height_eq (hside ▸ (sub_pos.2 hx).le : x ∈ Q.side)]
      exact sub_pos.2 hx
  have hlevel : ∀ x η, Q.height x ∈ Ioo 0 η ↔ G x ∈ Ioo ε (ε + η) := fun x η => by
    rw [mem_Ioo, mem_Ioo, hmem]
    refine and_congr_right fun hx => ?_
    rw [hQ.height_eq (((hmem x).2 hx).le : x ∈ Q.side)]
    exact sub_lt_iff_lt_add'
  have hsσ : ∀ x, Q.height x = 0 →
      (Q.sign x < 0 ∧ P.cutSign φ x < 0) ∨ (0 < Q.sign x ∧ 0 < P.cutSign φ x) := by
    intro x hx
    have hxG : G x = ε := by
      rw [hQ.height_eq (show x ∈ Q.side from hx.ge)] at hx
      exact sub_eq_zero.1 hx
    have h0 : P.cutSign φ x ≠ 0 :=
      cutSign_ne_zero hq hs hφh (hε.1.trans_eq hxG.symm) (hxG.trans_lt hε1)
    obtain ⟨e1, e2⟩ := hQ.2.2.2.1 x hx
    rcases h0.lt_or_gt with h' | h'
    · refine .inl ⟨?_, h'⟩
      exact (lt_or_gt_of_ne (mt e2.1 h0)).resolve_right fun h1 => h'.not_gt (e1.1 h1)
    · exact .inr ⟨e1.2 h', h'⟩
  have h₁ := eventually_isGroupoidOnto_levelGerm_of_collar hφ hq hs hε hε1 h hφh (κ := 1)
    (.inl rfl) (by simpa using hcol.mono fun _ h => h.1)
  have h₂ := eventually_isGroupoidOnto_levelGerm_of_collar hφ hq hs hε hε1 h hφh (κ := -1)
    (.inr rfl) (by
      refine hcol.mono fun δ h => ?_
      convert h.2 using 2
      ext x
      exact ⟨fun ⟨t, ht, hx⟩ => ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using hx⟩,
        fun ⟨t, ht, hx⟩ => ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using hx⟩⟩)
  filter_upwards [h₁, h₂,
    eventually_sideGerm_eq Q.continuous_height Q.contMDiff_sign.continuous hσ Q.isCompact_side hsσ,
    eventually_sideGerm_eq Q.continuous_height Q.contMDiff_sign.continuous.neg hσ.neg
      Q.isCompact_side fun x hx => by simpa [or_comm] using hsσ x hx] with η h1 h2 h3 h4
  have hV : {x | 0 < Q.height x} = {x | ε < G x} := Set.ext hmem
  rw [h3, h4, hV]
  simp only [hlevel]
  exact ⟨by simpa using h1, by simpa using h2⟩

end FurtherTheorems.ZeroSurgery

end
