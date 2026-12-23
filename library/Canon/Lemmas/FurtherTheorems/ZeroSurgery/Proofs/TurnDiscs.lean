/-
The hypothesis on discs for the turns of a taut cut.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CrossingDisc
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SutureReached

/-!
# Discs in the children of a taut cut with rim in a turned sheet

A turn of a taut cut makes a surface in each child. If the turn crosses the sheet without discs,
then the rim of this surface has a disc in the child only near the edge of the piece, where it is in
`R₊` and joined to a suture of the child.

## Main results

* `FurtherTheorems.ZeroSurgery.IsFreeTurn.eventually_not_mapsTo`
* `FurtherTheorems.ZeroSurgery.exists_forall_turn_disc`
-/

noncomputable section

open Set Metric Function Filter Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {w : N → ℝ} {δ : ℝ} {x : N}

/-- Where the angle is whole on the edge of a cut, the turned sheet passes. -/
theorem turn_eq_one_of_sideAngle (hφ : P.IsSheet φ) (hδ : 0 < δ) (hx : P.cutHeight φ δ x = 0)
    {k : ℤ} (hk : sideAngle φ w x = k) : Sutured.turn φ w x = 1 := by
  have hg : 0 < Piece.cutGauge φ x * P.height x := hδ.trans_eq (sub_eq_zero.1 hx).symm
  have h0 : φ x ≠ 1 := fun h => by
    rw [Piece.cutGauge, h, sub_self, map_zero, zero_mul] at hg
    exact lt_irrefl _ hg
  rw [turn_eq_exp_sheetTurn
    (hφ.norm_eq_one x (pos_of_mul_pos_right hg (Complex.normSq_nonneg _)).le) h0,
    show sheetTurn (φ x) + w x = k from hk, Circle.coe_eq_one, Circle.exp_eq_one]
  exact ⟨k, by ring⟩

/-- Below the sheet the edge of a narrow cut is in `R₊`. -/
theorem eventually_cutSign_pos (hφ : P.IsSheet φ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, P.cutHeight φ δ x = 0 → ρ ≤ P.height x → (φ x).im < 0 →
      0 < P.cutSign φ x := by
  obtain ⟨B, hB⟩ := P.isCompact_side.exists_bound_of_continuousOn P.continuous_sign.continuousOn
  have hlim : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * B ^ 2 < 3 / 4 * ρ ^ 3 ∧ δ < ρ := by
    exact nhdsWithin_le_nhds (((Continuous.tendsto' (by fun_prop) 0 0
      (by ring)).eventually_lt_const (by positivity)).and (eventually_lt_nhds hρ))
  filter_upwards [hlim, self_mem_nhdsWithin] with δ ⟨h1, h2⟩ hδ x hx hxρ him
  have hg : Piece.cutGauge φ x * P.height x = δ := sub_eq_zero.1 hx
  have hx0 : 0 < P.height x := hρ.trans_le hxρ
  set g := Piece.cutGauge φ x with hgdef
  set h := P.height x
  have hδ0 : 0 < δ := hδ
  have hg0 : 0 < g := pos_of_mul_pos_left (hg ▸ hδ0) hx0.le
  have hg1 : g < 1 := by
    by_contra! hge
    nlinarith
  have hsq : (φ x).im ^ 2 = g * (1 - g / 4) := by
    have hs := Complex.normSq_apply (φ x)
    rw [Complex.normSq_eq_norm_sq, hφ.norm_eq_one x hx0.le] at hs
    have hg2 : g = 2 - 2 * (φ x).re := by
      rw [hgdef, Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      linarith
    rw [hg2]
    linarith
  by_contra! hle
  have hs1 : g * P.sign x ≤ h * (φ x).im := sub_nonpos.1 hle
  have hsB : P.sign x ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 (hB x hx0.le)).1 (abs_le.1 (hB x hx0.le)).2
  have h3 : (h * (φ x).im) ^ 2 ≤ (g * P.sign x) ^ 2 := by
    have := mul_neg_of_pos_of_neg hx0 him
    nlinarith
  rw [mul_pow, mul_pow, hsq] at h3
  have h4 : h ^ 2 * (1 - g / 4) ≤ g * B ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hg0
    nlinarith [mul_le_mul_of_nonneg_left hsB (sq_nonneg g)]
  have h5 : 3 / 4 * h ^ 3 ≤ δ * B ^ 2 := by
    have := mul_le_mul_of_nonneg_left h4 hx0.le
    rw [← hg]
    nlinarith [pow_pos hx0 3]
  linarith [pow_le_pow_left₀ hρ.le hxρ 3]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A free turn of a taut cut has no disc in a child of small width with rim in the turned
sheet. -/
theorem IsFreeTurn.eventually_not_mapsTo (hN : IsOrientableManifold 3 N) (h : P.IsTautCut φ)
    {c r : ℝ} (hu : IsFreeTurn P φ w c r) (hc : c ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) {k : ℤ}
    (hk : 0 < k) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C, P.IsChildOfWidth φ δ C → ∀ D : ℂ → N, IsDiscMap D →
      MapsTo D (closedBall 0 1) C.side →
        ¬ MapsTo D (sphere 0 1) (C.edge ∩ {x | sideAngle φ w x = k}) := by
  have hgap : ∀ x ∈ P.sheet φ, P.height x = r → Sutured.turn φ w x ≠ 1 := fun x hx hxr h1 => by
    obtain ⟨n, hn⟩ := (turn_eq_one_iff hx.2).1 h1
    rw [hu.eq_neg x hxr.le] at hn
    have h2 : (n : ℝ) < 0 := by linarith [hc.1]
    have h3 : (-1 : ℝ) < n := by linarith [hc.2]
    norm_cast at h2 h3
    omega
  filter_upwards [eventually_exists_disc_crossing hN h hu.contMDiff hr hu.crosses hgap,
    self_mem_nhdsWithin] with δ hδ hδ0 C hC D hD hDs hDr
  have hx : ∀ z ∈ sphere (0 : ℂ) 1, P.cutHeight φ δ (D z) = 0 := fun z hz =>
    (hC.edge_eq.le (hDr hz).1).2
  obtain ⟨D', h1, h2, h3, h4⟩ := hδ D hD (fun z hz => hC.cutHeight_nonneg (hDs hz)) fun z hz =>
    ⟨hx z hz, by
      by_contra! hlt
      have h1 : sheetTurn (φ (D z)) + w (D z) = k := (hDr hz).2
      rw [hu.eq_neg _ hlt.le] at h1
      have h2 := (sheetTurn_mem_Ioo (φ (D z))).2
      have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [hc.1], turn_eq_one_of_sideAngle h.isSheet hδ0 (hx z hz) (hDr hz).2⟩
  obtain ⟨z, hz, hne⟩ := hu.exists_rim_ne D' h1 h2 h3
  obtain ⟨-, n, hn⟩ := h4 z hz
  exact hne n hn

/-- Let the turn of a taut cut climb from `-c` on the edge to `c` at the height `r`, and let it
cross the sheet without discs. If a disc in a child of small width has its rim in the turned sheet,
then the rim is in `R₊` and joined to a suture below the turned sheet. -/
theorem exists_forall_turn_disc (hN : IsOrientableManifold 3 N) (h : P.IsTautCut φ) (hP : P.IsTaut)
    (ht : ¬ P.HasTrivialCircle (P.rim φ)) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioo 0 c₀, ∀ r ∈ Ioo 0 c₀, ∀ w : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w →
      (∀ x, P.height x ≤ r → w x = c - 2 * c * Real.smoothTransition (2 - 3 * (P.height x / r))) →
      (∀ x ∈ P.sheet φ, ∀ k : ℤ, w x = k →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, w y)) x)) →
      (∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) (P.sheet φ) →
        MapsTo D (closedBall 0 1) {x | 0 < P.height x} →
          MapsTo D (sphere 0 1) {x | r < P.height x} →
            ∃ z ∈ sphere (0 : ℂ) 1, ∀ k : ℤ, w (D z) ≠ k) →
      ∀ k : ℤ, 0 < k → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C, P.IsChildOfWidth φ δ C → ∀ D : ℂ → N,
        IsDiscMap D → MapsTo D (closedBall 0 1) C.side →
          ¬ MapsTo D (sphere 0 1) (C.rMinus ∩ {x | sideAngle φ w x = k}) ∧
          (MapsTo D (sphere 0 1) (C.rPlus ∩ {x | sideAngle φ w x = k}) →
            (connectedComponentIn (C.edge ∩ {x | sideAngle φ w x ≤ k}) (D 1) ∩
              C.sutures).Nonempty) := by
  obtain ⟨c₀, hc₀, hreach⟩ :=
    exists_forall_suture_reached hN hP h.rPlus_nonempty h.rMinus_nonempty h.isSheet ht
  refine ⟨min c₀ (1 / 2), lt_min hc₀ one_half_pos, fun c hc r hr w hw hwr hcr hfree k hk => ?_⟩
  have hc' : c ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hc.1, hc.2.trans_le (min_le_right _ _)⟩
  have hwc : ∀ x, P.height x = r → w x = c := fun x hx => by
    rw [hwr x hx.le, hx, div_self hr.1.ne', Real.smoothTransition.zero_of_nonpos (by norm_num)]
    ring
  have hgap : ∀ x ∈ P.sheet φ, P.height x = r → Sutured.turn φ w x ≠ 1 := fun x hx hxr h1 => by
    obtain ⟨n, hn⟩ := (turn_eq_one_iff hx.2).1 h1
    rw [hwc x hxr] at hn
    have h2 : (0 : ℝ) < n := by linarith [hc'.1]
    have h3 : (n : ℝ) < 1 := by linarith [hc'.2]
    norm_cast at h2 h3
    omega
  -- on the edge of a narrow cut the turned sheet misses the height `r`
  have hmiss : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, P.height x = r → P.cutHeight φ δ x = 0 →
      Sutured.turn φ w x ≠ 1 := by
    have hφc := h.isSheet.contMDiff.continuous
    have hK : IsCompact {x | P.height x = r ∧ Sutured.turn φ w x = 1} :=
      P.isCompact_side.of_isClosed_subset ((isClosed_eq P.continuous_height continuous_const).inter
        (isClosed_eq (contMDiff_turn h.isSheet.contMDiff hw).continuous continuous_const))
        fun x hx => hr.1.le.trans hx.1.ge
    have h0 : (0 : ℝ) ∉ (fun x => Piece.cutGauge φ x * P.height x) ''
        {x | P.height x = r ∧ Sutured.turn φ w x = 1} := by
      rintro ⟨x, ⟨hx, hx1⟩, hx0⟩
      exact hgap x ⟨hr.1.le.trans hx.ge, sub_eq_zero.1 (Complex.normSq_eq_zero.1
        ((mul_eq_zero.1 hx0).resolve_right (hx.trans_ne hr.1.ne')))⟩ hx hx1
    have hgc : Continuous fun x => Piece.cutGauge φ x * P.height x :=
      (Complex.continuous_normSq.comp (hφc.sub continuous_const)).mul P.continuous_height
    filter_upwards [nhdsWithin_le_nhds ((hK.image hgc).isClosed.isOpen_compl.mem_nhds h0)] with
      δ hδ x hx hx0 h1
    exact hδ ⟨x, ⟨hx, h1⟩, sub_eq_zero.1 hx0⟩
  filter_upwards [hreach c ⟨hc.1, hc.2.trans_le (min_le_left _ _)⟩ r
      ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ w hwr,
    eventually_exists_disc_crossing hN h hw hr.1 hcr hgap, hmiss,
    eventually_cutSign_pos h.isSheet (div_pos hr.1 three_pos), self_mem_nhdsWithin] with
    δ hδr hδd hδm hδs hδ C hC D hD hDs
  -- the rim is near the edge of the piece
  have key : MapsTo D (sphere 0 1) (C.edge ∩ {x | sideAngle φ w x = k}) →
      k = 1 ∧ ∀ z ∈ sphere (0 : ℂ) 1, P.height (D z) ≤ r := fun hDr => by
    have hx : ∀ z ∈ sphere (0 : ℂ) 1, P.cutHeight φ δ (D z) = 0 := fun z hz =>
      (hC.edge_eq.le (hDr hz).1).2
    have hT : ∀ z ∈ sphere (0 : ℂ) 1, Sutured.turn φ w (D z) = 1 := fun z hz =>
      turn_eq_one_of_sideAngle h.isSheet hδ (hx z hz) (hDr hz).2
    rcases ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).image D
      (hD.continuousOn.mono sphere_subset_closedBall)).subset_or_subset
      (isOpen_lt continuous_const P.continuous_height)
      (isOpen_lt P.continuous_height continuous_const)
      (disjoint_left.2 fun x (h : r < P.height x) h' => lt_asymm h h')
      (image_subset_iff.2 fun z hz => (lt_or_gt_of_ne fun h' =>
        hδm _ h'.symm (hx z hz) (hT z hz) : r < P.height (D z) ∨ _)) with h' | h'
    · obtain ⟨D', h1, h2, h3, h4⟩ := hδd D hD (fun z hz => hC.cutHeight_nonneg (hDs hz))
        fun z hz => ⟨hx z hz, le_of_lt (h' (mem_image_of_mem D hz)), hT z hz⟩
      obtain ⟨z, hz, hne⟩ := hfree D' h1 h2 h3 fun z hz => (h4 z hz).1
      obtain ⟨-, n, hn⟩ := h4 z hz
      exact absurd hn (hne n)
    · have hlow : ∀ z ∈ sphere (0 : ℂ) 1, P.height (D z) ≤ r := fun z hz =>
        le_of_lt (h' (mem_image_of_mem D hz))
      refine ⟨?_, hlow⟩
      have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
      have h2 : sheetTurn (φ (D 1)) + w (D 1) = k := (hDr h1).2
      have h3 := (sheetTurn_mem_Ioo (φ (D 1))).2
      have h4 := Real.smoothTransition.nonneg (2 - 3 * (P.height (D 1) / r))
      rw [hwr _ (hlow 1 h1)] at h2
      have h5 : (k : ℝ) < 2 := by nlinarith [hc'.1, hc'.2]
      norm_cast at h5
      omega
  refine ⟨fun hDr => ?_, fun hDr => ?_⟩
  · obtain ⟨rfl, hlow⟩ := key fun z hz => ⟨(hDr hz).1.1, (hDr hz).2⟩
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hx := (hC.edge_eq.le (hDr h1).1.1).2
    obtain ⟨h2, -, h3, -⟩ := crossing_bounds h.isSheet hc' hr.1 hδ hwr hx (hlow 1 h1)
      ((hDr h1).2.trans Int.cast_one)
    exact (hδs _ hx h2.le h3).not_ge (hC.rMinus_eq.le (hDr h1).1).2
  · obtain ⟨rfl, hlow⟩ := key fun z hz => ⟨(hDr hz).1.1, (hDr hz).2⟩
    have := hδr C hC D hD hDs fun z hz => ⟨(hDr hz).1, hlow z hz, (hDr hz).2.trans Int.cast_one⟩
    rwa [Int.cast_one]

end FurtherTheorems.ZeroSurgery

end
