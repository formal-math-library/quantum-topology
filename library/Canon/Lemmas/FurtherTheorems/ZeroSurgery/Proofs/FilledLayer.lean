/-
The filled sutures of the children along a sheet of levels.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelRim

/-!
# Filled sutures in the layers between levels

A sheet that is the exponential of a function cuts the piece into layers between the levels of that
function. If the circles parallel to the one filled suture are on one side of it, one at each level,
the thin children have at most one filled suture.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isPreconnected_filled`
* `FurtherTheorems.ZeroSurgery.IsTightPair.exists_isPreconnected_filled`
* `FurtherTheorems.ZeroSurgery.IsTightPair.mem_filledBand_of_isParallelToFilled`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- Off the levels a function on a connected set stays in one layer. -/
private theorem floor_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : IsPreconnected D) {U : X → ℝ} (hU : ContinuousOn U D)
    (h : ∀ x ∈ D, ∀ i : ℤ, U x ≠ i + 1 / 2) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    ⌊U x + 1 / 2⌋ = ⌊U y + 1 / 2⌋ := by
  have key : ∀ x ∈ D, ∀ y ∈ D, ⌊U y + 1 / 2⌋ ≤ ⌊U x + 1 / 2⌋ := fun x hx y hy => by
    by_contra! hlt
    have h1 := Int.floor_lt.1 hlt
    have h2 := Int.floor_le (U y + 1 / 2)
    obtain ⟨z, hz, hzU⟩ := hD.intermediate_value hx hy hU
      (show (⌊U y + 1 / 2⌋ : ℝ) - 1 / 2 ∈ Icc (U x) (U y) from ⟨by linarith, by linarith⟩)
    exact h z hz (⌊U y + 1 / 2⌋ - 1) (by rw [hzU]; push_cast; ring)
  exact le_antisymm (key y hy x hx) (key x hx y hy)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {U : N → ℝ}

/-- Along the lines of the window the function rises through its level. -/
private theorem mul_sub_pos_of_window (C : CutCollar P φ) (hU : ContinuousOn U P.side)
    (hφU : ∀ x ∈ P.side, φ x = levelMap U x) (l : P.rim φ) {s : Ioo (-1 : ℝ) 1} (hs : s.1 ≠ 0) :
    |U (C.window (l, s)).1 - U l.1| < 1 / 4 ∧ 0 < s.1 * (U (C.window (l, s)).1 - U l.1) := by
  obtain ⟨i, hi⟩ := levelMap_eq_one_iff.1 ((hφU l.1 (show P.height l.1 = 0 from l.2.1).ge) ▸ l.2.2)
  set G : Ioo (-1 : ℝ) 1 → ℝ := fun r => U (C.window (l, r)).1 - U l.1
  have hside : ∀ r, (C.window (l, r)).1 ∈ P.side := fun r => edge_subset_side (C.window (l, r)).2
  have hG : Continuous G := (hU.comp_continuous (continuous_subtype_val.comp
    (C.isOpenEmbedding_window.continuous.comp (continuous_const.prodMk continuous_id)))
      hside).sub continuous_const
  have hval : ∀ r, φ (C.window (l, r)).1 = Circle.exp (2 * π * G r) := fun r => by
    rw [hφU _ (hside r), levelMap, show 2 * π * U (C.window (l, r)).1 = 2 * π * G r + π +
      2 * π * i by simp only [G, hi]; ring, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one,
      Circle.exp_add, Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I, mul_neg_one,
      _root_.neg_neg]
  have hre : ∀ r, 0 < Real.cos (2 * π * G r) := fun r => by
    have := C.re_window_pos l r
    rwa [hval, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at this
  have him : ∀ r : Ioo (-1 : ℝ) 1, Real.sin (2 * π * G r) = C.width * r := fun r => by
    have := C.im_window l r
    rwa [hval, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at this
  have hG0 : G ⟨0, by norm_num⟩ = 0 := by simp only [G, C.window_zero, sub_self]
  have : PreconnectedSpace (Ioo (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have hlt : |G s| < 1 / 4 := by
    by_contra! hle
    obtain ⟨r, hr : |G r| = 1 / 4⟩ := mem_range_of_exists_le_of_exists_ge hG.abs
      ⟨⟨0, by norm_num⟩, by rw [hG0, abs_zero]; norm_num⟩ ⟨s, hle⟩
    refine (hre r).ne' ?_
    rw [← Real.cos_abs, abs_mul, abs_of_pos (by positivity), hr,
      show 2 * π * (1 / 4) = π / 2 by ring, Real.cos_pi_div_two]
  refine ⟨hlt, ?_⟩
  have hw := C.width_pos
  have hπ := Real.pi_pos
  have h1 := him s
  obtain ⟨ha, hb⟩ := abs_lt.1 hlt
  rcases lt_trichotomy (G s) 0 with h | h | h
  · refine mul_pos_of_neg_of_neg ?_ h
    have : Real.sin (2 * π * G s) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith)
      (by nlinarith)
    by_contra! hs'
    rw [h1] at this
    exact this.not_ge (mul_nonneg hw.le hs')
  · rw [h, mul_zero, Real.sin_zero] at h1
    exact absurd (mul_eq_zero.1 h1.symm) (by simp [hw.ne', hs])
  · refine mul_pos ?_ h
    have : 0 < Real.sin (2 * π * G s) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    rw [h1] at this
    exact pos_of_mul_pos_right this hw.le

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- **One filled suture in each layer.**  If the circles parallel to the one filled suture are on
one side of it, one at each level, the thin children have at most one filled suture. -/
theorem exists_isPreconnected_filled (hφ : P.IsSheet φ) (hf : IsPreconnected P.filled)
    (hU : ContinuousOn U P.side) (hφU : ∀ x ∈ P.side, φ x = levelMap U x) {m : ℤ} {a : ℝ}
    (hm : ∀ x ∈ P.filled, U x = m)
    (hside : ∀ x, P.IsParallelToFilled φ x → 0 < a * P.sign x ∧ 0 < a * (U x - m))
    (hone : ∀ x y, P.IsParallelToFilled φ x → P.IsParallelToFilled φ y → U x = U y →
      y ∈ connectedComponentIn (P.rim φ) x) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ P', P.IsChildOfWidth φ ε P' → IsPreconnected P'.filled := by
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c, hc, hthin⟩ := B.exists_isThin
  obtain ⟨ε₁, hε₁, hthin⟩ := hthin c ⟨hc, le_rfl⟩
  refine ⟨ε₁, hε₁, fun ε hε P' hP' => ?_⟩
  have hB := hthin ε hε
  obtain ⟨n, Q, hQ, hd, hcover, i₀, rfl⟩ := hP'.exists_children_mem hφ
  obtain ⟨f, g, hT⟩ := hB.exists_isTransport_children (z := fun _ => 0) (r := 0) hφ
    ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    (fun δ hδ => hthin δ ⟨hδ.1, hδ.2.trans hε.2⟩) Q hQ hcover
  have hcpos := hB.height_pos
  have hεc : 0 < ε / c := div_pos hε.1 hcpos
  -- a layer of the cornered cut
  have hsub : (Q i₀).side ⊆ ⋃ i, (Q i).side := subset_iUnion (fun i => (Q i).side) i₀
  have hDc : IsPreconnected (f '' (Q i₀).side) :=
    (Q i₀).isConnected.isPreconnected.image f (hT.continuousOn.mono hsub)
  have hDs : f '' (Q i₀).side ⊆ (P.cornerCut φ c ε false).side :=
    image_subset_iff.2 fun x hx => hT.mapsTo (hsub hx)
  have hoff : ∀ x ∈ (P.cornerCut φ c ε false).side, φ x ≠ 1 := fun x hx h1 => by
    have := hx.2
    simp only [cond_false, mem_ofPred_eq, cutGauge, h1, sub_self, map_zero, zero_mul] at this
    exact hε.1.not_ge this
  have hlayer : ∀ x ∈ f '' (Q i₀).side, ∀ y ∈ f '' (Q i₀).side,
      ⌊U x + 1 / 2⌋ = ⌊U y + 1 / 2⌋ := fun x hx y hy =>
    floor_eq_of_isPreconnected hDc (hU.mono fun z hz => (hDs hz).1) (fun z hz i hi =>
      hoff z (hDs hz) ((hφU z (hDs hz).1).trans (levelMap_eq_one_iff.2 ⟨i, hi⟩))) hx hy
  -- its filled sutures, with the layers they are in
  have hwin : ∀ l : P.rim φ, ∀ s : Ioo (-1 : ℝ) 1, |s.1| = C.wall (ε / c) →
      P.IsParallelToFilled φ l.1 → 0 < s.1 * P.sign l.1 →
      (⌊U (C.window (l, s)).1 + 1 / 2⌋ : ℝ) = U l.1 + (if 0 < a then 1 / 2 else -(1 / 2)) := by
    intro l s hs hl hpos
    obtain ⟨i, hi⟩ := levelMap_eq_one_iff.1
      ((hφU l.1 (show P.height l.1 = 0 from l.2.1).ge) ▸ l.2.2)
    obtain ⟨h1, h2⟩ := mul_sub_pos_of_window C hU hφU l (hB.seam_param_ne hs)
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    have h5 := (hside l.1 hl).1
    split_ifs with ha
    · have h6 : 0 < P.sign l.1 := pos_of_mul_pos_right h5 ha.le
      have h7 := pos_of_mul_pos_right h2 (pos_of_mul_pos_left hpos h6.le).le
      rw [show ⌊U (C.window (l, s)).1 + 1 / 2⌋ = i + 1 from Int.floor_eq_iff.2
        ⟨by push_cast; linarith, by push_cast; linarith⟩, hi]
      push_cast
      ring
    · have h6 : P.sign l.1 < 0 := by
        by_contra! h
        exact h5.not_ge (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 ha) h)
      have h7 : s.1 < 0 := by
        by_contra! h
        exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos h h6.le)
      have h8 : U (C.window (l, s)).1 - U l.1 < 0 := by
        by_contra! h
        exact h2.not_ge (mul_nonpos_of_nonpos_of_nonneg h7.le h)
      rw [show ⌊U (C.window (l, s)).1 + 1 / 2⌋ = i from Int.floor_eq_iff.2
        ⟨by linarith, by linarith⟩, hi]
      ring
  have hold : ∀ x ∈ P.filled, ⌊U x + 1 / 2⌋ = m := fun x hx => by
    rw [hm x hx]
    exact Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  have hne : ∀ l : P.rim φ, P.IsParallelToFilled φ l.1 →
      (m : ℝ) ≠ U l.1 + (if 0 < a then 1 / 2 else -(1 / 2)) := fun l hl h => by
    have := (hside l.1 hl).2
    rw [h] at this
    split_ifs at this <;> nlinarith
  have hcase : ∀ p ∈ (P.cornerCut φ c ε false).filled, p ∈ P.filled ∨ ∃ l s,
      |s.1| = C.wall (ε / c) ∧ (C.window (l, s)).1 = p ∧ P.IsParallelToFilled φ l.1 ∧
        0 < s.1 * P.sign l.1 := fun p hp => by
    refine (cornerCut_filled_cases hp).imp (fun h => h.1) fun h => ?_
    obtain ⟨l, s, hs, rfl⟩ := (hB.mem_seam_iff hφ).1 h
    exact ⟨l, s, hs, rfl, by simpa using (hB.window_mem_filled_iff hφ false l hs).1 hp⟩
  have hjoin : ∀ p ∈ f '' (Q i₀).side, ∀ q ∈ f '' (Q i₀).side,
      p ∈ (P.cornerCut φ c ε false).filled → q ∈ (P.cornerCut φ c ε false).filled →
      ∃ A ⊆ (P.cornerCut φ c ε false).filled, IsPreconnected A ∧ p ∈ A ∧ q ∈ A := by
    intro p hp q hq hpf hqf
    have hpq := hlayer p hp q hq
    rcases hcase p hpf with h1 | ⟨l, s, hs, rfl, hl, hls⟩ <;>
      rcases hcase q hqf with h2 | ⟨l', s', hs', rfl, hl', hls'⟩
    · refine ⟨P.filled, fun z hz => .inl ⟨hz, ?_⟩, hf, h1, h2⟩
      have hE : ∀ w ∈ P.filled, P.height w = 0 := fun w hw => (P.filled_subset hw).1
      have := (hDs hp).2
      have hφz : φ z = φ p := by
        rw [hφU z (hE z hz).ge, hφU p (hE p h1).ge, levelMap, levelMap, hm z hz, hm p h1]
      simp only [cond_false, mem_ofPred_eq, cutGauge, hE p h1] at this
      refine ⟨(hE z hz).ge, ?_⟩
      simpa only [cond_false, mem_ofPred_eq, cutGauge, hE z hz, hφz] using this
    · exact absurd (by rw [← hwin l' s' hs' hl' hls', ← hpq, hold p h1]) (hne l' hl')
    · exact absurd (by rw [← hwin l s hs hl hls, hpq, hold q h2]) (hne l hl)
    · have hll := hone l.1 l'.1 hl hl' (by
        have := hwin l s hs hl hls
        rw [hpq, hwin l' s' hs' hl' hls'] at this
        exact (add_right_cancel this).symm)
      have hss : ∀ {x y z : ℝ}, 0 < x * z → 0 < y * z → 0 < x * y := fun {x y z} h1 h2 =>
        pos_of_mul_pos_left (b := z * z) (by linarith [mul_pos h1 h2]) (mul_self_nonneg z)
      have h1 := hss (hside l.1 hl).1 hls
      obtain rfl : s = s' := Subtype.ext <| by
        have h2 := hss (hside l'.1 hl').1 hls'
        rcases abs_eq_abs.1 (hs.trans hs'.symm) with h | h
        · exact h
        · rw [h] at h1
          linarith
      refine ⟨(fun v => (C.window (v, s)).1) '' connectedComponent l, ?_,
        isPreconnected_connectedComponent.image _ (continuous_subtype_val.comp
          (C.isOpenEmbedding_window.continuous.comp
            (continuous_id.prodMk continuous_const))).continuousOn,
        ⟨l, mem_connectedComponent, rfl⟩, ⟨l', ?_, rfl⟩⟩
      · rintro _ ⟨v, hv, rfl⟩
        have hv' : P.IsParallelToFilled φ v.1 := hl.of_mem_component (by
          rw [connectedComponentIn_eq_image l.2]
          exact ⟨v, hv, rfl⟩)
        refine (hB.window_mem_filled_iff hφ false v hs).2 ⟨hv', ?_⟩
        simpa using hss (z := a) (by linarith) (by linarith [(hside v.1 hv').1])
      · rw [connectedComponentIn_eq_image l.2] at hll
        obtain ⟨v, hv, hvl⟩ := hll
        rwa [← Subtype.ext hvl]
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have hmem : ∀ x ∈ (Q i₀).filled, x ∈ (Q i₀).side ∧ x ∈ ⋃ i, (Q i).edge ∧
      f x ∈ (P.cornerCut φ c ε false).filled := fun x hx => by
    have hE : x ∈ ⋃ i, (Q i).edge := mem_iUnion.2 ⟨i₀, ((Q i₀).filled_subset hx).1⟩
    exact ⟨edge_subset_side ((Q i₀).filled_subset hx).1, hE,
      (hT.mem_filled x hE).2 (mem_iUnion.2 ⟨i₀, hx⟩)⟩
  obtain ⟨hx1, hx2, hx3⟩ := hmem x hx
  obtain ⟨hy1, hy2, hy3⟩ := hmem y hy
  obtain ⟨A, hA, hAc, hxA, hyA⟩ :=
    hjoin _ (mem_image_of_mem f hx1) _ (mem_image_of_mem f hy1) hx3 hy3
  have hAE : ∀ z ∈ A, z ∈ (P.cornerCut φ c ε false).edge := fun z hz =>
    (hA hz).imp (fun h => ⟨(P.filled_subset h.1).1, h.2⟩) fun h => h.1.2
  have hAs : A ⊆ (P.cornerCut φ c ε false).side := fun z hz => hT.edge_subset' (hAE z hz)
  have hgA : ∀ z ∈ A, g z ∈ ⋃ i, (Q i).filled := fun z hz =>
    (hT.symm.mem_filled z (hAE z hz)).2 (hA hz)
  have hgx : g (f x) = x := hT.leftInvOn (hsub hx1)
  have hgy : g (f y) = y := hT.leftInvOn (hsub hy1)
  have hgc : IsPreconnected (g '' A) := hAc.image g (hT.continuousOn_inv.mono hAs)
  obtain ⟨x₀, -, hx₀⟩ := (hQ i₀).2.1
  have hin : g '' A ⊆ (Q i₀).side := by
    rw [hx₀, connectedComponentIn_eq (hx₀ ▸ hx1 : x ∈ connectedComponentIn _ x₀)]
    exact hgc.subset_connectedComponentIn ⟨f x, hxA, hgx⟩
      (image_subset_iff.2 fun z hz => hcover.subset (hT.mapsTo_inv (hAs hz)))
  refine ⟨g '' A, ?_, ⟨f x, hxA, hgx⟩, ⟨f y, hyA, hgy⟩, hgc⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hgA z hz)
  obtain rfl : j = i₀ := by_contra fun hji => disjoint_left.1 (hd hji)
    (edge_subset_side ((Q j).filled_subset hj).1) (hin ⟨z, hz, rfl⟩)
  exact hj

omit [SigmaCompactSpace N] in
/-- The band about the filled sutures is the band over these. -/
theorem exists_of_mem_filledBand {δ : ℝ} {e : N × ℝ → N} (he : P.IsBandChart δ e)
    (hδ : 0 ≤ δ) {z : N} (hz : z ∈ P.filledBand δ) :
    ∃ y ∈ P.filled, ∃ t ∈ Icc (-δ) δ, e (y, t) = z := by
  obtain ⟨x, hx, hz⟩ := hz
  have hcl : ∀ F ⊆ P.sutures, IsClosed F → IsClosed (e '' F ×ˢ Icc (-δ) δ) := fun F hF hFc =>
    (((P.isCompact_sutures.of_isClosed_subset hFc hF).prod isCompact_Icc).image_of_continuousOn
      (he.continuousOn.mono (prod_mono hF subset_rfl))).isClosed
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ⟩
  have hxB : x ∈ {z ∈ P.edge | |P.sign z| ≤ δ} :=
    ⟨(P.filled_subset hx).1, by rw [(P.filled_subset hx).2, abs_zero]; exact hδ⟩
  set B := connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} x
  have hB : ∀ w ∈ B, ∃ y ∈ P.sutures, ∃ t ∈ Icc (-δ) δ, e (y, t) = w := fun w hw => by
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, h⟩ := he.bijOn.surjOn (connectedComponentIn_subset _ _ hw)
    exact ⟨y, hy, t, ht, h⟩
  by_contra! hno
  obtain ⟨w, -, ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩, ⟨y', t'⟩, ⟨hy', ht'⟩, hw⟩ :=
    isPreconnected_closed_iff.1 (isPreconnected_connectedComponentIn : IsPreconnected B) _ _
      (hcl _ P.filled_subset P.isClosed_filled)
      (hcl _ sdiff_subset P.isCurve_sutures_diff_filled.isClosed) (fun w hw => by
        obtain ⟨y, hy, t, ht, rfl⟩ := hB w hw
        by_cases hf : y ∈ P.filled
        · exact .inl ⟨(y, t), ⟨hf, ht⟩, rfl⟩
        · exact .inr ⟨(y, t), ⟨⟨hy, hf⟩, ht⟩, rfl⟩)
      ⟨x, mem_connectedComponentIn hxB, (x, 0), ⟨hx, h0⟩, he.zero x (P.filled_subset hx)⟩ (by
        obtain ⟨y, hy, t, ht, h⟩ := hB z hz
        exact ⟨z, hz, (y, t), ⟨⟨hy, fun hf => hno y hf t ht h⟩, ht⟩, h⟩)
  have := he.bijOn.injOn (mk_mem_prod hy'.1 ht') (mk_mem_prod (P.filled_subset hy) ht) hw
  exact hy'.2 ((Prod.ext_iff.1 this).1 ▸ hy)

/-- **One filled suture in each layer of a tight pair.**  If one suture is filled, the thin children
along the moved level sheet have at most one filled suture. -/
theorem IsTightPair.exists_isPreconnected_filled {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N} {k l : ℕ}
    {ζ η : ℝ} {φ₀ ψ₀ ψ : N → ℂ} {u v : N → ℝ} {V : Set N} {Φ : ℝ → N → ℂ}
    (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) (hN : IsOrientableManifold 3 N)
    (hf : IsConnected P.filled) (hΦ : IsLevelPath P (k + l) U v Φ u) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ P', P.IsChildOfWidth (Φ 1) ε P' →
      IsPreconnected P'.filled := by
  have hb := h.isBanded hΦ
  have hφ := hΦ.isSheetPath.isSheet 1 ⟨zero_le_one, le_rfl⟩
  have ho := h.isCountPair.isSideChoice
  have hδ := hb.pos
  obtain ⟨y₀, hy₀⟩ := hf.nonempty
  have hov : ∀ y ∈ P.filled, ∀ t ∈ Icc (-δ) δ, o (e (y, t)) = o y₀ := fun y hy t ht =>
    sideChoice_apply_band hδ.le hb.chart ho (P.filled_subset hy₀)
      (hf.isPreconnected.subset_connectedComponentIn hy₀ P.filled_subset hy) ht
  have hE : ∀ y ∈ P.filled, ∀ t ∈ Icc (-δ) δ, e (y, t) ∈ P.edge := fun y hy t ht =>
    hb.chart.mem_edge (P.filled_subset hy) ht
  have hs : ∀ y ∈ P.filled, ∀ t ∈ Icc (-δ) δ, P.sign (e (y, t)) = t := fun y hy t ht =>
    hb.chart.sign y (P.filled_subset hy) t ht
  have hu : ∀ y ∈ P.filled, ∀ t ∈ Icc (-δ) δ,
      u (e (y, t)) = levelClip (k + l) (edgeLift δ ζ η k l (o y₀) t) := fun y hy t ht => by
    rw [h.eq_levelClip hΦ (hE y hy t ht), hov y hy t ht, hs y hy t ht]
  have hpar : ∀ x, P.IsParallelToFilled (Φ 1) x → ∃ y ∈ P.filled, ∃ t ∈ Icc (-δ) δ, e (y, t) = x :=
    fun x hx => exists_of_mem_filledBand hb.chart hδ.le
      (hb.mem_filledBand_of_isParallelToFilled hN hφ ho h.isCountPair.sidesAway hx)
  have hhalf : ∀ x ∈ P.rim (Φ 1), ∃ i : ℤ, u x = i + 1 / 2 := fun x hx =>
    levelMap_eq_one_iff.1 ((hΦ.one_eq x (show P.height x = 0 from hx.1).ge) ▸ hx.2)
  have hmono : Monotone fun t => levelClip (k + l) (edgeLift δ ζ η k l (o y₀) t) :=
    (monotone_levelClip _).comp (monotone_edgeLift hδ h.turn_mem.1.le η k l (ho.mem_Icc y₀))
  -- circles at one level are one
  have hone : ∀ y ∈ P.filled, ∀ t ∈ Icc (-δ) δ, ∀ y' ∈ P.filled, ∀ t' ∈ Icc (-δ) δ, t ≤ t' →
      e (y, t) ∈ P.rim (Φ 1) → u (e (y, t)) = u (e (y', t')) →
      ∃ A ⊆ P.rim (Φ 1), IsPreconnected A ∧ e (y, t) ∈ A ∧ e (y', t') ∈ A := by
    intro y hy t ht y' hy' t' ht' htt hrim heq
    have hI : Icc t t' ⊆ Icc (-δ) δ := Icc_subset_Icc ht.1 ht'.2
    refine ⟨e '' P.filled ×ˢ Icc t t', ?_, (hf.isPreconnected.prod isPreconnected_Icc).image e
      (hb.chart.continuousOn.mono (prod_mono P.filled_subset hI)),
      ⟨(y, t), ⟨hy, le_rfl, htt⟩, rfl⟩, ⟨(y', t'), ⟨hy', htt, le_rfl⟩, rfl⟩⟩
    rintro _ ⟨⟨w, r⟩, ⟨hw, hr⟩, rfl⟩
    have hw' : u (e (w, r)) = u (e (y, t)) := by
      refine le_antisymm ?_ ?_
      · rw [heq, hu w hw r (hI hr), hu y' hy' t' ht']
        exact hmono hr.2
      · rw [hu w hw r (hI hr), hu y hy t ht]
        exact hmono hr.1
    refine ⟨hE w hw r (hI hr), ?_⟩
    rw [hΦ.one_eq _ (edge_subset_side (hE w hw r (hI hr))), levelMap, hw', ← levelMap,
      ← hΦ.one_eq _ (edge_subset_side hrim.1), hrim.2]
  have hone' : ∀ x x', P.IsParallelToFilled (Φ 1) x → P.IsParallelToFilled (Φ 1) x' → u x = u x' →
      x' ∈ connectedComponentIn (P.rim (Φ 1)) x := fun x x' hx hx' heq => by
    obtain ⟨y, hy, t, ht, rfl⟩ := hpar x hx
    obtain ⟨y', hy', t', ht', rfl⟩ := hpar x' hx'
    rcases le_total t t' with hle | hle
    · obtain ⟨A, hA, hAc, h1, h2⟩ := hone y hy t ht y' hy' t' ht' hle hx.1 heq
      exact hAc.subset_connectedComponentIn h1 hA h2
    · obtain ⟨A, hA, hAc, h1, h2⟩ := hone y' hy' t' ht' y hy t ht hle hx'.1 heq.symm
      exact hAc.subset_connectedComponentIn h2 hA h1
  have hne : ∀ x, P.IsParallelToFilled (Φ 1) x → ∀ n : ℕ, u x ≠ n := fun x hx n hn => by
    obtain ⟨i, hi⟩ := hhalf x hx.1
    have : ((2 * i + 1 : ℤ) : ℝ) = (2 * n : ℤ) := by
      push_cast
      linarith
    have := Int.cast_injective this
    omega
  have hmem : ∀ x, P.IsParallelToFilled (Φ 1) x → u x ∈ Icc (0 : ℝ) (k + l : ℕ) := fun x hx => by
    rw [h.eq_levelClip hΦ hx.1.1]
    exact levelClip_mem_Icc _ _
  have hov0 : ∀ y ∈ P.filled, o y = o y₀ := fun y hy => by
    conv_lhs => rw [← hb.chart.zero y (P.filled_subset hy)]
    exact hov y hy 0 ⟨by linarith, hδ.le⟩
  have hs0 : ∀ y ∈ P.filled, P.sign y = 0 := fun y hy => (P.filled_subset hy).2
  rcases ho.eq_zero_or_one (P.filled_subset hy₀).1
    (by rw [hs0 y₀ hy₀, abs_zero]; exact hδ.le) with h0 | h1
  · refine FurtherTheorems.ZeroSurgery.exists_isPreconnected_filled (m := 0) (a := 1) hφ
      hf.isPreconnected hΦ.continuousOn hΦ.one_eq (fun x hx => ?_) (fun x hx => ?_) hone'
    · rw [(h.eq_of_side hΦ (P.filled_subset hx).1).1 ((hov0 x hx).trans h0) (hs0 x hx).le,
        Int.cast_zero]
    · have hn := hne x hx 0
      rw [Nat.cast_zero] at hn
      obtain ⟨y, hy, t, ht, rfl⟩ := hpar x hx
      rw [one_mul, one_mul, Int.cast_zero, sub_zero]
      refine ⟨?_, lt_of_le_of_ne (hmem _ hx).1 hn.symm⟩
      by_contra! hle
      exact hn ((h.eq_of_side hΦ hx.1.1).1 ((hov y hy t ht).trans h0) hle)
  · refine FurtherTheorems.ZeroSurgery.exists_isPreconnected_filled (m := (k + l : ℕ)) (a := -1) hφ
      hf.isPreconnected hΦ.continuousOn hΦ.one_eq (fun x hx => ?_) (fun x hx => ?_) hone'
    · rw [(h.eq_of_side hΦ (P.filled_subset hx).1).2 ((hov0 x hx).trans h1) (hs0 x hx).ge,
        Int.cast_natCast]
    · have hn := hne x hx (k + l)
      obtain ⟨y, hy, t, ht, rfl⟩ := hpar x hx
      rw [neg_one_mul, neg_one_mul, Int.cast_natCast, neg_sub, neg_pos, sub_pos]
      refine ⟨?_, lt_of_le_of_ne (hmem _ hx).2 hn⟩
      by_contra! hle
      exact hn ((h.eq_of_side hΦ hx.1.1).2 ((hov y hy t ht).trans h1) hle)

/-- Circles of the levels of a tight pair that are parallel to filled sutures are in the bands about
these. -/
theorem IsTightPair.mem_filledBand_of_isParallelToFilled {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N}
    {k l : ℕ} {ζ η : ℝ} {φ₀ ψ₀ ψ : N → ℂ} {v : N → ℝ} {V : Set N}
    (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) (hN : IsOrientableManifold 3 N) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ x,
      P.IsParallelToFilled (levelMap fun x => levelClip (k + l) (levelFun w v φ ψ x)) x →
      x ∈ P.filledBand δ := by
  obtain ⟨w₀, hw₀, hpath⟩ := h.exists_isLevelPath
  refine ⟨w₀, hw₀, fun w hw x hx => ?_⟩
  obtain ⟨Φ, u, hΦ⟩ := hpath w hw
  rw [← hΦ.zero_eq] at hx
  obtain ⟨r, hr, -, hr0, -, hrS⟩ :=
    hΦ.isSheetPath.isSheetFamily.exists_endMotion isOpen_univ (subset_univ _)
  have hiff := fun t ht => (hrS t ht).1.filmEnd_iff (hrS t ht).2.1 x
  simp only [Real.smoothTransition.zero] at hiff
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 := (hiff 1 h1).2.2.1.2 hx
  rw [Real.smoothTransition.one] at h2
  obtain ⟨y, hy, hxy⟩ := (h.isBanded hΦ).mem_filledBand_of_isParallelToFilled hN
    (hΦ.isSheetPath.isSheet 1 h1) h.isCountPair.isSideChoice h.isCountPair.sidesAway h2
  refine ⟨y, hy, ?_⟩
  -- the circle stays in the bands
  rw [connectedComponentIn_eq hxy]
  refine (isPreconnected_Icc.image (fun t => r t x)
    (hr.comp (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
      ⟨1, h1, rfl⟩ ?_ ⟨0, ⟨le_rfl, zero_le_one⟩, hr0 x⟩
  rintro _ ⟨t, ht, rfl⟩
  have hrim := (hiff t ht).1.2 hx.1
  refine ⟨hrim.1, ((h.isCountPair.abs_sign_lt h.turn_mem.1 (Ioo_subset_Icc_self h.shift_mem)
    h.isTurnedEdge hrim.1 ?_).trans_le ?_).le⟩
  · simpa using hΦ.mem_Ioo_of_rim _ _ hrim
  · linarith [h.isCountPair.left.isBanded.pos]

end FurtherTheorems.ZeroSurgery

end
