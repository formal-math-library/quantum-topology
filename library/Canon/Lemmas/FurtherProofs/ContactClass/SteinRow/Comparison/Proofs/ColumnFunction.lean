/-
The function of the column over a disc in a page.
-/
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.ColumnDisc

/-!
# The function of a column

The lower half of an open book with the column over a disc in the page of angle `π / 2` is the set
where the sine of the angle is less than a smooth function.  The function is constant along the turn
over the upper half and at least `1` on the disc only.

## Main definitions

* `FurtherProofs.ContactClass.IsColumnHeight L π H c`: such a function `c`.

## Main results

* `FurtherProofs.ContactClass.IsPagePlane.exists_isColumnHeight`: the function of a column.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {G : ℂ → M}

/-- The function `c` is the sine of the height of columns over the page of angle `π / 2`: it is
constant along the turn through the upper half and vanishes near the binding, and where it is `1` in
the page it is regular. -/
structure IsColumnHeight (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (c : M → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c
  nonneg : ∀ x, 0 ≤ c x
  turn : ∃ a > Real.pi / 2, ∀ x ∉ ⋃ i, range (L i), π x = Complex.I → ∀ s, |s| ≤ a → c (H s x) = c x
  binding : ∀ x ∈ ⋃ i, range (L i), c =ᶠ[𝓝 x] 0
  regular : ∀ x ∉ ⋃ i, range (L i), π x = Complex.I → c x = 1 → ∃ v : TangentSpace (𝓡 3) x,
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x v = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) c x v ≠ 0

/-- The height of the column is smooth. -/
theorem contDiff_columnHeight : ContDiff ℝ ∞ columnHeight := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => (2 * ‖z‖ ^ 2 - 1) / 16 :=
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const _
  exact contDiff_columnSine.comp h1

/-- The height of the column is zero off the unit disc. -/
theorem columnHeight_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) : columnHeight z = 0 :=
  columnSine_of_ge (by nlinarith)

/-- The points over which the column goes through the page of angle `π / 2`. -/
theorem one_le_columnHeight_iff {z : ℂ} : 1 ≤ columnHeight z ↔ 2 * ‖z‖ ^ 2 ≤ 1 := by
  rw [columnHeight]
  by_cases h : 2 * ‖z‖ ^ 2 ≤ 1
  · rw [columnSine_of_le (by linarith)]
    exact iff_of_true (by linarith) h
  · exact iff_of_false (columnSine_lt_one (by linarith)).not_ge h

/-- At the edge of the disc the height of the column changes along the radius. -/
theorem fderiv_columnHeight_ne_zero {z : ℂ} (hz : columnHeight z = 1) :
    fderiv ℝ columnHeight z z ≠ 0 := by
  have h1 := one_le_columnHeight_iff.1 hz.ge
  have h2 : 2 * ‖z‖ ^ 2 = 1 := by
    rw [columnHeight, columnSine_of_le (by linarith)] at hz
    linarith
  have h3 : columnHeight =ᶠ[𝓝 z] fun w => 1 - (2 * ‖w‖ ^ 2 - 1) / 16 := by
    have h4 : Continuous fun w : ℂ => (2 * ‖w‖ ^ 2 - 1) / 16 := by fun_prop
    filter_upwards [(isOpen_lt h4 continuous_const).mem_nhds
      (show (2 * ‖z‖ ^ 2 - 1) / 16 < 1 / 32 by linarith)] with w hw using columnSine_of_le hw.le
  have h5 := (((((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul 2).sub_const 1).mul_const
    (16 : ℝ)⁻¹).const_sub 1
  rw [(h5.congr_of_eventuallyEq (h3.trans (.of_eq (funext fun w => by
    rw [div_eq_mul_inv])))).fderiv]
  have h0 : z ≠ 0 := fun h0 => by simp [h0] at h2
  simpa using h0

/-- **The function of the column** over the unit disc of a plane in the page.  It vanishes on a
closed set which the turn through the upper half keeps off the plane. -/
theorem IsPagePlane.exists_isColumnHeight [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (hG : IsPagePlane L π G) (h : IsSmoothTurn π T H) {K : Set M} (hK : IsClosed K)
    (hGK : ∀ z s, |s| ≤ Real.pi / 2 → H s (G z) ∉ K) :
    ∃ c, IsColumnHeight L π H c ∧ (∀ x ∈ K, c x = 0) ∧
      (∀ x ∉ ⋃ i, range (L i), π x = Complex.I → (1 ≤ c x ↔ x ∈ G '' {z | 2 * ‖z‖ ^ 2 ≤ 1})) ∧
      columnSide L π H G = {x | x ∉ (⋃ i, range (L i)) ∧ (π x).im < c x} := by
  have hd := hG.isLocalDiffeomorph_turnBox h
  have ho := hG.isOpenEmbedding_turnBox h
  have hi := ho.injective
  have hD := isCompact_closedBall (0 : ℂ) 1
  -- the times near the upper half at which the disc misses the closed set
  obtain ⟨u, v, hu, -, hu1, hDv, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) hD (hK.isOpen_compl.preimage ho.continuous)
    fun p hp => by
      have h4 := Real.arctan_strictMono.monotone hp.1.1
      have h5 := Real.arctan_strictMono.monotone hp.1.2
      rw [Real.arctan_neg, Real.arctan_one] at h4
      rw [Real.arctan_one] at h5
      exact hGK p.2 _ (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨χ, hχ, hχI, hχ1, B, hB, hBu, hχ0⟩ := Manifold.exists_contDiff_eq_one_near isCompact_Icc hu
    hu1
  obtain ⟨b, hb, hχb⟩ : ∃ b > 1, ∀ t ∈ Icc (-b) b, χ t = 1 := by
    obtain ⟨δ, hδ, hχδ⟩ := (hasBasis_nhdsSet_cthickening isCompact_Icc).mem_iff.1 hχ1
    have h1 : Icc (-1 : ℝ) 1 = closedBall 0 1 := by simp [Real.closedBall_eq_Icc]
    rw [h1, cthickening_closedBall hδ.le zero_le_one, Real.closedBall_eq_Icc, zero_sub,
      zero_add] at hχδ
    exact ⟨δ + 1, by linarith, hχδ⟩
  let φ : ℝ × ℂ → ℝ := fun p => χ p.1 * columnHeight p.2
  have hφ0 : ∀ p ∉ B ×ˢ closedBall (0 : ℂ) 1, φ p = 0 := fun p hp => by
    by_cases h1 : p.1 ∈ B
    · have h2 : 1 < ‖p.2‖ := not_le.1 fun h2 => hp ⟨h1, mem_closedBall_zero_iff.2 h2⟩
      rw [show φ p = χ p.1 * columnHeight p.2 from rfl, columnHeight_of_one_le h2.le, mul_zero]
    · rw [show φ p = χ p.1 * columnHeight p.2 from rfl, hχ0 _ h1, zero_mul]
  have hφ : ContDiff ℝ ∞ φ := (hχ.comp contDiff_fst).mul (contDiff_columnHeight.comp contDiff_snd)
  have hBD := hB.prod hD
  let c : M → ℝ := extend (turnBox H G) φ 0
  have hc : ∀ p, c (turnBox H G p) = φ p := hi.extend_apply φ 0
  have hc0 : ∀ x ∉ turnBox H G '' (B ×ˢ closedBall 0 1), c x = 0 := fun x hx => by
    by_cases hxG : x ∈ range (turnBox H G)
    · obtain ⟨p, rfl⟩ := hxG
      exact (hc p).trans (hφ0 p fun hp => hx (mem_image_of_mem _ hp))
    · exact extend_apply' _ _ _ hxG
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c :=
    Manifold.contMDiff_extend_zero hd hi hφ.contMDiff hBD hφ0
  have hh : ∀ z, 0 ≤ columnHeight z := fun z => columnSine_nonneg _
  have hturn : ∀ z s, |s| ≤ 2 * Real.arctan b → c (H s (G z)) = columnHeight z := fun z s hs => by
    obtain ⟨h1, h2⟩ := turnBox_tan (H := H) (G := G) hs z
    rw [← h1, hc, show φ _ = χ (Real.tan (s / 2)) * columnHeight z from rfl, hχb _ h2, one_mul]
  have ha : Real.pi / 2 < 2 * Real.arctan b := by
    have := Real.arctan_strictMono hb
    rw [Real.arctan_one] at this
    linarith
  have ha' : 2 * Real.arctan b < Real.pi := by linarith [Real.arctan_lt_pi_div_two b]
  have hcG : ∀ z, c (G z) = columnHeight z := fun z => by
    rw [← hturn z 0 (by rw [abs_zero]; linarith [Real.pi_pos]), h.turn_zero]
  -- off the plane
  have hoff : ∀ x ∉ ⋃ i, range (L i), π x = Complex.I → x ∉ range G → ∀ s, |s| ≤ 2 * Real.arctan b →
      c (H s x) = 0 := fun x hx hπ hxG s hs =>
    hc0 _ fun ⟨p, _, hp⟩ => hxG ⟨p.2, hG.eq_of_turnBox_eq h hx hπ (hs.trans_lt ha') hp⟩
  have hoff0 : ∀ x ∉ ⋃ i, range (L i), π x = Complex.I → x ∉ range G → c x = 0 :=
    fun x hx hπ hxG => by
      rw [← h.turn_zero x]
      exact hoff x hx hπ hxG 0 (by rw [abs_zero]; linarith [Real.pi_pos])
  have him : ∀ z s, (π (H s (G z))).im = Real.cos s := fun z s => by
    rw [h.angle_turn _ (hG.mem_page z).1, (hG.mem_page z).2]
    simp [Complex.exp_ofReal_mul_I_re]
  have hcn : ∀ x, 0 ≤ c x := fun x => by
    by_cases hx : x ∈ range (turnBox H G)
    · obtain ⟨p, rfl⟩ := hx
      exact (hc p).ge.trans' (mul_nonneg (hχI _).1 (hh _))
    · exact (hc0 x fun hx' => hx (image_subset_range _ _ hx')).ge
  refine ⟨c, ⟨hcs, hcn, ⟨_, ha, fun x hx hπ s hs => ?_⟩, fun x hx => ?_, fun x hx hπ hcx => ?_⟩,
    fun x hx => hc0 x ?_, fun x hx hπ => ?_, Subset.antisymm ?_ ?_⟩
  · by_cases hxG : x ∈ range G
    · obtain ⟨z, rfl⟩ := hxG
      exact (hturn z s hs).trans (hcG z).symm
    · exact (hoff x hx hπ hxG s hs).trans (hoff0 x hx hπ hxG).symm
  · have hx' : x ∉ turnBox H G '' (B ×ˢ closedBall 0 1) := by
      rintro ⟨p, -, rfl⟩
      exact h.turn_notMem _ (hG.mem_page _).1 hx
    filter_upwards [(hBD.image ho.continuous).isClosed.isOpen_compl.mem_nhds hx'] with y hy
      using hc0 y hy
  · obtain ⟨w, rfl⟩ : x ∈ range G := by_contra fun hxG => by
      rw [hoff0 x hx hπ hxG] at hcx
      exact zero_ne_one hcx
    refine ⟨mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G w w, hG.mfderiv_angle_mfderiv h w w, ?_⟩
    refine (mfderiv_comp_apply w (hcs.mdifferentiableAt (by simp))
      (hG.contMDiff.mdifferentiableAt (by simp)) w).symm.trans_ne ?_
    rw [show c ∘ G = columnHeight from funext hcG, mfderiv_eq_fderiv]
    exact fderiv_columnHeight_ne_zero ((hcG w).symm.trans hcx)
  · rintro ⟨p, hp, rfl⟩
    exact huv ⟨hBu hp.1, hDv hp.2⟩ hx
  · by_cases hxG : x ∈ range G
    · obtain ⟨w, rfl⟩ := hxG
      rw [hcG, one_le_columnHeight_iff, hG.injective.mem_set_image]
      rfl
    · rw [hoff0 x hx hπ hxG]
      exact iff_of_false (by norm_num) fun hx' => hxG (image_subset_range _ _ hx')
  · rintro x (hx | ⟨z, s, hs, hz, rfl⟩)
    · exact ⟨hx.1, hx.2.trans_le (hcn x)⟩
    · refine ⟨h.turn_notMem _ (hG.mem_page _).1, ?_⟩
      rwa [him, hturn z s (hs.trans ha.le)]
  · rintro x ⟨hx, hxc⟩
    by_cases h0 : (π x).im < 0
    · exact .inl ⟨hx, h0⟩
    · obtain ⟨p, -, rfl⟩ : x ∈ turnBox H G '' (B ×ˢ closedBall 0 1) := by
        by_contra hxG
        exact h0 (hxc.trans_eq (hc0 x hxG))
      rw [hc] at hxc
      have h1 := him p.2 (2 * Real.arctan p.1)
      refine .inr ⟨p.2, 2 * Real.arctan p.1, not_lt.1 fun h2 => h0 ?_, ?_, rfl⟩
      · refine h1.trans_lt ?_
        rw [← Real.cos_abs]
        have h3 := Real.neg_pi_div_two_lt_arctan p.1
        have h4 := Real.arctan_lt_pi_div_two p.1
        exact Real.cos_neg_of_pi_div_two_lt_of_lt h2
          (abs_lt.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      · rw [← h1]
        exact hxc.trans_le (mul_le_of_le_one_left (hh _) (hχI _).2)

end FurtherProofs.ContactClass

end
