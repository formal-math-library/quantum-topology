/-
Lemmas only: short lines of the field in a thin band below the rounding.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.CollarMotion
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.MiddleSlab
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.SignBalance

/-!
# A thin band below the rounding

In a band of values below one a line of the field is no longer than a multiple of the rise of the
value.  So in a thin enough band below the rounding the points near those of bounded balance form a
compact set inside a given neighbourhood of the points of bounded balance on the rounding.

## Main results

* `FloerLinks.Lattice.exists_curve_length`
* `FloerLinks.Lattice.exists_bandEnds`
-/

noncomputable section

open Set Function Filter Topology Metric Grid.Cubical
open scoped ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex}

/-- A curve of the field in the coordinates of the lattice is one in space. -/
theorem hasDerivAt_spaceCurve {T : Space ≃L[ℝ] ℝ × ℝ × ℝ} (hT : ⇑T = latticeCoords N)
    (hTs : ∀ w, T.symm w = (N : ℝ)⁻¹ • !₂[w.2.1, w.1, w.2.2]) {γ : ℝ → ℝ × ℝ × ℝ} {k t : ℝ}
    (h : HasDerivAt γ (k • collarField L.sheets (γ t)) t) :
    HasDerivAt (fun u => T.symm (γ u)) (k • collarSpaceField N L.sheets (T.symm (γ t))) t := by
  refine (T.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_
  show T.symm (k • collarField L.sheets (γ t)) = _
  rw [map_smul, hTs, collarSpaceField, ← hT, T.apply_symm_apply]

/-- In a band below one a line of the field is no longer than a multiple of the rise of the
value. -/
theorem exists_curve_length (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) {a : ℝ} (ha : 7 / 8 < a) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∀ (γ : ℝ → Space) (τ : ℝ), 0 ≤ τ →
      (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openRegion N L.sheets c₀ ∧
        spaceValue N κ L.sheets (γ t) ∈ Icc a (15 / 16) ∧
        ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarSpaceField N L.sheets (γ t)) t) →
      dist (γ 0) (γ τ) ≤
        ℓ * (spaceValue N κ L.sheets (γ τ) - spaceValue N κ L.sheets (γ 0)) := by
  set U := openRegion N L.sheets c₀
  set F := spaceValue N κ L.sheets
  set W := collarSpaceField N L.sheets
  obtain ⟨hWs, hWpos⟩ := contDiffOn_collarSpaceField (L := L) (c₀ := c₀) hN hac
  have hU : IsOpen U := isOpen_openRegion hac
  have hFs : ContDiffOn ℝ ∞ F U := contDiffOn_spaceValue hac hκ hκ₁
  set B := {y ∈ U | F y ∈ Icc a (15 / 16)}
  have hB : IsCompact B := isCompact_spaceBand hN hac hκ hκ₁ ha (by norm_num)
  have hpos : ∀ y ∈ B, 0 < fderiv ℝ F y (W y) := fun y hy =>
    hWpos κ hκ hκ₁ y hy.1 (hy.2.2.trans_lt (by norm_num))
  have hcont : ContinuousOn (fun y => ‖W y‖ / fderiv ℝ F y (W y)) B :=
    (hWs.continuousOn.mono fun y hy => hy.1).norm.div
      (((hFs.continuousOn_fderiv_of_isOpen hU (by simp)).mono fun y hy => hy.1).clm_apply
        (hWs.continuousOn.mono fun y hy => hy.1)) fun y hy => (hpos y hy).ne'
  obtain ⟨ℓ, hℓ⟩ := hB.exists_bound_of_continuousOn hcont
  refine ⟨max ℓ 0, le_max_right _ _, fun γ τ hτ hγ => ?_⟩
  have hdiff : ∀ t ∈ Icc (0 : ℝ) τ, ∃ v : Space, HasDerivAt γ v t ∧
      HasDerivAt (fun u => F (γ u)) (fderiv ℝ F (γ t) v) t ∧
      ‖v‖ ≤ max ℓ 0 * fderiv ℝ F (γ t) v := fun t ht => by
    obtain ⟨hU', hv, k, hk, hd⟩ := hγ t ht
    refine ⟨_, hd, ((hFs.contDiffAt (hU.mem_nhds hU')).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hd, ?_⟩
    have hb := (le_abs_self _).trans ((hℓ (γ t) ⟨hU', hv⟩).trans (le_max_left ℓ 0))
    rw [div_le_iff₀ (hpos _ ⟨hU', hv⟩)] at hb
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb hk
  choose! v hv hFv hle using hdiff
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun u => γ u - γ 0) (f' := v) (B := fun u => max ℓ 0 * (F (γ u) - F (γ 0)))
    (B' := fun u => max ℓ 0 * fderiv ℝ F (γ u) (v u))
    (fun u hu => ((hv u hu).sub_const _).continuousAt.continuousWithinAt)
    (fun u hu => ((hv u (Ico_subset_Icc_self hu)).sub_const _).hasDerivWithinAt) (by simp)
    (fun u hu => (((hFv u hu).sub_const _).const_mul _).continuousAt.continuousWithinAt)
    (fun u hu => (((hFv u (Ico_subset_Icc_self hu)).sub_const _).const_mul _).hasDerivWithinAt)
    (fun u hu => hle u (Ico_subset_Icc_self hu)) (right_mem_Icc.2 hτ)
  rwa [dist_comm, dist_eq_norm]

/-- In a band of values between seven eighths and one, bounded balance is read by the balance. -/
theorem isBalancedWithin_iff (hac : ∀ u, IsAcuteAt L.sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    {y : Space} (h : 7 / 8 < spaceValue N κ L.sheets y) (h₁ : spaceValue N κ L.sheets y < 1)
    {c : ℝ} :
    (IsBalancedWithin N κ L c y ↔ |signBalance N κ L y| ≤ c) ∧
      ContinuousAt (signBalance N κ L) y := by
  rw [spaceValue_eq] at h h₁
  have hpos : 0 < faceShare L.sheets (vertexNear N y) (octantOf N y)
      (magnified N κ (vertexNear N y) y) :=
    faceShare_pos ((by norm_num : (0 : ℝ) < 7 / 8).trans h) h₁
  refine ⟨?_, ((fderiv_signBalance hκ hκ₁ hac h h₁).1.self_of_nhds).continuousAt⟩
  rw [signBalance, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  rfl

/-- **A thin band below the rounding.**  Its points near those of bounded balance form a compact set
inside the given neighbourhood, and the band is so thin that two lines across it are shorter. -/
theorem exists_bandEnds (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    {c : ℝ} {W : Set Space} (hW : IsOpen W) {g : Space → ℂ} (hgc : Continuous g)
    (hsub : ∀ y ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets y = 15 / 16 →
      IsBalancedWithin N κ L c y → y ∈ W ∧ g y ≠ 0) :
    ∃ b : ℝ, 7 / 8 < b ∧ b < 15 / 16 ∧ ∃ K, IsCompact K ∧ K ⊆ W ∧ (∀ p ∈ K, g p ≠ 0) ∧
      ∃ ℓ : ℝ, 0 ≤ ℓ ∧
        (∀ (γ : ℝ → Space) (τ : ℝ), 0 ≤ τ →
          (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openRegion N L.sheets c₀ ∧
            spaceValue N κ L.sheets (γ t) ∈ Icc b (15 / 16) ∧
            ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarSpaceField N L.sheets (γ t)) t) →
          dist (γ 0) (γ τ) ≤ ℓ * (15 / 16 - b)) ∧
        ∀ x ∈ openRegion N L.sheets c₀, spaceValue N κ L.sheets x ∈ Icc b (15 / 16) →
          IsBalancedWithin N κ L c x → ∀ p ∈ openRegion N L.sheets c₀,
            spaceValue N κ L.sheets p ∈ Icc b (15 / 16) → dist p x ≤ 2 * (ℓ * (15 / 16 - b)) →
              p ∈ K := by
  set U := openRegion N L.sheets c₀
  set F := spaceValue N κ L.sheets
  set β := signBalance N κ L
  set a : ℝ := (7 / 8 + 15 / 16) / 2 with ha
  have ha₇ : 7 / 8 < a := by rw [ha]; norm_num
  obtain ⟨ℓ, hℓ, hlen⟩ := exists_curve_length (c₀ := c₀) hN hac hκ hκ₁ ha₇
  set B := {y ∈ U | F y ∈ Icc a (15 / 16)}
  have hB : IsCompact B := isCompact_spaceBand hN hac hκ hκ₁ ha₇ (by norm_num)
  have hbal : ∀ y ∈ B, (IsBalancedWithin N κ L c y ↔ |β y| ≤ c) ∧ ContinuousAt β y := fun y hy =>
    isBalancedWithin_iff hac hκ hκ₁ (ha₇.trans_le hy.2.1) (hy.2.2.trans_lt (by norm_num))
  set C := B ∩ (fun y => |β y|) ⁻¹' Iic c
  have hβc : ContinuousOn (fun y => |β y|) B := fun y hy =>
    (hbal y hy).2.abs.continuousWithinAt
  have hC : IsCompact C := hB.of_isClosed_subset
    (hβc.preimage_isClosed_of_isClosed hB.isClosed isClosed_Iic) inter_subset_left
  have hFc : ContinuousOn F U := (contDiffOn_spaceValue hac hκ hκ₁).continuousOn
  set E := C ∩ F ⁻¹' {15 / 16}
  have hE : IsCompact E := hC.of_isClosed_subset
    ((hFc.mono fun y hy => hy.1.1).preimage_isClosed_of_isClosed hC.isClosed isClosed_singleton)
    inter_subset_left
  have hEW : E ⊆ W ∩ {y | g y ≠ 0} := fun y hy =>
    hsub y hy.1.1.1 hy.2 ((hbal y hy.1.1).1.2 hy.1.2)
  obtain ⟨ε, hε, hεW⟩ := hE.exists_cthickening_subset_open
    (hW.inter (isOpen_ne_fun hgc continuous_const)) hEW
  -- the band so thin that its balanced points are near those on the rounding
  obtain ⟨b₁, hb₁, hb₁near⟩ : ∃ b₁ < (15 : ℝ) / 16, ∀ y ∈ C, b₁ ≤ F y → y ∈ thickening
      (ε / 2) E := by
    rcases (C \ thickening (ε / 2) E).eq_empty_or_nonempty with h0 | hne
    · exact ⟨a, by rw [ha]; norm_num, fun y hy _ => sdiff_eq_empty.1 h0 hy⟩
    obtain ⟨y₀, hy₀, hmax⟩ := (hC.diff isOpen_thickening).exists_isMaxOn hne
      (hFc.mono fun y hy => hy.1.1.1)
    have hlt : F y₀ < 15 / 16 := lt_of_le_of_ne hy₀.1.1.2.2 fun he =>
      hy₀.2 (self_subset_thickening (by linarith) _ ⟨hy₀.1, he⟩)
    refine ⟨(F y₀ + 15 / 16) / 2, by linarith, fun y hy hle => by_contra fun hn => ?_⟩
    linarith [(isMaxOn_iff.1 hmax) y ⟨hy, hn⟩]
  obtain ⟨b, hab, hb₁b, hb15, hbℓ⟩ : ∃ b, a ≤ b ∧ b₁ ≤ b ∧ b < 15 / 16 ∧
      2 * (ℓ * (15 / 16 - b)) ≤ ε / 2 := by
    refine ⟨max (max a b₁) (15 / 16 - ε / (4 * (ℓ + 1))), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), max_lt (max_lt (by rw [ha]; norm_num) hb₁)
        (by linarith [div_pos hε (show 0 < 4 * (ℓ + 1) by linarith)]), ?_⟩
    have h := le_max_right (max a b₁) (15 / 16 - ε / (4 * (ℓ + 1)))
    have h' : ε / (4 * (ℓ + 1)) * (ℓ + 1) = ε / 4 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left (sub_le_comm.1 h) hℓ,
      div_pos hε (show 0 < 4 * (ℓ + 1) by linarith)]
  refine ⟨b, ha₇.trans_le hab, hb15, {y ∈ U | F y ∈ Icc b (15 / 16)} ∩ cthickening ε E,
    (isCompact_spaceBand hN hac hκ hκ₁ (ha₇.trans_le hab) (by norm_num)).inter_right
      isClosed_cthickening, fun y hy => (hεW hy.2).1, fun y hy => (hεW hy.2).2, ℓ, hℓ,
    fun γ τ hτ hγ => ?_, fun x hxU hx hxb p hpU hp hd => ⟨⟨hpU, hp⟩, ?_⟩⟩
  · refine (hlen γ τ hτ fun t ht => ?_).trans (mul_le_mul_of_nonneg_left ?_ hℓ)
    · obtain ⟨h₁, h₂, h₃⟩ := hγ t ht
      exact ⟨h₁, ⟨hab.trans h₂.1, h₂.2⟩, h₃⟩
    · linarith [(hγ 0 (left_mem_Icc.2 hτ)).2.1.1, (hγ τ (right_mem_Icc.2 hτ)).2.1.2]
  · have hxC : x ∈ C :=
      ⟨⟨hxU, hab.trans hx.1, hx.2⟩, (hbal x ⟨hxU, hab.trans hx.1, hx.2⟩).1.1 hxb⟩
    obtain ⟨z, hz, hzx⟩ := mem_thickening_iff.1 (hb₁near x hxC (hb₁b.trans hx.1))
    exact mem_cthickening_of_dist_le p z ε E hz (by linarith [dist_triangle p x z])

end FloerLinks.Lattice

end
