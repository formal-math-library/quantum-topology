/-
Lemmas only: twins whose sutures are pushed into the faces of one sign.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Field
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Sheet
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CarriedSheet
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.SignBalance
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# Pushed twins

Let a smooth balance near the edge of a model lie between minus one and one, be one of these
exactly next to one sign only, and not fall along the tangent vectors on which the sign of the
model grows.  Then a twin with the same model is as little negative as wanted on the side of one
sign where the balance is off the other extreme, and at most minus one at that extreme.  In between
it differs from a falling function of the balance by as little in slope as wanted, so the rim of a
parallel sheet of this twin lies where the faces of that sign have little weight and runs nearly
along a level of the balance.

## Main results

* `FloerLinks.Lattice.IsModel.exists_pushedTwin_of_balance`, `IsModel.exists_pushedTwin`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- A point of the edge of a model lies over a point of space on the frontier of the rounded
part. -/
theorem IsModel.exists_space_of_mem_edge (hN : 0 < N) (hac : ∀ v, IsAcuteAt L.sheets v)
    (h : IsModel N κ L c₀ P e) {x : SphereThree} (hx : x ∈ P.edge) :
    ∃ y, Canon.toSphereThree y = e x ∧ y ∈ frontier (roundedPart N κ L.sheets c₀) := by
  have hf : e x ∈ frontier (roundedSide N κ L.sheets c₀) := h.edge ▸ mem_image_of_mem e hx
  obtain ⟨y, hy⟩ : e x ∈ range Canon.toSphereThree := by
    rw [Canon.range_toSphereThree]
    exact fun he => northPole_notMem_frontier_roundedSide hN hac h.pos h.le_one
      L.squares.finite_toSet (he ▸ hf)
  exact ⟨y, hy, (toSphereThree_mem_frontier_roundedSide_iff hac h.pos h.le_one).1 (hy ▸ hf)⟩

/-- Along the frontier the differential of the height is a multiple of that of the share. -/
theorem IsModel.exists_fderiv_height_eq_smul (hN : 0 < N) (hac : ∀ v, IsAcuteAt L.sheets v)
    (h : IsModel N κ L c₀ P e) {x : SphereThree} (hx : x ∈ P.edge) {y : Space}
    (hy : Canon.toSphereThree y = e x) :
    ∃ c : ℝ, fderiv ℝ (fun z => P.height (e.symm (Canon.toSphereThree z))) y =
      c • fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y := by
  have hfr : y ∈ frontier (roundedPart N κ L.sheets c₀) :=
    (toSphereThree_mem_frontier_roundedSide_iff hac h.pos h.le_one).1
      (hy ▸ h.edge ▸ mem_image_of_mem e hx)
  obtain ⟨hy₁, hy₂⟩ := (mem_frontier_roundedPart_iff hN hac h.pos h.le_one).1 hfr
  refine exists_eq_smul_of_eventually_nonneg (a := 15 / 16)
    (contDiff_sectorValue.differentiable (by simp) y).hasFDerivAt
    ((Detection.comp_toSphereThree
      (P.isCompactSide.contMDiff.comp e.symm.contMDiff)).1.differentiable (by simp) y).hasFDerivAt
    hy₂ (by simpa [hy] using show P.height x = 0 from hx) ?_ ?_
  · intro h0
    obtain ⟨w, hd⟩ := exists_fderiv_sectorValue_neg hN h.pos (hac (vertexNear N y))
      (o := octantOf N y) (y := y) (by rw [hy₂]; norm_num) (by rw [hy₂]; norm_num)
    rw [h0, zero_apply] at hd
    exact lt_irrefl _ hd
  · filter_upwards [eventually_mem_roundedPart_iff hac h.pos h.le_one hy₁] with z hz hFz
    obtain ⟨u, hu, huz⟩ : Canon.toSphereThree z ∈ e '' P.side :=
      h.side ▸ (toSphereThree_mem_roundedSide_iff hac h.pos h.le_one).2 (hz.1.2 hFz)
    simpa [← huz] using show 0 ≤ P.height u from hu

/-- A function that is smooth near a compact set is there equal to a function smooth
everywhere. -/
theorem exists_contMDiff_eventuallyEq {b : SphereThree → ℝ} {K : Set SphereThree}
    (hK : IsCompact K) (hb : ∀ u ∈ K, ∀ᶠ z in 𝓝 u, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ b z) :
    ∃ G : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G ∧ ∀ u ∈ K, G =ᶠ[𝓝 u] b := by
  obtain ⟨t, ht, hKt, htU⟩ := exists_compact_between hK isOpen_interior
    (show K ⊆ interior {z | ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ b z} from
      fun u hu => mem_interior_iff_mem_nhds.2 (hb u hu))
  obtain ⟨f, hf, hf₀, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := (⊤ : ℕ∞))
    hK.isClosed hKt
  refine ⟨fun z => f z * b z, fun z => ?_, fun u hu => ?_⟩
  · by_cases hz : z ∈ t
    · exact f.contMDiff.contMDiffAt.mul (interior_subset (htU hz) :)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ht.isClosed.isOpen_compl.mem_nhds hz] with w hw
      simp [hf₀ w hw]
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hf u hu] with w hw
    simp [hw]

set_option maxHeartbeats 400000 in
/-- **The pushed twin of a balance.**  If a balance near the edge is one of `-1`, `1` exactly next
to one sign only and does not fall where the sign grows, a twin with the same model is at least
`-ε` on the side of the sign `a` where the balance is at least `c`, and at most minus one where it
is that of the other sign only.  In between the balance is off that extreme, and the twin
grows along vectors bounded by any given multiple of the growth of the balance. -/
theorem IsModel.exists_pushedTwin_of_balance (hN : 0 < N) (hac : ∀ v, IsAcuteAt L.sheets v)
    (h : IsModel N κ L c₀ P e) (hfill : P.filled = ∅) {a : ℝ} (ha : a ^ 2 = 1) {B : Space → ℝ}
    (hB : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x →
      ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ B z)
    (hbound : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → |B y| ≤ 1)
    (hpure : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → ∀ b : Bool,
      (IsPureAt N κ L y b ↔ B y = if b then -1 else 1))
    (htrans : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → ¬IsPureAt N κ L y true →
      ¬IsPureAt N κ L y false → ∃ w : Space, (∀ p, ¬IsInOverlap N κ y p → w (axisIndex p) = 0) ∧
        fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y w = 0 ∧
          0 < fderiv ℝ (fun z => P.sign (e.symm (Canon.toSphereThree z))) y w ∧
            0 ≤ balanceSlope N κ L y w ∧ 0 ≤ fderiv ℝ B y w)
    {c ε : ℝ} (hc : -1 < c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Λ : ℝ, ∃ P₂, IsTwin P P₂ ∧ IsModel N κ L c₀ P₂ e ∧
      ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x →
        (c ≤ a * B y → -ε ≤ Detection.Collar.part P₂ a x) ∧
        (a * B y ≤ -1 → Detection.Collar.part P₂ a x ≤ -1) ∧
        (-1 < Detection.Collar.part P₂ a x → Detection.Collar.part P₂ a x < -ε →
          -1 + δ ≤ a * B y ∧ ∀ w, 0 < a * fderiv ℝ B y w → ‖w‖ ≤ Λ * (a * fderiv ℝ B y w) →
            0 < fderiv ℝ (fun z =>
              Detection.Collar.part P₂ a (e.symm (Canon.toSphereThree z))) y w) := by
  have haa : ∀ r : ℝ, a * (a * r) = r := fun r => by rw [← mul_assoc, ← sq, ha, one_mul]
  -- the balance of the sign, read on the piece
  set b : SphereThree → ℝ := fun u => a * B (Canon.ofSphereThree (e u)) with hbdef
  have hby : ∀ {x y}, Canon.toSphereThree y = e x → b x = a * B y := fun hy => by
    rw [hbdef]
    dsimp only
    rw [← hy, Canon.ofSphereThree_toSphereThree]
  have hbsmooth : ∀ u ∈ P.edge, ∀ᶠ z in 𝓝 u, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ b z := by
    intro u hu
    obtain ⟨y, hy, -⟩ := h.exists_space_of_mem_edge hN hac hu
    have hne : e u ≠ SphereThree.northPole := hy ▸ Canon.toSphereThree_ne_northPole y
    have hcont : ContinuousAt (fun z => Canon.ofSphereThree (e z)) u :=
      (Canon.continuousOn_ofSphereThree.continuousAt
        (isOpen_compl_singleton.mem_nhds hne)).comp e.continuous.continuousAt
    filter_upwards [hcont.eventually (show ∀ᶠ z in 𝓝 (Canon.ofSphereThree (e u)),
        ContDiffAt ℝ ∞ B z by rw [← hy, Canon.ofSphereThree_toSphereThree]; exact hB u hu y hy),
      e.continuous.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hne)] with z hz hzn
    exact contMDiffAt_const.mul (hz.contMDiffAt.comp z
      ((Canon.contMDiffOn_ofSphereThree.contMDiffAt
        (isOpen_compl_singleton.mem_nhds hzn)).comp z e.contMDiff.contMDiffAt))
  have hbcont : ContinuousOn b P.edge := fun u hu =>
    (hbsmooth u hu).self_of_nhds.continuousAt.continuousWithinAt
  -- next to one sign only the sign has its own
  have hhi : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → 1 ≤ a * B y →
      0 < a * P.sign x := by
    intro x hx y hy h1
    have hb := abs_le.1 (hbound x hx y hy)
    rcases eq_or_eq_neg_of_sq_eq_sq a 1 (by rw [ha, one_pow]) with rfl | rfl
    · simpa using h.sign_pos x hx y hy ((hpure x hx y hy false).2 (by simp; linarith))
    · simpa using h.sign_neg x hx y hy ((hpure x hx y hy true).2 (by simp; linarith))
  have hlo : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → a * B y ≤ -1 →
      a * P.sign x < 0 := by
    intro x hx y hy h1
    have hb := abs_le.1 (hbound x hx y hy)
    rcases eq_or_eq_neg_of_sq_eq_sq a 1 (by rw [ha, one_pow]) with rfl | rfl
    · simpa using h.sign_neg x hx y hy ((hpure x hx y hy true).2 (by simp; linarith))
    · simpa using h.sign_pos x hx y hy ((hpure x hx y hy false).2 (by simp; linarith))
  -- bounds by compactness
  have hσc : Continuous fun u => a * P.sign u := continuous_const.mul P.continuous_sign
  obtain ⟨c', hc', hc'c, hc'σ⟩ : ∃ c', -1 < c' ∧ c' ≤ c ∧
      ∀ x ∈ P.edge, b x ≤ c' → a * P.sign x < 0 := by
    set K := P.edge ∩ (fun u => a * P.sign u) ⁻¹' Ici 0 with hKdef
    rcases K.eq_empty_or_nonempty with hK | hK
    · exact ⟨c, hc, le_rfl, fun x hx _ => lt_of_not_ge fun h1 =>
        (hK ▸ notMem_empty x : x ∉ K) ⟨hx, h1⟩⟩
    · obtain ⟨z, hz, hmin⟩ := (P.isCompact_edge.inter_right (isClosed_Ici.preimage hσc))
        |>.exists_isMinOn hK (hbcont.mono inter_subset_left)
      have hz1 : -1 < b z := by
        by_contra! h1
        obtain ⟨y, hy, -⟩ := h.exists_space_of_mem_edge hN hac hz.1
        exact (hlo z hz.1 y hy (hby hy ▸ h1)).not_ge hz.2
      exact ⟨min c ((b z - 1) / 2), lt_min hc (by linarith), min_le_left _ _, fun x hx h1 =>
        lt_of_not_ge fun h2 => by
          have := isMinOn_iff.1 hmin x ⟨hx, h2⟩
          linarith [min_le_right c ((b z - 1) / 2)]⟩
  obtain ⟨s₀, hs₀, hs₀le⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧
      ∀ x ∈ P.edge, b x ≤ c' ∨ 1 ≤ b x → s₀ < |a * P.sign x| := by
    obtain ⟨s₀, hs₀, hle⟩ := (P.isCompact_edge.of_isClosed_subset
      (hbcont.preimage_isClosed_of_isClosed P.isCompact_edge.isClosed
        (isClosed_Iic.union isClosed_Ici)) inter_subset_left :
        IsCompact (P.edge ∩ b ⁻¹' (Iic c' ∪ Ici 1))).exists_forall_le' hσc.abs.continuousOn
      (a := 0) (by
        rintro x ⟨hx, h1 | h1⟩
        · exact abs_pos.2 (hc'σ x hx h1).ne
        · obtain ⟨y, hy, -⟩ := h.exists_space_of_mem_edge hN hac hx
          exact abs_pos.2 (hhi x hx y hy (hby hy ▸ h1)).ne')
    exact ⟨s₀ / 2, half_pos hs₀, fun x hx h1 => by linarith [hle x ⟨hx, h1⟩]⟩
  obtain ⟨C, hC₀, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ P.edge, |a * P.sign x| ≤ C := by
    obtain ⟨C, hC⟩ := P.isCompact_edge.exists_bound_of_continuousOn hσc.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  -- the push: all of it at one extreme, none from `c'` on
  set H : ℝ → ℝ := fun r => 2 * (1 - Real.smoothTransition ((r + 1) / (c' + 1))) with hHdef
  have hH : ContDiff ℝ ∞ H := contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)))
  have hH0 : ∀ r, 0 ≤ H r := fun r =>
    mul_nonneg two_pos.le (sub_nonneg.2 (Real.smoothTransition.le_one _))
  have hH1 : ∀ r, r ≤ -1 → H r = 2 := fun r hr => by
    simp only [hHdef]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero, mul_one]
  have hHc : ∀ r, c' ≤ r → H r = 0 := fun r hr => by
    simp only [hHdef]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
      sub_self, mul_zero]
  have hHanti : Antitone H := fun r s hrs => mul_le_mul_of_nonneg_left (sub_le_sub_left
    (Real.smoothTransition.monotone ((div_le_div_iff_of_pos_right (by linarith)).2
      (by linarith))) _) two_pos.le
  -- where it is neither small nor above one it is steep
  obtain ⟨δ, hδ, hband⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ r, ε / 2 ≤ H r → H r ≤ 1 →
      -1 + δ ≤ r ∧ r < c' ∧ deriv H r ≤ -δ := by
    have hKc : IsCompact (Icc (-1) c' ∩ H ⁻¹' Icc (ε / 2) 1) :=
      isCompact_Icc.inter_right (isClosed_Icc.preimage hH.continuous)
    obtain ⟨δ, hδ, hle⟩ := hKc.exists_forall_le'
      (f := fun r => min (r + 1) (-deriv H r)) (a := 0)
      ((continuous_id.add continuous_const).min
        (hH.continuous_deriv (by simp)).neg).continuousOn (by
      rintro r ⟨⟨h1, h2⟩, h3, h4⟩
      have h1' : -1 < r := h1.lt_of_ne fun e => by
        rw [hH1 r e.ge] at h4
        linarith
      have h2' : r < c' := h2.lt_of_ne fun e => by
        rw [hHc r e.ge] at h3
        linarith
      have hd : HasDerivAt H
          (2 * -(deriv Real.smoothTransition ((r + 1) / (c' + 1)) * (1 / (c' + 1)))) r :=
        ((((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp r
          (((hasDerivAt_id' r).add_const 1).div_const (c' + 1))).const_sub 1).const_mul 2
      refine lt_min (by linarith) ?_
      rw [hd.deriv, neg_pos, mul_neg, neg_lt_zero]
      exact mul_pos two_pos (mul_pos (Port.deriv_smoothTransition_pos
        (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith)))
        (one_div_pos.2 (by linarith))))
    refine ⟨δ, hδ, fun r h1 h2 => ?_⟩
    have h3 : -1 < r := by
      by_contra! h3
      linarith [hH1 r h3]
    have h4 : r < c' := by
      by_contra! h4
      linarith [hHc r h4]
    obtain ⟨h5, h6⟩ := le_min_iff.1 (hle r ⟨⟨h3.le, h4.le⟩, h1, h2⟩)
    exact ⟨by linarith, h4, by linarith⟩
  obtain ⟨G, hG, hGeq⟩ := exists_contMDiff_eventuallyEq (b := H ∘ b) P.isCompact_edge
    fun u hu => (hbsmooth u hu).mono fun z hz => hH.contMDiff.contMDiffAt.comp z hz
  refine ⟨δ, hδ, fun Λ => ?_⟩
  -- the slope of the sign
  obtain ⟨A, hA₀, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x →
      ‖fderiv ℝ (fun z => P.sign (e.symm (Canon.toSphereThree z))) y‖ ≤ A := by
    have hK : IsCompact ((fun u => Canon.ofSphereThree (e u)) '' P.edge) :=
      P.isCompact_edge.image_of_continuousOn fun u hu => by
        obtain ⟨y, hy, -⟩ := h.exists_space_of_mem_edge hN hac hu
        exact ((Canon.continuousOn_ofSphereThree.continuousAt (isOpen_compl_singleton.mem_nhds
          (hy ▸ Canon.toSphereThree_ne_northPole y))).comp
            e.continuous.continuousAt).continuousWithinAt
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn ((Detection.comp_toSphereThree
      (P.contMDiff_sign.comp e.symm.contMDiff)).1.continuous_fderiv (by simp)).continuousOn
    exact ⟨max A 0, le_max_right _ _, fun x hx y hy =>
      (hA y ⟨x, hx, by simp [← hy, Canon.ofSphereThree_toSphereThree]⟩).trans (le_max_left _ _)⟩
  set k := min (ε / (2 * (C + 1))) (δ / (2 * (A * |Λ| + 1))) with hkdef
  have hk : 0 < k := lt_min (div_pos hε (by linarith)) (div_pos hδ (by positivity))
  have hkC : k * C ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (ε / (2 * (C + 1)))
      (δ / (2 * (A * |Λ| + 1)))) (by linarith : (0 : ℝ) ≤ C + 1)
    rw [← hkdef, div_mul_eq_mul_div, mul_comm 2 (C + 1), ← div_div,
      mul_div_cancel_right₀ _ (by linarith : C + 1 ≠ 0)] at h1
    linarith
  have hkA : k * (A * |Λ|) < δ := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (ε / (2 * (C + 1)))
      (δ / (2 * (A * |Λ| + 1)))) (by positivity : (0 : ℝ) ≤ A * |Λ| + 1)
    rw [← hkdef, div_mul_eq_mul_div, mul_comm 2 (A * |Λ| + 1), ← div_div,
      mul_div_cancel_right₀ _ (by positivity : A * |Λ| + 1 ≠ 0)] at h1
    linarith
  set T : ℝ → ℝ := fun r => Real.smoothTransition (r / s₀) with hTdef
  -- the pushed sign
  set σ : SphereThree → ℝ := fun u => a * P.sign u with hσdef
  set q : SphereThree → ℝ := fun u => k * σ u + 2 * T (σ u) - G u * T (-σ u) with hqdef
  have hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ := contMDiff_const.mul P.contMDiff_sign
  have hT : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)
  have hTm : Monotone T := fun r s hrs => Real.smoothTransition.monotone (by gcongr)
  have hT0 : ∀ r, r ≤ 0 → T r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hr hs₀.le)
  have hT1 : ∀ r, s₀ ≤ r → T r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div hs₀).2 hr)
  have hTn : ∀ r, 0 ≤ T r := fun r => Real.smoothTransition.nonneg _
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q := ((contMDiff_const.mul hσ).add
    (contMDiff_const.mul (hT.contMDiff.comp hσ))).sub (hG.mul (hT.contMDiff.comp hσ.neg))
  have hG0 : ∀ x ∈ P.edge, G x = H (b x) := fun x hx => (hGeq x hx).eq_of_nhds
  -- its signs
  have hqpos : ∀ x, 0 < σ x → k * σ x ≤ q x ∧ q x = k * σ x + 2 * T (σ x) := fun x hx => by
    simp only [hqdef, hT0 (-σ x) (by linarith), mul_zero, sub_zero, and_true]
    exact le_add_of_nonneg_right (mul_nonneg two_pos.le (hTn _))
  have hqnp : ∀ x, σ x ≤ 0 → q x = k * σ x - G x * T (-σ x) := fun x hx => by
    simp [hqdef, hT0 _ hx]
  have hqneg : ∀ x ∈ P.edge, σ x < 0 → q x < 0 := fun x hx hneg => by
    rw [hqnp x hneg.le, hG0 x hx]
    nlinarith [mul_pos hk (neg_pos.2 hneg), mul_nonneg (hH0 (b x)) (hTn (-σ x))]
  have hq0 : ∀ x, σ x = 0 → q x = 0 := fun x hx => by
    simp [hqnp x hx.le, hx, hT0 0 le_rfl]
  have hsgn : ∀ x ∈ P.edge,
      (0 < a * q x ↔ 0 < P.sign x) ∧ (a * q x = 0 ↔ P.sign x = 0) := by
    intro x hx
    have hp : ∀ r, 0 < r → σ x = r → 0 < q x := fun r hr hr' =>
      lt_of_lt_of_le (mul_pos hk (hr' ▸ hr)) (hqpos x (hr' ▸ hr)).1
    rcases eq_or_eq_neg_of_sq_eq_sq a 1 (by rw [ha, one_pow]) with rfl | rfl <;>
      rcases lt_trichotomy (σ x) 0 with h1 | h1 | h1 <;>
      first
        | (have h2 := hqneg x hx h1; simp only [hσdef] at h1
           constructor <;> constructor <;> intro h3 <;> linarith)
        | (have h2 := hq0 x h1; simp only [hσdef] at h1
           constructor <;> constructor <;> intro h3 <;> linarith)
        | (have h2 := hp _ h1 rfl; simp only [hσdef] at h1
           constructor <;> constructor <;> intro h3 <;> linarith)
  have hfar : ∀ x ∈ P.edge, b x ≤ c' → σ x < -s₀ := fun x hx h1 => by
    have h2 : σ x < 0 := hc'σ x hx h1
    have h3 := hs₀le x hx (.inl h1)
    rw [abs_of_neg h2] at h3
    linarith
  have hlow : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → a * B y ≤ -1 → q x ≤ -2 := by
    intro x hx y hy h1
    have h2 := hfar x hx (by rw [hby hy]; linarith)
    rw [hqnp x (by linarith), hG0 x hx, hby hy, hH1 _ h1, hT1 _ (by linarith), mul_one]
    nlinarith [mul_pos hk (show 0 < -σ x by linarith)]
  have hhigh : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → 1 ≤ a * B y → 2 ≤ q x := by
    intro x hx y hy h1
    have hpos : 0 < σ x := hhi x hx y hy h1
    have h2 := hs₀le x hx (.inr (hby hy ▸ h1))
    rw [abs_of_pos hpos] at h2
    rw [(hqpos x hpos).2, hT1 _ h2.le]
    nlinarith [mul_pos hk hpos]
  -- it grows along the vectors of the model
  have hgrow : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → ∀ w : Space,
      0 < fderiv ℝ (fun z => P.sign (e.symm (Canon.toSphereThree z))) y w →
      0 ≤ fderiv ℝ B y w →
      0 < fderiv ℝ (fun z => a * q (e.symm (Canon.toSphereThree z))) y w := by
    intro x hx y hy w hs hBw
    set S := fun z => P.sign (e.symm (Canon.toSphereThree z)) with hSdef
    have hSd : DifferentiableAt ℝ S y := ((Detection.comp_toSphereThree
      (P.contMDiff_sign.comp e.symm.contMDiff)).1.differentiable (by simp)) y
    have hBd : DifferentiableAt ℝ B y :=
      (hB x hx y hy).self_of_nhds.differentiableAt (by simp)
    have hev : (fun z => a * q (e.symm (Canon.toSphereThree z))) =ᶠ[𝓝 y] fun z =>
        a * (k * (a * S z) + 2 * T (a * S z) - H (a * B z) * T (-(a * S z))) := by
      have hc' : ContinuousAt (fun z => e.symm (Canon.toSphereThree z)) y :=
        (e.symm.continuous.comp Canon.continuous_toSphereThree).continuousAt
      filter_upwards [hc'.eventually (show ∀ᶠ u in 𝓝 (e.symm (Canon.toSphereThree y)),
        G u = H (b u) by rw [hy, e.symm_apply_apply]; exact hGeq x hx)] with z hz
      simp only [hqdef, hσdef, hz, hSdef, hby (e.apply_symm_apply (Canon.toSphereThree z)).symm]
    have hTd : ∀ r, HasDerivAt T (deriv T r) r := fun r =>
      ((hT.differentiable (by simp)) r).hasDerivAt
    have hHd : ∀ r, HasDerivAt H (deriv H r) r := fun r =>
      ((hH.differentiable (by simp)) r).hasDerivAt
    have d₁ := hSd.hasFDerivAt.const_mul a
    have d₂ := hBd.hasFDerivAt.const_mul a
    have d₃ : HasFDerivAt (fun z => k * (a * S z) + 2 * T (a * S z) -
        H (a * B z) * T (-(a * S z))) _ y :=
      ((d₁.const_mul k).fun_add (((hTd (a * S y)).comp_hasFDerivAt y d₁).const_mul 2)).fun_sub
        (((hHd (a * B y)).comp_hasFDerivAt y d₂).fun_mul
          (HasDerivAt.comp_hasFDerivAt (f := fun z => -(a * S z)) y (hTd (-(a * S y))) d₁.fun_neg))
    rw [hev.fderiv_eq, (d₃.const_mul a).fderiv]
    simp only [smul_add, smul_sub, smul_neg, add_apply, sub_apply, neg_apply, smul_apply,
      smul_eq_mul, comp_apply]
    set S' := fderiv ℝ S y w
    set B' := fderiv ℝ B y w
    have h₁ : 0 ≤ deriv T (a * S y) := hTm.deriv_nonneg
    have h₂ : 0 ≤ deriv T (-(a * S y)) := hTm.deriv_nonneg
    have h₃ : deriv H (a * B y) ≤ 0 := hHanti.deriv_nonpos
    have key : 0 < k * S' + 2 * deriv T (a * S y) * S' +
        H (a * B y) * deriv T (-(a * S y)) * S' -
          T (-(a * S y)) * deriv H (a * B y) * B' := by
      nlinarith [mul_pos hk hs, mul_nonneg (mul_nonneg two_pos.le h₁) hs.le,
        mul_nonneg (mul_nonneg (hH0 (a * B y)) h₂) hs.le,
        mul_nonneg (mul_nonneg (hTn (-(a * S y))) (neg_nonneg.2 h₃)) hBw]
    calc (0 : ℝ) < a ^ 2 * (k * S' + 2 * deriv T (a * S y) * S' +
        H (a * B y) * deriv T (-(a * S y)) * S' -
          T (-(a * S y)) * deriv H (a * B y) * B') := by rw [ha, one_mul]; exact key
      _ = _ := by ring
  -- points off both extremes have the vectors
  have hmixed : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → |a * q x| ≤ 1 →
      ¬IsPureAt N κ L y true ∧ ¬IsPureAt N κ L y false := by
    intro x hx y hy h1
    have habs : |q x| ≤ 1 := by
      rwa [abs_mul, (abs_eq zero_le_one).2 (eq_or_eq_neg_of_sq_eq_sq a 1 (by rw [ha, one_pow])),
        one_mul] at h1
    obtain ⟨h2, h3⟩ := abs_le.1 habs
    have hl : ¬a * B y ≤ -1 := fun h4 => by linarith [hlow x hx y hy h4]
    have hu : ¬1 ≤ a * B y := fun h4 => by linarith [hhigh x hx y hy h4]
    rcases eq_or_eq_neg_of_sq_eq_sq a 1 (by rw [ha, one_pow]) with rfl | rfl <;>
      constructor <;> intro hp <;> have h5 := (hpure x hx y hy _).1 hp <;> simp at h5 hl hu <;>
      linarith
  let P₂ : Piece SphereThree :=
    { height := P.height
      sign := fun u => a * q u
      filled := P.filled
      isCompactSide := P.isCompactSide
      contMDiff_sign := contMDiff_const.mul hq
      transverse := fun x hx hs => by
        obtain ⟨y, hy, -⟩ := h.exists_space_of_mem_edge hN hac hx
        obtain ⟨hn, hn'⟩ := hmixed x hx y hy hs
        obtain ⟨w, -, hw, hws, -, hwB⟩ := htrans x hx y hy hn hn'
        obtain ⟨r, hr⟩ := h.exists_fderiv_height_eq_smul hN hac hx hy
        have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun u => (P.height u, a * q u) :=
          P.isCompactSide.contMDiff.prodMk_space (contMDiff_const.mul hq)
        set H₀ := fun z => P.height (e.symm (Canon.toSphereThree z))
        set Q := fun z => a * q (e.symm (Canon.toSphereThree z))
        have hH₀ : ContDiff ℝ ∞ H₀ := (Detection.comp_toSphereThree
          (P.isCompactSide.contMDiff.comp e.symm.contMDiff)).1
        have hQ : ContDiff ℝ ∞ Q := (Detection.comp_toSphereThree
          ((contMDiff_const.mul hq).comp e.symm.contMDiff)).1
        have hψ : MDifferentiableAt (𝓡 3) (𝓡 3)
            (fun z => e.symm (Canon.toSphereThree z)) y :=
          (e.symm.contMDiff.comp Canon.contMDiff_toSphereThree).mdifferentiableAt (by simp)
        have hex : e.symm (Canon.toSphereThree y) = x := by rw [hy, e.symm_apply_apply]
        have hne : fderiv ℝ H₀ y ≠ 0 := by
          intro h0
          have hreg : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x) := fun z => by
            let T' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x
            obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (show T' ≠ 0 from P.isCompactSide.regular x hx)
            exact ⟨((show ℝ from z) / T' v) • v,
              (T'.map_smul _ _).trans (div_mul_cancel₀ _ hv)⟩
          obtain ⟨u, hu⟩ :=
            surjective_fderiv_comp_symm P.isCompactSide.contMDiff e hy hreg (1 : ℝ)
          rw [show fderiv ℝ (fun z => P.height (e.symm (Canon.toSphereThree z))) y = 0 from h0]
            at hu
          exact zero_ne_one hu
        obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ H₀ y v ≠ 0 := DFunLike.ne_iff.1 hne
        have hw₀ : fderiv ℝ H₀ y w = 0 := by rw [hr, smul_apply, hw, smul_zero]
        have hw₁ : 0 < fderiv ℝ Q y w := hgrow x hx y hy w hws hwB
        have hsurj : Surjective (fderiv ℝ (fun z => (H₀ z, Q z)) y) := by
          rw [(hH₀.differentiable (by simp) y).fderiv_prodMk (hQ.differentiable (by simp) y)]
          rintro ⟨s₁, s₂⟩
          refine ⟨(s₁ / fderiv ℝ H₀ y v) • v +
            ((s₂ - s₁ / fderiv ℝ H₀ y v * fderiv ℝ Q y v) / fderiv ℝ Q y w) • w, ?_⟩
          simp [hw₀, hv, hw₁.ne']
        intro s
        obtain ⟨u, hu⟩ := hsurj s
        have h1 := mfderiv_comp y (hF.mdifferentiableAt (by simp)
          (x := e.symm (Canon.toSphereThree y))) hψ
        rw [← hex]
        exact ⟨_, ((congrArg (fun T => T u) (mfderiv_eq_fderiv.symm.trans h1)).symm.trans hu)⟩
      isConnected := P.isConnected
      filled_subset := by simp [hfill]
      filled_components := by simp [hfill] }
  refine ⟨P₂, ⟨rfl, rfl, hsgn⟩, ⟨h.pos, h.le_one, h.side, h.edge,
    fun x hx y hy hp => ?_, fun x hx y hy hp => (hsgn x hx).1.2 (h.sign_pos x hx y hy hp),
    fun x hx y hy hn hn' => ?_⟩, fun x hx y hy => ?_⟩
  · have h1 := h.sign_neg x hx y hy hp
    exact lt_of_le_of_ne (not_lt.1 fun h2 => h1.not_gt ((hsgn x hx).1.1 h2))
      fun h2 => h1.ne ((hsgn x hx).2.1 h2)
  · obtain ⟨w, hw, hw', hws, hws', hwB⟩ := htrans x hx y hy hn hn'
    exact ⟨w, hw, hw', hgrow x hx y hy w hws hwB, hws'⟩
  · rw [show Detection.Collar.part P₂ a x = q x from haa _]
    refine ⟨fun h1 => ?_, fun h1 => by linarith [hlow x hx y hy h1], fun h1 h2 => ?_⟩
    · rcases le_or_gt (σ x) 0 with h2 | h2
      · rw [hqnp x h2, hG0 x hx, hby hy, hHc _ (hc'c.trans h1), zero_mul, sub_zero]
        nlinarith [mul_le_mul_of_nonneg_left (hC x hx) hk.le, neg_abs_le (σ x)]
      · linarith [(hqpos x h2).1, mul_pos hk h2]
    -- in between the sign is beyond its scale and only the balance moves the push
    have hneg : σ x ≤ 0 := not_lt.1 fun h3 => by linarith [(hqpos x h3).1, mul_pos hk h3]
    have hkσ : -(ε / 2) ≤ k * σ x := by
      nlinarith [mul_le_mul_of_nonneg_left (hC x hx) hk.le, neg_abs_le (σ x)]
    rw [hqnp x hneg, hG0 x hx] at h1 h2
    have hbc : b x < c' := by
      by_contra! h3
      rw [hHc _ h3, zero_mul, sub_zero] at h2
      linarith
    have hσs := hfar x hx hbc.le
    rw [hT1 _ (by linarith), mul_one] at h1 h2
    obtain ⟨hlo', -, hsteep⟩ := hband (b x) (by linarith)
      (by linarith [mul_nonpos_of_nonneg_of_nonpos hk.le hneg])
    rw [hby hy] at hlo' hsteep
    refine ⟨hlo', fun w hw hwΛ => ?_⟩
    set S := fun z => P.sign (e.symm (Canon.toSphereThree z)) with hSdef
    have hSd : DifferentiableAt ℝ S y := ((Detection.comp_toSphereThree
      (P.contMDiff_sign.comp e.symm.contMDiff)).1.differentiable (by simp)) y
    have hBd : DifferentiableAt ℝ B y :=
      (hB x hx y hy).self_of_nhds.differentiableAt (by simp)
    have hev : (fun z => Detection.Collar.part P₂ a (e.symm (Canon.toSphereThree z))) =ᶠ[𝓝 y]
        fun z => k * (a * S z) - H (a * B z) := by
      have hc' : ContinuousAt (fun z => e.symm (Canon.toSphereThree z)) y :=
        (e.symm.continuous.comp Canon.continuous_toSphereThree).continuousAt
      filter_upwards [hc'.eventually (show ∀ᶠ u in 𝓝 (e.symm (Canon.toSphereThree y)),
        G u = H (b u) ∧ σ u < -s₀ by
          rw [hy, e.symm_apply_apply]
          exact (hGeq x hx).and (hσ.continuous.continuousAt.eventually (gt_mem_nhds hσs)))]
        with z hz
      rw [show Detection.Collar.part P₂ a (e.symm (Canon.toSphereThree z)) =
        q (e.symm (Canon.toSphereThree z)) from haa _, hqnp _ (by linarith [hz.2]), hz.1,
        hT1 _ (by linarith [hz.2]), mul_one, hby (e.apply_symm_apply (Canon.toSphereThree z)).symm]
    have hHd : HasDerivAt H (deriv H (a * B y)) (a * B y) :=
      ((hH.differentiable (by simp)) _).hasDerivAt
    have d : HasFDerivAt (fun z => k * (a * S z) - (H ∘ fun z => a * B z) z) _ y :=
      ((hSd.hasFDerivAt.const_mul a).const_mul k).fun_sub
        (hHd.comp_hasFDerivAt y (hBd.hasFDerivAt.const_mul a))
    rw [hev.fderiv_eq, show fderiv ℝ (fun z => k * (a * S z) - H (a * B z)) y = _ from d.fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    have hS : |a * fderiv ℝ S y w| ≤ A * (|Λ| * (a * fderiv ℝ B y w)) := by
      rw [abs_mul, (abs_eq zero_le_one).2 (eq_or_eq_neg_of_sq_eq_sq a 1 (by rw [ha, one_pow])),
        one_mul]
      exact ((fderiv ℝ S y).le_opNorm w).trans (mul_le_mul (hA x hx y hy)
        (hwΛ.trans (mul_le_mul_of_nonneg_right (le_abs_self Λ) hw.le)) (norm_nonneg _) hA₀)
    have hkS := mul_le_mul_of_nonneg_left ((neg_abs_le (a * fderiv ℝ S y w)).trans' (neg_le_neg hS))
      hk.le
    linarith [mul_lt_mul_of_pos_right hkA hw, mul_le_mul_of_nonneg_right hsteep hw.le]

variable {v : Vertex} {o : Octant}

/-- The weights of the exposed faces add up to at most three. -/
theorem faceShare_le_three {p : ℝ × ℝ × ℝ} {sheets : Set Square} :
    faceShare sheets v o p ≤ 3 := by
  have hle : ∀ f : Octant × Plane, faceWeight v f.1 f.2 p ≤ octantWeight v f.1 p := fun f =>
    mul_le_of_le_one_right (octantWeight_nonneg v _ p) (by
      cases !f.1.side f.2 <;> simp [sideWeight, step_nonneg, step_le_one])
  calc faceShare sheets v o p ≤ ∑ f ∈ sectorFaces sheets v o, octantWeight v f.1 p :=
        Finset.sum_le_sum fun f _ => hle f
    _ ≤ ∑ f ∈ Finset.univ ×ˢ planes, octantWeight v f.1 p :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun f _ => Finset.mem_product.2 ⟨Finset.mem_univ _, mem_planes _⟩)
          fun f _ _ => octantWeight_nonneg v _ p
    _ = 3 := by
        rw [Finset.sum_product_right, Finset.sum_congr rfl fun r _ => sum_octantWeight v p]
        simp [planes]

/-- A face of sign `a` with weight keeps the balance from the opposite extreme. -/
theorem le_signShare_of_faceWeight {sheets : Set Square} {neg : Square → Bool} {p : ℝ × ℝ × ℝ}
    {a m : ℝ} (ha : a = 1 ∨ a = -1) {f : Octant × Plane}
    (hf : f ∈ sectorFaces sheets v o) (hu : faceUnit sheets neg v f.1 f.2 = a)
    (hm : m ≤ faceWeight v f.1 f.2 p) :
    2 * m - faceShare sheets v o p ≤ a * signShare sheets neg v o p := by
  have hnn : ∀ g ∈ sectorFaces sheets v o,
      0 ≤ (1 + a * faceUnit sheets neg v g.1 g.2) * faceWeight v g.1 g.2 p := fun g _ =>
    mul_nonneg (by rcases ha with rfl | rfl <;> rw [faceUnit] <;> split_ifs <;> norm_num)
      faceWeight_nonneg
  have h := Finset.single_le_sum hnn hf
  have hsum : (∑ g ∈ sectorFaces sheets v o,
      (1 + a * faceUnit sheets neg v g.1 g.2) * faceWeight v g.1 g.2 p) =
        faceShare sheets v o p + a * signShare sheets neg v o p := by
    simp only [add_mul, one_mul, Finset.sum_add_distrib, faceShare, signShare, Finset.mul_sum,
      mul_assoc]
  rw [hsum, hu] at h
  rcases ha with rfl | rfl <;> linarith

/-- At a point with share above seven eighths both shares are read at every near vertex from
every cube at the point. -/
theorem signShare_eq_own {y : Space} (hac : ∀ w, IsAcuteAt L.sheets w) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    {v₀ : Vertex} {o₀ : Octant} (hv₀ : IsNear v₀ (latticeCoords N y))
    (h : 7 / 8 < sectorValue N κ L.sheets v₀ o₀ y) (hv : IsNear v (latticeCoords N y))
    (hc : latticeCoords N y ∈ closedCube (octantCube v o)) :
    signShare L.sheets L.neg v o (magnified N κ v y) =
        signShare L.sheets L.neg v₀ o₀ (magnified N κ v₀ y) ∧
      faceShare L.sheets v o (magnified N κ v y) =
        faceShare L.sheets v₀ o₀ (magnified N κ v₀ y) := by
  obtain ⟨a, ha, hs⟩ := exists_sameSector_of_mem_closedCube hκ hκ₁ hv₀ h hc
  have hn := isNear_shrinkPoint hκ hκ₁ hv
  have hn₀ := isNear_shrinkPoint hκ hκ₁ hv₀
  constructor
  · rw [← signShare_congr hs (p := magnified N κ v₀ y),
      show magnified N κ v y = magnifyAt κ v (latticeCoords N y) from rfl,
      show magnified N κ v₀ y = magnifyAt κ v₀ (latticeCoords N y) from rfl,
      ← signShare_shrinkPoint hκ hκ₁ hv, ← signShare_shrinkPoint hκ hκ₁ hv₀]
    exact signShare_eq_of_octantCube_eq (hac v) (hac v₀) hn hn₀ ha.symm
  · rw [← faceShare_congr hs (p := magnified N κ v₀ y),
      show magnified N κ v y = magnifyAt κ v (latticeCoords N y) from rfl,
      show magnified N κ v₀ y = magnifyAt κ v₀ (latticeCoords N y) from rfl,
      ← faceShare_shrinkPoint hκ hκ₁ hv, ← faceShare_shrinkPoint hκ hκ₁ hv₀]
    exact faceShare_eq_of_octantCube_eq (hac v) (hac v₀) hn hn₀ ha.symm

/-- **The pushed twin.**  For either sign, any weight, any margin and any balance off the other
extreme a twin with the same model is at least `-ε` on the side of that sign where a face of it has
that weight or the balance is at least that one, and at most minus one where no face has weight.  In
between the balance is off that extreme, and the twin grows along vectors bounded by any given
multiple of the growth of the balance. -/
theorem IsModel.exists_pushedTwin (hN : 0 < N) (hac : ∀ v, IsAcuteAt L.sheets v)
    (h : IsModel N κ L c₀ P e) (hfill : P.filled = ∅) {a : ℝ} (ha : a = 1 ∨ a = -1)
    {m c ε : ℝ} (hm : 0 < m) (hc : -1 < c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Λ : ℝ, ∃ P₂, IsTwin P P₂ ∧ IsModel N κ L c₀ P₂ e ∧
      ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x →
        (c ≤ a * signBalance N κ L y → -ε ≤ Detection.Collar.part P₂ a x) ∧
        (-1 < Detection.Collar.part P₂ a x → Detection.Collar.part P₂ a x < -ε →
          -1 + δ ≤ a * signBalance N κ L y ∧
            ∀ w, 0 < a * fderiv ℝ (signBalance N κ L) y w →
              ‖w‖ ≤ Λ * (a * fderiv ℝ (signBalance N κ L) y w) →
              0 < fderiv ℝ (fun z =>
                Detection.Collar.part P₂ a (e.symm (Canon.toSphereThree z))) y w) ∧
        ∀ v o₀, IsNear v (latticeCoords N y) →
        octantCube v o₀ ∈ cubesAt (latticeCoords N y) →
        ((∀ f ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v f.1 f.2 = a →
          m ≤ faceWeight v f.1 f.2 (magnify κ v (latticeCoords N y)) →
            -ε ≤ Detection.Collar.part P₂ a x) ∧
        ((∀ f ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v f.1 f.2 = a →
          faceWeight v f.1 f.2 (magnify κ v (latticeCoords N y)) = 0) →
            Detection.Collar.part P₂ a x ≤ -1)) := by
  have hedge : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x →
      sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y = 15 / 16 := fun x hx y hy =>
    ((mem_frontier_roundedPart_iff hN hac h.pos h.le_one).1
      ((toSphereThree_mem_frontier_roundedSide_iff hac h.pos h.le_one).1
        (hy ▸ h.edge ▸ mem_image_of_mem e hx))).2
  have h78 : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x →
      7 / 8 < sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y := fun x hx y hy => by
    rw [hedge x hx y hy]; norm_num
  have hlt : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x →
      sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y < 1 := fun x hx y hy => by
    rw [hedge x hx y hy]; norm_num
  have hpos : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x →
      0 < faceShare L.sheets (vertexNear N y) (octantOf N y)
        (magnified N κ (vertexNear N y) y) := fun x hx y hy =>
    faceShare_pos ((by norm_num : (0 : ℝ) < 7 / 8).trans (h78 x hx y hy)) (hlt x hx y hy)
  have hsmooth : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x →
      ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (signBalance N κ L) z := fun x hx y hy =>
    (fderiv_signBalance h.pos h.le_one hac (h78 x hx y hy) (hlt x hx y hy)).1
  have hpure : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → ∀ b : Bool,
      (IsPureAt N κ L y b ↔ signBalance N κ L y = if b then -1 else 1) := fun x hx y hy b => by
    cases b
    · rw [if_neg Bool.false_ne_true, (signBalance_eq_one_iff (hpos x hx y hy)).1]
    · rw [if_pos rfl, (signBalance_eq_one_iff (hpos x hx y hy)).2]
  have hbound : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → |signBalance N κ L y| ≤ 1 :=
    fun x hx y hy => abs_signBalance_le_one (hpos x hx y hy)
  have htrans : ∀ x ∈ P.edge, ∀ y, Canon.toSphereThree y = e x → ¬IsPureAt N κ L y true →
      ¬IsPureAt N κ L y false → ∃ w : Space, (∀ p, ¬IsInOverlap N κ y p → w (axisIndex p) = 0) ∧
        fderiv ℝ (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y)) y w = 0 ∧
          0 < fderiv ℝ (fun z => P.sign (e.symm (Canon.toSphereThree z))) y w ∧
            0 ≤ balanceSlope N κ L y w ∧ 0 ≤ fderiv ℝ (signBalance N κ L) y w := by
    intro x hx y hy hn hn'
    obtain ⟨w, h₁, h₂, h₃, h₄⟩ := h.transverse x hx y hy hn hn'
    exact ⟨w, h₁, h₂, h₃, h₄,
      (fderiv_signBalance h.pos h.le_one hac (h78 x hx y hy) (hlt x hx y hy)).2 w h₄⟩
  have ha2 : a ^ 2 = 1 := by rcases ha with rfl | rfl <;> norm_num
  obtain ⟨δ, hδ, hpush⟩ := h.exists_pushedTwin_of_balance hN hac hfill ha2 hsmooth hbound hpure
    htrans (show (-1 : ℝ) < min (-1 + 2 * m / 3) c from lt_min (by linarith) hc) hε
  refine ⟨δ, hδ, fun Λ => ?_⟩
  obtain ⟨P₂, htw, hmod, hP₂⟩ := hpush Λ
  refine ⟨P₂, htw, hmod, fun x hx y hy =>
    ⟨fun hb => (hP₂ x hx y hy).1 ((min_le_right _ _).trans hb), (hP₂ x hx y hy).2.2,
      fun v o₀ hv ho => ?_⟩⟩
  obtain ⟨e₁, e₂⟩ := signShare_eq_own hac h.pos h.le_one (v₀ := vertexNear N y)
    (isNear_nearestVertex _) (h78 x hx y hy) hv ho
  set S := signShare L.sheets L.neg v o₀ (magnified N κ v y)
  set E := faceShare L.sheets v o₀ (magnified N κ v y)
  have hBy : signBalance N κ L y = S / E := by rw [signBalance, ← e₁, ← e₂]
  have hEpos : 0 < E := lt_of_lt_of_eq (hpos x hx y hy) e₂.symm
  obtain ⟨hP, hP', -⟩ := hP₂ x hx y hy
  refine ⟨fun f hf hu hw => hP ?_, fun hall => hP' ?_⟩
  · have h1 := le_signShare_of_faceWeight ha hf hu hw
    refine (min_le_left _ _).trans ?_
    rw [hBy, mul_div_assoc', le_div_iff₀ hEpos]
    calc (-1 + 2 * m / 3) * E ≤ 2 * m - E := by
          nlinarith [mul_le_mul_of_nonneg_left (faceShare_le_three (sheets := L.sheets) (v := v)
            (o := o₀) (p := magnified N κ v y)) hm.le]
      _ ≤ a * S := h1
  · have h1 : S = -a * E := by
      rcases ha with rfl | rfl
      · rw [neg_one_mul]
        exact signShare_eq_neg_faceShare_iff.2 fun f hf hne => by_contra fun hn => hne
          (hall f hf (by rw [faceUnit, if_neg hn]))
      · rw [neg_neg, one_mul]
        exact signShare_eq_faceShare_iff.2 fun f hf hne hn => hne
          (hall f hf (by rw [faceUnit, if_pos hn]))
    rw [hBy, h1, mul_div_assoc, div_self hEpos.ne', mul_one]
    rcases ha with rfl | rfl <;> norm_num

end FloerLinks.Lattice

end
