/-
The sign of a problem on the closed disc is the same in all trivialisations.
-/
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedGauge

/-!
# Trivialisations over the closed disc

Two trivialisations of a boundary condition over the closed disc differ by a change of frame that is
the identity on the boundary.  It is joined to the identity by such changes of frame, so a problem
has the same sign in both trivialisations.

## Main results

* `KnotContact.IsClosedFrame.hasClosedSign`: the sign of a change of frame.
* `KnotContact.EndProblem.HasClosedSign.of_isClosedGauge`: one trivialisation is enough.
-/

open FloerAnalysis.Orientation Set Filter SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The sign depends only on the term of order zero on the half plane. -/
theorem HasClosedSign.congr {B B' : ℂ → Vec →L[ℝ] Vec} {b : Border (ℂ → Vec) (ℂ → Vec)} {s : ℤ}
    (h : HasClosedSign B b s) (hB : ∀ z ∈ upperHalf, B' z = B z) : HasClosedSign B' b s := by
  have h1 : (fun t : ℝ => dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z => (1 - t) • B' z) =
      fun t : ℝ => dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z => (1 - t) • B z :=
    funext fun t => dbarOperator_eq_of_forall fun z hz => by rw [hB z hz]
  rwa [HasClosedSign, h1]

/-- The real constants have the sign one. -/
theorem hasClosedSign_standard :
    HasClosedSign 0 ⟨0, 3, Fin.elim0, fun ξ i => standardForms i ξ, 0⟩ 1 := by
  have hD := (realises_closed zero_mem_closedPotentials).isLinearMap
  have h := FarFloer.Taubes.transportSign_const hD (T0 := closedTargetSpace) closedFrames_standard
    (b := ⟨0, 3, Fin.elim0, fun ξ i => standardForms i ξ, 0⟩)
  have h0 : relSign (dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0) (closedSectionSpace : Set (ℂ → Vec))
      closedTargetSpace (discForms (Fin.elim0 : Fin 0 → ℝ))
      ⟨0, 3, Fin.elim0, fun ξ i => standardForms i ξ, 0⟩
      ⟨0, 3, Fin.elim0, fun ξ i => standardForms i ξ, 0⟩ = 1 :=
    relSign_self closedFrames_standard closedSectionSpace.zero_mem closedTargetSpace.zero_mem
      hD.map_zero
  rw [h0] at h
  have h1 : (fun t : ℝ => dbarOperator (Fin.elim0 : Fin 0 → ℝ)
      fun z => (1 - t) • (0 : ℂ → Vec →L[ℝ] Vec) z) = fun _ => dbarOperator Fin.elim0 0 :=
    funext fun t => dbarOperator_eq_of_forall fun z _ => smul_zero (A := Vec →L[ℝ] Vec) (1 - t)
  unfold HasClosedSign
  rw [h1]
  exact h

section Families

variable {X : Type*} [TopologicalSpace X] {K : Set X} {B B' : X → ℂ → Vec →L[ℝ] Vec}

/-- Sums of terms of order zero over the closed disc. -/
theorem add_mem_closedPotentials {B B' : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ closedPotentials)
    (hB' : B' ∈ closedPotentials) : (fun z => B z + B' z) ∈ closedPotentials := by
  obtain ⟨h, b, hb, hbB⟩ := hB
  obtain ⟨h', b', hb', hbB'⟩ := hB'
  exact ⟨h.add h', fun z => b z + b' z, hb.add hb', fun z hz h0 => by
    simp only [hbB z hz h0, hbB' z hz h0, invertForm, smul_add]⟩

/-- Sums of families. -/
theorem IsClosedFamily.add (h : IsClosedFamily K B) (h' : IsClosedFamily K B') :
    IsClosedFamily K fun x z => B x z + B' x z where
  mem x hx := add_mem_closedPotentials (h.mem x hx) (h'.mem x hx)
  continuousOn := h.continuousOn.add h'.continuousOn
  exists_norm_le := by
    obtain ⟨C, hC⟩ := h.exists_norm_le
    obtain ⟨C', hC'⟩ := h'.exists_norm_le
    refine ⟨C + C', fun x hx z hz => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (norm_add_le (B x z) (B' x z))
      (by positivity : 0 ≤ 1 + ‖z‖ ^ 2)
    rw [mul_add] at h1
    exact h1.trans (add_le_add (hC x hx z hz) (hC' x hx z hz))

/-- Segments between terms of order zero over the closed disc. -/
theorem isClosedFamily_between {B B' : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ closedPotentials)
    (hB' : B' ∈ closedPotentials) :
    IsClosedFamily (Icc (0 : ℝ) 1) fun t z => (1 - t) • B z + t • B' z :=
  (isClosedFamily_segment hB).add ((isClosedFamily_const (K := univ) hB').smul
    (a := fun t : ℝ => t) (g := fun _ => (0 : ℝ)) continuousOn_const (fun _ _ => mem_univ _)
      continuousOn_id fun t ht => by
        rw [abs_of_nonneg ht.1]
        exact ht.2)

end Families

section Frames

variable {N N' : ℝ → ℂ → Vec →L[ℂ] Vec}

/-- **Families of changes of frame** over the closed disc give families of terms of order zero. -/
theorem isClosedFamily_gaugePotential
    (hN : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => N x.1 x.2) (univ ×ˢ upperHalf))
    (hN' : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => N' x.1 x.2) (univ ×ˢ upperHalf))
    (h : ∀ t, IsClosedFrame (N t) (N' t)) :
    IsClosedFamily (Icc (0 : ℝ) 1) fun t => gaugePotential (N t) 0 := by
  have h1 := (contDiffOn_gaugePotential (B := fun _ => 0) hN (fun t => (h t).bijective)
    contDiffOn_const).continuousOn
  have h2 := (contDiffOn_gaugePotential (B := fun _ => 0) hN' (fun t => (h t).bijective_turned)
    contDiffOn_const).continuousOn
  have hk : IsCompact (Icc (0 : ℝ) 1 ×ˢ (upperHalf ∩ Metric.closedBall 0 1)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).inter_left ScaledHalfPlane.isClosed_upperHalf)
  have hs : Icc (0 : ℝ) 1 ×ˢ (upperHalf ∩ Metric.closedBall 0 1) ⊆ univ ×ˢ upperHalf :=
    prod_mono (subset_univ _) inter_subset_left
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (h1.mono hs)
  obtain ⟨C', hC'⟩ := hk.exists_bound_of_continuousOn (h2.mono hs)
  refine ⟨fun t _ => (h t).gaugePotential_mem zero_mem_closedPotentials,
    h1.mono (prod_mono (subset_univ _) subset_rfl), 2 * max C C', fun t ht z hz => ?_⟩
  rcases le_total ‖z‖ 1 with h3 | h3
  · have h4 := hC (t, z) ⟨ht, hz, mem_closedBall_zero_iff.2 h3⟩
    have h5 : 1 + ‖z‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg z]
    exact mul_le_mul h5 (h4.trans (le_max_left _ _)) (norm_nonneg _) two_pos.le
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h3)
    have hz1 : 0 < ‖z‖ := one_pos.trans_le h3
    have h4 := hC' (t, invert z) ⟨ht, invert_mem_upperHalf hz, mem_closedBall_zero_iff.2 (by
      rw [norm_invert]
      exact inv_le_one_of_one_le₀ h3)⟩
    have h5 := gaugePotential_invert (h t).contDiffOn (h t).eq_turned (B := 0) (B' := 0)
      (fun z _ _ => by simp [invertForm]) (invert_mem_upperHalf hz) (invert_ne_zero hz0)
    simp only at h4
    rw [h5, invertForm, invert_invert hz0, norm_smul, norm_inv, norm_pow, RCLike.norm_conj,
      norm_invert, inv_pow, inv_inv] at h4
    calc (1 + ‖z‖ ^ 2) * ‖gaugePotential (N t) 0 z‖ ≤
        2 * (‖z‖ ^ 2 * ‖gaugePotential (N t) 0 z‖) := by
          rw [← mul_assoc]
          gcongr
          nlinarith
      _ ≤ _ := by
        gcongr
        exact h4.trans (le_max_right _ _)

/-- A change of frame that is the identity on the boundary frames the operator of the constants. -/
theorem IsClosedFrame.closedFrames {M Ψ : ℂ → Vec →L[ℂ] Vec} (h : IsClosedFrame M Ψ)
    (hr : ∀ s : ℝ, M s = .id ℂ Vec) :
    ClosedFrames ⟨0, 3, Fin.elim0, fun ξ i => standardForms i (frameMul M ξ), 0⟩
      (gaugePotential M 0) := by
  obtain ⟨C, -, hback, hC⟩ := h.exists_sectionChange hr
  have h1 := C.isFraming (hC 0 zero_mem_closedPotentials) closedFrames_standard
  rwa [Border.transport, hback, show (fun j : Fin 0 => C.out (Fin.elim0 j)) = Fin.elim0 from
    funext fun j => j.elim0] at h1

/-- **The sign is constant** in families of changes of frame that are the identity on the
boundary. -/
theorem HasClosedSign.of_frames
    (hN : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => N x.1 x.2) (univ ×ˢ upperHalf))
    (hN' : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => N' x.1 x.2) (univ ×ˢ upperHalf))
    (h : ∀ t, IsClosedFrame (N t) (N' t)) (hr : ∀ t (s : ℝ), N t s = .id ℂ Vec) {s : ℤ}
    (hs : HasClosedSign (gaugePotential (N 0) 0)
      ⟨0, 3, Fin.elim0, fun ξ i => standardForms i (frameMul (N 0) ξ), 0⟩ s) :
    HasClosedSign (gaugePotential (N 1) 0)
      ⟨0, 3, Fin.elim0, fun ξ i => standardForms i (frameMul (N 1) ξ), 0⟩ s := by
  refine HasClosedSign.of_family (B := fun t => gaugePotential (N t) 0) (ψ := fun _ => Fin.elim0)
    (q := fun t i ξ => standardForms i (frameMul (N t) ξ)) (M := fun _ => 0) (C := 0)
    (isClosedFamily_gaugePotential hN hN' h) (fun j => j.elim0) (fun _ _ j => j.elim0) (fun i => ?_)
    continuousOn_const (fun t _ => (h t).closedFrames (hr t)) hs
  exact (isContinuousForm_const (Submodule.subset_span ⟨Complex.I, puncturedHalf_elim0 ▸
    (by simp [upperHalf]), Complex.reCLM.comp (.proj i), rfl⟩)).comp_frame hN.continuousOn

end Frames

namespace IsClosedFrame

variable {M Ψ : ℂ → Vec →L[ℂ] Vec}

/-- The sign of a change of frame that is the identity on the boundary and far out. -/
theorem hasClosedSign_of_isIdFarOut (h : IsClosedFrame M Ψ) (hr : ∀ s : ℝ, M s = .id ℂ Vec)
    (hfar : IsIdFarOut M) : HasClosedSign (gaugePotential M 0)
      ⟨0, 3, Fin.elim0, fun ξ i => standardForms i (frameMul M ξ), 0⟩ 1 := by
  classical
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  obtain ⟨N, hN, hNb, hN01, hNr, R, hR⟩ := exists_homotopy_id h.contDiffOn h.bijective hr hfar
  let N' (t : ℝ) (w : ℂ) : Vec →L[ℂ] Vec := if w = 0 then .id ℂ Vec else N (t, invert w)
  have hN'0 {t : ℝ} {w : ℂ} (hw : w ∈ upperHalf) (h : ‖w‖ < (|R| + 1)⁻¹) : N' t w = .id ℂ Vec := by
    simp only [N']
    split_ifs with h0
    · rfl
    · refine hR t _ (invert_mem_upperHalf hw) ?_
      rw [norm_invert]
      have h1 := (lt_inv_comm₀ (norm_pos_iff.2 h0) (by positivity)).1 h
      linarith [le_abs_self R]
  have hN' : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => N' x.1 x.2) (univ ×ˢ upperHalf) := by
    rintro ⟨t, w⟩ ⟨-, hw⟩
    rcases eq_or_ne w 0 with rfl | h0
    · refine (contDiffWithinAt_const (c := .id ℂ Vec)).congr_of_eventuallyEq ?_ (if_pos rfl)
      have h1 : ∀ᶠ x : ℝ × ℂ in 𝓝 (t, (0 : ℂ)), ‖x.2‖ < (|R| + 1)⁻¹ :=
        (continuous_snd.norm).continuousAt.eventually_lt_const (by simpa using by positivity)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with x hx hx' using
        hN'0 hx.2 hx'
    · have h1 : ContDiffWithinAt ℝ ∞ (fun x : ℝ × ℂ => N (x.1, invert x.2)) (univ ×ˢ upperHalf)
          (t, w) := ContDiffWithinAt.comp (f := fun x : ℝ × ℂ => (x.1, invert x.2)) (t, w)
        (hN (t, invert w) ⟨mem_univ _, invert_mem_upperHalf hw⟩) (contDiffWithinAt_fst.prodMk
          ((contDiffAt_invert h0).comp_contDiffWithinAt (t, w) contDiffWithinAt_snd))
            fun x hx => ⟨mem_univ _, invert_mem_upperHalf hx.2⟩
      refine h1.congr_of_eventuallyEq ?_ (if_neg h0)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.eventually_ne h0)]
        with x hx using if_neg hx
  have hf (t : ℝ) : IsClosedFrame (fun z => N (t, z)) (N' t) := by
    refine ⟨hN.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨mem_univ _, hz⟩,
      hN'.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨mem_univ _, hz⟩, hNb t,
      fun w hw => ?_, fun w _ h0 => if_neg h0⟩
    simp only [N']
    split_ifs
    · exact Function.bijective_id
    · exact hNb t _ (invert_mem_upperHalf hw)
  have hg {t : ℝ} {M' : ℂ → Vec →L[ℂ] Vec} (h : ∀ z ∈ upperHalf, N (t, z) = M' z) :
      (∀ z ∈ upperHalf, gaugePotential (fun z => N (t, z)) 0 z = gaugePotential M' 0 z) ∧
        (fun (ξ : ℂ → Vec) i => standardForms i (frameMul (fun z => N (t, z)) ξ)) =
          fun ξ i => standardForms i (frameMul M' ξ) :=
    ⟨fun z hz => gaugePotential_congr 0 h hz, funext₂ fun ξ i => by
      rw [standardForms, standardForms, frameMul_apply, frameMul_apply, h _ hI]⟩
  obtain ⟨h1, h2⟩ := hg (t := 1) (M' := M) fun z hz => (hN01 z hz).2
  obtain ⟨h3, h4⟩ := hg (t := 0) (M' := fun _ => .id ℂ Vec) fun z hz => (hN01 z hz).1
  have key := HasClosedSign.of_frames (N := fun t z => N (t, z)) hN hN' hf hNr (s := 1) (by
    rw [h4]
    exact hasClosedSign_standard.congr fun z hz => (h3 z hz).trans
      (gaugePotential_of_eventuallyEq hz (.of_forall fun _ => rfl)))
  rw [h2] at key
  exact key.congr fun z hz => (h1 z hz).symm

/-- **The sign of a change of frame** that is the identity on the boundary. -/
theorem hasClosedSign (h : IsClosedFrame M Ψ) (hr : ∀ s : ℝ, M s = .id ℂ Vec) :
    HasClosedSign (gaugePotential M 0)
      ⟨0, 3, Fin.elim0, fun ξ i => standardForms i (frameMul M ξ), 0⟩ 1 := by
  have h0 : (0 : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hΨ0 : Ψ 0 = .id ℂ Vec := by simpa using h.turned_eq_id hr 0
  -- near infinity the change of frame is close to the identity
  obtain ⟨ε, hε, hεΨ⟩ : ∃ ε > 0, ∀ w ∈ upperHalf, ‖w‖ < ε → ‖Ψ w - .id ℂ Vec‖ < 1 := by
    have h1 := (h.contDiffOn_turned.continuousOn 0 h0).sub_const (.id ℂ Vec) |>.norm
    simp only [hΨ0, sub_self, norm_zero] at h1
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 (h1.eventually_lt_const one_pos)
    exact ⟨ε, hε, fun w hw h => h2 ⟨by simpa using h, hw⟩⟩
  set a : ℝ := 2 * (1 + ε⁻¹ ^ 2)
  let σ := Real.smoothTransition
  have hσ (t : ℝ) : 0 ≤ σ t ∧ σ t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let c (z : ℂ) : ℝ := σ (2 - a / (1 + ‖z‖ ^ 2))
  let c' (w : ℂ) : ℝ := σ (2 - a * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2))
  have hcc {w : ℂ} (hw : w ≠ 0) : c' w = c (invert w) := by
    have h1 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    simp only [c, c', norm_invert]
    congr 2
    field_simp
    ring
  let N (t : ℝ) (z : ℂ) : Vec →L[ℂ] Vec := M z - (σ (1 - t) * c z) • (M z - .id ℂ Vec)
  let N' (t : ℝ) (w : ℂ) : Vec →L[ℂ] Vec := Ψ w - (σ (1 - t) * c' w) • (Ψ w - .id ℂ Vec)
  have h00 (A : Vec →L[ℂ] Vec) : (0 : ℝ) • A = 0 := zero_smul ℝ A
  have hNN {t : ℝ} {w : ℂ} (hw : w ∈ upperHalf) (h0 : w ≠ 0) : N' t w = N t (invert w) := by
    simp only [N, N', hcc h0, h.eq_turned w hw h0]
  have hbN (t : ℝ) (z : ℂ) (hz : z ∈ upperHalf) : Function.Bijective (N t z) := by
    rcases eq_or_ne (c z) 0 with h1 | h1
    · simp only [N, h1, mul_zero, h00, sub_zero]
      exact h.bijective z hz
    · have h2 : 0 < 2 - a / (1 + ‖z‖ ^ 2) := by
        by_contra h2
        exact h1 (Real.smoothTransition.zero_of_nonpos (not_lt.1 h2))
      have h3 : ε⁻¹ < ‖z‖ := by
        rw [sub_pos, div_lt_iff₀ (by positivity)] at h2
        exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg z) (by linarith)
      have hz0 : z ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hε).trans h3)
      have h4 := hεΨ _ (invert_mem_upperHalf hz) (by
        rw [norm_invert]
        exact inv_lt_of_inv_lt₀ hε h3)
      rw [h.eq_turned _ (invert_mem_upperHalf hz) (invert_ne_zero hz0), invert_invert hz0] at h4
      have h5 : N t z = 1 - (1 - σ (1 - t) * c z) • (.id ℂ Vec - M z) := by
        simp only [N, ContinuousLinearMap.one_def]
        module
      rw [h5]
      refine ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_one_sub_of_norm_lt_one ?_)
      have h6 := mul_le_one₀ (hσ (1 - t)).2 (hσ _).1 (hσ (2 - a / (1 + ‖z‖ ^ 2))).2
      have h7 := mul_nonneg (hσ (1 - t)).1 (hσ (2 - a / (1 + ‖z‖ ^ 2))).1
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h6), norm_sub_rev]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans_lt h4
  have hσ' : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hd (z : ℂ) : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hc : ContDiff ℝ ∞ c := hσ'.comp (contDiff_const.sub (contDiff_const.div
    (contDiff_const.add (contDiff_norm_sq ℝ)) hd))
  have hc' : ContDiff ℝ ∞ c' := hσ'.comp (contDiff_const.sub ((contDiff_const.mul
    (contDiff_norm_sq ℝ)).div (contDiff_const.add (contDiff_norm_sq ℝ)) hd))
  have hsm {M : ℂ → Vec →L[ℂ] Vec} (hM : ContDiffOn ℝ ∞ M upperHalf) {c : ℂ → ℝ}
      (hc : ContDiff ℝ ∞ c) : ContDiffOn ℝ ∞
        (fun x : ℝ × ℂ => M x.2 - (σ (1 - x.1) * c x.2) • (M x.2 - .id ℂ Vec))
          (univ ×ˢ upperHalf) := by
    have h1 : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => M x.2) (univ ×ˢ upperHalf) :=
      hM.comp contDiffOn_snd fun x hx => hx.2
    exact h1.sub ((((hσ'.comp (contDiff_const.sub contDiff_fst)).mul
      (hc.comp contDiff_snd)).contDiffOn).smul (h1.sub contDiffOn_const))
  have hf (t : ℝ) : IsClosedFrame (N t) (N' t) := by
    refine ⟨(hsm h.contDiffOn hc).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun z hz => ⟨mem_univ t, hz⟩, (hsm h.contDiffOn_turned hc').comp
        (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨mem_univ t, hz⟩, hbN t,
      fun w hw => ?_, fun w hw h0 => hNN hw h0⟩
    rcases eq_or_ne w 0 with rfl | h0
    · simp only [N', hΨ0, sub_self, smul_zero, sub_zero]
      exact Function.bijective_id
    · rw [hNN hw h0]
      exact hbN t _ (invert_mem_upperHalf hw)
  have hr' (t s : ℝ) : N t s = .id ℂ Vec := by simp only [N, hr, sub_self, smul_zero, sub_zero]
  have h1 : N 1 = M := funext fun z => by simp [N, σ, h00]
  rw [← h1]
  refine .of_frames (hsm h.contDiffOn hc) (hsm h.contDiffOn_turned hc') hf hr'
    ((hf 0).hasClosedSign_of_isIdFarOut (hr' 0) ⟨a, fun z _ hz => ?_⟩)
  have h2 : 2 ≤ a := by
    have : 0 ≤ ε⁻¹ ^ 2 := by positivity
    linarith
  have h3 : c z = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have : a / (1 + ‖z‖ ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    linarith
  simp [N, σ, h3]

end IsClosedFrame

namespace EndProblem

variable {E : EndProblem} {Φ Φ' : ℂ → Vec →L[ℂ] Vec}

theorem IsClosedGauge.exists_isClosedFrame (hΦ : E.IsClosedGauge Φ) : ∃ Ψ, IsClosedFrame Φ Ψ := by
  obtain ⟨hs, hb, ⟨Ψ, hΨ, hΨ0, hΨΦ⟩, -⟩ := hΦ
  refine ⟨Ψ, hs, hΨ, hb, fun z hz => ?_, hΨΦ⟩
  rcases eq_or_ne z 0 with rfl | h0
  · exact hΨ0
  · exact hΨΦ z hz h0 ▸ hb _ (invert_mem_upperHalf hz)

/-- **Two trivialisations** differ by a change of frame that is the identity on the boundary. -/
theorem IsClosedGauge.exists_change (hΦ : E.IsClosedGauge Φ) (hΦ' : E.IsClosedGauge Φ') :
    ∃ M Ψ, IsClosedFrame M Ψ ∧ (∀ s : ℝ, M s = .id ℂ Vec) ∧
      ∀ z ∈ upperHalf, (Φ z).comp (M z) = Φ' z := by
  obtain ⟨Ψ, h⟩ := hΦ.exists_isClosedFrame
  obtain ⟨Ψ', h'⟩ := hΦ'.exists_isClosedFrame
  refine ⟨_, _, h.inverse.comp h', fun s => ?_, fun z hz => ContinuousLinearMap.ext fun v =>
    (isInvertible_of_bijective (h.bijective z hz)).self_apply_inverse _⟩
  refine eq_id_of_frame (f := .pi fun i => Complex.ofRealCLM.comp (.proj i)) ?_ fun v => ?_
  · convert (Pi.basisFun ℂ (Fin 3)).linearIndependent using 1
    ext i j
    simp [Pi.single_apply, apply_ite]
  · have h1 : Φ' s (fun i => (v i : ℂ)) = Φ s fun i => (v i : ℂ) :=
      (hΦ'.2.2.2 s v).symm.trans (hΦ.2.2.2 s v)
    exact (congrArg (Φ s).inverse h1).trans ((isInvertible_of_bijective
      (h.bijective s (Complex.ofReal_im s).ge)).inverse_apply_self _)

/-- **One trivialisation is enough** for the sign of a problem on the closed disc. -/
theorem HasClosedSign.of_isClosedGauge (hB : E.potential ∈ closedPotentials)
    (hi : ∀ j, ∀ z ∉ upperHalf, E.image j z = 0)
    (hq : ∀ i, E.form i ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) {σ : ℤˣ} (hΦ : E.IsClosedGauge Φ)
    (h : KnotContact.HasClosedSign (gaugePotential Φ E.potential) (E.gaugedBorder Φ) σ) :
    E.HasClosedSign σ := by
  refine ⟨⟨Φ, hΦ⟩, fun Φ' hΦ' => ?_⟩
  obtain ⟨M, Ψ, hM, hr, hΦM⟩ := hΦ.exists_change hΦ'
  obtain ⟨C, hout, hback, hC⟩ := hM.exists_sectionChange hr
  obtain ⟨Ψ₀, hΨ₀⟩ := hΦ.exists_isClosedFrame
  set G := gaugePotential Φ E.potential
  have hG : G ∈ closedPotentials := hΨ₀.gaugePotential_mem hB
  have hfam := isClosedFamily_between (hM.gaugePotential_mem hG)
    (hM.gaugePotential_mem zero_mem_closedPotentials)
  have hfr := h.isFraming σ.ne_zero
  have key := C.transportSign (D := fun t => dbarOperator (Fin.elim0 : Fin 0 → ℝ)
    fun z => (1 - t) • G z) (fun t _ => hC _ (smul_mem_closedPotentials hG (1 - t))) hfr.1 hfr.2 h
  -- the changed border is that of the other trivialisation
  have e1 : (E.gaugedBorder Φ).transport C.out C.back = E.gaugedBorder Φ' := by
    have h1 : (fun j => C.out fun z => (Φ z).inverse (E.image j z)) =
        fun j z => (Φ' z).inverse (E.image j z) := funext₂ fun j z => by
      rw [hout, frameMul_apply]
      by_cases hz : z ∈ upperHalf
      · refine ((isInvertible_of_bijective (hΦ'.2.1 z hz)).inverse_apply_eq.2 ?_).symm
        rw [← hΦM z hz, ContinuousLinearMap.comp_apply,
          (isInvertible_of_bijective (hM.bijective z hz)).self_apply_inverse,
          (isInvertible_of_bijective (hΦ.2.1 z hz)).self_apply_inverse]
      · rw [hi j z hz, map_zero, map_zero, map_zero]
    have h2 : (fun (ξ : ℂ → Vec) i => E.form i fun z => Φ z (C.back ξ z)) =
        fun ξ i => E.form i fun z => Φ' z (ξ z) := funext₂ fun ξ i => by
      obtain ⟨N, w, l, hw, hl⟩ := mem_discForms_iff.1 (hq i)
      rw [hl, hl, hback]
      exact Finset.sum_congr rfl fun k _ => by rw [frameMul_apply, ← hΦM _ (hw k)]; rfl
    rw [gaugedBorder, Border.transport, h1, h2]
    rfl
  have e2 (t : ℝ) : gaugePotential M (fun z => (1 - t) • G z) =
      fun z => (1 - t) • gaugePotential M G z + t • gaugePotential M 0 z := by
    have h1 : (fun z => (1 - t) • G z) = fun z => (1 - t) • G z + t • (0 : ℂ → Vec →L[ℝ] Vec) z :=
      funext fun z => ((congrArg (_ + ·) (smul_zero (A := Vec →L[ℝ] Vec) t)).trans
        (add_zero _)).symm
    rw [h1]
    exact funext fun z => gaugePotential_segment M G 0 t z
  have e3 : (fun j : Fin 0 => C.out (Fin.elim0 j)) = Fin.elim0 := funext fun j => j.elim0
  have hM1 := hM.hasClosedSign hr
  simp only [e2, e1] at key
  rw [Border.transport, e3, hback] at key
  have hS {V : Type} [AddCommGroup V] [Module ℝ V] (u v : V) :
      (1 - (0 : ℝ)) • u + (0 : ℝ) • v = u ∧ (1 - (1 : ℝ)) • u + (1 : ℝ) • v = v :=
    ⟨by module, by module⟩
  have hS0 : (fun z => (1 - (0 : ℝ)) • gaugePotential M G z + (0 : ℝ) • gaugePotential M 0 z) =
      gaugePotential M G := funext fun z => (hS _ _).1
  have hS1 : (fun z => (1 - (1 : ℝ)) • gaugePotential M G z + (1 : ℝ) • gaugePotential M 0 z) =
      gaugePotential M 0 := funext fun z => (hS _ _).2
  have hb := key.isFraming σ.ne_zero
  simp only [hS0, hS1] at hb
  obtain ⟨τ, hτ⟩ := exists_hasClosedSign (hM.gaugePotential_mem hG) hb.1
  have h1 := HasClosedSign.eq_mul (B := fun t z => (1 - t) • gaugePotential M G z +
    t • gaugePotential M 0 z) (by rw [hS0]; exact hτ) hfam (by rw [hS0]; exact hb.1)
      (by rw [hS1]; exact hb.2) key (by rw [hS1]; exact hM1)
  rw [mul_one] at h1
  rw [h1] at hτ
  refine hτ.congr fun z hz => ?_
  exact (gaugePotential_congr _ (fun w hw => (hΦM w hw).symm) hz).trans
    (gaugePotential_comp _ hΦ.1 hM.contDiffOn hz (hΦ.2.1 z hz))

end EndProblem

end KnotContact

end
