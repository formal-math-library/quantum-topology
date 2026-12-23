/-
Sections over the closed disc in the frame of a boundary point.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedCalculus
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NeckStar
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Pieces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SmallerSpaces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedSections

/-!
# Sections in the frame of a boundary point

In the frame of a boundary point the sections over the closed disc tend to multiples of one vector.
Conversely, a section with such a limit is smooth over the closed disc when its image vanishes near
the boundary point.  So an operator that is trivial there has the same signs on both kinds of
sections.

## Main definitions

* `KnotContact.farTargetSpace`: the right-hand sides that vanish far out.

## Main results

* `KnotContact.HasClosedSign.of_transports`: the signs.
-/

open Set Filter Topology SingularInstanton
open scoped ContDiff
open FloerAnalysis (CR.realSubspace)
open FloerAnalysis.Orientation (Realisation SectionChange)

noncomputable section

namespace KnotContact

variable {ρ : ℝ} {f ξ u : ℂ → Vec}

/-- The smooth right-hand sides that vanish far out. -/
def farTargetSpace : Submodule ℝ (ℂ → Vec) where
  carrier := {f | (∀ z ∉ upperHalf, f z = 0) ∧ ContDiffOn ℝ ∞ f upperHalf ∧
    ∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → f z = 0}
  zero_mem' := ⟨fun _ _ => rfl, contDiffOn_const, 0, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, hfs, R, hR⟩ ⟨hg, hgs, R', hR'⟩
    exact ⟨fun z hz => by rw [Pi.add_apply, hf z hz, hg z hz, add_zero], hfs.add hgs, max R R',
      fun z hz h => by rw [Pi.add_apply, hR z hz ((le_max_left _ _).trans h),
        hR' z hz ((le_max_right _ _).trans h), add_zero]⟩
  smul_mem' := by
    rintro c f ⟨hf, hfs, R, hR⟩
    exact ⟨fun z hz => by rw [Pi.smul_apply, hf z hz, smul_zero], hfs.const_smul c, R,
      fun z hz h => by rw [Pi.smul_apply, hR z hz h, smul_zero]⟩

theorem farTargetSpace_le : farTargetSpace ≤ closedTargetSpace :=
  fun _ ⟨h0, hs, _, hR⟩ => mem_closedTargets_of_far hs h0 hR

theorem mem_discTargets_of_far (hf : f ∈ farTargetSpace) :
    f ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
  obtain ⟨h0, hs, R, hR⟩ := hf
  refine mem_discTargets_of_eq_zero (by rwa [puncturedHalf_elim0]) (by rwa [puncturedHalf_elim0])
    (fun i => i.elim0) ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop R] with z hz h
  exact hR z (puncturedHalf_elim0 ▸ h) hz

/-- Right-hand sides that vanish far out, in another frame. -/
theorem frameMul_mem_farTargetSpace {M : ℂ → Vec →L[ℂ] Vec} (hM : ContDiffOn ℝ ∞ M upperHalf)
    (hf : f ∈ farTargetSpace) : frameMul M f ∈ farTargetSpace := by
  obtain ⟨h0, hs, R, hR⟩ := hf
  exact ⟨fun z hz => by rw [frameMul_apply, h0 z hz, map_zero], contDiffOn_frame_apply hM hs, R,
    fun z hz h => by rw [frameMul_apply, hR z hz h, map_zero]⟩

/-- A slowly growing solution of the equation without a term of order zero is constant. -/
theorem eq_of_dbarOperator_zero_of_le (hs : ContDiffOn ℝ ∞ ξ upperHalf)
    (hr : ∀ (s : ℝ) i, (ξ s i).im = 0) {C : ℝ}
    (hC : ∀ z ∈ upperHalf, ∀ i, ‖ξ z i‖ ≤ C * (1 + ‖z‖) ^ (1 / 2 : ℝ))
    (h : ∀ z ∈ upperHalf, dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0 ξ z = 0) {z : ℂ}
    (hz : z ∈ upperHalf) : ξ z = ξ 0 := by
  refine funext fun i => eq_const_of_equation (η := fun z => ξ z i) (C := C) (γ := 1 / 2)
    ((continuous_apply i).comp_continuousOn hs.continuousOn) (fun z hz => ?_) (fun s => hr s i)
    (fun z hz => hC z hz i) (by norm_num) (by norm_num) hz
  have hn : upperHalf ∈ 𝓝 z := mem_of_superset ((isOpen_lt continuous_const
      Complex.continuous_im).mem_nhds hz) fun w hw => (le_of_lt hw : 0 ≤ w.im)
  have h3 := congrFun (h z (mem_of_mem_nhds hn)) i
  rw [dbarOperator_apply _ _ (mem_of_mem_nhds hn), fderivWithin_of_mem_nhds hn] at h3
  have h4 := hasFDerivAt_pi'.1 ((hs.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt i
  refine ⟨h4.differentiableAt, ?_⟩
  rw [h4.fderiv]
  simpa using h3

/-- Coordinates in the frame of a boundary point. -/
theorem inverse_pointFrame_apply (R : ℝ) (z : ℂ) (v : Vec) (i : Fin 3) :
    (pointFrame R z).inverse v i =
      ((if i = 0 then 1 else Real.exp (pointExponent R (‖z‖ ^ 2)) : ℝ)⁻¹ : ℝ) * v i := by
  have h : (pointFrame R z).inverse v = fun i =>
      (((if i = 0 then 1 else Real.exp (pointExponent R (‖z‖ ^ 2)) : ℝ)⁻¹ : ℝ) * v i : ℂ) := by
    refine (isInvertible_of_bijective (bijective_pointFrame z)).inverse_apply_eq.2
      (funext fun j => ?_)
    rw [pointFrame_apply]
    split_ifs with h
    · simp
    · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.exp_pos _).ne',
        Complex.ofReal_one, one_mul]
  exact congrFun h i

/-- **Sections over the closed disc** in the frame of a boundary point. -/
theorem inverse_pointFrame_mem (hρ : 0 < ρ) (hξ : ξ ∈ closedSections) :
    frameMul (fun z => (pointFrame (2 * ρ) z).inverse) ξ ∈
      discSections (Fin.elim0 : Fin 0 → ℝ) (pointOperator (2 * ρ)).frame (Pi.single 0 1) := by
  obtain ⟨h0, hs, hr, g, hg, hgr, hgξ⟩ := hξ
  have hP := contDiff_pointFrame (R := 2 * ρ) (by positivity)
  refine ⟨fun z hz => ?_, ?_, fun s _ => ?_, fun i => i.elim0, (g 0 0).re, ?_⟩
  · rw [frameMul_apply, h0 z (puncturedHalf_elim0 ▸ hz), map_zero]
  · rw [puncturedHalf_elim0]
    exact contDiffOn_frame_apply (contDiffOn_frame_inverse hP.contDiffOn fun z _ =>
      bijective_pointFrame z) hs
  · rw [range_frame_pointOperator]
    intro i
    rw [frameMul_apply, inverse_pointFrame_apply, Complex.im_ofReal_mul, hr, mul_zero]
  · refine (isExpDecaying_inverse_pointFrame hρ hg).congr (R := 0) fun w hw _ => ?_
    have h1 := mapsTo_exp_upperHalf hw
    have h2 := Complex.exp_ne_zero w
    rw [frameMul_apply, hgξ _ (invert_mem_upperHalf h1) (invert_ne_zero h2), invert_invert h2]
    congr 1
    have h3 : ((g 0 0).re : ℂ) = g 0 0 := Complex.ext rfl (by simpa using (hgr 0).symm)
    refine funext fun i => Fin.cases ?_ (fun j => ?_) i <;> simp [headProj, h3]

/-- The admitted sections of the operator of a boundary point are bounded. -/
theorem exists_norm_le_of_mem_sections {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {r : Vec}
    (hu : u ∈ discSections (Fin.elim0 : Fin 0 → ℝ) F r) : ∃ C, ∀ z ∈ upperHalf, ‖u z‖ ≤ C := by
  obtain ⟨-, hs, -, -, a, ha⟩ := hu
  rw [← puncturedHalf_elim0]
  refine exists_norm_le_of_ends hs.continuousOn <| Option.rec ?_ fun i => i.elim0
  obtain ⟨S, hS⟩ := ha.exists_norm_lt one_pos
  refine ⟨1 + ‖a • r‖, S, fun w hw h => ?_⟩
  have h1 := (norm_add_le _ _).trans (add_le_add_left (hS w hw h).le ‖a • r‖)
  rwa [sub_add_cancel, ← endPoint_none (x := Fin.elim0)] at h1

/-- A section in the frame of a boundary point whose image vanishes far out is smooth over the
closed disc. -/
theorem pointFrame_mem (hρ : 1 ≤ 2 * ρ)
    (hu : u ∈ discSections (Fin.elim0 : Fin 0 → ℝ) (pointOperator (2 * ρ)).frame (Pi.single 0 1))
    (hf : dbarOperator (Fin.elim0 : Fin 0 → ℝ) (pointOperator (2 * ρ)).potential u ∈
      farTargetSpace) : frameMul (pointFrame (2 * ρ)) u ∈ closedSections := by
  have hP := contDiff_pointFrame (R := 2 * ρ) (by linarith)
  have hb (z : ℂ) : Function.Bijective (pointFrame (2 * ρ) z) := bijective_pointFrame z
  obtain ⟨C, hC⟩ := exists_norm_le_of_mem_sections hu
  obtain ⟨h0, hs, hr, -, -⟩ := hu
  rw [puncturedHalf_elim0] at h0 hs
  set v := frameMul (pointFrame (2 * ρ)) u with hv
  have hvs : ContDiffOn ℝ ∞ v upperHalf := contDiffOn_frame_apply hP.contDiffOn hs
  have hvr (s : ℝ) (i : Fin 3) : (v s i).im = 0 := by
    have h1 : u s ∈ CR.realSubspace 3 := (range_frame_pointOperator (R := 2 * ρ) s).le
      (hr s fun i => i.elim0)
    rw [hv, frameMul_apply, pointFrame_apply]
    split_ifs
    · simpa using h1 i
    · rw [Complex.im_ofReal_mul, h1 i, mul_zero]
  -- the equation has a solution over the closed disc
  have h1 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0 v ∈ farTargetSpace := by
    convert frameMul_mem_farTargetSpace hP.contDiffOn hf using 1
    funext z
    have h2 := congrFun (dbarOperator_gaugePotential hP.contDiffOn (fun z _ => hb z) 0 hs) z
    exact ((isInvertible_of_bijective (hb z)).inverse_apply_eq.1 h2.symm)
  obtain ⟨-, -, -, -, hex⟩ := closedFrames_standard
  obtain ⟨⟨η, p⟩, ⟨hη, he⟩, -⟩ := hex _ (farTargetSpace_le h1) 0
  change η ∈ closedSections at hη
  have he1 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0 η = dbarOperator Fin.elim0 0 v := by
    simpa [Border.extend] using congrArg Prod.fst he
  have hηs : ContDiffOn ℝ ∞ η upperHalf := hη.2.1
  have hηr (s : ℝ) (i : Fin 3) : (η s i).im = 0 := hη.2.2.1 s i
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ z ∈ upperHalf, ‖η z‖ ≤ C' := by
    obtain ⟨-, -, -, g, hg, -, hgη⟩ := hη
    exact exists_norm_le_of_closed hηs.continuousOn hg.continuousOn fun z hz h0 =>
      (congrArg norm (hgη z hz h0)).ge
  have key {z : ℂ} (hz : z ∈ upperHalf) : (v - η) z = (v - η) 0 := by
    refine eq_of_dbarOperator_zero_of_le (ξ := v - η) (C := C + C') (hvs.sub hηs) (fun s i => ?_)
      (fun z hz i => ?_) (fun z hz => ?_) hz
    · rw [Pi.sub_apply, Pi.sub_apply, Complex.sub_im, hvr, hηr, sub_zero]
    · have h2 : 1 ≤ (1 + ‖z‖) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by simp) (by norm_num)
      have h3 := norm_pointFrame_le hρ z (u z) i
      have h4 := (norm_le_pi_norm (η z) i).trans (hC' z hz)
      have h5 := hC z hz
      calc ‖(v - η) z i‖ ≤ ‖v z i‖ + ‖η z i‖ := norm_sub_le _ _
        _ ≤ C * (1 + ‖z‖) ^ (1 / 2 : ℝ) + C' * (1 + ‖z‖) ^ (1 / 2 : ℝ) := by
          refine add_le_add (h3.trans (by gcongr)) (h4.trans ?_)
          exact le_mul_of_one_le_right ((norm_nonneg _).trans h4) h2
        _ = _ := by ring
    · rw [dbarOperator_sub (puncturedHalf_elim0 ▸ hvs) (puncturedHalf_elim0 ▸ hηs), he1, sub_self]
      rfl
  have h2 : v = η + (constSection fun i => ((v - η) 0 i).re) := by
    funext z
    rw [Pi.add_apply]
    by_cases hz : z ∈ upperHalf
    · have h3 : (constSection fun i => ((v - η) 0 i).re).1 z = (v - η) 0 := by
        refine Eq.trans (indicator_of_mem hz fun _ i => (((v - η) 0 i).re : ℂ))
          (funext fun i => Complex.ext rfl ?_)
        have h4 := hvr 0 i
        have h5 := hηr 0 i
        rw [Complex.ofReal_zero] at h4 h5
        rw [Complex.ofReal_im, Pi.sub_apply, Pi.sub_apply, Complex.sub_im, h4, h5, sub_zero]
      rw [h3, ← key hz, Pi.sub_apply, add_sub_cancel]
    · rw [hη.1 z hz, (constSection _).2.1 z hz, hv, frameMul_apply, h0 z hz, map_zero, add_zero]
  rw [h2]
  exact closedSectionSpace.add_mem hη (constSection _).2

/-- Operators that agree far out differ by right-hand sides that vanish far out. -/
theorem dbarOperator_mem_far_iff {B B' : ℂ → Vec →L[ℝ] Vec} (hB : ContDiffOn ℝ ∞ B upperHalf)
    (hB' : ContDiffOn ℝ ∞ B' upperHalf) (h : ∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → B z = B' z)
    (hu : ContDiffOn ℝ ∞ u upperHalf) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B u ∈ farTargetSpace ↔
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) B' u ∈ farTargetSpace := by
  have h1 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) B u - dbarOperator (Fin.elim0 : Fin 0 → ℝ) B' u ∈
      farTargetSpace := by
    have h2 {z : ℂ} (hz : z ∈ upperHalf) : (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B u -
        dbarOperator (Fin.elim0 : Fin 0 → ℝ) B' u) z = (B z - B' z) (u z) := by
      rw [Pi.sub_apply, dbarOperator_apply _ _ hz, dbarOperator_apply _ _ hz, sub_apply]
      abel
    refine ⟨fun z hz => ?_, ((hB.sub hB').clm_apply hu).congr fun z hz => h2 hz, h.imp
      fun R hR z hz hRz => ?_⟩
    · rw [Pi.sub_apply, dbarOperator, dbarOperator, if_neg (puncturedHalf_elim0 ▸ hz),
        if_neg (puncturedHalf_elim0 ▸ hz), sub_zero]
    · rw [h2 hz, hR z hz hRz, sub_self, zero_apply]
  rw [← sub_add_cancel (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B u)
    (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B' u)]
  exact farTargetSpace.add_mem_iff_right h1

/-- **Signs of operators that are trivial near a boundary point** on both kinds of sections. -/
theorem HasClosedSign.of_transports (hρ : 1 ≤ 2 * ρ) {B : ℂ → Vec →L[ℝ] Vec}
    (hB : ContDiffOn ℝ ∞ B upperHalf) (hB0 : ∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → B z = 0) {m n : ℕ}
    {ψ : Fin m → ℂ → Vec} {q : Fin n → (ℂ → Vec) → ℝ}
    (hψ : ∀ j, ψ j ∈ farTargetSpace ∧ ∀ z, 2 * ρ < ‖z‖ → ψ j z = 0)
    (hq : ∀ i, ∃ f : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z ∈ f.support, z ∈ upperHalf ∧ ‖z‖ ≤ 2 * ρ) ∧
      ∀ ξ, q i ξ = f.sum fun z ℓ => ℓ (ξ z)) {σ : ℤˣ}
    (h : (pointOperator (2 * ρ)).Transports (Pi.single 0 1)
      (fun t z => (1 - t) • gaugePotential (pointFrame (2 * ρ)) B z +
        t • (pointOperator (2 * ρ)).potential z)
      ⟨m, n, ψ, fun ξ i => q i ξ, 0⟩ (pointOperator (2 * ρ)).toProblem.border σ) :
    HasClosedSign B ⟨m, n, ψ, fun ξ i => q i ξ, 0⟩ σ := by
  have hρ0 : 0 < ρ := by linarith
  set top := pointOperator (2 * ρ)
  set P := pointFrame (2 * ρ)
  have hP : ContDiffOn ℝ ∞ P upperHalf := (contDiff_pointFrame (by linarith)).contDiffOn
  have hb (z : ℂ) (_ : z ∈ upperHalf) : Function.Bijective (P z) := bijective_pointFrame z
  have hP' := contDiffOn_frame_inverse hP hb
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := (isCap_pointOperator hρ).exists_realisation
  obtain ⟨R₀, hR₀⟩ := hB0
  have hcl : B ∈ closedPotentials := mem_closedPotentials_of_far hB hR₀
  -- the terms of order zero along the two segments
  let A (t : ℝ) (z : ℂ) : Vec →L[ℝ] Vec := (1 - t) • gaugePotential P B z + t • top.potential z
  have hA (t : ℝ) (z : ℂ) : A t z = gaugePotential P (fun z => (1 - t) • B z) z := by
    refine (gaugePotential_segment P B 0 t z).symm.trans (gaugePotential_congr_term P ?_)
    exact (congrArg ((1 - t) • B z + ·) (smul_zero t)).trans (add_zero _)
  have hgt : gaugePotential P B ∈ top.potentials := by
    refine ⟨contDiffOn_gauged hP hb hB, R₀, fun z hz h => ?_⟩
    exact gaugePotential_congr_term P (hR₀ z hz h)
  have hfam : top.IsFamily (Icc (0 : ℝ) 1) A :=
    (EndOperator.isFamily_const hgt).segment (EndOperator.isFamily_const
      ⟨contDiffOn_gaugePotential_pointFrame (by linarith), 0, fun _ _ _ => rfl⟩) continuousOn_id
  have hseg := isClosedFamily_segment hcl
  have hRA := fun t ht => R.realises (A t) (hfam.mem t ht)
  have hRB := fun t ht => realises_closed (hseg.mem t ht)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hRs {u : ℂ → Vec} : u ∈ R.source ↔
      u ∈ discSections (Fin.elim0 : Fin 0 → ℝ) top.frame (Pi.single 0 1) := by
    rw [← SetLike.mem_coe, R.coe_source]
  have hus {u : ℂ → Vec} (hu : u ∈ R.source) : ContDiffOn ℝ ∞ u upperHalf :=
    puncturedHalf_elim0 ▸ (hRs.1 hu).2.1
  have hu0 {u : ℂ → Vec} (hu : u ∈ R.source) : ∀ z ∉ upperHalf, u z = 0 :=
    puncturedHalf_elim0 ▸ (hRs.1 hu).1
  -- the sections whose images vanish far out
  have hexU {U0 : Submodule ℝ (ℂ → Vec)} {D : (ℂ → Vec) → ℂ → Vec}
      (hD : IsLinearMap ℝ fun u : U0 => D u) : ∃ U1 : Submodule ℝ (ℂ → Vec), ∀ u, u ∈ U1 ↔
        u ∈ U0 ∧ D u ∈ farTargetSpace :=
    ⟨(farTargetSpace.comap (IsLinearMap.mk' _ hD)).map U0.subtype, fun u => by simp [and_comm]⟩
  obtain ⟨U, hU⟩ := hexU (hRA 0 h01).isLinearMap
  obtain ⟨V, hV⟩ := hexU (hRB 0 h01).isLinearMap
  have hoff (B : ℂ → Vec →L[ℝ] Vec) (ξ : ℂ → Vec) : ∀ z ∉ upperHalf,
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ z = 0 := fun z hz =>
    if_neg (puncturedHalf_elim0 ▸ hz)
  -- the two operators correspond
  have hrel (t : ℝ) {ξ : ℂ → Vec} (hξ : ξ ∈ closedSectionSpace) :
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) (fun z => (1 - t) • B z) ξ =
        frameMul P (dbarOperator Fin.elim0 (A t) (frameMul (fun z => (P z).inverse) ξ)) := by
    have h1 := dbarOperator_gaugePotential hP hb (fun z => (1 - t) • B z)
      (contDiffOn_frame_apply hP' hξ.2.1)
    have h2 : frameMul P (frameMul (fun z => (P z).inverse) ξ) = ξ :=
      frameMul_frameMul_inverse hb hξ.1
    rw [dbarOperator_eq_of_forall fun z _ => hA t z]
    refine Eq.trans ?_ (congrArg (frameMul P) h1.symm)
    refine Eq.trans ?_ (frameMul_frameMul_inverse hb (hoff _ _)).symm
    exact congrArg _ h2.symm
  have hts : ContDiffOn ℝ ∞ top.potential upperHalf :=
    contDiffOn_gaugePotential_pointFrame (by linarith)
  have hAs (t : ℝ) : ContDiffOn ℝ ∞ (A t) upperHalf :=
    (hgt.1.const_smul _).add (hts.const_smul _)
  have hfarA (t : ℝ) {z : ℂ} (hz : z ∈ upperHalf) (h : R₀ ≤ ‖z‖) : A t z = top.potential z := by
    have h1 : gaugePotential P B z = top.potential z :=
      gaugePotential_congr_term P (hR₀ z hz h)
    simp only [A]
    rw [h1]
    module
  have hUt (t : ℝ) {u : ℂ → Vec} (hu : u ∈ R.source) :
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) (A t) u ∈ farTargetSpace ↔ u ∈ U := by
    refine (dbarOperator_mem_far_iff (hAs t) (hAs 0) ⟨R₀, fun z hz h => ?_⟩ (hus hu)).trans
      ((hU u).trans (and_iff_right hu)).symm
    rw [hfarA t hz h, hfarA 0 hz h]
  have hVt (t : ℝ) {ξ : ℂ → Vec} (hξ : ξ ∈ closedSectionSpace) :
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) (fun z => (1 - t) • B z) ξ ∈ farTargetSpace ↔ ξ ∈ V := by
    refine (dbarOperator_mem_far_iff (hB.const_smul _) (hB.const_smul _) ⟨R₀, fun z hz h => ?_⟩
      hξ.2.1).trans ((hV ξ).trans (and_iff_right hξ)).symm
    rw [hR₀ z hz h, smul_zero, smul_zero]
  have hUV {ξ : ℂ → Vec} (hξ : ξ ∈ V) : frameMul (fun z => (P z).inverse) ξ ∈ U := by
    obtain ⟨h1, h2⟩ := (hV ξ).1 hξ
    refine (hUt 0 (hRs.2 (inverse_pointFrame_mem hρ0 h1))).1 ?_
    rw [hrel 0 h1] at h2
    have h3 := frameMul_mem_farTargetSpace hP' h2
    rwa [frameMul_inverse_frameMul hb (hoff _ _)] at h3
  have hVU {u : ℂ → Vec} (hu : u ∈ U) : frameMul P u ∈ V := by
    obtain ⟨h1, h2⟩ := (hU u).1 hu
    have h3 : frameMul P u ∈ closedSectionSpace := pointFrame_mem hρ (hRs.1 h1)
      ((dbarOperator_mem_far_iff (hAs 0) hts ⟨R₀, fun z hz h => hfarA 0 hz h⟩ (hus h1)).1 h2)
    refine (hVt 0 h3).1 ?_
    rw [hrel 0 h3, frameMul_inverse_frameMul hb (hu0 h1)]
    exact frameMul_mem_farTargetSpace hP h2
  let C : SectionChange U farTargetSpace (discForms (Fin.elim0 : Fin 0 → ℝ)) V farTargetSpace
      (discForms (Fin.elim0 : Fin 0 → ℝ)) :=
    { out := frameMul P
      back := frameMul fun z => (P z).inverse
      bijOn_out := InvOn.bijOn ⟨fun f hf => frameMul_inverse_frameMul hb hf.1,
          fun f hf => frameMul_frameMul_inverse hb hf.1⟩
          (fun f hf => frameMul_mem_farTargetSpace hP hf)
          fun f hf => frameMul_mem_farTargetSpace hP' hf
      bijOn_back := InvOn.bijOn ⟨fun f hf => frameMul_frameMul_inverse hb ((hV f).1 hf).1.1,
          fun f hf => frameMul_inverse_frameMul hb (hu0 ((hU f).1 hf).1)⟩
          (fun f hf => hUV hf) fun f hf => hVU hf
      form_mem := fun q hq => gauge_mem_discForms _ hq
      exists_form := fun q hq => ⟨_, gauge_mem_discForms P hq, fun u hu =>
        congrArg q (frameMul_frameMul_inverse hb ((hV u).1 hu).1.1).symm⟩ }
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, C.Intertwines (dbarOperator (Fin.elim0 : Fin 0 → ℝ) (A t))
      (dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z => (1 - t) • B z) := fun t ht =>
    { isLinearMap :=
        { map_add := fun u v => (hRA t ht).isLinearMap.map_add ⟨u, ((hU u).1 u.2).1⟩
            ⟨v, ((hU v).1 v.2).1⟩
          map_smul := fun c u => (hRA t ht).isLinearMap.map_smul c ⟨u, ((hU u).1 u.2).1⟩ }
      mapsTo := fun u hu => (hUt t ((hU u).1 hu).1).2 hu
      eq := fun ξ hξ => hrel t ((hV ξ).1 hξ).1 }
  have hdE : R.spaces.IsDense U farTargetSpace :=
    { unknowns_le := fun u hu => ((hU u).1 hu).1
      targets_le := fun f hf => by
        rw [← SetLike.mem_coe, R.coe_target]
        exact mem_discTargets_of_far hf
      exists_near := fun y η hη => by
        obtain ⟨f, hf, h1⟩ := R.dense_tgt y η hη
        have h2 : f.1 ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := R.coe_target.le f.2
        exact ⟨f, ⟨puncturedHalf_elim0 ▸ h2.1, puncturedHalf_elim0 ▸ h2.2.1, hf⟩, h1⟩ }
  have hdC : closedRealisation.IsDense V farTargetSpace :=
    { unknowns_le := fun u hu => ((hV u).1 hu).1
      targets_le := farTargetSpace_le
      exists_near := fun y η hη => by
        obtain ⟨f, hf, h1⟩ := exists_norm_closedTgt_sub_lt (by norm_num) y hη
        exact ⟨f, ⟨f.2.1, f.2.2.1, hf⟩, h1⟩ }
  have hs : TransportSign (fun t => dbarOperator (Fin.elim0 : Fin 0 → ℝ) (A t))
      (discSections (Fin.elim0 : Fin 0 → ℝ) top.frame (Pi.single 0 1))
      (discTargets (Fin.elim0 : Fin 0 → ℝ)) (discForms (Fin.elim0 : Fin 0 → ℝ))
      ⟨m, n, ψ, fun ξ i => q i ξ, 0⟩ top.toProblem.border σ := h
  rw [← R.coe_source, ← R.coe_target] at hs
  have h1 := (hdE.transportSign_iff hRA (fun t ht => R.isFredholm _ (hfam.mem t ht))
    (hfam.continuousOn_operator R) (fun t _ u hu => hUt t hu)
    (f := ⟨m, n, ψ, fun ξ i => q i ξ, 0⟩) (g := top.toProblem.border) (fun j => (hψ j).1)
      fun j => j.elim0).2 hs
  obtain ⟨hf0, hf1⟩ := h1.isFraming σ.ne_zero
  have h2 := C.transportSign hint hf0 hf1 h1
  -- the added unknowns and equations are where the frame is the identity
  have hPid {z : ℂ} (hz : ‖z‖ ≤ 2 * ρ) : P z = .id ℂ Vec := pointFrame_of_le (by linarith) hz
  have e1 : (fun j => frameMul P (ψ j)) = ψ := funext₂ fun j z => by
    rcases le_or_gt ‖z‖ (2 * ρ) with hz | hz
    · rw [frameMul_apply, hPid hz]
      rfl
    · rw [frameMul_apply, (hψ j).2 z hz, map_zero]
  have hval (ξ : ℂ → Vec) {z : ℂ} (hz : ‖z‖ ≤ 2 * ρ) :
      frameMul (fun z => (P z).inverse) ξ z = ξ z := by
    rw [frameMul_apply, hPid hz, ContinuousLinearMap.inverse_id]
    rfl
  have e2 : (fun ξ i => q i (frameMul (fun z => (P z).inverse) ξ)) = fun ξ i => q i ξ :=
    funext₂ fun ξ i => by
      obtain ⟨f, hf, hq⟩ := hq i
      rw [hq, hq]
      exact Finsupp.sum_congr fun z hz => by rw [hval ξ (hf z hz).2]
  have e3 : (fun ξ i => standardForms i (frameMul (fun z => (P z).inverse) ξ)) =
      fun ξ i => standardForms i ξ := funext₂ fun ξ i => by
    rw [standardForms, standardForms, hval ξ (by simpa using hρ)]
  have key := (hdC.transportSign_iff hRB
    (fun t ht => (isFredholm_closedOperator (hseg.mem t ht)).1) hseg.continuousOn_operator
    (fun t _ ξ hξ => hVt t hξ)
    (f := ⟨m, n, fun j => frameMul P (ψ j),
      fun ξ i => q i (frameMul (fun z => (P z).inverse) ξ), 0⟩)
    (g := ⟨0, 3, fun j => frameMul P (Fin.elim0 j),
      fun ξ i => standardForms i (frameMul (fun z => (P z).inverse) ξ), 0⟩)
    (fun j => frameMul_mem_farTargetSpace hP (hψ j).1) fun j => j.elim0).1 h2
  rw [e1, e2, e3, show (fun j : Fin 0 => frameMul P (Fin.elim0 j)) = Fin.elim0 from
    funext fun j => j.elim0] at key
  exact key

end KnotContact

end
