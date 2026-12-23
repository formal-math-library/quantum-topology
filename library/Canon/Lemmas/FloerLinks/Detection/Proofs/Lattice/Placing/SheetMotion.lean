/-
A motion of space carries a sheet along a path of sheets.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.ThickSurface
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath

/-!
# Paths of sheets from motions of space

A piece is read in space through a diffeomorphism of the three-sphere, and its sheet extends
to a map of an open set of space with regular zero set.  A motion of space, fixed far out, that takes the
piece into the open set gives a path of sheets, as soon as along it the zero set stays transversal
to the edge and to the sutures.

## Main definitions

* `FloerLinks.Lattice.readHeight`, `FloerLinks.Lattice.readSign`

## Main results

* `FloerLinks.Lattice.exists_sheetPath_of_motion`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- The height of a piece, read in space through a diffeomorphism. -/
def readHeight (P : Piece SphereThree) (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (y : Space) : ℝ :=
  P.height (e.symm (Canon.toSphereThree y))

/-- The suture function of a piece, read in space through a diffeomorphism. -/
def readSign (P : Piece SphereThree) (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (y : Space) : ℝ :=
  P.sign (e.symm (Canon.toSphereThree y))

variable {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {y : Space}

/-- The read height is smooth. -/
theorem contDiff_readHeight : ContDiff ℝ ∞ (readHeight P e) :=
  (Detection.comp_toSphereThree (P.isCompactSide.contMDiff.comp e.symm.contMDiff)).1

/-- The read suture function is smooth. -/
theorem contDiff_readSign : ContDiff ℝ ∞ (readSign P e) :=
  (Detection.comp_toSphereThree (P.contMDiff_sign.comp e.symm.contMDiff)).1

/-- The zeros of the read height are regular. -/
theorem fderiv_readHeight_ne_zero (hy : readHeight P e y = 0) :
    fderiv ℝ (readHeight P e) y ≠ 0 := by
  intro h0
  set x := e.symm (Canon.toSphereThree y)
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (show T ≠ 0 from P.isCompactSide.regular x hy)
  have hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x) := fun r =>
    ⟨((show ℝ from r) / T v) • v, (T.map_smul _ _).trans (div_mul_cancel₀ _ hv)⟩
  have hs' : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun u => P.height (e.symm u))
      (Canon.toSphereThree y)) := by
    intro r
    obtain ⟨u, rfl⟩ := hs r
    obtain ⟨w, rfl⟩ := (e.symm.mfderivToContinuousLinearEquiv (by simp)
      (Canon.toSphereThree y)).surjective u
    exact ⟨w, congrArg (fun D => D w) (mfderiv_comp (Canon.toSphereThree y)
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp))
      (e.symm.contMDiff.mdifferentiableAt (by simp)))⟩
  obtain ⟨w, hw⟩ := (Detection.comp_toSphereThree
    (P.isCompactSide.contMDiff.comp e.symm.contMDiff)).2 y hs' (1 : ℝ)
  rw [show (fun z => (P.height ∘ e.symm) (Canon.toSphereThree z)) = readHeight P e from rfl,
    h0] at hw
  exact zero_ne_one hw

/-- A function that vanishes where another is not negative, near a regular zero of that one, has no
differential there. -/
theorem fderiv_eq_zero_of_eventually_nonneg {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → ℝ} {k : E → V} {a : E}
    (hF : DifferentiableAt ℝ F a) (hk : DifferentiableAt ℝ k a) (hne : fderiv ℝ F a ≠ 0)
    (ha : F a = 0) (hev : ∀ᶠ z in 𝓝 a, 0 ≤ F z → k z = 0) : fderiv ℝ k a = 0 := by
  have hka : k a = 0 := hev.self_of_nhds ha.ge
  have key : ∀ v, 0 < fderiv ℝ F a v → fderiv ℝ k a v = 0 := by
    intro v hv
    have hl : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add a
    have h₁ := hk.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have hf₁ := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have e₁ := (hasDerivAt_iff_tendsto_slope.1 hf₁).eventually (lt_mem_nhds hv)
    have ht : Tendsto (fun t : ℝ => a + t • v) (𝓝 0) (𝓝 a) := by
      simpa using hl.continuousAt.tendsto
    have hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ), k (a + t • v) = 0 := by
      filter_upwards [e₁.filter_mono (nhdsWithin_mono (0 : ℝ) fun t (h : 0 < t) => ne_of_gt h),
        nhdsWithin_le_nhds (ht.eventually hev), self_mem_nhdsWithin] with t h1 h2 (h3 : 0 < t)
      refine h2 ?_
      simp only [slope_def_field, comp_apply, zero_smul, add_zero, sub_zero, ha] at h1
      rw [lt_div_iff₀ h3, zero_mul] at h1
      exact h1.le
    have h₂ : HasDerivWithinAt (fun t : ℝ => k (a + t • v)) 0 (Ioi 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (0 : V)).congr_of_eventuallyEq hzero
        (by simpa using hka)
    exact (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ h₁.hasDerivWithinAt h₂
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hne
  replace hu : fderiv ℝ F a u ≠ 0 := hu
  set v := (fderiv ℝ F a u)⁻¹ • u with hv
  have hv1 : fderiv ℝ F a v = 1 := by simp [hv, hu]
  refine ContinuousLinearMap.ext fun w => ?_
  have h₁ := key (w + (|fderiv ℝ F a w| + 1) • v) (by
    rw [map_add, map_smul, hv1, smul_eq_mul, mul_one]
    linarith [neg_abs_le (fderiv ℝ F a w)])
  rw [map_add, map_smul, key v (hv1 ▸ one_pos), smul_zero, add_zero] at h₁
  simpa using h₁

/-- A differential that is onto after composing with the reading is onto. -/
theorem surjective_mfderiv_of_read {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : SphereThree → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (hs : Surjective (fderiv ℝ (fun z => f (e.symm (Canon.toSphereThree z))) y)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) f (e.symm (Canon.toSphereThree y))) := by
  have hc : ContMDiff 𝓘(ℝ, Space) (𝓡 3) ∞ fun z => e.symm (Canon.toSphereThree z) :=
    e.symm.contMDiff.comp Canon.contMDiff_toSphereThree
  have h1 := mfderiv_comp y (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h1
  intro v
  obtain ⟨w, rfl⟩ := hs v
  exact ⟨_, (congrArg (fun D => D w) h1).symm⟩

/-- **A motion of space gives a path of sheets.**  On the piece the sheet at time `u` is the map
after the motion at `u`. -/
theorem exists_sheetPath_of_motion (hφ : P.IsSheet φ) (hfill : P.filled = ∅) {U : Set Space}
    (hU : IsOpen U) {g : Space → ℂ} (hg : ContDiffOn ℝ ∞ g U) (hnorm : ∀ y ∈ U, ‖g y‖ = 1)
    (hreg : ∀ y ∈ U, g y = 1 → fderiv ℝ (fun z => (g z).im) y ≠ 0)
    (heq : ∀ y, 0 ≤ readHeight P e y → g y = φ (e.symm (Canon.toSphereThree y)))
    (hpole : SphereThree.northPole ∉ e '' P.edge)
    {H : ℝ → Space → Space} (hH : ContDiff ℝ ∞ fun p : ℝ × Space => H p.1 p.2) {C : Set Space}
    (hC : IsCompact C) (hfix : ∀ u y, y ∉ C → H u y = y) (hstart : ∀ y, H 0 y = y)
    (hmaps : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y, 0 ≤ readHeight P e y → H u y ∈ U)
    (hsurj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y, 0 ≤ readHeight P e y → Surjective (fderiv ℝ (H u) y))
    (hpair : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y, readHeight P e y = 0 → g (H u y) = 1 →
      ∃ w, fderiv ℝ (readHeight P e) y w = 0 ∧ fderiv ℝ (fun z => (g (H u z)).im) y w ≠ 0)
    (htriple : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y, readHeight P e y = 0 → readSign P e y = 0 →
      g (H u y) = 1 → Surjective (fderiv ℝ
        (fun z => (readHeight P e z, readSign P e z, (g (H u z)).im)) y)) :
    ∃ Φ : ℝ → SphereThree → ℂ, P.IsSheetPath Φ ∧ Φ 0 = φ ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, ∀ y, Canon.toSphereThree y = e x → Φ u x = g (H u y)) ∧
      ∀ u x, e x = SphereThree.northPole → Φ u x = φ x := by
  classical
  set A : Set Space := {y | 0 ≤ readHeight P e y}
  have hA : IsClosed A := isClosed_le continuous_const contDiff_readHeight.continuous
  have hHc : Continuous fun p : ℝ × Space => H p.1 p.2 := hH.continuous
  set K := (fun p : ℝ × Space => H p.1 p.2) '' (Icc 0 1 ×ˢ (A ∩ C))
  have hK : IsCompact K := (isCompact_Icc.prod (hC.inter_left hA)).image hHc
  have hKU : K ⊆ U := fun z ⟨p, hp, hz⟩ => hz ▸ hmaps _ hp.1 _ hp.2.1
  obtain ⟨T, hT, hKT, hTU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, Space)) (n := (⊤ : ℕ∞)) hK.isClosed hKT
  set Ψ : Space → ℂ := fun z => (χ z : ℂ) * g z with hΨ
  have hΨs : ContDiff ℝ ∞ Ψ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ T
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z χ.contMDiff.contDiff.contDiffAt).mul
        (hg.contDiffAt (hU.mem_nhds (hTU hz)))
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (eventually_of_mem (hT.isClosed.isOpen_compl.mem_nhds hz) fun w hw => by
          simp [Ψ, hχ0 w hw])
  have hΨg : ∀ z ∈ K, Ψ =ᶠ[𝓝 z] g := fun z hz => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hz)] with w hw
    simp [Ψ, hw]
  set D : ℝ → Space → ℂ := fun u z => Ψ (H u z) - Ψ z with hD
  have hDs : ContDiff ℝ ∞ fun p : ℝ × Space => D p.1 p.2 :=
    (hΨs.comp hH).sub (hΨs.comp contDiff_snd)
  set Δ : ℝ → SphereThree → ℂ := fun u x =>
    if e x = SphereThree.northPole then 0 else D u (Canon.ofSphereThree (e x)) with hΔ
  have hof : ∀ {q : SphereThree}, q ≠ SphereThree.northPole →
      Canon.toSphereThree (Canon.ofSphereThree q) = q := fun h =>
    Canon.toSphereThree_ofSphereThree h
  have hto : ∀ z, Canon.ofSphereThree (Canon.toSphereThree z) = z := fun z =>
    Canon.ofSphereThree_toSphereThree z
  have hΔz : ∀ u z, Δ u (e.symm (Canon.toSphereThree z)) = D u z := fun u z => by
    simp [Δ, Canon.toSphereThree_ne_northPole, hto]
  have hΔs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × SphereThree => Δ p.1 p.2 := by
    rintro ⟨u, x⟩
    by_cases hx : e x = SphereThree.northPole
    · -- the motion is the identity near the pole
      refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hC' : IsClosed (Canon.toSphereThree '' C) :=
        (hC.image Canon.continuous_toSphereThree).isClosed
      have hmem : (Canon.toSphereThree '' C)ᶜ ∈ 𝓝 (e x) := hC'.isOpen_compl.mem_nhds
        fun ⟨z, _, hz⟩ => Canon.toSphereThree_ne_northPole z (hz.trans hx)
      filter_upwards [(continuous_snd.tendsto (u, x)).eventually
        (e.continuous.continuousAt.preimage_mem_nhds hmem)] with p hp
      simp only [Δ]
      split_ifs with hp'
      · rfl
      · have : Canon.ofSphereThree (e p.2) ∉ C := fun h =>
          hp ⟨_, h, hof hp'⟩
        simp [D, hfix _ _ this]
    · have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × Space) ∞
          (fun p : ℝ × SphereThree => (p.1, Canon.ofSphereThree (e p.2))) (u, x) :=
        contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (g := Canon.ofSphereThree)
          (f := fun p : ℝ × SphereThree => e p.2) (u, x)
          ((Canon.contMDiffOn_ofSphereThree (e x) hx).contMDiffAt
            (isOpen_compl_singleton.mem_nhds hx))
          (e.contMDiff.contMDiffAt.comp (u, x) contMDiffAt_snd))
      have h2 : ContMDiff 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Space => D p.1 p.2 :=
        hDs.contMDiff
      refine ((h2.contMDiffAt).comp (u, x) h1).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (u, x)).eventually
        ((isOpen_compl_singleton.preimage e.continuous).mem_nhds hx)] with p hp
      exact if_neg hp
  set Φ : ℝ → SphereThree → ℂ := fun u x => φ x + Δ u x with hΦ
  have hΦs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × SphereThree => Φ p.1 p.2 :=
    (hφ.contMDiff.comp contMDiff_snd).add hΔs
  have hΦu : ∀ u, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (Φ u) := fun u =>
    hΦs.comp (contMDiff_const.prodMk contMDiff_id)
  set φe : Space → ℂ := fun z => φ (e.symm (Canon.toSphereThree z))
  have hφe : ContDiff ℝ ∞ φe :=
    (Detection.comp_toSphereThree (hφ.contMDiff.comp e.symm.contMDiff)).1
  have hread : ∀ u z, Φ u (e.symm (Canon.toSphereThree z)) = φe z + D u z := fun u z => by
    simp [Φ, φe, hΔz]
  -- at the piece the read path is the map after the motion, to first order
  have hval : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, 0 ≤ readHeight P e z → φe z + D u z = g (H u z) := by
    intro u hu z hz
    rw [show φe z = g z from (heq z hz).symm]
    by_cases hzC : z ∈ C
    · have h1 := (hΨg (H u z) ⟨(u, z), ⟨hu, hz, hzC⟩, rfl⟩).eq_of_nhds
      have h2 := (hΨg z ⟨(0, z), ⟨left_mem_Icc.2 zero_le_one, hz, hzC⟩, hstart z⟩).eq_of_nhds
      simp [D, h1, h2]
    · simp [D, hfix u z hzC]
  have hdiff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, 0 ≤ readHeight P e z →
      DifferentiableAt ℝ (fun w => g (H u w)) z ∧
        fderiv ℝ (fun w => φe w + D u w) z = fderiv ℝ (fun w => g (H u w)) z := by
    intro u hu z hz
    have hHu : ContDiff ℝ ∞ (H u) := hH.comp (contDiff_const.prodMk contDiff_id)
    have hzU : H u z ∈ U := hmaps u hu z hz
    have hd1 : DifferentiableAt ℝ (fun w => g (H u w)) z :=
      ((hg.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).comp z
        (hHu.differentiable (by simp) z)
    refine ⟨hd1, ?_⟩
    have hD' : Differentiable ℝ (D u) :=
      (hDs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    rcases (show 0 ≤ readHeight P e z from hz).eq_or_lt with h0 | hpos
    · have hk := fderiv_eq_zero_of_eventually_nonneg (k := fun w => φe w + D u w - g (H u w))
        (contDiff_readHeight.differentiable (by simp) z)
        (((hφe.differentiable (by simp) z).add (hD' z)).sub hd1)
        (fderiv_readHeight_ne_zero h0.symm) h0.symm
        (Eventually.of_forall fun w hw => by rw [hval u hu w hw, sub_self])
      rwa [fderiv_fun_sub ((hφe.differentiable (by simp) z).fun_add (hD' z)) hd1, sub_eq_zero] at hk
    · refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [(isOpen_lt continuous_const contDiff_readHeight.continuous).mem_nhds hpos]
        with w hw using hval u hu w hw.le
  have him : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, 0 ≤ readHeight P e z →
      fderiv ℝ (fun w => (Φ u (e.symm (Canon.toSphereThree w))).im) z =
        fderiv ℝ (fun w => (g (H u w)).im) z := fun u hu z hz => by
    obtain ⟨hd1, hd2⟩ := hdiff u hu z hz
    have hd3 : DifferentiableAt ℝ (fun w => φe w + D u w) z :=
      (hφe.differentiable (by simp) z).add
        ((hDs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z)
    simp only [hread]
    have e₁ := fderiv_comp z (g := Complex.imCLM) (f := fun w => φe w + D u w)
      Complex.imCLM.differentiableAt hd3
    have e₂ := fderiv_comp z (g := Complex.imCLM) (f := fun w => g (H u w))
      Complex.imCLM.differentiableAt hd1
    rw [hd2, Complex.imCLM.fderiv] at e₁
    rw [Complex.imCLM.fderiv] at e₂
    exact (e₁.trans e₂.symm : _)
  -- points of the piece other than the pole are read in space
  have hpt : ∀ x, e x ≠ SphereThree.northPole →
      ∃ z, x = e.symm (Canon.toSphereThree z) := fun x hx =>
    ⟨Canon.ofSphereThree (e x), by rw [hof hx, e.symm_apply_apply]⟩
  have hIm : ∀ u, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (Φ u x).im := fun u =>
    Complex.imCLM.contDiff.contMDiff.comp (hΦu u)
  refine ⟨Φ, ⟨hΦs, fun u hu => ⟨hΦu u, fun x hx => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_,
    fun x hx hs h1 => ?_, fun x hx => absurd hx (by simp [hfill])⟩⟩, ?_, ?_, fun u x hx => ?_⟩
  · by_cases hp : e x = SphereThree.northPole
    · simpa [Φ, Δ, hp] using hφ.norm_eq_one x hx
    · obtain ⟨z, rfl⟩ := hpt x hp
      rw [hread, hval u hu z hx]
      exact hnorm _ (hmaps u hu z hx)
  · by_cases hp : e x = SphereThree.northPole
    · have hev : (fun w => (Φ u w).im) =ᶠ[𝓝 x] fun w => (φ w).im := by
        have hC' : IsClosed (Canon.toSphereThree '' C) :=
          (hC.image Canon.continuous_toSphereThree).isClosed
        filter_upwards [e.continuous.continuousAt.preimage_mem_nhds (hC'.isOpen_compl.mem_nhds
          (fun ⟨z, _, hz⟩ => Canon.toSphereThree_ne_northPole z (hz.trans hp)))] with w hw
        simp only [Φ, Δ]
        split_ifs with hw'
        · simp
        · have : Canon.ofSphereThree (e w) ∉ C := fun h => hw ⟨_, h, hof hw'⟩
          simp [D, hfix _ _ this]
      rw [hev.mfderiv_eq]
      exact hφ.regular x hx (by simpa [Φ, Δ, hp] using h1)
    · obtain ⟨z, rfl⟩ := hpt x hp
      rw [hread, hval u hu z hx] at h1
      intro h0
      have hzU := hmaps u hu z hx
      have hne := hreg _ hzU h1
      obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hne
      obtain ⟨w, rfl⟩ := hsurj u hu z hx v
      refine hv ?_
      have hcomp := fderiv_comp z (g := fun q => (g q).im) (f := H u)
        (((Complex.imCLM.contDiff.comp_contDiffOn hg).contDiffAt (hU.mem_nhds hzU)).differentiableAt
          (by simp))
        ((hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z)
      have hm := mfderiv_comp z ((hIm u).mdifferentiableAt (by simp))
        ((e.symm.contMDiff.comp Canon.contMDiff_toSphereThree).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hm
      have h2 : fderiv ℝ (fun w => (g (H u w)).im) z w = 0 := by
        rw [← him u hu z hx]
        refine (congrArg (fun T => T w) hm).trans ?_
        show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q => (Φ u q).im) (e.symm (Canon.toSphereThree z)) _ = 0
        rw [h0]
        rfl
      rw [show (fun w => (g (H u w)).im) = (fun q => (g q).im) ∘ H u from rfl, hcomp] at h2
      exact h2
  · have hp : e x ≠ SphereThree.northPole := fun h => hpole ⟨x, hx, h⟩
    obtain ⟨z, rfl⟩ := hpt x hp
    have hx' : readHeight P e z = 0 := hx
    rw [hread, hval u hu z hx'.ge] at h1
    obtain ⟨w, hw0, hw1⟩ := hpair u hu z hx' h1
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (fderiv_readHeight_ne_zero hx')
    replace hv : fderiv ℝ (readHeight P e) z v ≠ 0 := hv
    refine surjective_mfderiv_of_read (P.isCompactSide.contMDiff.prodMk_space (hIm u)) ?_
    have hd : DifferentiableAt ℝ (fun q => (Φ u (e.symm (Canon.toSphereThree q))).im) z :=
      (Detection.comp_toSphereThree ((hIm u).comp e.symm.contMDiff)).1.differentiable (by simp) z
    show Surjective (fderiv ℝ (fun q => (readHeight P e q,
      (Φ u (e.symm (Canon.toSphereThree q))).im)) z)
    rw [(contDiff_readHeight.differentiable (by simp) z).fderiv_prodMk hd, him u hu z hx'.ge]
    rintro ⟨a, b⟩
    set L₁ := fderiv ℝ (readHeight P e) z
    set L₂ := fderiv ℝ (fun q => (g (H u q)).im) z
    refine ⟨(a / L₁ v) • v + ((b - a / L₁ v * L₂ v) / L₂ w) • w, Prod.ext ?_ ?_⟩
    · simp [hw0, hv]
    · simp [hw1]
  · have hp : e x ≠ SphereThree.northPole := fun h => hpole ⟨x, hx, h⟩
    obtain ⟨z, rfl⟩ := hpt x hp
    have hx' : readHeight P e z = 0 := hx
    rw [hread, hval u hu z hx'.ge] at h1
    refine surjective_mfderiv_of_read
      (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space (hIm u))) ?_
    have hd : DifferentiableAt ℝ (fun q => (Φ u (e.symm (Canon.toSphereThree q))).im) z :=
      (Detection.comp_toSphereThree ((hIm u).comp e.symm.contMDiff)).1.differentiable (by simp) z
    obtain ⟨hd1, -⟩ := hdiff u hu z hx'.ge
    have hd2 : DifferentiableAt ℝ (fun q => (g (H u q)).im) z :=
      Complex.imCLM.differentiableAt.comp z hd1
    have hs' := contDiff_readSign (P := P) (e := e) |>.differentiable (by simp) z
    have hh' := contDiff_readHeight (P := P) (e := e) |>.differentiable (by simp) z
    have h3 := htriple u hu z hx' hs h1
    rw [hh'.fderiv_prodMk (hs'.prodMk hd2), hs'.fderiv_prodMk hd2] at h3
    show Surjective (fderiv ℝ (fun q => (readHeight P e q, readSign P e q,
      (Φ u (e.symm (Canon.toSphereThree q))).im)) z)
    rwa [hh'.fderiv_prodMk (hs'.prodMk hd), hs'.fderiv_prodMk hd, him u hu z hx'.ge]
  · funext x
    simp only [Φ, Δ, D, hstart, sub_self, ite_self, add_zero]
  · intro u hu x hx z hz
    obtain rfl : x = e.symm (Canon.toSphereThree z) := by rw [hz, e.symm_apply_apply]
    rw [hread, hval u hu z hx]
  · simp [Φ, Δ, hx]

end FloerLinks.Lattice

end
