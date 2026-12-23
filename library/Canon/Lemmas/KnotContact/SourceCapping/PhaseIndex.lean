/-
The index of boundary conditions that are given in three complex directions.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FramedEnd
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CappingModel
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.FrameFamilies
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.ShiftedEnds

/-!
# Boundary conditions in three directions

A boundary condition on the half plane that is spanned by three complex lines, one of them constant
and the others turning, has an index that counts by how many multiples of `π` they turn.

## Main results

* `KnotContact.DiscProblem.hasIndex_of_phases`: the index.
-/

open Set Filter Topology
open scoped ContDiff
open FloerAnalysis (CR.realSubspace)

noncomputable section

namespace KnotContact

open ScaledHalfPlane

/-- The term of a path of frames, in other frames. -/
theorem framedTerm_twistTerm {S : ℝ → Vec →L[ℝ] Vec} {G : ℝ → Vec →L[ℂ] Vec} {θ : ℝ}
    (hθ : θ ∈ Icc 0 Real.pi) (hS : DifferentiableAt ℝ S θ) (hi : (S θ).IsInvertible)
    (hG : DifferentiableAt ℝ G θ) (hb : Function.Bijective (G θ)) :
    framedTerm G (twistTerm S) θ =
      twistTerm (fun s => (S s).comp ((G s).restrictScalars ℝ)) θ := by
  have hu := uniqueDiffOn_Icc Real.pi_pos θ hθ
  have hg := isInvertible_of_bijective hb
  have h1 : HasDerivAt (fun s => (G s).restrictScalars ℝ) ((deriv G θ).restrictScalars ℝ) θ :=
    (ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ
      hG.hasDerivAt
  have h2 := (hS.hasDerivAt.clm_comp h1).hasDerivWithinAt.derivWithin hu
  have h3 : ((S θ).comp ((G θ).restrictScalars ℝ)).IsInvertible :=
    hi.comp (isInvertible_of_bijective (f := (G θ).restrictScalars ℝ) hb)
  refine ContinuousLinearMap.ext fun v => ?_
  have h4 (w : Vec) : ((S θ).comp ((G θ).restrictScalars ℝ)).inverse w =
      (G θ).inverse ((S θ).inverse w) := by
    rw [h3.inverse_apply_eq]
    change w = S θ (G θ _)
    rw [hg.self_apply_inverse, hi.self_apply_inverse]
  simp only [framedTerm, twistTerm, h2, hS.hasDerivAt.hasDerivWithinAt.derivWithin hu]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_restrictScalars', h4, map_add, map_smul, smul_add,
    hi.inverse_apply_self]
  exact add_comm _ _

namespace DiscProblem

/-- **The index of a boundary condition in three complex directions.**  In the direction `e 0` it is
constant, in the others it is given by functions without zeros on the half plane, which far out
depend on the argument alone. -/
theorem hasIndex_of_phases (e : Module.Basis (Fin 3) ℂ Vec) {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
    {B : ℂ → Vec →L[ℝ] Vec} {N : ℂ → Fin 2 → ℂ} {b : ℝ → Fin 2 → ℝ} {R : ℝ}
    (hB : ContDiffOn ℝ ∞ B upperHalf) (hB0 : ∀ z ∈ upperHalf, R ≤ ‖z‖ → B z = 0)
    (hN : ContDiffOn ℝ ∞ N upperHalf) (hN0 : ∀ z ∈ upperHalf, ∀ j, N z j ≠ 0)
    (hb : ContDiff ℝ ∞ b)
    (hNb : ∀ z ∈ upperHalf, R ≤ ‖z‖ → N z = fun j => Complex.exp (b z.arg j * Complex.I))
    (hF : ∀ s : ℝ, range (F s) = Submodule.span ℝ (range fun i =>
      (Fin.cons 1 (N s) : Vec) i • e i))
    (hsin : ∀ j, Real.sin (b 0 j - b Real.pi j) ≠ 0) :
    (⟨0, Fin.elim0, F, B, e 0, 0, Fin.elim0⟩ : DiscProblem).HasIndex
      (1 + ∑ j, (⌊(b 0 j - b Real.pi j) / Real.pi⌋ + 1)) := by
  set T : Vec ≃L[ℂ] Vec := e.equivFunL
  have hT (v : Vec) : T.symm v = ∑ i, v i • e i := e.equivFun_symm_apply v
  -- the change of frame
  set M : Vec → Vec →L[ℂ] Vec := fun n => (T.symm : Vec →L[ℂ] Vec).comp (.mul ℂ Vec n)
  have hMv (n v : Vec) : M n v = T.symm (n * v) := rfl
  have hM : ContDiff ℝ ∞ M := ((ContinuousLinearMap.compL ℂ Vec Vec Vec T.symm).comp
    (ContinuousLinearMap.mul ℂ Vec)).contDiff.restrict_scalars ℝ
  have hMb {n : Vec} (hn : ∀ i, n i ≠ 0) : Function.Bijective (M n) := by
    refine T.symm.bijective.comp (Function.bijective_iff_has_inverse.2
      ⟨fun v => n⁻¹ * v, fun v => funext fun i => ?_, fun v => funext fun i => ?_⟩)
    · simp [hn]
    · simp [hn]
  have hcons {f : Fin 2 → ℂ} (hf : ∀ j, f j ≠ 0) (i : Fin 3) : (Fin.cons 1 f : Vec) i ≠ 0 :=
    Fin.cases one_ne_zero hf i
  have hcs {S : Set ℂ} {f : ℂ → Fin 2 → ℂ} (hf : ContDiffOn ℝ ∞ f S) :
      ContDiffOn ℝ ∞ (fun z => (Fin.cons 1 (f z) : Vec)) S :=
    contDiffOn_pi.2 fun i => Fin.cases contDiffOn_const (fun j => contDiffOn_pi.1 hf j) i
  -- the end
  let L (θ : ℝ) (j : Fin 2) : ℂ := b θ j * Complex.I
  have hLi (θ : ℝ) (j : Fin 2) : (L θ j).im = b θ j := by simp [L]
  have hL : ContDiff ℝ ∞ L := contDiff_pi.2 fun j =>
    (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ j).comp hb)).mul contDiff_const
  have hLs (j : Fin 2) : Real.sin ((L 0 j).im - (L Real.pi j).im) ≠ 0 := by
    rw [hLi, hLi]
    exact hsin j
  set G : ℝ → Vec →L[ℂ] Vec := fun θ => M (Fin.cons 1 fun j => Complex.exp (L θ j))
  have hG : ContDiff ℝ ∞ G := hM.comp (contDiff_pi.2 fun i => Fin.cases contDiff_const
    (fun j => (contDiff_pi.1 hL j).cexp) i)
  have hGb (θ : ℝ) : Function.Bijective (G θ) := hMb (hcons fun j => Complex.exp_ne_zero _)
  have hE : ContDiff ℝ ∞ fun θ => expFrame (L θ) :=
    (ContinuousLinearMap.mul ℝ (Fin 2 → ℂ)).contDiff.comp
      (contDiff_pi.2 fun j => (contDiff_pi.1 hL j).cexp)
  have hterm : ∀ θ ∈ Icc 0 Real.pi, framedTerm G 0 θ =
      consTerm 0 (twistTerm fun θ => expFrame (L θ)) θ := fun θ hθ => by
    set T' : Vec →L[ℝ] Vec := (T : Vec →L[ℂ] Vec).restrictScalars ℝ
    have h1 : framedTerm G 0 θ = framedTerm G (twistTerm fun _ => T') θ := by
      have h2 : twistTerm (fun _ : ℝ => T') θ = 0 :=
        ContinuousLinearMap.ext fun v => by simp [twistTerm]
      rw [framedTerm, framedTerm, h2]
      rfl
    have h3 : (fun s => T'.comp ((G s).restrictScalars ℝ)) =
        consTerm 1 fun θ => expFrame (L θ) := by
      refine funext fun θ => ContinuousLinearMap.ext fun v => ?_
      rw [consTerm_apply, one_smul]
      refine (T.apply_symm_apply _).trans (funext fun i => Fin.cases ?_ (fun j => ?_) i)
      · simp
      · rfl
    rw [h1, framedTerm_twistTerm hθ (differentiableAt_const _)
      (isInvertible_of_bijective (f := T') T.bijective) (hG.differentiable (by simp) θ) (hGb θ), h3,
      twistTerm_consTerm hθ (hE.differentiable (by simp) θ).differentiableWithinAt
        (isInvertible_expFrame _)]
  have hslow : IsSlowEnd (framedTerm G 0) (1 + ∑ j, (⌊(b 0 j - b Real.pi j) / Real.pi⌋ + 1)) := by
    obtain ⟨δ, hδ, h1⟩ := (isTamePath_expFrame hL.contDiffOn hLs).isInvertibleEnd.exists_shift
      (d := 2) (P := .id ℂ Vec) (Q := .id ℂ Vec) (fun _ => rfl) (fun _ => rfl)
      (fun b hb => ⟨hb, hb⟩) hterm
    rw [endIndex_expFrame hL.contDiffOn hLs] at h1
    simp only [hLi] at h1
    refine ⟨δ, hδ, fun s hs => ?_⟩
    obtain ⟨h2, h3, h4, h5⟩ := h1 s hs
    exact ⟨h2, h3.trans (add_comm _ _), h4, h5.trans (by ring)⟩
  have hsm : ContDiffOn ℝ ∞ (framedTerm G 0) (Icc 0 Real.pi) := by
    have h2 : ContDiff ℝ ∞ fun θ => (G θ).inverse := contDiffOn_univ.1
      (contDiffOn_frame_inverse hG.contDiffOn fun θ _ => hGb θ)
    have hr {Φ : ℝ → Vec →L[ℂ] Vec} (hΦ : ContDiff ℝ ∞ Φ) :
        ContDiff ℝ ∞ fun θ => (Φ θ).restrictScalars ℝ :=
      (ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp hΦ
    exact ((hr h2).clm_comp (((hr (contDiff_infty_iff_deriv.1 hG).2).const_smul _).add
      (contDiff_const.clm_comp (hr hG)))).contDiffOn
  -- the change of frame on the half plane
  set Φ : ℂ → Vec →L[ℂ] Vec := fun z => M (Fin.cons 1 (N z))
  have hΦ : ContDiffOn ℝ ∞ Φ upperHalf := hM.comp_contDiffOn (hcs hN)
  have hΦG {z : ℂ} (hz : z ∈ upperHalf) (h : R ≤ ‖z‖) : Φ z = G z.arg := by
    simp only [Φ, hNb z hz h]
    rfl
  have hr (s : ℝ) : e 0 ∈ range (F s) := by
    rw [hF]
    exact Submodule.subset_span ⟨0, one_smul _ _⟩
  refine ⟨hasRadial_of_const (e.ne_zero 0) hB hr fun z hz h => by rw [hB0 z hz h]; rfl,
    fun j => j.elim0, Φ, fun _ => framedTerm G 0, fun _ => _,
    isGaugedBy_of_static (R := max R 0 + 1) (by positivity) hB hΦ
      (fun z hz => hMb (hcons (hN0 z hz))) (fun s => ?_) hsm (fun z hz h t ht => ?_)
      fun z hz h => ?_, fun _ => hslow, by simp⟩
  · have h1 (v : Vec) : Φ s v = ∑ i, v i • (Fin.cons 1 (N s) : Vec) i • e i := by
      refine (hT _).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [smul_smul, mul_comm]
      rfl
    ext x
    rw [hF, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun ⟨c, hc⟩ => ⟨fun i => (c i : ℂ), fun i => Complex.ofReal_im _, (h1 _).trans hc⟩,
      fun ⟨v, hv, h2⟩ => ⟨fun i => (v i).re, h2 ▸ (h1 v).symm ▸ Finset.sum_congr rfl fun i _ => ?_⟩⟩
    conv_rhs => rw [show v i = ((v i).re : ℂ) from Complex.ext rfl (hv i)]
    rfl
  · have h2 : R ≤ ‖z‖ := by linarith [le_max_left R 0]
    have h3 : (t * z : ℂ) ∈ upperHalf := by
      simpa [upperHalf] using mul_nonneg (zero_le_one.trans ht) hz
    rw [hΦG hz h2, hΦG h3 (h2.trans (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht)]
      exact le_mul_of_one_le_left (norm_nonneg _) ht)),
      Complex.arg_real_mul _ (zero_lt_one.trans_le ht)]
  · have h2 : R < ‖z‖ := by linarith [le_max_left R 0]
    have h3 : z ≠ 0 := norm_pos_iff.1 (by linarith [le_max_right R 0])
    have h4 : (fun w => (Φ w).restrictScalars ℝ) =ᶠ[𝓝[upperHalf] z]
        fun w => (G w.arg).restrictScalars ℝ := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_norm).mem_nhds h2)] with w hw hw'
      rw [hΦG hw (le_of_lt hw')]
    have h5 : gaugePotential Φ B z = gaugePotential (fun w => G w.arg) B z := by
      rw [gaugePotential, gaugePotential, h4.fderivWithin_eq (by rw [hΦG hz h2.le]), hΦG hz h2.le]
    have h6 : (starRingEnd ℂ) z • B z = 0 :=
      ContinuousLinearMap.ext fun v => by simp [hB0 z hz h2.le]
    rw [h5, conj_smul_gaugePotential hG hz h3, h6]
    rfl

end DiscProblem

end KnotContact

end
