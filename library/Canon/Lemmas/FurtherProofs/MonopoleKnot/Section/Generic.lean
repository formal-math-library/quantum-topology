/-
Generic functions of pairs are transverse to zero along all trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.AtlasFunctions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.RegularZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.TrajectoryFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Transverse

/-!
# Generic functions of pairs

In a family of functions of the pairs on a slice that depends linearly on a parameter, the generic
members are transverse to zero along all trajectories at which the parameters give all values.  So
the line bundle of each basepoint has generic sections.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_isGδ_isTransverse`: generic functions.
* `FurtherProofs.MonopoleKnot.SliceDatum.isGenericSection`: sections from functions.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_isGenericSection`: generic sections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} (hD : D.IsRegular)
include hD

/-- **Generic functions are transverse to zero** along all trajectories, in a family that depends
linearly on a parameter, where the parameters give all values. -/
theorem IsRegular.exists_isGδ_isTransverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {f : P → MonopoleFloer.Field D.Slice → E}
    (hf : ∀ K {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice}, IsSmoothFamily z →
      ContDiff ℝ ∞ fun t => f K (z t))
    (hT : ∀ x, IsSmoothField x → ∃ T : P →L[ℝ] E, ∀ K, f K x = f 0 x + T K)
    (hg : ∀ g ∈ gaugeGroup D.Slice, ∃ U : E ≃L[ℝ] E, ∀ K x, IsSmoothField x →
      f K (gaugeField D.isLocalFrameOn D.field g x) = U (f K x)) :
    ∃ G : Set P, IsGδ G ∧ Dense G ∧ ∀ K ∈ G, ∀ x y z,
      D.IsGenerator x → D.IsGenerator y →
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z → (∀ c, ∃ L, f L (z 0) = c) →
        f K (z 0) = 0 → D.IsTransverse (f K) x y z := by
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field hu0
  choose! T hT using hT
  obtain ⟨C, hC, hCs, hcov⟩ := hD.exists_flowFamilies
  have := hC.to_subtype
  have hs (Z : C) (w) := isSmoothField_slice (hCs Z Z.2).1 w
  have hfT (Z : C) (K) : (fun w => f 0 (Z.1.2 w) + T (Z.1.2 w) K) = fun w => f K (Z.1.2 w) :=
    funext fun w => (hT _ (hs Z w) K).symm
  choose G hG hGd hGK using fun Z : C => exists_isGδ_surjective_fderiv
    (a := fun w => f 0 (Z.1.2 w)) (T := fun w => T (Z.1.2 w)) (hf 0 (hCs Z Z.2).1) fun K => by
      have h1 := (hf K (hCs Z Z.2).1).sub (hf 0 (hCs Z Z.2).1)
      simpa only [hT _ (hs Z _) K, add_sub_cancel_left] using h1
  refine ⟨⋂ Z, G Z, .iInter hG, dense_iInter_of_Gδ hG hGd,
    fun K hK x y z hx hy hz hs' h0 c => ?_⟩
  obtain ⟨Z, hZ, g, hg', w, hw⟩ := hcov x y z hx hy hz
  obtain ⟨U, hU⟩ := hg g hg'
  have hz0 := isSmoothField_slice hz.smooth 0
  have h1 : gaugeField D.isLocalFrameOn D.field g (z 0) = Z.2 w := hw.apply_zero
  have h2 := hGK ⟨Z, hZ⟩ K (mem_iInter.1 hK _) w (fun c => by
    obtain ⟨L, hL⟩ := hs' (U.symm (f 0 (Z.2 w) + c))
    refine ⟨L, add_left_cancel ((hT _ (hs ⟨Z, hZ⟩ w) L).symm.trans ?_)⟩
    rw [← h1, hU _ _ hz0, hL, U.apply_symm_apply, h1]) (by
      rw [← hT _ (hs ⟨Z, hZ⟩ w), ← h1, hU _ _ hz0, h0, map_zero])
  rw [hfT ⟨Z, hZ⟩] at h2
  obtain ⟨v, hv⟩ := h2 (U c)
  obtain ⟨h, hh, hh0, hhv⟩ := hw.exists_decaysBetween v
  -- back to the trajectory
  have hi := inv_mem_gaugeGroup hg'
  have hback (x) : gaugeField D.isLocalFrameOn D.field (fun y => (g y)⁻¹)
      (gaugeField D.isLocalFrameOn D.field g x) = x := gaugeField_inv_gaugeField hu0 hg' x
  have h2 := hh.turnField hn hu0 hi (isSmoothField_gaugeField hn hg' hx.smooth)
    (isSmoothField_gaugeField hn hg' hy.smooth)
  have h3 := pairFlow_turnField hn hu0 hi D.isTame (hz.gaugeField D.contMDiff_field hu0 D.isTame
    hx.smooth hy.smooth hg').smooth hh.1
  simp only [hback] at h2 h3
  refine ⟨_, h2, funext fun t => ?_, ?_⟩
  · rw [h3, hh0]
    exact Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  · have hk := isSmoothField_turnField hn hi (isSmoothField_slice hh.1 0)
    set k := turnField D.isLocalFrameOn D.field (fun y => (g y)⁻¹) (h 0)
    have hl : ContDiff ℝ ∞ fun s : ℝ => w + s • v :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have h4 := (hasDerivAt_comp_of_contDiff (hf K) (isSmoothFamily_comp (hCs Z hZ).1 hl)).deriv
    have h5 := ((hf K (hCs Z hZ).1).differentiable (by simp) w).lineDeriv_eq_fderiv (v := v)
    have h6 (s : ℝ) : f K (gaugeField D.isLocalFrameOn D.field g (z 0) + s • h 0) =
        U (f K (z 0 + s • k)) := by
      rw [← hU _ _ (isSmoothField_add_smul hz0 hk s), gaugeField_add_smul, turnField_inv hu0 hg']
    rw [← hhv, zero_smul, add_zero, ← h1] at h4
    simp only [h6] at h4
    refine U.injective (Eq.trans ?_ (h4.symm.trans (h5.trans hv)))
    exact (U.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_comp_of_contDiff (hf K)
      (isSmoothFamily_add_smul hz0 hk)).differentiableAt.hasDerivAt).deriv.symm

variable (hA : D.allowed = univ) (h' : IsIrreducible D.isLocalFrameOn D.field D.perturbation)
include hA h'

omit hD in
/-- **Generic sections from functions of pairs** that are transverse to zero, if no critical point
is reducible. -/
theorem isGenericSection {p : D.Slice} {χ : (D.Slice → ℂ) → ℂ}
    {τ f : MonopoleFloer.Field D.Slice → ℂ} (hτ : D.IsBasepointFactor p χ τ)
    (hf : D.IsEquivariantFunction χ f) (ht : ∀ x y z,
      D.IsGenerator x → D.IsGenerator y →
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z → f (z 0) = 0 →
        D.IsTransverse f x y z) :
    IsGenericSection D.isLocalFrameOn D.field D.perturbation p
      fun c => τ c.blowDown * f c.blowDown := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  refine ⟨hτ.isBasepointSection hf, fun a b γ hγ h0 => ?_⟩
  obtain ⟨x, y, z, hx, hy, -, -, hz, rfl⟩ := (MonopoleKnot.isTrajectory_iff hu hu0 D.isTame
    (irreducibleClasses_eq_univ h' ▸ mem_univ a) (irreducibleClasses_eq_univ h' ▸ mem_univ b)).1 hγ
  obtain ⟨-, hc, hr, -, hz'⟩ := hz.blowUp_path hu hu0 D.isTame hx hy
  refine ⟨fun c => ?_, fun h => absurd (h 0) (hr 0)⟩
  have hτ0 : τ (z 0) ≠ 0 := norm_ne_zero_iff.1 ((hτ.norm_eq_one _).trans_ne one_ne_zero)
  simp only [hz'] at h0
  have h1 := (mul_eq_zero.1 h0).resolve_left hτ0
  obtain ⟨h, hh, hh0, hd⟩ := ht x y z ⟨hx, hA ▸ mem_univ x⟩ ⟨hy, hA ▸ mem_univ y⟩ hz h1
    ((τ (z 0))⁻¹ * c)
  obtain ⟨h2, h3⟩ := isDecaying_liftTangent hu hu0 D.isTame hz hx hy hh
  refine ⟨_, mem_univ _, h2, h3.trans (funext fun t => by simp [hh0, liftTangent]), ?_⟩
  rw [hτ.sectionDeriv_eq hf (hc 0).1 (by rw [hz', h1]) (h2.1.2 0).1, hz',
    pushTangent_liftTangent (hr 0), hd, mul_inv_cancel_left₀ hτ0]

/-- **Generic sections exist** for regular data without reducible critical points. -/
theorem IsRegular.exists_isGenericSection (p : D.Slice) :
    ∃ σ, IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ := by
  have hu := And.intro D.contMDiff_field D.field_ne_zero
  obtain ⟨P⟩ := nonempty_phaseAtlas D.isLocalFrameOn
  obtain ⟨τ, hτ⟩ := exists_isBasepointFactor P p
  have hs := isEquivariantFunction_spinors P
  obtain ⟨G, -, hG, h⟩ := hD.exists_isGδ_isTransverse (fun K => (hs K).contDiff) (fun x hx => by
    obtain ⟨L, hL⟩ := P.exists_clm_spinors (he := D.isLocalFrameOn) hu hx
    exact ⟨L, fun K => by rw [← hL, ← hL, map_zero, zero_add]⟩) fun g hg => by
      have h0 : P.character g ≠ 0 := norm_ne_zero_iff.1 ((P.norm_character hg).trans_ne one_ne_zero)
      refine ⟨(ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h0)).restrictScalars ℝ,
        fun K x hx => ?_⟩
      rw [(hs K).apply_gaugeField hx hg]
      exact mul_comm _ _
  obtain ⟨K, hK⟩ := hG.nonempty
  exact ⟨_, isGenericSection hA h' hτ (hs K) fun x y z hx hy hz => h K hK x y z hx hy hz fun c =>
    P.exists_spinors_eq (he := D.isLocalFrameOn) hu (isSmoothField_slice hz.smooth 0)
      (hz.spinor_ne_zero hu.1 hu.2 D.isTame hx.spinor_ne_zero 0) c⟩

end FurtherProofs.MonopoleKnot.SliceDatum
