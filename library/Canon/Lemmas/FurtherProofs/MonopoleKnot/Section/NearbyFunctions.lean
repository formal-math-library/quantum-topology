/-
Equivariant functions near a given function of the pairs on trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.DiscFunctions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.SimpleZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.TrajectorySpace

/-!
# Equivariant functions near a given one

A function of the pairs on a slice is smooth where the spinor does not vanish, and gauge
transformations multiply it by the character of a phase atlas.  If it is transverse to zero along
all trajectories, it is near an equivariant function with the same zeros and the same derivatives
there, on the trajectories in moduli spaces of dimension at most two.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_near`: the function.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- Two functions which gauge transformations multiply by the same character have the same
derivatives on the decaying solutions along a flow line if this is true along a gauge transform. -/
private theorem deriv_eq_of_gaugeField {χ : (D.Slice → ℂ) → ℂ}
    {n s : MonopoleFloer.Field D.Slice → ℂ} (hn : ∀ x, IsSmoothField x → ∀ g ∈ gaugeGroup D.Slice,
      n (gaugeField D.isLocalFrameOn D.field g x) = χ g * n x)
    (hs : ∀ x, IsSmoothField x → ∀ g ∈ gaugeGroup D.Slice,
      s (gaugeField D.isLocalFrameOn D.field g x) = χ g * s x)
    {x y x' y' : MonopoleFloer.Field D.Slice} {z z' : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (hx' : IsSmoothField x') (hy' : IsSmoothField y')
    (hz' : IsFlowLine D.isLocalFrameOn D.field D.perturbation x' y' z') {g : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) (h0 : z' 0 = gaugeField D.isLocalFrameOn D.field g (z 0))
    (h1 : ∀ h, DecaysBetween D.isLocalFrameOn D.field x y h →
      pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0 →
        deriv (fun r : ℝ => n (z 0 + r • h 0)) 0 = deriv (fun r : ℝ => s (z 0 + r • h 0)) 0)
    {h : ℝ → MonopoleFloer.Field D.Slice} (hh : DecaysBetween D.isLocalFrameOn D.field x' y' h)
    (hh0 : pairFlow D.isLocalFrameOn D.field D.perturbation z' h = 0) :
    deriv (fun r : ℝ => n (z' 0 + r • h 0)) 0 = deriv (fun r : ℝ => s (z' 0 + r • h 0)) 0 := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hd := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hi := inv_mem_gaugeGroup hg
  have h2 := hz'.gaugeField hu hu0 D.isTame hx' hy' hi
  have h3 := eq_of_flow hu hu0 D.isTame h2.smooth hz.smooth h2.flow hz.flow (t₀ := 0)
    (by rw [h0, gaugeField_inv_gaugeField hu0 hg])
  have h4 := hh.turnField hd hu0 hi hx' hy'
  rw [h3] at h2
  rw [h2.tendsto_atBot.eq hz.tendsto_atBot, h2.tendsto_atTop.eq hz.tendsto_atTop] at h4
  have h5 := h1 _ h4 (funext fun t => by
    have h5 := pairFlow_turnField hd hu0 hi D.isTame hz'.smooth hh.1 t
    rw [h3, hh0] at h5
    rw [h5]
    exact Prod.ext rfl (funext fun y => by simp [turnField, SeibergWitten.spinorSMul]))
  have h6 {f : MonopoleFloer.Field D.Slice → ℂ} (hf : ∀ x, IsSmoothField x →
      ∀ g ∈ gaugeGroup D.Slice, f (gaugeField D.isLocalFrameOn D.field g x) = χ g * f x) :
      deriv (fun r : ℝ => f (z' 0 + r • h 0)) 0 = χ g * deriv (fun r : ℝ => f (z 0 + r •
        turnField D.isLocalFrameOn D.field (fun y => (g y)⁻¹) (h 0))) 0 := by
    rw [← deriv_const_mul_field]
    refine congrArg (deriv · 0) (funext fun r => ?_)
    rw [← hf _ (isSmoothField_add_smul (isSmoothField_slice hz.smooth 0)
      (isSmoothField_slice h4.1 0) r) g hg, gaugeField_add_smul, turnField_inv hu0 hg, h0]
  rw [h6 hn, h6 hs, h5]

variable (hD : D.IsRegular) (P : PhaseAtlas D.frame) {s : MonopoleFloer.Field D.Slice → ℂ}
  (hs : ∀ {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice}, IsSmoothFamily z →
    (∀ t, (z t).2 ≠ 0) → ContDiff ℝ ∞ fun t => s (z t))
  (hsg : ∀ x, IsSmoothField x → ∀ g ∈ gaugeGroup D.Slice,
    s (gaugeField D.isLocalFrameOn D.field g x) = P.character g * s x)
  (hst : ∀ x y z, D.IsGenerator x → D.IsGenerator y →
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z → s (z 0) = 0 →
        D.IsTransverse s x y z)
include hD hs hsg hst

/-- **An equivariant function `n` near a given one**, on the pairs on trajectories of dimension at
most two.  The function `H` vanishes on the gauge orbits of finitely many zeros only. -/
theorem IsRegular.exists_near : ∃ H n : MonopoleFloer.Field D.Slice → ℂ,
    D.IsEquivariantFunction (fun _ => 1) H ∧ D.IsEquivariantFunction P.character n ∧
    (∀ c, IsSmoothField c → c.2 ≠ 0 → H c = ‖H c‖) ∧
    (∃ M > 0, ∀ c, D.IsOnTrajectory 2 c → ‖H c‖ ≤ M * ‖s c‖ ∧ ‖n c - s c‖ ≤ ‖s c‖ / 2) ∧
    ∃ R : Set (MonopoleFloer.Field D.Slice), R.Finite ∧ (∀ r ∈ R, D.IsOnTrajectory 2 r ∧ s r = 0) ∧
      ∀ x y z, D.IsGenerator x → D.IsGenerator y →
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z → H (z 0) = 0 →
          (∃ r ∈ R, ∃ g ∈ gaugeGroup D.Slice, z 0 = gaugeField D.isLocalFrameOn D.field g r) ∧
          ∀ h, DecaysBetween D.isLocalFrameOn D.field x y h →
            pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0 →
              deriv (fun r : ℝ => n (z 0 + r • h 0)) 0 =
                deriv (fun r : ℝ => s (z 0 + r • h 0)) 0 := by
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, D.field x⟩ : TangentBundle (𝓡 3) D.Slice)) ∧ ∀ x, D.field x ≠ 0 :=
    ⟨D.contMDiff_field, D.field_ne_zero⟩
  obtain ⟨t, ht, htc, hcont⟩ := hD.exists_compactSpace P 2
  choose a b w ha hb hw hm hc using fun c : {c // D.IsOnTrajectory 2 c} => c.2
  have h0 {c : {c // D.IsOnTrajectory 2 c}} (hc0 : s c.1 = 0) (g) (hg : g ∈ gaugeGroup D.Slice) :
      s (gaugeField D.isLocalFrameOn D.field g (w c 0)) = 0 := by
    rw [hc, hsg _ c.2.isSmoothField.1 g hg, hc0, mul_zero]
  have h1 (c : {c // D.IsOnTrajectory 2 c}) :
      ∃ Z, s c.1 = 0 → D.IsZeroDisc s (a c) (b c) (w c) Z := by
    by_cases hc0 : s c.1 = 0
    · obtain ⟨Z, hZ⟩ := (hst _ _ _ (ha c) (hb c) (hw c) (by rw [hc, hc0])).exists_isZeroDisc hD
        (ha c) (hb c) (hw c) (hm c) hs (h0 hc0)
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨fun _ => c.1, fun h => absurd h hc0⟩
  choose Z hZ using h1
  have hcA {F} (hF : D.IsEquivariantFunction (fun _ => 1) F) :
      Continuous fun c : {c // D.IsOnTrajectory 2 c} => F c.1 :=
    hcont 0 F (fun x hx g hg => by rw [pow_zero]; exact hF.apply_gaugeField hx hg)
      fun z hz _ => hF.continuous hz
  obtain ⟨H, n, hH, hn, hHn, ⟨M, hM, hMs⟩, R, hR, hRs, hR0⟩ := exists_near_of_isSimpleDisc P
    (p := fun c : {c // D.IsOnTrajectory 2 c} => c.1) (fun c => c.2.isSmoothField) hcA
    (fun {F} hF => hcont 1 F (fun x hx g hg => by rw [pow_one]; exact hF.apply_gaugeField hx hg)
      fun z hz _ => hF.continuous hz)
    (hcont 1 s (fun x hx g hg => by rw [pow_one]; exact hsg x hx g hg) fun z hz hz0 =>
      (hs (isSmoothFamily_comp hz (contDiff_apply ℝ ℝ (0 : Fin 1))) fun t => hz0 _).continuous.comp
        (continuous_pi fun _ => continuous_id))
    (fun x hx _ => hsg x hx) (Z := Z) fun c h =>
      { isSmoothFamily := (hZ c h).isSmoothFamily
        spinor_ne_zero := (hZ c h).spinor_ne_zero
        apply_zero := (hZ c h).apply_zero.trans (hc c)
        differentiableAt :=
          (hs (hZ c h).isSmoothFamily (hZ c h).spinor_ne_zero).differentiable (by simp) 0
        injective_fderiv := (hZ c h).injective_fderiv
        exists_fderiv_ne_zero := (hZ c h).exists_fderiv_ne_zero
        eventually_eq := fun {c' g} hg hcc U hU => eventually_iff_seq_eventually.2 fun c₁ h1 =>
          (hZ c h).eventually_eq (c := fun n => (c₁ n).1) (fun n => (c₁ n).2) (fun F hF => by
            have h3 : F c'.1 = F (w c 0) := by
              rw [hc, show c'.1 = _ from hcc, hF.apply_gaugeField c.2.isSmoothField.1 hg, one_mul]
            exact h3 ▸ ((hcA hF).tendsto c').comp h1) U hU }
  refine ⟨H, n, hH, hn, hHn, ⟨M, hM, fun c hc => hMs ⟨c, hc⟩⟩, (·.1) '' R, hR.image _, ?_,
    fun x y z hx hy hz hz0 => ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨r.2, (hRs r hr).1⟩
  · obtain ⟨r, hr, g, hg, h2⟩ := hR0 _ (isSmoothField_slice hz.smooth 0)
      (hz.spinor_ne_zero hu.1 hu.2 D.isTame hx.spinor_ne_zero 0) hz0
    refine ⟨⟨_, mem_image_of_mem _ hr, g, hg, h2⟩, fun h hh hh0 => ?_⟩
    refine deriv_eq_of_gaugeField (fun x hx g hg => hn.apply_gaugeField hx hg) hsg (hw r) hx.smooth
      hy.smooth hz hg (by rw [hc]; exact h2) (fun h hh hh0 => ?_) hh hh0
    refine (hZ r (hRs r hr).1).deriv_eq hn.contDiff (fun g hg => ?_) (hRs r hr).2 h hh hh0
    have h3 := (hMs r).2
    rw [(hRs r hr).1, norm_zero, zero_div, sub_zero, norm_le_zero_iff] at h3
    rw [hc, hn.apply_gaugeField r.2.isSmoothField.1 hg, h3, mul_zero]

end FurtherProofs.MonopoleKnot.SliceDatum
