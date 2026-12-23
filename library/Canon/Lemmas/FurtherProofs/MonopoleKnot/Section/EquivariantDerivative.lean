/-
The derivatives of equivariant functions of the pairs on a slice.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Equivariant

/-!
# Derivatives of equivariant functions

A function of the pairs on a slice which is smooth along smooth families obeys the chain rule.  If
gauge transformations multiply it by a character, its derivative at a zero vanishes on gauge
directions.  So the derivative of a section of the line bundle of a basepoint can be taken along
variations of pairs, modulo gauge.

## Main results

* `FurtherProofs.MonopoleKnot.hasDerivAt_comp_of_contDiff`: the chain rule.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsEquivariantFunction.deriv_orbitDirection`: gauge
  directions.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsBasepointFactor.sectionDeriv_eq`: sections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Families

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : MonopoleFloer.Field Y → V}
  (hf : ∀ {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field Y}, IsSmoothFamily z →
    ContDiff ℝ ∞ fun t => f (z t))

include hf

/-- **The chain rule** for functions which are smooth along smooth families. -/
theorem hasDerivAt_comp_of_contDiff {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    HasDerivAt (fun s => f (z s)) (deriv (fun s : ℝ => f (z 0 + s • timeDeriv 1 z 0)) 0) 0 := by
  obtain ⟨w, hw, h1, h2⟩ := exists_isSmoothFamily_eq_add_smul hz
  have h0 := isSmoothField_slice hz 0
  have hp (i : Fin 2) : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun x : (Fin 2 → ℝ) × Y => x.1 i :=
    (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).contMDiff.comp contMDiff_fst
  have hF : IsSmoothFamily fun x : Fin 2 → ℝ => z 0 + x 0 • w (x 1) :=
    ⟨(h0.1.comp contMDiff_snd).add ((hp 0).smul (hw.1.comp ((hp 1).prodMk contMDiff_snd))),
      (h0.2.comp contMDiff_snd).add ((hp 0).smul (hw.2.comp ((hp 1).prodMk contMDiff_snd)))⟩
  have h3 := hasDerivAt_diagonal ((hf hF).differentiable (by simp) 0) fun t => by simp
  simpa [← h1, h2] using h3

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative at a smooth pair is additive. -/
theorem deriv_add_of_contDiff {x h k : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hh : IsSmoothField h) (hk : IsSmoothField k) :
    deriv (fun s : ℝ => f (x + s • (h + k))) 0 =
      deriv (fun s : ℝ => f (x + s • h)) 0 + deriv (fun s : ℝ => f (x + s • k)) 0 := by
  have hp (i : Fin 2) : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun x : (Fin 2 → ℝ) × Y => x.1 i :=
    (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).contMDiff.comp contMDiff_fst
  have hF : IsSmoothFamily fun a : Fin 2 → ℝ => x + (a 0 • h + a 1 • k) :=
    ⟨(hx.1.comp contMDiff_snd).add (((hp 0).smul (hh.1.comp contMDiff_snd)).add
        ((hp 1).smul (hk.1.comp contMDiff_snd))),
      (hx.2.comp contMDiff_snd).add (((hp 0).smul (hh.2.comp contMDiff_snd)).add
        ((hp 1).smul (hk.2.comp contMDiff_snd)))⟩
  have h1 := (hf hF).differentiable (by simp) 0
  have h2 (a : Fin 2 → ℝ) := h1.lineDeriv_eq_fderiv (v := a)
  have h3 := map_add (fderiv ℝ (fun a : Fin 2 → ℝ => f (x + (a 0 • h + a 1 • k))) 0) ![1, 0] ![0, 1]
  rw [← h2, ← h2, ← h2] at h3
  simpa [lineDeriv, smul_add] using h3

end Families

namespace SliceDatum

variable {D : SliceDatum} {χ : (D.Slice → ℂ) → ℂ} {f : MonopoleFloer.Field D.Slice → ℂ}

/-- **At a zero the derivative vanishes on gauge directions.** -/
theorem IsEquivariantFunction.deriv_orbitDirection (hf : D.IsEquivariantFunction χ f)
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (h0 : f x = 0) {u : D.Slice → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u) :
    deriv (fun s : ℝ => f (x + s • orbitDirection D.isLocalFrameOn D.field x u)) 0 = 0 := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have h1 := hasDerivAt_comp_of_contDiff hf.contDiff (isSmoothFamily_orbitPath hu hn hx)
  have h2 : orbitPath D.isLocalFrameOn D.field x u 0 = x := by simp [orbitPath]
  rw [timeDeriv_orbitPath, h2] at h1
  have h3 (s : ℝ) : f (orbitPath D.isLocalFrameOn D.field x u s) = 0 := by
    rw [← gaugeField_exp hu, hf.apply_gaugeField hx (exp_mem_gaugeGroup hu s), h0, mul_zero]
  simp only [h3] at h1
  exact h1.unique (hasDerivAt_const 0 0)

/-- **The derivative of a section at a zero** is, up to a factor, that of the equivariant function
along the variation of pairs. -/
theorem IsBasepointFactor.sectionDeriv_eq {p : D.Slice} {τ : MonopoleFloer.Field D.Slice → ℂ}
    (hτ : D.IsBasepointFactor p χ τ) (hf : D.IsEquivariantFunction χ f)
    {γ : ℝ → BlownUp D.Slice} (hγ : IsSmoothField ((γ 0).form, (γ 0).spinor))
    (h0 : f (γ 0).blowDown = 0) {v : ℝ → Tangent D.Slice}
    (hv : IsSmoothField ((v 0).1, (v 0).2.2)) :
    sectionDeriv (fun c => τ c.blowDown * f c.blowDown) γ v = τ (γ 0).blowDown *
      deriv (fun s : ℝ => f ((γ 0).blowDown + s • pushTangent (γ 0) (v 0))) 0 := by
  set z : ℝ → MonopoleFloer.Field D.Slice := fun s => ((γ 0).move s (v 0)).blowDown with hz
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => p.1 := contMDiff_fst
  have hzs : IsSmoothFamily z :=
    ⟨(hγ.1.comp contMDiff_snd).add (hs.smul (hv.1.comp contMDiff_snd)),
      (contMDiff_const.add (hs.mul contMDiff_const)).smul
        ((hγ.2.comp contMDiff_snd).add (hs.smul (hv.2.comp contMDiff_snd)))⟩
  have h1 : z 0 = (γ 0).blowDown := congrArg BlownUp.blowDown (move_zero _ _)
  have h2 : timeDeriv 1 z 0 = pushTangent (γ 0) (v 0) := by
    have hd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V) :
        HasDerivAt (fun s : ℝ => a + s • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
    rw [timeDeriv_one]
    refine Prod.ext (funext fun y => (hd _ _).deriv) (funext fun y => ?_)
    have h3 := (hd (γ 0).radius (v 0).2.1).smul (hd ((γ 0).spinor y) ((v 0).2.2 y))
    refine h3.deriv.trans ?_
    simp [pushTangent, add_comm]
  have h3 := (hasDerivAt_comp_of_contDiff hτ.contDiff hzs).mul
    (hasDerivAt_comp_of_contDiff hf.contDiff hzs)
  rw [h1, h2, h0, mul_zero, zero_add] at h3
  exact h3.deriv

end SliceDatum

end FurtherProofs.MonopoleKnot
