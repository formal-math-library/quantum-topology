/-
Changes of frame of the half plane in families, and their action on terms of order zero.
-/
import Canon.Lemmas.KnotContact.StripMap
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Invertible
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndRealisation

/-!
# Changes of frame in families

Inverses and composites of smooth fields of invertible complex linear maps of `ℂ³` are smooth, and
terms of order zero in a smooth family of frames are smooth in the parameter too.

## Main results

* `KnotContact.contDiffOn_gaugePotential`: terms of order zero in a family of frames.
* `KnotContact.gaugePotential_comp`, `KnotContact.gaugePotential_segment`: changes of frame after
  each other, and segments.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- Inverses depend smoothly on invertible maps. -/
theorem contDiffOn_frame_inverse {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set Y}
    {f : Y → Vec →L[ℂ] Vec} (hf : ContDiffOn ℝ ∞ f S) (hb : ∀ y ∈ S, Function.Bijective (f y)) :
    ContDiffOn ℝ ∞ (fun y => (f y).inverse) S := fun y hy => by
  obtain ⟨e, he⟩ := isInvertible_of_bijective (hb y hy)
  refine ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse) y ?_ (hf y hy)
  rw [← he]
  exact (contDiffAt_map_inverse (𝕜 := ℂ) e).restrict_scalars ℝ

/-- Changes of frame that are the identity far out, after each other. -/
theorem IsIdFarOut.comp {Φ Ψ : ℂ → Vec →L[ℂ] Vec} (hΦ : IsIdFarOut Φ) (hΨ : IsIdFarOut Ψ) :
    IsIdFarOut fun z => (Φ z).comp (Ψ z) := by
  obtain ⟨ρ, h⟩ := hΦ
  obtain ⟨ρ', h'⟩ := hΨ
  refine ⟨max ρ ρ', fun z hz hm => ?_⟩
  simp only [h z hz ((le_max_left _ _).trans hm), h' z hz ((le_max_right _ _).trans hm),
    ContinuousLinearMap.comp_id]

/-- The inverse of a change of frame that is the identity far out. -/
theorem IsIdFarOut.inverse {Φ : ℂ → Vec →L[ℂ] Vec} (hΦ : IsIdFarOut Φ) :
    IsIdFarOut fun z => (Φ z).inverse :=
  hΦ.imp fun _ h z hz hρ =>
    (congrArg ContinuousLinearMap.inverse (h z hz hρ)).trans ContinuousLinearMap.inverse_id

variable {Φ : ℝ → ℂ → Vec →L[ℂ] Vec} {B : ℝ → ℂ → Vec →L[ℝ] Vec}

/-- Terms of order zero in a smooth family of frames are smooth in the parameter too. -/
theorem contDiffOn_gaugePotential
    (hΦ : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => Φ x.1 x.2) (univ ×ˢ upperHalf))
    (hb : ∀ t, ∀ z ∈ upperHalf, Function.Bijective (Φ t z))
    (hB : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => B x.1 x.2) (univ ×ˢ upperHalf)) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => gaugePotential (Φ x.1) (B x.1) x.2) (univ ×ˢ upperHalf) := by
  have hS : UniqueDiffOn ℝ upperHalf := fun z hz => uniqueDiffWithinAt_upper hz
  have hres : ∀ {Φ : ℝ → ℂ → Vec →L[ℂ] Vec},
      ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => Φ x.1 x.2) (univ ×ˢ upperHalf) →
        ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => (Φ x.1 x.2).restrictScalars ℝ) (univ ×ˢ upperHalf) :=
    (ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn
  have hd : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun x : ℝ × ℂ =>
      fderivWithin ℝ (fun w => (Φ x.1 w).restrictScalars ℝ) upperHalf x.2 v)
      (univ ×ˢ upperHalf) := fun v x hx => by
    refine ContDiffWithinAt.fderivWithin_apply (n := ∞)
      (f := fun (x : ℝ × ℂ) w => (Φ x.1 w).restrictScalars ℝ) ?_ contDiffWithinAt_snd
      contDiffWithinAt_const hS (by simp) hx fun _ h => h.2
    exact (hres hΦ).comp (s := (univ ×ˢ upperHalf) ×ˢ upperHalf) (f := fun y => (y.1.1, y.2))
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun y hy => ⟨mem_univ _, hy.2⟩) (x, x.2) ⟨hx, hx.2⟩
  have hinv := contDiffOn_frame_inverse hΦ fun x hx => hb x.1 x.2 hx.2
  exact (hres (Φ := fun t z => (Φ t z).inverse) hinv).clm_comp
    (((hd 1).add ((hd Complex.I).const_smul Complex.I)).add (hB.clm_comp (hres hΦ)))

/-- A change of frame that is the identity near a point does nothing there. -/
theorem gaugePotential_of_eventuallyEq {Φ : ℂ → Vec →L[ℂ] Vec} {B : ℂ → Vec →L[ℝ] Vec} {z : ℂ}
    (hz : z ∈ upperHalf) (h : ∀ᶠ w in 𝓝[upperHalf] z, Φ w = .id ℂ Vec) :
    gaugePotential Φ B z = B z := by
  have h1 := h.self_of_nhdsWithin hz
  have h2 : fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) upperHalf z = 0 := by
    rw [Filter.EventuallyEq.fderivWithin_eq (f₁ := fun w => (Φ w).restrictScalars ℝ)
      (f := fun _ => (ContinuousLinearMap.id ℂ Vec).restrictScalars ℝ)
      (h.mono fun w hw => congrArg (ContinuousLinearMap.restrictScalars ℝ) hw) (by rw [h1]),
      fderivWithin_const_apply]
  ext v
  simp [gaugePotential, h1, h2]

/-- The term of order zero on the half plane depends only on the change of frame there. -/
theorem gaugePotential_congr {Φ Φ' : ℂ → Vec →L[ℂ] Vec} (B : ℂ → Vec →L[ℝ] Vec)
    (h : ∀ z ∈ upperHalf, Φ z = Φ' z) {z : ℂ} (hz : z ∈ upperHalf) :
    gaugePotential Φ B z = gaugePotential Φ' B z := by
  rw [gaugePotential, gaugePotential,
    fderivWithin_congr (fun w hw => by rw [h w hw]) (by rw [h z hz]), h z hz]

/-- A change of frame carries segments of terms of order zero to segments. -/
theorem gaugePotential_segment (Φ : ℂ → Vec →L[ℂ] Vec) (B B' : ℂ → Vec →L[ℝ] Vec) (t : ℝ) (z : ℂ) :
    gaugePotential Φ (fun w => (1 - t) • B w + t • B' w) z =
      (1 - t) • gaugePotential Φ B z + t • gaugePotential Φ B' z := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [gaugePotential, ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add,
    map_smul]
  module

/-- Changes of frame after each other. -/
theorem gaugePotential_comp {Φ Ψ : ℂ → Vec →L[ℂ] Vec} (B : ℂ → Vec →L[ℝ] Vec)
    (hΦ : ContDiffOn ℝ ∞ Φ upperHalf) (hΨ : ContDiffOn ℝ ∞ Ψ upperHalf)
    {z : ℂ} (hz : z ∈ upperHalf) (hb : Function.Bijective (Φ z)) :
    gaugePotential (fun w => (Φ w).comp (Ψ w)) B z = gaugePotential Ψ (gaugePotential Φ B) z := by
  have hr : ∀ {Φ : ℂ → Vec →L[ℂ] Vec}, ContDiffOn ℝ ∞ Φ upperHalf →
      HasFDerivWithinAt (fun w => (Φ w).restrictScalars ℝ)
        (fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) upperHalf z) upperHalf z := fun h =>
    ((((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn
      h).differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have hd : fderivWithin ℝ (fun w => ((Φ w).comp (Ψ w)).restrictScalars ℝ) upperHalf z = _ :=
    ((hr hΦ).clm_comp (hr hΨ)).fderivWithin (uniqueDiffWithinAt_upper hz)
  refine ContinuousLinearMap.ext fun v => ?_
  have hi := isInvertible_of_bijective hb
  simp only [gaugePotential, hd]
  simp [hi.inverse_comp_apply_of_left, hi.inverse_apply_self]
  module

end KnotContact

end
