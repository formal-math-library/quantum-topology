/-
Curves without energy for the family of a target with two ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderExponent
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Rescale
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedCurves
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedFamily
import Mathlib.Analysis.Convex.PathConnected

/-!
# Curves without energy for a family with two ends

Curves without energy for a target with two ends are constant.  For the targets of the two ends they
are constant or cylinders; hence the same holds for the whole family.

## Main results

* `KnotContact.Compactness.Target.IsTwoEnded.exists_eq`: curves without energy on the half plane and
  on the half plane without the origin.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {ι ι' : Type*} {T T' T₀ T₁ : Target} {A₀ A₁ : Set Phase} {L : Set Phase} {R c : ℝ}
  {S D : Set ℂ} {u : ℂ → Phase} {V : Cylinders ι} {V' : Cylinders ι'}

/-- The half plane without the origin is connected. -/
theorem isPreconnected_compl_upperHalf : IsPreconnected ({0}ᶜ ∩ upperHalf : Set ℂ) := by
  have h : StarConvex ℝ Complex.I ({0}ᶜ ∩ upperHalf : Set ℂ) := by
    refine fun z hz a b ha hb hab => ⟨fun h0 => ?_, ?_⟩
    · have h1 : a + b * z.im = 0 := by simpa using congrArg Complex.im h0
      have h2 : 0 ≤ b * z.im := mul_nonneg hb hz.2
      have h3 : a = 0 := by linarith
      subst h3
      rw [zero_add] at hab
      subst hab
      exact hz.1 (by simpa using h0)
    · have h2 : 0 ≤ b * z.im := mul_nonneg hb hz.2
      simpa [upperHalf] using add_nonneg ha h2
  exact (h.isPathConnected ⟨Complex.I_ne_zero, by simp [upperHalf]⟩).isConnected.isPreconnected

/-- A curve for a scaled target is, up to the scaling, a curve for the target. -/
theorem IsBoundedCurve.of_scale (hu : IsBoundedCurve T' L R S D u) (hT : T'.IsSame (T.scale c))
    (hc : 0 < c) (hL : IsLagrangianCone L) (hS : UniqueDiffOn ℝ S) :
    IsBoundedCurve T L R S D fun z => scaleFibre c (u z) := by
  have h1 := (hT.isBoundedCurve hu).scale hS hc fun x hx => hL.scale_mem x hx c hc
  rwa [Target.scale_scale, mul_inv_cancel₀ hc.ne', Target.scale_one] at h1

/-- The energy of a curve for a scaled target. -/
theorem Target.IsSame.density_eq_scaleFibre (hT : T'.IsSame (T.scale c)) (hc : 0 < c)
    (hw : ContDiffOn ℝ ∞ T.weight punctured) (hS : UniqueDiffOn ℝ S) {z : ℂ} (hz : z ∈ S)
    (hu : u z ∈ punctured) : T.density S (fun z => scaleFibre c (u z)) z = T'.density S u z := by
  have hd : DifferentiableOn ℝ (T.scale c).weight punctured := fun x hx =>
    (((hw.contDiffAt (isOpen_punctured.mem_nhds
      (smul_ne_zero hc.ne' hx : scaleFibre c x ∈ punctured))).differentiableAt (by simp)).comp x
        (fibreScaling c).differentiableAt).const_mul c |>.differentiableWithinAt
  have h1 := Target.density_scale hd hS hc hz hu
  rwa [Target.scale_scale, mul_inv_cancel₀ hc.ne', Target.scale_one, ← hT.density_eq hu] at h1

namespace Target.IsTwoEnded

/-- **Curves without energy** on the plane and on the half plane are constant. -/
theorem exists_eq (hT : T.IsTwoEnded T₀ T₁ A₀ A₁) (h₀ : IsSetting {S | S.IsSame T₀} L R V)
    (h₁ : IsSetting {S | S.IsSame T₁} L R V') (hS : S = univ ∨ S = upperHalf)
    (hu : IsBoundedCurve T L R S univ u) (h0 : ∀ z ∈ S, T.density S u z = 0) :
    ∃ y, ∀ z ∈ S, u z = y := by
  obtain ⟨-, hconv, -⟩ := isClosed_convex_uniqueDiffOn hS
  rcases hT.eq_or_mapsTo hconv (by simpa using hconv.isPreconnected) hu
    fun z hz => h0 z hz.2 with ⟨y, hy⟩ | hA | hA
  · exact ⟨y, fun z hz => hy z ⟨mem_univ z, hz⟩⟩
  · obtain ⟨h2, h3⟩ := isBoundedCurve_of_mapsTo_closure hT.contDiffOn_acs hT.contDiffOn_weight
      (h₀.isFamily.contDiffOn_acs T₀ (.refl T₀)) (h₀.isFamily.contDiffOn_weight T₀ (.refl T₀))
      hT.isOpen.1 hT.lower hu hA
    exact h₀.exists_eq T₀ (.refl T₀) S hS u h2 fun z hz => (h3 z ⟨mem_univ z, hz⟩).trans (h0 z hz)
  · obtain ⟨h2, h3⟩ := isBoundedCurve_of_mapsTo_closure hT.contDiffOn_acs hT.contDiffOn_weight
      (h₁.isFamily.contDiffOn_acs T₁ (.refl T₁)) (h₁.isFamily.contDiffOn_weight T₁ (.refl T₁))
      hT.isOpen.2 hT.upper hu hA
    exact h₁.exists_eq T₁ (.refl T₁) S hS u h2 fun z hz => (h3 z ⟨mem_univ z, hz⟩).trans (h0 z hz)

end Target.IsTwoEnded

/-- The covectors of a cylinder take all sizes. -/
theorem IsSetting.exists_norm_eq {𝒯 : Set Target} (h : IsSetting 𝒯 L R V) (i : ι) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) :
    ∃ z ∈ upperHalf, z ≠ 0 ∧ ‖(scaleFibre s (V.map i z)).2‖ = r := by
  obtain ⟨κ, hκ, h1⟩ := h.exists_exponent i
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  have h2 := norm_pos_iff.2 (h.map_snd_ne_zero i hI Complex.I_ne_zero)
  set a := (r / (s * ‖(V.map i Complex.I).2‖)) ^ κ⁻¹ with ha
  have h3 : 0 < r / (s * ‖(V.map i Complex.I).2‖) := by positivity
  have h4 : 0 < a := Real.rpow_pos_of_pos h3 κ⁻¹
  refine ⟨a * Complex.I, by simp [upperHalf, h4.le], by simp [h4.ne'], ?_⟩
  rw [h1 a h4 _ hI Complex.I_ne_zero, ha, Real.rpow_inv_rpow h3.le hκ]
  simp only [scaleFibre, norm_smul, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos h3]
  field_simp

namespace Target.IsTwoEnded

/-- **Curves without energy** on the half plane without the origin are constant. -/
theorem exists_eq_compl (hT : T.IsTwoEnded T₀ T₁ A₀ A₁) (h₀ : IsSetting {S | S.IsSame T₀} L R V)
    (h₁ : IsSetting {S | S.IsSame T₁} L R V') (hu : IsBoundedCurve T L R upperHalf {0}ᶜ u)
    (h0 : ∀ z ∈ upperHalf, z ≠ 0 → T.density upperHalf u z = 0) :
    ∃ y, ∀ z ∈ upperHalf, z ≠ 0 → u z = y := by
  obtain ⟨r, r', hr, hrr⟩ := hT.exists_size
  rcases hT.eq_or_mapsTo (isClosed_convex_uniqueDiffOn (.inr rfl)).2.1
    isPreconnected_compl_upperHalf hu fun z hz => h0 z hz.2 hz.1 with ⟨y, hy⟩ | hA | hA
  · exact ⟨y, fun z hz hz0 => hy z ⟨hz0, hz⟩⟩
  · obtain ⟨h2, h3⟩ := isBoundedCurve_of_mapsTo_closure hT.contDiffOn_acs hT.contDiffOn_weight
      (h₀.isFamily.contDiffOn_acs T₀ (.refl T₀)) (h₀.isFamily.contDiffOn_weight T₀ (.refl T₀))
      hT.isOpen.1 hT.lower hu hA
    refine (h₀.exists_eq_or T₀ (.refl T₀) u h2 fun z hz hz0 =>
      (h3 z ⟨hz0, hz⟩).trans (h0 z hz hz0)).resolve_right fun ⟨i, _, s, hs, hi⟩ => ?_
    obtain ⟨z, hz, hz0, h4⟩ := h₀.exists_norm_eq i hs (lt_max_of_lt_right one_pos : 0 < max r' 1)
    rw [← hi z hz hz0] at h4
    exact hT.disjoint _ (hu.mapsTo ⟨hz0, hz⟩) (hA ⟨hz0, hz⟩)
      (subset_closure ((hrr _ (hu.mapsTo ⟨hz0, hz⟩)).2 (h4 ▸ le_max_left _ _)))
  · obtain ⟨h2, h3⟩ := isBoundedCurve_of_mapsTo_closure hT.contDiffOn_acs hT.contDiffOn_weight
      (h₁.isFamily.contDiffOn_acs T₁ (.refl T₁)) (h₁.isFamily.contDiffOn_weight T₁ (.refl T₁))
      hT.isOpen.2 hT.upper hu hA
    refine (h₁.exists_eq_or T₁ (.refl T₁) u h2 fun z hz hz0 =>
      (h3 z ⟨hz0, hz⟩).trans (h0 z hz hz0)).resolve_right fun ⟨i, _, s, hs, hi⟩ => ?_
    obtain ⟨z, hz, hz0, h4⟩ := h₁.exists_norm_eq i hs hr
    rw [← hi z hz hz0] at h4
    exact hT.disjoint _ (hu.mapsTo ⟨hz0, hz⟩)
      (subset_closure ((hrr _ (hu.mapsTo ⟨hz0, hz⟩)).1 h4.le)) (hA ⟨hz0, hz⟩)

end Target.IsTwoEnded

end KnotContact.Compactness
