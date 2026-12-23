/-
Existence and uniqueness of sections of the eigenlines over the covering.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverSection
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LineSection

/-!
# Sections of the eigenlines over the covering

Over the line of every ordinary point there is a section of the eigenline with a given limit on the
left whose limit on the right is a multiple of a given vector.  It is unique, and its limit on the
right depends holomorphically on the point.

## Main results

* `FurtherProofs.PropertyP.IsCoverLineField.exists_isCoverSection`: existence.
* `FurtherProofs.PropertyP.IsCoverLineField.eq_of_isCoverSection`: uniqueness.
* `FurtherProofs.PropertyP.IsCoverLineField.exists_mdifferentiableAt`: the limits on the right.
-/

open scoped Manifold Quaternion Topology
open Filter
open FloerAnalysis.Diag.Hyperelliptic
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

/-- Sections over the lines of a family exist. -/
theorem IsLineFamily.exists_isLineSection {D : Set ℂ} {C δ : ℝ} {a b c e x y : ℂ × ℂ → ℍ[ℝ]}
    {x₀ x₁ y₀ y₁ v w : ℍ[ℝ]} {ξ : ℂ} (F : IsLineFamily D C δ a b c e x y x₀ x₁ y₀ y₁) (hξ : ξ ∈ D)
    (hv : v ≠ 0) (hv' : lineEnd x₀ y₀ v = v * (I : ℂ)) (hw : w ≠ 0)
    (hw' : lineEnd x₁ y₁ w = w * (I : ℂ)) : ∃ (d : ℤ) (s : ℂ → ℍ[ℝ]) (u : ℂ), u ≠ 0 ∧
      IsLineSection (fun z => a (z, ξ)) (fun z => b (z, ξ)) (fun z => x (z, ξ)) (fun z => y (z, ξ))
        d s v (w * u) :=
  (F.isLineField hξ).exists_isLineSection F.pos (F.hasEnds hξ (by simp)) (F.hasEnds hξ (by simp))
    (F.hasEnds_left hξ) (F.hasEnds_right hξ) hv hv' hw hw'

namespace IsCoverLineField

variable {a : Fin 2 → ℤˣ} {l : Fin 3} {σ : ℤˣ} {α β x y : ℂ × curveRoots.Cover → ℍ[ℝ]}
  {p : curveRoots.Cover} {v v₁ : ℍ[ℝ]}

private theorem lineEnd_right {k u : ℍ[ℝ]} (hk : ‖k‖ = 1) (hu : u * v₁ = v₁ * (I : ℂ)) :
    lineEnd (k * u * k⁻¹) 0 (k * v₁) = k * v₁ * (I : ℂ) := by
  have h1 : k ≠ 0 := norm_ne_zero_iff.1 (by rw [hk]; exact one_ne_zero)
  rw [lineEnd, zero_mul, zero_mul, add_zero, mul_assoc, inv_mul_cancel_left₀ h1, mul_assoc, hu,
    mul_assoc]

/-- Sections with given limits exist. -/
theorem exists_isCoverSection (h : IsCoverLineField a l σ α β x y)
    (hp : curveRoots.proj p ∈ ordinary 2) (hv : v ≠ 0) (hv' : partUnit l * v = v * (I : ℂ))
    (hv₁ : v₁ ≠ 0) (hv₁' : (σ : ℤ) • partUnit l * v₁ = v₁ * (I : ℂ)) :
    ∃ (d : ℤ) (s : ℂ → ℍ[ℝ]) (c : ℂ), c ≠ 0 ∧ IsCoverSection a α β x y p d s v (v₁ * c) := by
  obtain ⟨k, g, U, hg, hU⟩ := exists_isLineGauge a p
  obtain ⟨D, ψ, C, δ, c, e, hD, hψ, F⟩ := h.exists_isLineFamily hp hg hU
  have hk : k ≠ 0 := norm_ne_zero_iff.1 (by rw [hg.norm_const]; exact one_ne_zero)
  obtain ⟨d, s, u, hu, hs⟩ := F.exists_isLineSection hD hv (by simpa [lineEnd] using hv')
    (mul_ne_zero hk hv₁) (lineEnd_right hg.norm_const hv₁')
  refine ⟨d, fun z => (g (z, p))⁻¹ * s z, u, hu, (isCoverSection_iff hg hU).2 ?_⟩
  simpa only [hψ.self_of_nhds, mul_inv_cancel_left₀ (hg.ne_zero hU _), mul_assoc] using hs

/-- A section is determined by its limit on the left. -/
theorem eq_of_isCoverSection (h : IsCoverLineField a l σ α β x y)
    (hp : curveRoots.proj p ∈ ordinary 2) {d d' : ℤ} {s s' : ℂ → ℍ[ℝ]} {w w' : ℍ[ℝ]} (hv : v ≠ 0)
    (hw : w ≠ 0) (hw' : w' ≠ 0) (hs : IsCoverSection a α β x y p d s v w)
    (hs' : IsCoverSection a α β x y p d' s' v w') : d = d' ∧ s = s' := by
  obtain ⟨k, g, U, hg, hU⟩ := exists_isLineGauge a p
  obtain ⟨D, ψ, C, δ, c, e, hD, hψ, F⟩ := h.exists_isLineFamily hp hg hU
  have hk : k ≠ 0 := norm_ne_zero_iff.1 (by rw [hg.norm_const]; exact one_ne_zero)
  have L := F.isLineField hD
  simp only [hψ.self_of_nhds] at L
  have h1 := L.eq_of_isLineSection hv (mul_ne_zero hk hw) (mul_ne_zero hk hw')
    ((isCoverSection_iff hg hU).1 hs) ((isCoverSection_iff hg hU).1 hs')
  exact ⟨h1.1, funext fun z => mul_left_cancel₀ (hg.ne_zero hU z) (congrFun h1.2 z)⟩

/-- The limit on the right depends holomorphically on the point. -/
theorem exists_mdifferentiableAt (h : IsCoverLineField a l σ α β x y)
    (hp : curveRoots.proj p ∈ ordinary 2) (hv' : partUnit l * v = v * (I : ℂ))
    (hv₁' : (σ : ℤ) • partUnit l * v₁ = v₁ * (I : ℂ)) {d : ℤ} {s : ℂ → ℍ[ℝ]} {c : ℂ} (hc : c ≠ 0)
    (hs : IsCoverSection a α β x y p d s v (v₁ * c)) :
    ∃ W : curveRoots.Cover → ℂ, ∀ᶠ q in 𝓝 p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) W q ∧ W q ≠ 0 ∧
      ∃ t, IsCoverSection a α β x y q d t v (v₁ * W q) := by
  obtain ⟨k, g, U, hg, hU⟩ := exists_isLineGauge a p
  obtain ⟨D, ψ, C, δ, c', e, hD, hψ, F⟩ := h.exists_isLineFamily hp hg hU
  have hs' := (isCoverSection_iff hg hU).1 hs
  rw [← mul_assoc] at hs'
  obtain ⟨W, V, hV, hW, hWV⟩ := F.exists_differentiableOn (by simpa [lineEnd] using hv')
    (lineEnd_right hg.norm_const hv₁') hD (d := d) (s := fun z => g (z, p) * s z) hc
    (by simpa only [hψ.self_of_nhds] using hs')
  have hcont : ContinuousAt coverCoord p := (mdifferentiableAt_coverCoord hp.1).continuousAt
  refine ⟨W ∘ coverCoord, ?_⟩
  filter_upwards [hcont.eventually (eventually_mem_nhds_iff.2 hV), hψ, hg.isOpen.mem_nhds hU,
    (isOpen_piece false).preimage isLocalDiffeomorph_curveRoots_proj.contMDiff.continuous
      |>.mem_nhds hp.1] with q hq hψq hqU hqp
  obtain ⟨h0, t, ht⟩ := hWV _ (mem_of_mem_nhds hq)
  refine ⟨(hW.differentiableAt hq).mdifferentiableAt.comp q (mdifferentiableAt_coverCoord hqp), h0,
    fun z => (g (z, q))⁻¹ * t z, (isCoverSection_iff hg hqU).2 ?_⟩
  simpa only [hψq, mul_inv_cancel_left₀ (hg.ne_zero hqU _), mul_assoc, Function.comp_apply] using ht

end IsCoverLineField

end FurtherProofs.PropertyP
