/-
Eigenlines over the lines of the covering of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveCoord
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LineFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LineGauge

/-!
# Eigenlines over the covering

Every point `p` of the covering of the curve of genus two gives a line, which is a plane modulo
`2 i`.  Over the lines of the ordinary points there are endomorphisms with the square `-1`,
holomorphic for a connection which is flat at both ends.  On the right end a gauge transformation
turns the connection into zero.  This file defines the sections of the eigenlines which have limits
at both ends, on the right after this transformation.

## Main definitions

* `FurtherProofs.PropertyP.IsLineGauge`: gauge transformations of the lines.
* `FurtherProofs.PropertyP.IsCoverLineField`: the endomorphisms.
* `FurtherProofs.PropertyP.IsCoverSection`: the sections.

## Main result

* `FurtherProofs.PropertyP.isCoverSection_iff`: the sections on the cylinder.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A gauge transformation on the lines over a part of the covering which is one on the left and a
multiple of `rightGauge` on the right. -/
structure IsLineGauge (a : Fin 2 → ℤˣ) (k : ℍ[ℝ]) (g : ℂ × curveRoots.Cover → ℍ[ℝ])
    (U : Set curveRoots.Cover) : Prop where
  norm_const : ‖k‖ = 1
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ g (univ ×ˢ U)
  norm_eq {p : curveRoots.Cover} (hp : p ∈ U) (z : ℂ) : ‖g (z, p)‖ = 1
  add {p : curveRoots.Cover} (hp : p ∈ U) (z : ℂ) : g (z + 2 * I, p) = g (z, p)
  eq_one {p : curveRoots.Cover} (hp : p ∈ U) {z : ℂ} (hz : z.re ≤ 1) : g (z, p) = 1
  eq_mul {p : curveRoots.Cover} (hp : p ∈ U) {z : ℂ} (hz : 2 ≤ z.re) :
    g (z, p) = k * rightGauge a z.im p

/-- Endomorphisms of the lines over the ordinary points of the covering, with the square `-1`, and
a connection along the lines.  After a gauge transformation which is one on the left, the limit of
the endomorphism on the left is the unit quaternion `l` and the one on the right is this unit
quaternion or minus it. -/
structure IsCoverLineField (a : Fin 2 → ℤˣ) (l : Fin 3) (σ : ℤˣ)
    (α β x y : ℂ × curveRoots.Cover → ℍ[ℝ]) : Prop where
  quaternionSign_eq : quaternionSign a l = 1
  add_I {p : curveRoots.Cover} (hp : curveRoots.proj p ∈ ordinary 2) (z : ℂ) :
    α (z + I, a • p) = α (z, p) ∧ β (z + I, a • p) = β (z, p) ∧
    x (z + I, a • p) = x (z, p) ∧ y (z + I, a • p) = y (z, p)
  smul (g : Fin 2 → ℤˣ) {p : curveRoots.Cover} (hp : curveRoots.proj p ∈ ordinary 2) (z : ℂ) :
    α (z, g • p) = pairTwist g * α (z, p) * (pairTwist g)⁻¹ ∧
    β (z, g • p) = pairTwist g * β (z, p) * (pairTwist g)⁻¹ ∧
    x (z, g • p) = (quaternionSign g l : ℤ) • (pairTwist g * x (z, p) * (pairTwist g)⁻¹) ∧
    y (z, g • p) = (quaternionSign g l : ℤ) • (pairTwist g * y (z, p) * (pairTwist g)⁻¹)
  exists_isLineFamily {p₀ : curveRoots.Cover} (hp₀ : curveRoots.proj p₀ ∈ ordinary 2) {k : ℍ[ℝ]}
    {g : ℂ × curveRoots.Cover → ℍ[ℝ]} {U : Set curveRoots.Cover} (hg : IsLineGauge a k g U)
    (hU : p₀ ∈ U) : ∃ (D : Set ℂ) (ψ : ℂ → curveRoots.Cover) (C δ : ℝ) (c e : ℂ × ℂ → ℍ[ℝ]),
      coverCoord p₀ ∈ D ∧ (∀ᶠ p in 𝓝 p₀, ψ (coverCoord p) = p) ∧
      IsLineFamily D C δ
        (fun q => gaugedPart (fun z => g (z, ψ q.2)) (fun z => α (z, ψ q.2)) 1 q.1)
        (fun q => gaugedPart (fun z => g (z, ψ q.2)) (fun z => β (z, ψ q.2)) I q.1) c e
        (fun q => g (q.1, ψ q.2) * x (q.1, ψ q.2) * (g (q.1, ψ q.2))⁻¹)
        (fun q => g (q.1, ψ q.2) * y (q.1, ψ q.2) * (g (q.1, ψ q.2))⁻¹)
        (partUnit l) (k * ((σ : ℤ) • partUnit l) * k⁻¹) 0 0
  exists_hasEnds (p₀ : curveRoots.Cover) {k : ℍ[ℝ]} {g : ℂ × curveRoots.Cover → ℍ[ℝ]}
    {U : Set curveRoots.Cover} (hg : IsLineGauge a k g U) (hU : p₀ ∈ U) : ∃ C δ : ℝ, 0 < δ ∧
      ∀ᶠ p in 𝓝 p₀, HasEnds C δ (gaugedPart (fun z => g (z, p)) (fun z => α (z, p)) 1) 0 0 ∧
        HasEnds C δ (gaugedPart (fun z => g (z, p)) (fun z => β (z, p)) I) 0 0
  exists_norm_le (p₀ : curveRoots.Cover) : ∃ C : ℝ, ∀ᶠ p in 𝓝 p₀, curveRoots.proj p ∈ ordinary 2 →
    ∀ v, IsCoverLift p v → ∀ r : ℝ, ‖v (l + 1).castSucc * v (l + 2).castSucc‖ *
      (‖x (r * I, p)‖ + ‖y (r * I, p)‖) ≤ C * liftSize v

/-- A section of the eigenline over the line of `p` with limits at both ends, on the right after the
gauge transformation. -/
structure IsCoverSection (a : Fin 2 → ℤˣ) (α β x y : ℂ × curveRoots.Cover → ℍ[ℝ])
    (p : curveRoots.Cover) (d : ℤ) (s : ℂ → ℍ[ℝ]) (v w : ℍ[ℝ]) : Prop where
  contDiff : ContDiff ℝ ∞ s
  add (z : ℂ) : s (z + 2 * I) = s z
  ne_zero (z : ℂ) : s z ≠ 0
  lineEnd_eq (z : ℂ) : lineEnd (x (z, p)) (y (z, p)) (s z) = s z * (I : ℂ)
  lineDbar_eq (z : ℂ) : lineDbar (fun z => α (z, p)) (fun z => β (z, p)) s z = 0
  tendsto_left : Tendsto s (comap Complex.re atBot) (𝓝 v)
  tendsto_right : Tendsto (fun z => rightGauge a z.im p * s z * (Complex.exp (Real.pi * d * z) : ℂ))
    (comap Complex.re atTop) (𝓝 w)

variable {a : Fin 2 → ℤˣ} {α β x y : ℂ × curveRoots.Cover → ℍ[ℝ]}
  {p : curveRoots.Cover} {d : ℤ} {s : ℂ → ℍ[ℝ]} {v w : ℍ[ℝ]}

theorem lineEnd_conj {g : ℍ[ℝ]} (hg : g ≠ 0) (x y v : ℍ[ℝ]) :
    lineEnd (g * x * g⁻¹) (g * y * g⁻¹) (g * v) = g * lineEnd x y v := by
  simp only [lineEnd, mul_add, mul_assoc, inv_mul_cancel_left₀ hg]

namespace IsLineGauge

variable {k : ℍ[ℝ]} {g : ℂ × curveRoots.Cover → ℍ[ℝ]} {U : Set curveRoots.Cover}
  (hg : IsLineGauge a k g U) (hp : p ∈ U)

include hg hp

theorem ne_zero (z : ℂ) : g (z, p) ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [hg.norm_eq hp]; exact one_ne_zero)

theorem contDiff : ContDiff ℝ ∞ fun z => g (z, p) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => g (z, p)) univ :=
    hg.contMDiffOn.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      fun z _ => ⟨mem_univ _, hp⟩
  exact contMDiff_iff_contDiff.1 (contMDiffOn_univ.1 h1)

theorem contDiff_inv : ContDiff ℝ ∞ fun z => (g (z, p))⁻¹ := contDiff_iff_contDiffAt.2 fun z => by
  have h2 : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => z⁻¹) (g (z, p)) := by
    simpa [Ring.inverse_eq_inv'] using
      contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (g (z, p)) (hg.ne_zero hp z))
  exact h2.comp z (hg.contDiff hp).contDiffAt

end IsLineGauge

/-- The sections over a line are those on the cylinder, after a gauge transformation. -/
theorem isCoverSection_iff {k : ℍ[ℝ]} {g : ℂ × curveRoots.Cover → ℍ[ℝ]} {U : Set curveRoots.Cover}
    (hg : IsLineGauge a k g U) (hp : p ∈ U) : IsCoverSection a α β x y p d s v w ↔
      IsLineSection (gaugedPart (fun z => g (z, p)) (fun z => α (z, p)) 1)
        (gaugedPart (fun z => g (z, p)) (fun z => β (z, p)) I)
        (fun z => g (z, p) * x (z, p) * (g (z, p))⁻¹) (fun z => g (z, p) * y (z, p) * (g (z, p))⁻¹)
        d (fun z => g (z, p) * s z) v (k * w) := by
  have h0 := hg.ne_zero hp
  have hk : k ≠ 0 := norm_ne_zero_iff.1 (by rw [hg.norm_const]; exact one_ne_zero)
  have hs : ContDiff ℝ ∞ s ↔ ContDiff ℝ ∞ fun z => g (z, p) * s z := by
    refine ⟨fun h => (hg.contDiff hp).mul h, fun h => ?_⟩
    have h1 := (hg.contDiff_inv hp).mul h
    simpa only [inv_mul_cancel_left₀ (h0 _)] using h1
  have hl : Tendsto s (comap Complex.re atBot) (𝓝 v) ↔
      Tendsto (fun z => g (z, p) * s z) (comap Complex.re atBot) (𝓝 v) := by
    refine tendsto_congr' ?_
    filter_upwards [tendsto_comap.eventually (eventually_le_atBot (1 : ℝ))] with z hz
    rw [hg.eq_one hp hz, one_mul]
  have hr : Tendsto (fun z => rightGauge a z.im p * s z * (Complex.exp (Real.pi * d * z) : ℂ))
      (comap Complex.re atTop) (𝓝 w) ↔ Tendsto (fun z => g (z, p) * s z *
        (Complex.exp (Real.pi * d * z) : ℂ)) (comap Complex.re atTop) (𝓝 (k * w)) := by
    have h1 : (fun z => g (z, p) * s z * ((Complex.exp (Real.pi * d * z) : ℂ) : ℍ[ℝ]))
        =ᶠ[comap Complex.re atTop] fun z => k * (rightGauge a z.im p * s z *
          (Complex.exp (Real.pi * d * z) : ℂ)) := by
      filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (2 : ℝ))] with z hz
      simp only [hg.eq_mul hp hz, mul_assoc]
    rw [tendsto_congr' h1]
    refine ⟨fun h => h.const_mul k, fun h => ?_⟩
    have h2 := h.const_mul k⁻¹
    simpa only [inv_mul_cancel_left₀ hk] using h2
  constructor
  · intro h
    refine ⟨hs.1 h.contDiff, fun z => ?_, fun z => mul_ne_zero (h0 z) (h.ne_zero z), fun z => ?_,
      fun z => ?_, hl.1 h.tendsto_left, hr.1 h.tendsto_right⟩
    · rw [hg.add hp, h.add]
    · rw [lineEnd_conj (h0 z), h.lineEnd_eq, mul_assoc]
    · rw [lineDbar_gaugedPart ((hg.contDiff hp).differentiable (by simp) z) (h0 z)
        (h.contDiff.differentiable (by simp) z), h.lineDbar_eq, mul_zero]
  · intro h
    have h1 := hs.2 h.contDiff
    refine ⟨h1, fun z => ?_, fun z => right_ne_zero_of_mul (h.ne_zero z), fun z => ?_, fun z => ?_,
      hl.2 h.tendsto_left, hr.2 h.tendsto_right⟩
    · have h2 := h.add z
      rw [hg.add hp] at h2
      exact mul_left_cancel₀ (h0 z) h2
    · have h2 := h.lineEnd_eq z
      rw [lineEnd_conj (h0 z), mul_assoc] at h2
      exact mul_left_cancel₀ (h0 z) h2
    · have h2 := h.lineDbar_eq z
      rw [lineDbar_gaugedPart ((hg.contDiff hp).differentiable (by simp) z) (h0 z)
        (h1.differentiable (by simp) z)] at h2
      exact (mul_eq_zero.1 h2).resolve_left (h0 z)

/-- Such gauge transformations exist near every point. -/
theorem exists_isLineGauge (a : Fin 2 → ℤˣ) (p : curveRoots.Cover) :
    ∃ k g U, IsLineGauge a k g U ∧ p ∈ U := by
  obtain ⟨k, g, U, hk, hU, hg, h⟩ := exists_lineGauge a p
  have h1 := fun z p (hp : p ∈ interior U) => h z p (interior_subset hp)
  exact ⟨k, g, interior U, ⟨hk, isOpen_interior, hg.mono (prod_mono subset_rfl interior_subset),
    fun hp z => (h1 z _ hp).1, fun hp z => (h1 z _ hp).2.1, fun hp _ hz => (h1 _ _ hp).2.2.1 hz,
    fun hp _ hz => (h1 _ _ hp).2.2.2 hz⟩, mem_interior_iff_mem_nhds.2 hU⟩

end FurtherProofs.PropertyP
