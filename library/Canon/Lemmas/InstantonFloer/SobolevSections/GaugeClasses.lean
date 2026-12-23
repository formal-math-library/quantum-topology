/-
Gauge transformations of class `C¹` define an equivalence relation of connections.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.ClosedGradient
import Canon.Lemmas.InstantonFloer.SobolevSections.SobolevConnections

/-!
# Gauge classes of connections in Sobolev spaces

Gauge transformations of class `C¹` with values in the unit quaternions can be composed and
inverted, so their orbits are classes of connections.

## Main results

* `SingularInstanton.sobolevGaugeOrbit_eq_iff`: the orbits of connections are classes.
-/

open scoped Quaternion ContDiff Topology
open MeasureTheory Filter Set

noncomputable section

namespace SingularInstanton

variable {W : ℝ → Set ℍ[ℝ]} {A A' : PairPath} {g k : ℝ → ℍ[ℝ] → ℍ[ℝ]}

/-- A connection is the transform of another by `g` at a point, by components. -/
theorem valueAt_eq_transform_iff {p : ℝ × EuclideanSpace ℝ (Fin 4)} :
    valueAt A' p = valueAt (fun t => (fun x => (g t x)⁻¹ * (A t).1 x * g t x +
        (g t x)⁻¹ * deriv (fun s => g s x) t, gaugeTransform (g t) (A t).2)) p ↔
      ∀ μ, formComponent A' μ p.1 (toQuaternion p.2) = (g p.1 (toQuaternion p.2))⁻¹ *
        formComponent A μ p.1 (toQuaternion p.2) * g p.1 (toQuaternion p.2) +
          (g p.1 (toQuaternion p.2))⁻¹ * alongFrame μ g p.1 (toQuaternion p.2) :=
  ⟨fun h μ => μ.cases (congrArg Prod.fst h) fun a => congrFun (congrArg Prod.snd h) a,
    fun h => Prod.ext (h 0) (funext fun a => h a.succ)⟩

section Derivative

variable (hW : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1}) (h1 : ∀ t, ∀ x ∈ W t, ‖x‖ = 1)
include hW h1

/-- A function of class `C¹` over an open part is differentiable. -/
private theorem differentiableAt_radial
    (hg : ContDiffOn ℝ 1 (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
    {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) :
    DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) (t, x) := by
  have h2 : ((t, x) : ℝ × ℍ[ℝ]) ∈ {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1} := by
    simpa [h1 t x hx] using hx
  exact ((hg _ h2).contDiffAt (hW.mem_nhds h2)).differentiableAt one_ne_zero

/-- The derivatives of a product along the frame. -/
theorem alongFrame_mul
    (hg : ContDiffOn ℝ 1 (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
    (hk : ContDiffOn ℝ 1 (fun p : ℝ × ℍ[ℝ] => k p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
    {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) (μ : Fin 4) :
    alongFrame μ (fun t x => g t x * k t x) t x =
      alongFrame μ g t x * k t x + g t x * alongFrame μ k t x := by
  have h2 := differentiableAt_radial hW h1 hg hx
  have h3 := differentiableAt_radial hW h1 hk hx
  have h4 : HasFDerivAt (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2) * k p.1 (‖p.2‖⁻¹ • p.2)) _
    (t, x) := h2.hasFDerivAt.mul' h3.hasFDerivAt
  rw [alongFrame_eq_fderiv (h1 t x hx) h2, alongFrame_eq_fderiv (h1 t x hx) h3,
    alongFrame_eq_fderiv (h1 t x hx) h4.differentiableAt, h4.fderiv]
  simp [h1 t x hx, add_comm]

/-- The derivatives of a function that is constant over an open part. -/
theorem alongFrame_of_eq_one {f : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hf : ∀ t, ∀ x ∈ W t, f t x = 1)
    {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W t) (μ : Fin 4) : alongFrame μ f t x = 0 := by
  have h2 : ((t, x) : ℝ × ℍ[ℝ]) ∈ {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1} := by
    simpa [h1 t x hx] using hx
  have h3 : (fun p : ℝ × ℍ[ℝ] => f p.1 (‖p.2‖⁻¹ • p.2)) =ᶠ[𝓝 (t, x)] fun _ => 1 := by
    filter_upwards [hW.mem_nhds h2] with p hp using hf _ _ hp
  rw [alongFrame_eq_fderiv (h1 t x hx) (h3.differentiableAt_iff.2 (differentiableAt_const _)),
    h3.fderiv_eq]
  simp

end Derivative

/-- Smooth gauge transformations are of class `C¹`. -/
theorem cobordismGaugeOrbit_subset_sobolevGaugeOrbit (W : ℝ → Set ℍ[ℝ]) (A : PairPath) :
    cobordismGaugeOrbit W A ⊆ sobolevGaugeOrbit W A := fun _ ⟨g, hg, hn, h⟩ =>
  ⟨g, hg.of_le (by simp), hn,
    .of_forall fun _ hp => Prod.ext (h _ _ hp).1 (funext (h _ _ hp).2)⟩

/-- **The orbits of connections** under the gauge transformations of class `C¹` are classes. -/
theorem sobolevGaugeOrbit_eq_iff (hW : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
    (h1 : ∀ t, ∀ x ∈ W t, ‖x‖ = 1) :
    sobolevGaugeOrbit W A = sobolevGaugeOrbit W A' ↔ A' ∈ sobolevGaugeOrbit W A := by
  have key {A A' : PairPath} (h : A' ∈ sobolevGaugeOrbit W A) :
      sobolevGaugeOrbit W A' ⊆ sobolevGaugeOrbit W A := by
    obtain ⟨g, hg, hgn, h⟩ := h
    rintro B ⟨k, hk, hkn, hB⟩
    refine ⟨fun t x => g t x * k t x, hg.mul hk, fun t x hx => by
      rw [norm_mul, hgn t x hx, hkn t x hx, mul_one], ?_⟩
    filter_upwards [h, hB] with p hp hpB hpW
    have h0 : g p.1 (toQuaternion p.2) ≠ 0 := norm_ne_zero_iff.1 (by simp [hgn _ _ hpW])
    refine valueAt_eq_transform_iff.2 fun μ => ?_
    rw [valueAt_eq_transform_iff.1 (hpB hpW) μ, valueAt_eq_transform_iff.1 (hp hpW) μ,
      alongFrame_mul hW h1 hg hk hpW]
    simp only [mul_inv_rev, mul_add, add_mul, mul_assoc, inv_mul_cancel_left₀ h0, add_assoc]
  refine ⟨fun h => h ▸ ⟨fun _ _ => 1, contDiffOn_const, fun _ _ _ => norm_one,
    .of_forall fun p hp => valueAt_eq_transform_iff.2 fun μ => ?_⟩,
    fun h => (key ?_).antisymm (key h)⟩
  · rw [alongFrame_of_eq_one hW h1 (fun _ _ _ => rfl) hp]
    simp
  obtain ⟨g, hg, hgn, h⟩ := h
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  have hs : ContDiffOn ℝ 1 (fun p : ℝ × ℍ[ℝ] => star (g p.1 (‖p.2‖⁻¹ • p.2)))
      {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1} :=
    (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp_contDiffOn hg
  have hgs : ∀ t, ∀ x ∈ W t, g t x * star (g t x) = 1 := fun t x hx => by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hgn t x hx, mul_one,
      Quaternion.coe_one]
  refine ⟨fun t x => star (g t x), hs, fun t x hx => (norm_star _).trans (hgn t x hx), ?_⟩
  filter_upwards [h] with p hp hpW
  refine valueAt_eq_transform_iff.2 fun μ => ?_
  have h0 : g p.1 (toQuaternion p.2) ≠ 0 := norm_ne_zero_iff.1 (by simp [hgn _ _ hpW])
  have h2 : star (g p.1 (toQuaternion p.2)) = (g p.1 (toQuaternion p.2))⁻¹ :=
    eq_inv_of_mul_eq_one_right (hgs _ _ hpW)
  have h3 := (alongFrame_mul hW h1 hg hs hpW μ).symm.trans (alongFrame_of_eq_one hW h1 hgs hpW μ)
  rw [h2] at h3
  simp only [h2, valueAt_eq_transform_iff.1 (hp hpW) μ, inv_inv, mul_add, add_mul, mul_assoc,
    mul_inv_cancel_left₀ h0, mul_inv_cancel₀ h0, mul_one, add_assoc, h3, add_zero]

end SingularInstanton
