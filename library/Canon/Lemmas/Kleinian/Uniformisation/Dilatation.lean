/-
The calculus of dilatations of sense-preserving maps of the plane.
-/
import Canon.Lemmas.Kleinian.Uniformisation.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Transfer
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The calculus of dilatations

The dilatation `∂̄f / ∂f` of a sense-preserving `C¹` map does not change when a holomorphic map
is composed on the left, is multiplied by `conj γ' / γ'` when a holomorphic map `γ` is composed
on the right, and is conjugated when the map is conjugated by complex conjugation.  Two maps with
the same dilatation differ by a holomorphic map.

## Main definitions

* `Kleinian.Uniformisation.dilatation`: the quotient `∂̄f / ∂f`.

## Main results

* `IsDilatationOn.comp_left`, `IsDilatationOn.comp_right`, `IsDilatationOn.conj_conj`.
* `IsDilatationOn.differentiableAt_of_eventuallyEq_comp`,
  `IsDilatationOn.differentiableOn_of_eqOn_comp`: maps of equal dilatation.
* `isDilatationOn_zero`, `IsDilatationOn.differentiableOn_of_eq_zero`: the dilatation `0`.
* `exists_norm_le_of_compact_orbits`: the bound `k < 1` of an invariant dilatation.
-/

open Complex Filter Set Topology
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace Kleinian.Uniformisation

variable {μ ν f g γ k : ℂ → ℂ} {U V : Set ℂ} {z : ℂ}

/-- The dilatation `∂̄f / ∂f` of a map of the plane. -/
def dilatation (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  wirtingerBar f z / wirtinger f z

/-! ### The point of view of one point -/

/-- A holomorphic map composed on the left multiplies both Wirtinger derivatives. -/
theorem wirtinger_comp_left (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g (f z)) :
    wirtinger (g ∘ f) z = deriv g (f z) * wirtinger f z ∧
      wirtingerBar (g ∘ f) z = deriv g (f z) * wirtingerBar f z := by
  obtain ⟨h1, h2⟩ := wirtinger_comp (hg.restrictScalars ℝ) hf
  obtain ⟨h3, h4⟩ := wirtinger_of_differentiableAt hg
  rw [h1, h2, h3, h4]
  constructor <;> ring

/-- A holomorphic map composed on the right multiplies the Wirtinger derivatives by its derivative
and the conjugate of it. -/
theorem wirtinger_comp_right (hf : DifferentiableAt ℝ f (γ z)) (hγ : DifferentiableAt ℂ γ z) :
    wirtinger (f ∘ γ) z = wirtinger f (γ z) * deriv γ z ∧
      wirtingerBar (f ∘ γ) z = wirtingerBar f (γ z) * conj (deriv γ z) := by
  obtain ⟨h1, h2⟩ := wirtinger_comp hf (hγ.restrictScalars ℝ)
  obtain ⟨h3, h4⟩ := wirtinger_of_differentiableAt hγ
  rw [h1, h2, h3, h4]
  constructor <;> simp

/-- The Wirtinger derivatives after complex conjugation of the variable. -/
theorem wirtinger_comp_conj (hf : DifferentiableAt ℝ f (conj z)) :
    wirtinger (fun w => f (conj w)) z = wirtingerBar f (conj z) ∧
      wirtingerBar (fun w => f (conj w)) z = wirtinger f (conj z) := by
  refine eq_wirtinger_of_fderiv_apply fun v => ?_
  have h : HasFDerivAt (fun w => f (conj w))
      ((fderiv ℝ f (conj z)).comp (conjCLE : ℂ →L[ℝ] ℂ)) z :=
    hf.hasFDerivAt.comp z (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply]
  rw [fderiv_apply_eq f, Complex.conj_conj]
  ring

/-- A map with smaller `∂̄` has non-zero `∂`. -/
theorem wirtinger_ne_zero_of_normSq_lt (h : normSq (wirtingerBar f z) < normSq (wirtinger f z)) :
    wirtinger f z ≠ 0 :=
  fun h0 => by rw [h0, map_zero] at h; exact absurd h (normSq_nonneg _).not_gt

/-! ### Maps of given dilatation -/

/-- A map of given dilatation has non-zero `∂`. -/
theorem IsDilatationOn.wirtinger_ne_zero (h : IsDilatationOn μ f U) (hz : z ∈ U) :
    wirtinger f z ≠ 0 :=
  wirtinger_ne_zero_of_normSq_lt (h.normSq_lt z hz)

/-- The given dilatation is the quotient of the Wirtinger derivatives. -/
theorem IsDilatationOn.eq_dilatation (h : IsDilatationOn μ f U) (hz : z ∈ U) :
    μ z = dilatation f z := by
  rw [dilatation, h.equation z hz, mul_div_assoc, div_self (h.wirtinger_ne_zero hz), mul_one]

/-- A map has one dilatation only. -/
theorem IsDilatationOn.eqOn (h : IsDilatationOn μ f U) (h' : IsDilatationOn ν f U) : EqOn μ ν U :=
  fun _ hz => (h.eq_dilatation hz).trans (h'.eq_dilatation hz).symm

/-- A map of given dilatation is real differentiable. -/
theorem IsDilatationOn.differentiableAt (h : IsDilatationOn μ f U) (hU : IsOpen U) (hz : z ∈ U) :
    DifferentiableAt ℝ f z :=
  (h.contDiffOn.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)

/-- A map of given dilatation is open at the points of the set. -/
theorem IsDilatationOn.map_nhds_eq (h : IsDilatationOn μ f U) (hU : IsOpen U) (hz : z ∈ U) :
    Filter.map f (𝓝 z) = 𝓝 (f z) :=
  map_nhds_eq_of_normSq_lt (h.contDiffOn.contDiffAt (hU.mem_nhds hz)) (h.normSq_lt z hz)

/-- A map of given dilatation carries open subsets to open sets. -/
theorem IsDilatationOn.isOpen_image (h : IsDilatationOn μ f U) (hU : IsOpen U) :
    IsOpen (f '' U) :=
  isOpen_iff_mem_nhds.2 fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hw
    rw [← h.map_nhds_eq hU hz]
    exact image_mem_map (hU.mem_nhds hz)

/-- A map equal on an open set to one of given dilatation has the same dilatation there. -/
theorem IsDilatationOn.congr_fun (h : IsDilatationOn μ f U) (hU : IsOpen U) (he : EqOn g f U) :
    IsDilatationOn μ g U := by
  have hw : ∀ z ∈ U, wirtinger g z = wirtinger f z ∧ wirtingerBar g z = wirtingerBar f z :=
    fun z hz => wirtinger_congr (he.eventuallyEq_of_mem (hU.mem_nhds hz))
  refine ⟨h.contDiffOn.congr he, fun z hz => ?_, fun z hz => ?_⟩
  · rw [(hw z hz).1, (hw z hz).2]; exact h.normSq_lt z hz
  · rw [(hw z hz).1, (hw z hz).2]; exact h.equation z hz

/-- The property is local. -/
theorem isDilatationOn_of_forall_exists (h : ∀ z ∈ U, ∃ W, IsOpen W ∧ z ∈ W ∧
    IsDilatationOn μ f W) : IsDilatationOn μ f U := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;> obtain ⟨W, hW, hzW, hfW⟩ := h z hz
  · exact (hfW.contDiffOn.contDiffAt (hW.mem_nhds hzW)).contDiffWithinAt
  · exact hfW.normSq_lt z hzW
  · exact hfW.equation z hzW

/-- A holomorphic map with non-vanishing derivative has dilatation zero. -/
theorem isDilatationOn_zero (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hd : ∀ z ∈ U, deriv f z ≠ 0) (hμ : ∀ z ∈ U, μ z = 0) : IsDilatationOn μ f U := by
  have hw : ∀ z ∈ U, wirtinger f z = deriv f z ∧ wirtingerBar f z = 0 :=
    fun z hz => wirtinger_of_differentiableAt (hf.differentiableAt (hU.mem_nhds hz))
  refine ⟨(hf.contDiffOn hU).restrict_scalars ℝ, fun z hz => ?_, fun z hz => ?_⟩
  · rw [(hw z hz).1, (hw z hz).2, map_zero]; exact normSq_pos.2 (hd z hz)
  · rw [(hw z hz).2, hμ z hz, zero_mul]

/-- Where the dilatation vanishes the map is holomorphic, with non-vanishing derivative. -/
theorem IsDilatationOn.differentiableOn_of_eq_zero (h : IsDilatationOn μ f U) (hU : IsOpen U)
    (hμ : ∀ z ∈ U, μ z = 0) : DifferentiableOn ℂ f U ∧ ∀ z ∈ U, deriv f z ≠ 0 := by
  have hd : ∀ z ∈ U, DifferentiableAt ℂ f z := fun z hz =>
    differentiableAt_of_wirtingerBar_eq_zero (h.differentiableAt hU hz)
      (by rw [h.equation z hz, hμ z hz, zero_mul])
  refine ⟨fun z hz => (hd z hz).differentiableWithinAt, fun z hz => ?_⟩
  rw [← (wirtinger_of_differentiableAt (hd z hz)).1]
  exact h.wirtinger_ne_zero hz

/-- A holomorphic map composed on the left does not change the dilatation. -/
theorem IsDilatationOn.comp_left (h : IsDilatationOn μ f U) (hU : IsOpen U) (hV : IsOpen V)
    (hg : DifferentiableOn ℂ g V) (hg' : ∀ w ∈ V, deriv g w ≠ 0) (hm : MapsTo f U V) :
    IsDilatationOn μ (g ∘ f) U := by
  have hw := fun z (hz : z ∈ U) => wirtinger_comp_left (h.differentiableAt hU hz)
    (hg.differentiableAt (hV.mem_nhds (hm hz)))
  refine ⟨((hg.contDiffOn hV).restrict_scalars ℝ).comp h.contDiffOn hm, fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [(hw z hz).1, (hw z hz).2, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left (h.normSq_lt z hz) (normSq_pos.2 (hg' _ (hm hz)))
  · rw [(hw z hz).1, (hw z hz).2, h.equation z hz]
    ring

/-- A holomorphic map composed on the right pulls the dilatation back: the new one, `ν`, satisfies
`μ (γ z) * conj (γ' z) = ν z * γ' z`.  For an invariant dilatation `ν` is `μ` itself. -/
theorem IsDilatationOn.comp_right (h : IsDilatationOn μ f V) (hV : IsOpen V) (hU : IsOpen U)
    (hγ : DifferentiableOn ℂ γ U) (hγ' : ∀ z ∈ U, deriv γ z ≠ 0) (hm : MapsTo γ U V)
    (hν : ∀ z ∈ U, μ (γ z) * conj (deriv γ z) = ν z * deriv γ z) :
    IsDilatationOn ν (f ∘ γ) U := by
  have hw := fun z (hz : z ∈ U) => wirtinger_comp_right (h.differentiableAt hV (hm hz))
    (hγ.differentiableAt (hU.mem_nhds hz))
  refine ⟨h.contDiffOn.comp ((hγ.contDiffOn hU).restrict_scalars ℝ) hm, fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [(hw z hz).1, (hw z hz).2, map_mul, map_mul, normSq_conj]
    exact mul_lt_mul_of_pos_right (h.normSq_lt _ (hm hz)) (normSq_pos.2 (hγ' z hz))
  · rw [(hw z hz).1, (hw z hz).2, h.equation _ (hm hz)]
    linear_combination wirtinger f (γ z) * hν z hz

/-- Conjugating a map by complex conjugation conjugates its dilatation. -/
theorem IsDilatationOn.conj_conj (h : IsDilatationOn μ f U) (hU : IsOpen U) :
    IsDilatationOn (fun z => conj (μ (conj z))) (fun z => conj (f (conj z))) (conj ⁻¹' U) := by
  have hw : ∀ z ∈ conj ⁻¹' U, wirtinger (fun z => conj (f (conj z))) z
      = conj (wirtinger f (conj z)) ∧
      wirtingerBar (fun z => conj (f (conj z))) z = conj (wirtingerBar f (conj z)) := by
    intro z hz
    have hd := h.differentiableAt hU hz
    obtain ⟨h1, h2⟩ := wirtinger_conj (f := fun w => f (conj w)) (z := z)
      (hd.comp z (conjCLE : ℂ →L[ℝ] ℂ).differentiableAt)
    rw [(wirtinger_comp_conj hd).1] at h2
    rw [(wirtinger_comp_conj hd).2] at h1
    exact ⟨h1, h2⟩
  refine ⟨conjCLE.contDiff.comp_contDiffOn
    (h.contDiffOn.comp conjCLE.contDiff.contDiffOn (mapsTo_preimage _ _)), fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [(hw z hz).1, (hw z hz).2, normSq_conj, normSq_conj]; exact h.normSq_lt _ hz
  · rw [(hw z hz).1, (hw z hz).2, h.equation _ hz, map_mul]

/-! ### Maps of equal dilatation -/

/-- If two maps have the same dilatation and one is the composite of a map `k` with the other near
a point, then `k` is holomorphic at the image, with non-zero derivative. -/
theorem IsDilatationOn.differentiableAt_of_eventuallyEq_comp (hf : IsDilatationOn μ f U)
    (hg : IsDilatationOn μ g U) (hU : IsOpen U) (hz : z ∈ U) (he : g =ᶠ[𝓝 z] k ∘ f) :
    DifferentiableAt ℂ k (f z) ∧ deriv k (f z) ≠ 0 := by
  have hdet : (fderiv ℝ f z).det ≠ 0 := by
    rw [det_fderiv]; linarith [hf.normSq_lt z hz]
  let L : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero
    (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ) hdet).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt f (L : ℂ →L[ℝ] ℂ) z := by
    rw [show (L : ℂ →L[ℝ] ℂ) = fderiv ℝ f z from ContinuousLinearMap.ext fun _ => rfl]
    exact (hf.contDiffOn.contDiffAt (hU.mem_nhds hz)).hasStrictFDerivAt one_ne_zero
  set φ := hs.localInverse f L z
  have hφz : φ (f z) = z := hs.eventually_left_inverse.self_of_nhds
  have hk : k =ᶠ[𝓝 (f z)] g ∘ φ := by
    filter_upwards [hs.eventually_right_inverse, hs.localInverse_tendsto.eventually he] with y hy hy'
    rw [Function.comp_apply, hy', Function.comp_apply, hy]
  have hkd : DifferentiableAt ℝ k (f z) := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hk
    exact DifferentiableAt.comp (f z) (by rw [hφz]; exact hg.differentiableAt hU hz)
      hs.to_localInverse.differentiableAt
  obtain ⟨h1, h2⟩ := wirtinger_comp (f := k) (g := f) hkd (hf.differentiableAt hU hz)
  rw [← (wirtinger_congr he).1] at h1
  rw [← (wirtinger_congr he).2, hg.equation z hz, h1, hf.equation z hz, map_mul] at h2
  have ha : conj (wirtinger f z) ≠ 0 := by
    simpa using hf.wirtinger_ne_zero hz
  have hμ1 : (1 - μ z * conj (μ z)) ≠ 0 := by
    rw [Complex.mul_conj, normSq_eq_norm_sq]
    intro h0
    have h1' : ‖μ z‖ ^ 2 = 1 := by exact_mod_cast (sub_eq_zero.1 h0).symm
    nlinarith [hf.norm_lt_one hz, norm_nonneg (μ z)]
  have hb : wirtingerBar k (f z) = 0 := by
    have h3 : wirtingerBar k (f z) * (conj (wirtinger f z) * (1 - μ z * conj (μ z))) = 0 := by
      linear_combination -h2
    exact (mul_eq_zero.1 h3).resolve_right (mul_ne_zero ha hμ1)
  have hc := differentiableAt_of_wirtingerBar_eq_zero hkd hb
  refine ⟨hc, fun h0 => hg.wirtinger_ne_zero hz ?_⟩
  rw [h1, hb, (wirtinger_of_differentiableAt hc).1, h0]
  simp

/-- Two maps with the same dilatation differ by a holomorphic map: if `g = k ∘ f` on the open set
`U`, then `k` is holomorphic on `f '' U` with non-vanishing derivative. -/
theorem IsDilatationOn.differentiableOn_of_eqOn_comp (hf : IsDilatationOn μ f U)
    (hg : IsDilatationOn μ g U) (hU : IsOpen U) (he : EqOn g (k ∘ f) U) :
    DifferentiableOn ℂ k (f '' U) ∧ ∀ w ∈ f '' U, deriv k w ≠ 0 := by
  have h : ∀ w ∈ f '' U, DifferentiableAt ℂ k w ∧ deriv k w ≠ 0 := by
    rintro w ⟨z, hz, rfl⟩
    exact hf.differentiableAt_of_eventuallyEq_comp hg hU hz
      (he.eventuallyEq_of_mem (hU.mem_nhds hz))
  exact ⟨fun w hw => (h w hw).1.differentiableWithinAt, fun w hw => (h w hw).2⟩

/-- For homeomorphisms `e` of the plane: a map with the same dilatation as `e` is a holomorphic
function of `e`. -/
theorem IsDilatationOn.differentiableOn_comp_symm (e : ℂ ≃ₜ ℂ) (hf : IsDilatationOn μ e U)
    (hg : IsDilatationOn μ g U) (hU : IsOpen U) :
    DifferentiableOn ℂ (g ∘ e.symm) (e '' U) ∧ ∀ w ∈ e '' U, deriv (g ∘ e.symm) w ≠ 0 :=
  hf.differentiableOn_of_eqOn_comp hg hU fun z _ => by simp

/-! ### The bound of an invariant dilatation -/

/-- The modulus of an invariant dilatation is invariant. -/
theorem norm_eq_of_invariant {a b : ℂ} {d : ℂ} (hd : d ≠ 0) (h : a * conj d = b * d) :
    ‖a‖ = ‖b‖ := by
  have h1 := congrArg (‖·‖) h
  simp only [norm_mul, Complex.norm_conj] at h1
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 hd) h1

/-- A dilatation of modulus less than one whose modulus takes on a compact set every value it
takes is bounded by a number less than one. -/
theorem exists_norm_le_of_compact_orbits (hμ : ContinuousOn μ U) (hlt : ∀ z ∈ U, ‖μ z‖ < 1)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) (h : ∀ z ∈ U, ∃ w ∈ K, ‖μ z‖ = ‖μ w‖) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ z ∈ U, ‖μ z‖ ≤ k := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, one_pos, fun z hz => by obtain ⟨w, hw, -⟩ := h z hz; exact hw.elim⟩
  obtain ⟨w₀, hw₀, hmax⟩ := hK.exists_isMaxOn hne (hμ.norm.mono hKU)
  refine ⟨‖μ w₀‖, norm_nonneg _, hlt _ (hKU hw₀), fun z hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := h z hz
  exact hzw.le.trans (hmax hw)

end Kleinian.Uniformisation
