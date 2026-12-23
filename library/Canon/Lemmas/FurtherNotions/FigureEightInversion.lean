/-
The symmetries of the elliptic curve of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheory.FigureEightCurve.Genus
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# The symmetries of the curve of the figure-eight knot

The figure-eight knot is amphichiral, and its curve `w² = (x² + x + 1) (x² - 3 x + 1)` has two
holomorphic involutions: `(x, w) ↦ (x, -w)`, which keeps `m² = x` and inverts `ℓ`, and
`(x, w) ↦ (1/x, -w/x²)`, which inverts `m²` and keeps `ℓ`.  Their product inverts both.

## Main definitions

* `FurtherNotions.FigureEightInversion.sheetSwap`: the first one.
* `FurtherNotions.FigureEightInversion.inversion`: the product.

## Main results

* `FurtherNotions.FigureEightInversion.contMDiff_sheetSwap`, `…contMDiff_flip`, `…contMDiff_inversion`:
  they are holomorphic.
-/

noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace FurtherNotions.FigureEightInversion

open Canon.Models.RiemannSphereOnePoint FurtherTheory FigureEightCurve

/-- The exchange of the points over `x`, on the ambient space. -/
def swapAmbient (r : Ambient) : Ambient := (r.1, -r.2.1, -r.2.2)

/-- It changes the sign of `w`. -/
theorem swapAmbient_emb (c : ℂ × ℂ) : swapAmbient (emb c) = emb (c.1, -c.2) := by
  simp [swapAmbient, emb, neg_div]

/-- It commutes with the exchange of the pieces. -/
theorem swapAmbient_flipAmbient (r : Ambient) :
    swapAmbient (flipAmbient r) = flipAmbient (swapAmbient r) := rfl

/-- It keeps the curve. -/
theorem swapAmbient_mem {r : Ambient} (hr : r ∈ carrier) : swapAmbient r ∈ carrier := by
  obtain ⟨c, hc, h⟩ := hr
  refine ⟨(c.1, -c.2), (neg_sq _).trans hc, h.imp (fun h => ?_) fun h => ?_⟩
  · rw [← h, swapAmbient_emb]
  · rw [← h, swapAmbient_flipAmbient, swapAmbient_emb]

/-- The involution `(x, w) ↦ (x, -w)`. -/
def sheetSwap (r : Surface) : Surface := ⟨swapAmbient r.1, swapAmbient_mem r.2⟩

/-- It is an involution. -/
theorem sheetSwap_sheetSwap (r : Surface) : sheetSwap (sheetSwap r) = r :=
  Subtype.ext (by simp [sheetSwap, swapAmbient])

/-- It is continuous. -/
theorem continuous_sheetSwap : Continuous sheetSwap :=
  ((continuous_fst.prodMk ((by fun_prop : Continuous fun r : Ambient => -r.2.1).prodMk
    (by fun_prop : Continuous fun r : Ambient => -r.2.2))).comp continuous_subtype_val).subtype_mk
      fun r => swapAmbient_mem r.2

/-- It commutes with the exchange of the pieces. -/
theorem sheetSwap_flip (r : Surface) : sheetSwap (flip r) = flip (sheetSwap r) := rfl

/-- It keeps the pieces and changes the sign of their second coordinates. -/
theorem coords_sheetSwap (k : Bool) (r : Surface) :
    coords k (sheetSwap r) = ((coords k r).1, -(coords k r).2) := by
  have h : ∀ r, affine (sheetSwap r) = ((affine r).1, -(affine r).2) := fun r =>
    Prod.ext rfl (neg_mul _ _)
  cases k
  · exact h r
  · exact (congrArg affine (sheetSwap_flip r).symm).trans (h _)

/-- The exchange of the pieces exchanges their coordinates. -/
theorem coords_flip (k : Bool) (r : Surface) : coords k (flip r) = coords (!k) r := by
  cases k
  · rfl
  · exact congrArg affine (flip_flip r)

/-- A continuous map that is holomorphic in the coordinates of the pieces is holomorphic. -/
theorem contMDiff_of_coords {φ : Surface → Surface} (hφ : Continuous φ) (κ : Bool → Bool)
    {T : ℂ × ℂ → ℂ × ℂ} (hT : Differentiable ℂ T) (hp : ∀ k r, φ r ∈ piece k → r ∈ piece (κ k))
    (h : ∀ k r, coords k (φ r) = T (coords (κ k) r)) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ := fun r => by
  refine contMDiffAt_iff.2 ⟨hφ.continuousAt, ContDiffAt.contDiffWithinAt ?_⟩
  obtain ⟨k, hsub, hc, -⟩ := chart_mem_atlas ℂ (φ r)
  obtain ⟨h1, h2, h3⟩ := analyticAt_coords (hp k r (hsub (mem_chart_source ℂ (φ r))))
  have h4 : Tendsto (fun z => φ ((chartAt ℂ r).symm z)) (𝓝 (chartAt ℂ r r)) (𝓝 (φ r)) := by
    have h5 := (chartAt ℂ r).continuousAt_symm (mem_chart_target ℂ r)
    have h6 := (hφ.tendsto ((chartAt ℂ r).symm (chartAt ℂ r r))).comp h5.tendsto
    rwa [(chartAt ℂ r).left_inv (mem_chart_source ℂ r)] at h6
  have h5 : ∀ᶠ z in 𝓝 (chartAt ℂ r r), φ ((chartAt ℂ r).symm z) ∈ (chartAt ℂ (φ r)).source :=
    h4.eventually ((chartAt ℂ (φ r)).open_source.mem_nhds (mem_chart_source ℂ (φ r)))
  have h6 : ∀ᶠ z in 𝓝 (chartAt ℂ r r), DifferentiableAt ℂ
      (fun z => T (coords (κ k) ((chartAt ℂ r).symm z))) z := by
    filter_upwards [h1.eventually_analyticAt, h2.eventually_analyticAt] with z h1 h2
    exact (hT _).comp z (h1.differentiableAt.prodMk h2.differentiableAt)
  have h7 := Complex.analyticAt_iff_eventually_differentiableAt.2 h6
  simp only [← h] at h7
  have h8 : AnalyticAt ℂ (fun z => chartAt ℂ (φ r) (φ ((chartAt ℂ r).symm z))) (chartAt ℂ r r) := by
    rcases hc with hc | hc
    · refine AnalyticAt.congr (f := fun z => (coords k (φ ((chartAt ℂ r).symm z))).1)
        (analyticAt_fst.comp h7) ?_
      filter_upwards [h5] with z hz
      exact (hc _ hz).symm
    · refine AnalyticAt.congr (f := fun z => (coords k (φ ((chartAt ℂ r).symm z))).2)
        (analyticAt_snd.comp h7) ?_
      filter_upwards [h5] with z hz
      exact (hc _ hz).symm
  simpa [Function.comp_def] using h8.contDiffAt

/-- The exchange of the sheets is holomorphic. -/
theorem contMDiff_sheetSwap : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω sheetSwap :=
  contMDiff_of_coords continuous_sheetSwap id (T := fun c => (c.1, -c.2)) (by fun_prop)
    (fun k r h => by cases k <;> exact h) coords_sheetSwap

/-- The exchange of the pieces is holomorphic. -/
theorem contMDiff_flip : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω flip :=
  contMDiff_of_coords flip.continuous not (T := id) differentiable_id
    (fun k r h => by
      cases k
      · exact h
      · rw [← flip_flip r]
        exact h) coords_flip

/-- The involution `(x, w) ↦ (1/x, w/x²)`. -/
def inversion (r : Surface) : Surface := sheetSwap (flip r)

/-- It is holomorphic. -/
theorem contMDiff_inversion : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω inversion :=
  contMDiff_sheetSwap.comp contMDiff_flip

/-- It is an involution. -/
theorem inversion_inversion (r : Surface) : inversion (inversion r) = r := by
  rw [inversion, inversion, sheetSwap_flip, sheetSwap_sheetSwap, FigureEightCurve.flip_flip]

/-- The exchange of the sheets keeps `m²`. -/
theorem meridianSq_sheetSwap (r : Surface) : meridianSq (sheetSwap r) = meridianSq r := rfl

/-- The exchange of the pieces inverts `m²`. -/
theorem meridianSq_flip (r : Surface) : meridianSq (flip r) = (meridianSq r)⁻¹ := by
  rw [meridianSq, meridianSq, proj_flip]
  generalize proj r = q
  induction q using OnePoint.rec with
  | infty =>
    rw [sphereInv_infty]
    exact inv_zero.symm
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · rw [sphereInv_zero]
      exact inv_zero.symm
    · rw [sphereInv_coe_of_ne hz]
      rfl

/-- The exchange of the sheets inverts `ℓ`. -/
theorem longitude_sheetSwap (r : Surface) : longitude (sheetSwap r) = (longitude r)⁻¹ := by
  obtain ⟨k, hk⟩ : ∃ k, r ∈ piece k :=
    (finite_or_finite_flip r).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  have hk' : sheetSwap r ∈ piece k := by cases k <;> exact hk
  obtain ⟨c, hc, e⟩ := exists_point (r := pieceMap k r) hk
  rw [longitude_eq hk, longitude_eq hk', coords_sheetSwap, coords, ← e, affine_point]
  rcases eq_or_ne c.1 0 with h0 | h0
  · simp [longitudeValue, h0]
  · exact eq_inv_of_mul_eq_one_right (longitudeValue_mul_neg h0 hc)

/-- The exchange of the pieces keeps `ℓ`. -/
theorem longitude_flip (r : Surface) : longitude (flip r) = longitude r := by
  obtain ⟨k, hk⟩ : ∃ k, r ∈ piece k :=
    (finite_or_finite_flip r).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  have hk' : flip r ∈ piece !k := by
    cases k
    · show proj (flip (flip r)) ≠ OnePoint.infty
      rw [FigureEightCurve.flip_flip]
      exact hk
    · exact hk
  rw [longitude_eq hk, longitude_eq hk', coords_flip, Bool.not_not]

end FurtherNotions.FigureEightInversion

end
