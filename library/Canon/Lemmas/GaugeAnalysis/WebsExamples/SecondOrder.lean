/-
Changes of charts and local models of webs need more than one derivative.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.Web
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# What separates smooth from once differentiable

The curve `x₁ = x₀|x₀|`, `x₂ = 0` and the change `z ↦ (1 + |z|) z` of the normal planes of a line
are continuously differentiable and no more, as `u|u|` is not twice differentiable where `u`
vanishes simply.

* `GaugeAnalysis.WebsExamples.not_hasLocalModel_kink`: the curve has no smooth line as local model.
* `GaugeAnalysis.WebsExamples.kink_mem_vertices`: no web looks like it off its vertices.
* `GaugeAnalysis.WebsExamples.not_bifoldAtlas_kinkChart`: no bifold atlas has both the chart
  `(x₀, z) ↦ (x₀, z²)` and its composite with the change.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel

namespace GaugeAnalysis.WebsExamples

/-- The absolute value of a function is not differentiable at a simple zero. -/
theorem deriv_eq_zero_of_differentiableAt_abs {u : ℝ → ℝ} {d : ℝ} (hu : HasDerivAt u d 0)
    (h0 : u 0 = 0) (h : DifferentiableAt ℝ (fun s => |u s|) 0) : d = 0 := by
  have hmin : IsLocalMin (fun s => |u s|) 0 := Eventually.of_forall fun s => by simp [h0]
  have habs : HasDerivAt (fun s => |u s|) 0 0 := by
    have := h.hasDerivAt
    rwa [hmin.deriv_eq_zero] at this
  have hlo : IsLocalMin (fun s => |u s| - u s) 0 := Eventually.of_forall fun s => by
    simpa [h0] using le_abs_self (u s)
  simpa using hlo.hasDerivAt_eq_zero (habs.sub hu)

/-- `u|u|` is not twice continuously differentiable at a simple zero of `u`. -/
theorem deriv_eq_zero_of_mul_abs {u w : ℝ → ℝ} (hu : ContDiffAt ℝ 2 u 0) (h0 : u 0 = 0)
    (hw : ContDiffAt ℝ 2 w 0) (he : ∀ᶠ s in 𝓝 0, w s = u s * |u s|) : deriv u 0 = 0 := by
  by_contra hd
  have key : ∀ f : ℝ → ℝ, ContDiffAt ℝ 2 f 0 → DifferentiableAt ℝ (deriv f) 0 := fun f hf => by
    show DifferentiableAt ℝ (fun x => fderiv ℝ f x 1) 0
    exact ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hu' := key u hu
  have hw' := key w hw
  have hev : ∀ᶠ s in 𝓝 0, deriv w s = 2 * deriv u s * |u s| := by
    filter_upwards [he.eventually_nhds, hu.eventually (by norm_num)] with s hs hus
    have hd := (hus.differentiableAt (by norm_num)).hasDerivAt
    rw [EventuallyEq.deriv_eq hs]
    refine HasDerivAt.deriv ?_
    exact ((Real.hasDerivAt_mul_abs (u s)).comp s hd).congr_deriv (by ring)
  have habs : DifferentiableAt ℝ (fun s => |u s|) 0 := by
    refine (hw'.div ((differentiableAt_const (2 : ℝ)).mul hu') (by simpa using hd))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hev, hu'.continuousAt.eventually_ne hd] with s hs hne
    rw [Pi.div_apply, Pi.mul_apply, hs]
    field_simp
  exact hd (deriv_eq_zero_of_differentiableAt_abs
    (hu.differentiableAt (by norm_num)).hasDerivAt h0 habs)

/-- The curve `x₁ = x₀|x₀|` in the plane `x₂ = 0`. -/
def kink : Set Space := {x | x 1 = x 0 * |x 0| ∧ x 2 = 0}

/-- **No diffeomorphism carries the kinked curve at the origin onto a line.** -/
theorem not_hasLocalModel_kink :
    ¬ HasLocalModel kink (0 : Space) {x | x 1 = 0 ∧ x 2 = 0} := by
  rintro ⟨φ, hp, hp0, hφ, hψ, hmem⟩
  set c : ℝ → Space := fun s => s • EuclideanSpace.single (0 : Fin 3) 1
  set γ : ℝ → Space := fun s => φ.symm (c s)
  have hc0 : c 0 = 0 := by simp [c]
  have h0 : (0 : Space) ∈ φ.target := hp0 ▸ φ.map_source hp
  have hγ0 : γ 0 = 0 := by
    simp only [γ, hc0]
    have h := φ.left_inv hp
    rwa [hp0] at h
  have hcs : ContDiff ℝ ∞ c := contDiff_id.smul contDiff_const
  have hγs : ContDiffAt ℝ ∞ γ 0 :=
    (hc0.symm ▸ hψ.contDiffAt (φ.open_target.mem_nhds h0) :
      ContDiffAt ℝ ∞ φ.symm (c 0)).comp 0 hcs.contDiffAt
  have hk : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun s => γ s k) 0 := fun k =>
    (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffAt.comp 0 hγs).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hcurve : ∀ᶠ s in 𝓝 0, γ s 1 = γ s 0 * |γ s 0| ∧ γ s 2 = 0 := by
    filter_upwards [hcs.continuous.continuousAt.preimage_mem_nhds
      (φ.open_target.mem_nhds (hc0.symm ▸ h0))] with s hs
    refine (hmem (γ s) (φ.map_target hs)).2 ?_
    rw [φ.right_inv hs]
    simp [c]
  have hd0 : deriv (fun s => γ s 0) 0 = 0 :=
    deriv_eq_zero_of_mul_abs (hk 0) (by simp [hγ0]) (hk 1) (hcurve.mono fun s hs => hs.1)
  have hv : HasDerivAt γ (deriv γ 0) 0 := (hγs.differentiableAt (by simp)).hasDerivAt
  have hcoord : ∀ k : Fin 3, HasDerivAt (fun s => γ s k) (deriv γ 0 k) 0 := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 hv
  have e0 : deriv γ 0 0 = 0 := (hcoord 0).deriv.symm.trans hd0
  have e1 : deriv γ 0 1 = 0 := by
    refine ((hcoord 1).congr_of_eventuallyEq (hcurve.mono fun s hs => hs.1.symm)).unique ?_
    exact ((Real.hasDerivAt_mul_abs (γ 0 0)).comp (0 : ℝ) (hcoord 0)).congr_deriv
      (show 2 * |γ 0 0| * deriv γ 0 0 = 0 by simp [hγ0])
  have e2 : deriv γ 0 2 = 0 := ((hcoord 2).congr_of_eventuallyEq
    (hcurve.mono fun s hs => hs.2.symm)).unique (hasDerivAt_const 0 0)
  have hvz : deriv γ 0 = 0 := by
    ext k
    fin_cases k <;> simp [e0, e1, e2]
  have hφd : DifferentiableAt ℝ φ (γ 0) := by
    rw [hγ0]
    exact (hφ.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hcomp : HasDerivAt c (fderiv ℝ φ (γ 0) (deriv γ 0)) 0 :=
    (hφd.hasFDerivAt.comp_hasDerivAt 0 hv).congr_of_eventuallyEq <| by
      filter_upwards [hcs.continuous.continuousAt.preimage_mem_nhds
        (φ.open_target.mem_nhds (hc0.symm ▸ h0))] with s hs
      exact (φ.right_inv hs).symm
  have hcd : HasDerivAt c (EuclideanSpace.single (0 : Fin 3) 1) 0 := by
    simpa [c] using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have := congrArg (fun x : Space => x 0) (hcd.unique (hvz ▸ hcomp))
  simp at this

/-- No web is the kinked curve near the origin with the origin off its vertices. -/
theorem kink_mem_vertices (K : Web) {U : Set Space} (hU : IsOpen U) (h0 : (0 : Space) ∈ U)
    (hK : K.carrier ∩ U = kink ∩ U) : (0 : Space) ∈ K.vertices := by
  by_contra hv
  have h0c : (0 : Space) ∈ K.carrier := by
    have : (0 : Space) ∈ kink ∩ U := ⟨by simp [kink], h0⟩
    exact (hK ▸ this).1
  obtain ⟨φ, hp, hp0, hφ, hψ, hmem⟩ := K.smooth_edge 0 ⟨h0c, hv⟩
  refine not_hasLocalModel_kink ⟨φ.restrOpen U hU, ⟨hp, h0⟩, hp0, hφ.mono inter_subset_left,
    hψ.mono inter_subset_left, fun x hx => ?_⟩
  have := Set.ext_iff.1 hK x
  simp only [mem_inter_iff, hx.2, and_true] at this
  exact this.symm.trans (hmem x hx.1)

/-- The chart `(x₀, z) ↦ (x₀, ((1 + |z|) z)²)`. -/
def kinkChart (x : Coord 3) : Coord 3 :=
  pt (x 0) ((1 + √(x 1 ^ 2 + x 2 ^ 2)) ^ 2 * (x 1 ^ 2 - x 2 ^ 2))
    ((1 + √(x 1 ^ 2 + x 2 ^ 2)) ^ 2 * (2 * x 1 * x 2))

/-- **No bifold atlas of space has both charts around a point of the line.** -/
theorem not_bifoldAtlas_kinkChart {S : Set (Coord 3)}
    (A : BifoldAtlas 3 𝓘(ℝ, Coord 3) (Coord 3) S) (i j : A.Index) (hi : (0 : Coord 3) ∈ A.domain i)
    (hj : (0 : Coord 3) ∈ A.domain j)
    (hi' : EqOn (A.chart i) (fun x => pt (x 0) (x 1 ^ 2 - x 2 ^ 2) (2 * x 1 * x 2)) (A.domain i))
    (hj' : EqOn (A.chart j) kinkChart (A.domain j)) : False := by
  obtain ⟨U, ψ, hU, h0, hUj, hψ0, hmaps, hsmooth, hover⟩ := A.exists_lift j i 0 hj 0 hi (by
    rw [hi' hi, hj' hj]
    simp [kinkChart])
  set c : ℝ → Coord 3 := fun s => s • EuclideanSpace.single (1 : Fin 3) 1
  have hc0 : c 0 = 0 := by simp [c]
  have hcs : ContDiff ℝ ∞ c := contDiff_id.smul contDiff_const
  have hk : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun s => ψ (c s) k) 0 := fun k =>
    (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffAt.comp 0
      ((hc0.symm ▸ hsmooth.contDiffAt (hU.mem_nhds h0) : ContDiffAt ℝ ∞ ψ (c 0)).comp 0
        hcs.contDiffAt)).of_le (WithTop.coe_le_coe.2 le_top)
  set g : ℝ → ℝ := fun s => ψ (c s) 1
  have hg0 : g 0 = 0 := by simp [g, hc0, hψ0]
  have hsq : ∀ᶠ s in 𝓝 0, g s ^ 2 = s ^ 2 * (1 + |s|) ^ 2 := by
    filter_upwards [hcs.continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (hc0.symm ▸ h0))] with s hs
    have h := (hi' (hmaps hs)).symm.trans ((hover _ hs).trans (hj' (hUj hs)))
    have h1 := congrArg (fun x : Coord 3 => x 1) h
    have h2 := congrArg (fun x : Coord 3 => x 2) h
    have hc1 : c s 1 = s := by simp [c]
    have hc2 : c s 2 = 0 := by simp [c]
    simp [kinkChart, hc1, hc2, Real.sqrt_sq_eq_abs] at h1 h2
    rcases h2 with h2 | h2
    · simp only [g, h2]
      nlinarith [sq_nonneg (ψ (c s) 2), sq_nonneg (s * (1 + |s|))]
    · simp only [g]
      rw [h2] at h1
      linear_combination h1
  have hgd : DifferentiableAt ℝ g 0 := (hk 1).differentiableAt (by norm_num)
  have hcd := continuousAt_dslope_same.2 hgd
  have hslope : ∀ᶠ s in 𝓝[≠] 0, dslope g 0 s ^ 2 = (1 + |s|) ^ 2 := by
    filter_upwards [hsq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hne
    rw [dslope_of_ne _ hne, slope_def_field, hg0, sub_zero, sub_zero, div_pow, hs]
    field_simp [show s ≠ 0 from hne]
  have h1 : dslope g 0 0 ^ 2 = 1 := tendsto_nhds_unique
    ((hcd.pow 2).tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_congr' hslope).2 (tendsto_nhdsWithin_of_tendsto_nhds
      ((Continuous.tendsto' (by fun_prop) 0 1 (by simp)))))
  obtain ⟨e, he, hpos⟩ : ∃ e : ℝ, e ^ 2 = 1 ∧ ∀ᶠ s in 𝓝 0, 0 < e * dslope g 0 s :=
    ⟨dslope g 0 0, h1, (continuousAt_const.mul hcd).eventually
      (eventually_gt_nhds (by simp only [Pi.mul_apply]; rw [← sq, h1]; exact one_pos))⟩
  have hw : ∀ᶠ s in 𝓝 0, e * g s - s = s * |s| := by
    have h' : ∀ᶠ s in 𝓝 0, g s ^ 2 = s ^ 2 * (1 + |s|) ^ 2 := hsq
    filter_upwards [h', hpos] with s hs hp
    rcases eq_or_ne s 0 with rfl | hne
    · simp [hg0]
    · rw [dslope_of_ne _ hne, slope_def_field, hg0, sub_zero, sub_zero] at hp
      have hb : 0 ≤ 1 + |s| := by positivity
      have he' : (e * g s / s) ^ 2 = (1 + |s|) ^ 2 := by
        rw [div_pow, mul_pow, he, hs]
        field_simp
      have := (pow_left_inj₀ (by rw [mul_div_assoc]; exact hp.le) hb two_ne_zero).1 he'
      field_simp at this
      linarith
  have := deriv_eq_zero_of_mul_abs (u := fun s => s) contDiffAt_id rfl
    ((contDiffAt_const.mul (hk 1)).sub contDiffAt_id) hw
  simp at this

end GaugeAnalysis.WebsExamples
