/-
Germs of diffeomorphisms along the rim of a disc in a solid cylinder.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CompactChart
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Germs along the rim of a disc

Two discs in a side of a surface which have the same rim are compared by the germ along the
horizontal unit circle of a diffeomorphism of `ℂ × ℝ` which keeps the circle and the solid cylinder.
Such a germ carries the horizontal plane to the graph of a function near the circle.

## Main definitions

* `IsRimGerm ψ`: the germ `ψ` keeps the circle and the solid cylinder.

## Main results

* `IsRimGerm.injective_fderiv`: the plane part of the germ is a local diffeomorphism of the plane.
* `IsRimGerm.exists_graph`: the image of the plane is a graph.
-/

open Set Metric Filter Function Topology Complex
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The germ `ψ` of a diffeomorphism along the horizontal unit circle keeps the circle and the solid
cylinder. -/
structure IsRimGerm (ψ : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ ψ ψ.source
  contDiffOn_symm : ContDiffOn ℝ ∞ ψ.symm ψ.target
  subset_source : sphere 0 1 ×ˢ {0} ⊆ ψ.source
  image_eq : ψ '' (sphere 0 1 ×ˢ {0}) = sphere 0 1 ×ˢ {0}
  lt_iff : ∀ p ∈ ψ.source, ‖(ψ p).1‖ < 1 ↔ ‖p.1‖ < 1
  eq_iff : ∀ p ∈ ψ.source, ‖(ψ p).1‖ = 1 ↔ ‖p.1‖ = 1

/-- The velocity of a curve in the plane which stays on the unit circle is orthogonal to it. -/
theorem inner_eq_zero_of_norm_eq_one {c : ℝ → ℂ} {v : ℂ} (hc : HasDerivAt c v 0)
    (h : ∀ᶠ s in 𝓝 0, ‖c s‖ = 1) : ⟪c 0, v⟫_ℝ = 0 := by
  have h1 := hc.norm_sq
  have h2 : (fun s => ‖c s‖ ^ 2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := h.mono fun s hs => by simp [hs]
  have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const _ _)
  linarith

/-- A vector of the plane orthogonal to a point of the unit circle is tangent to the circle. -/
theorem eq_smul_mul_I_of_inner_eq_zero {z v : ℂ} (hz : ‖z‖ = 1) (h : ⟪z, v⟫_ℝ = 0) :
    v = (v / z).im • (z * I) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  have hre : (v / z).re = 0 := by
    rw [Complex.inner] at h
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc]
    simp [Complex.normSq_eq_norm_sq, hz, h]
  calc v = v / z * z := (div_mul_cancel₀ v hz0).symm
    _ = ((v / z).im * I) * z := by
      congr 1
      apply Complex.ext <;> simp [hre]
    _ = _ := by simp only [Complex.real_smul]; ring

namespace IsRimGerm

variable {ψ : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)} (h : IsRimGerm ψ)
include h

/-- A point of the circle is in the domain of the germ. -/
theorem mem_source {z : ℂ} (hz : ‖z‖ = 1) : ((z, 0) : ℂ × ℝ) ∈ ψ.source :=
  h.subset_source ⟨mem_sphere_zero_iff_norm.2 hz, rfl⟩

/-- A point of the circle goes to the circle. -/
theorem apply_mem {z : ℂ} (hz : ‖z‖ = 1) : ‖(ψ (z, 0)).1‖ = 1 ∧ (ψ (z, 0)).2 = 0 := by
  obtain ⟨h1, h2⟩ := h.image_eq.subset (mem_image_of_mem ψ
    (show ((z, 0) : ℂ × ℝ) ∈ sphere 0 1 ×ˢ {0} from ⟨mem_sphere_zero_iff_norm.2 hz, rfl⟩))
  exact ⟨mem_sphere_zero_iff_norm.1 h1, h2⟩

/-- The inverse of the germ is one of the same kind. -/
theorem symm : IsRimGerm ψ.symm where
  contDiffOn := h.contDiffOn_symm
  contDiffOn_symm := h.contDiffOn
  subset_source := by
    rw [← h.image_eq]
    exact image_subset_iff.2 fun p hp => ψ.map_source (h.subset_source hp)
  image_eq := by
    conv_lhs => rw [← h.image_eq]
    exact ψ.symm_image_image_of_subset_source h.subset_source
  lt_iff p hp := by
    have := h.lt_iff _ (ψ.map_target hp)
    rw [ψ.right_inv hp] at this
    exact this.symm
  eq_iff p hp := by
    have := h.eq_iff _ (ψ.map_target hp)
    rw [ψ.right_inv hp] at this
    exact this.symm

/-- The differential of the germ. -/
theorem hasFDerivAt {p : ℂ × ℝ} (hp : p ∈ ψ.source) : HasFDerivAt ψ (fderiv ℝ ψ p) p :=
  ((h.contDiffOn.contDiffAt (ψ.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt

/-- The differential of the germ on the plane. -/
theorem hasFDerivAt_plane {z : ℂ} (hz : ((z, (0 : ℝ)) : ℂ × ℝ) ∈ ψ.source) :
    HasFDerivAt (fun w : ℂ => ψ (w, 0))
      ((fderiv ℝ ψ (z, 0)).comp ((ContinuousLinearMap.id ℝ ℂ).prod 0)) z :=
  (h.hasFDerivAt hz).comp z ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z))

/-- The differential of the inverse is inverse to the differential. -/
theorem fderiv_symm_fderiv {p : ℂ × ℝ} (hp : p ∈ ψ.source) (v : ℂ × ℝ) :
    fderiv ℝ ψ.symm (ψ p) (fderiv ℝ ψ p v) = v := by
  have h1 := (h.symm.hasFDerivAt (ψ.map_source hp)).comp p (h.hasFDerivAt hp)
  exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_id _).congr_of_eventuallyEq
    (eventually_of_mem (ψ.open_source.mem_nhds hp) fun q hq => ψ.left_inv hq))) v

/-- The image of a vertical vector at a point of the circle is tangent to the cylinder. -/
theorem inner_vertical {z : ℂ} (hz : ‖z‖ = 1) :
    ⟪(ψ (z, 0)).1, (fderiv ℝ ψ (z, 0) (0, 1)).1⟫_ℝ = 0 := by
  have hδ : HasDerivAt (fun s : ℝ => ((z, s) : ℂ × ℝ)) (0, 1) 0 :=
    (hasDerivAt_const _ z).prodMk (hasDerivAt_id' _)
  have h1 := (h.hasFDerivAt (h.mem_source hz)).comp_hasDerivAt 0 hδ
  refine inner_eq_zero_of_norm_eq_one (c := fun s => (ψ (z, s)).1) h1.fst ?_
  filter_upwards [((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).eventually_mem
    (ψ.open_source.mem_nhds (h.mem_source hz))] with s hs
  exact (h.eq_iff _ hs).2 hz

/-- The image of a vector tangent to the circle is horizontal. -/
theorem snd_tangent {z : ℂ} (hz : ‖z‖ = 1) : (fderiv ℝ ψ (z, 0) (z * I, 0)).2 = 0 := by
  have hγ : HasDerivAt (fun s => ((z * circleMap 0 1 s, (0 : ℝ)) : ℂ × ℝ)) (z * I, 0) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    simpa [circleMap] using (hasDerivAt_circleMap (0 : ℂ) 1 0).const_mul z
  have h1 : HasDerivAt (fun s => (ψ (z * circleMap 0 1 s, 0)).2) _ 0 :=
    hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) ((h.hasFDerivAt
      (h.mem_source hz)).comp_hasDerivAt_of_eq 0 hγ (by simp [circleMap]))
  rw [show (fun s => (ψ (z * circleMap 0 1 s, 0)).2) = fun _ => 0 from
    funext fun s => (h.apply_mem (by simp [hz])).2] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- **The plane part of the germ** has injective differential along the circle. -/
theorem injective_fderiv {z : ℂ} (hz : ‖z‖ = 1) :
    Injective (fderiv ℝ (fun w => (ψ (w, 0)).1) z) := by
  have hs := h.mem_source hz
  set M := fderiv ℝ ψ (z, 0)
  set N := fderiv ℝ ψ.symm (ψ (z, 0))
  have hNM : ∀ p, N (M p) = p := h.fderiv_symm_fderiv hs
  have hT := (hasFDerivAt_fst (𝕜 := ℝ)).comp z (h.hasFDerivAt_plane hs)
  rw [show (fun w => (ψ (w, 0)).1) = Prod.fst ∘ fun w => ψ (w, 0) from rfl, hT.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : (M (v, 0)).1 = 0 := hv
  -- the vector goes to a vertical one, so it is tangent to the cylinder
  have h1 : M (v, 0) = (M (v, 0)).2 • ((0 : ℂ), (1 : ℝ)) := Prod.ext (by simp [hv']) (by simp)
  have h2 : ((v, 0) : ℂ × ℝ) = (M (v, 0)).2 • N (0, 1) := by
    rw [← map_smul, ← h1, hNM]
  have h3 := h.symm.inner_vertical (z := (ψ (z, 0)).1) (h.apply_mem hz).1
  have h4 : (((ψ (z, 0)).1, 0) : ℂ × ℝ) = ψ (z, 0) := Prod.ext rfl (h.apply_mem hz).2.symm
  rw [h4, ψ.left_inv hs] at h3
  have h5 : ⟪z, v⟫_ℝ = 0 := by
    have : v = (M (v, 0)).2 • (N (0, 1)).1 := congrArg Prod.fst h2
    rw [this, inner_smul_right, show ⟪z, (N (0, 1)).1⟫_ℝ = 0 from h3, mul_zero]
  have h6 := eq_smul_mul_I_of_inner_eq_zero hz h5
  have h7 : ((v, 0) : ℂ × ℝ) = (v / z).im • (z * I, (0 : ℝ)) := Prod.ext h6 (by simp)
  have h8 : (M (v, 0)).2 = 0 := by
    rw [h7, map_smul, Prod.smul_snd, h.snd_tangent hz, smul_zero]
  have h9 := h2
  rw [h8, zero_smul] at h9
  exact congrArg Prod.fst h9

/-- **The image of the plane** is the graph of a function which vanishes on the circle. -/
theorem exists_graph : ∃ (V : Set ℂ) (a : ℂ → ℝ), IsOpen V ∧ sphere 0 1 ⊆ V ∧ ContDiffOn ℝ ∞ a V ∧
    (∀ z ∈ sphere (0 : ℂ) 1, a z = 0) ∧
    ∀ᶠ w in 𝓝ˢ (sphere (0 : ℂ) 1), (ψ (w, 0)).2 = a (ψ (w, 0)).1 := by
  set O : Set ℂ := {w | ((w, (0 : ℝ)) : ℂ × ℝ) ∈ ψ.source}
  have hO : IsOpen O := ψ.open_source.preimage (continuous_id.prodMk continuous_const)
  have hψ : ContDiffOn ℝ ∞ (fun w => ψ (w, 0)) O :=
    h.contDiffOn.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun w hw => hw
  have hα : ContDiffOn ℝ ∞ (fun w => (ψ (w, 0)).1) O := contDiff_fst.comp_contDiffOn hψ
  have hcO : sphere 0 1 ⊆ O := fun z hz => h.mem_source (mem_sphere_zero_iff_norm.1 hz)
  obtain ⟨A, hcA, hAO, hAα, hAs, hAs'⟩ := exists_openPartialHomeomorph_of_isCompact
    (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (isCompact_sphere (0 : ℂ) 1) hO hcO
    (fun x hx y hy hxy => congrArg Prod.fst (ψ.injOn (hcO hx) (hcO hy) (Prod.ext hxy (by
      rw [(h.apply_mem (mem_sphere_zero_iff_norm.1 hx)).2,
        (h.apply_mem (mem_sphere_zero_iff_norm.1 hy)).2]))))
    fun z hz => isLocalDiffeomorphAt_of_injective_fderiv (hO.mem_nhds (hcO hz)) hα
      (h.injective_fderiv (mem_sphere_zero_iff_norm.1 hz))
  have hA : ∀ w, A w = (ψ (w, 0)).1 := congrFun hAα
  refine ⟨A.target, fun z => (ψ (A.symm z, 0)).2, A.open_target, fun z hz => ?_,
    contDiff_snd.comp_contDiffOn (hψ.comp (contMDiffOn_iff_contDiffOn.1 hAs') fun z hz =>
      hAO (A.map_target hz)), fun z hz => ?_, ?_⟩
  · obtain ⟨⟨w, t⟩, ⟨hw, rfl : t = 0⟩, hwz⟩ := h.image_eq.superset
      (show ((z, 0) : ℂ × ℝ) ∈ sphere 0 1 ×ˢ {0} from ⟨hz, rfl⟩)
    rw [show z = A w by rw [hA, hwz]]
    exact A.map_source (hcA hw)
  · obtain ⟨⟨w, t⟩, ⟨hw, rfl : t = 0⟩, hwz⟩ := h.image_eq.superset
      (show ((z, 0) : ℂ × ℝ) ∈ sphere 0 1 ×ˢ {0} from ⟨hz, rfl⟩)
    simp only [show z = A w by rw [hA, hwz], A.left_inv (hcA hw)]
    exact (h.apply_mem (mem_sphere_zero_iff_norm.1 hw)).2
  · filter_upwards [A.open_source.mem_nhdsSet.2 hcA] with w hw
    simp only [← hA, A.left_inv hw]

end IsRimGerm

end FurtherProofs.KuperbergFramed
