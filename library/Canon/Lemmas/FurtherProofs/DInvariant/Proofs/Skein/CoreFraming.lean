import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Framings of core systems

A system of disjoint embedded closed curves in the interior of a three-manifold `M` is the
system of cores of a family of bands: every link of `M` has a framing.  No orientation of `M` is
needed.

For one curve `c` the band is a smooth map `g` of the plane, of period `1` in the first
variable, with `g (s, 0) = c s` and injective differential along the first axis; thin bands
about the cores of such maps are families of bands
(`Skein.exists_pos_forall_isBandFamily_thinBand`).  The map `g` is built from `(s, t) ↦ c s` in
finitely many steps, one for each of finitely many periodic windows covering the parameter
circle: in a chart `e` onto `ℝ³` containing the curve over the window, `t` times a window
function of `s` times a fixed vector `v` is added.  At the points of the axis the derivative in
the second direction changes by the window function times `v`, and for almost every `v` the
result is nowhere over the window a multiple of the velocity of the curve: the multiples of the
velocity sweep out a set of dimension two in a space of dimension three
(`ParamTransversality.ae_ne_zero`).  So no choice of a side has to be carried around the curve.
-/

open Set Filter Topology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Skein.CoreFraming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Maps read in a chart onto a vector space -/

section Chart

variable {e : OpenPartialHomeomorph M V} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : F → M} {p : F}

omit [IsManifold I ∞ M] in
/-- A map which is smooth at `p`, read in a smooth chart `e` whose domain contains its value at
`p`, is smooth at `p`. -/
theorem contDiffAt_chart_comp (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hf : ContMDiffAt 𝓘(ℝ, F) I ∞ f p) (hp : f p ∈ e.source) : ContDiffAt ℝ ∞ (e ∘ f) p :=
  contMDiffAt_iff_contDiffAt.1 ((he.contMDiffAt (e.open_source.mem_nhds hp)).comp p hf)

omit [IsManifold I ∞ M] in
/-- The differential of a map smooth at `p` vanishes on a vector exactly if the derivative of the
map read in a smooth chart with smooth inverse does. -/
theorem fderiv_chart_comp_eq_zero_iff (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hes : ContMDiff 𝓘(ℝ, V) I ∞ e.symm) (hf : ContMDiffAt 𝓘(ℝ, F) I ∞ f p)
    (hp : f p ∈ e.source) {w : F} :
    fderiv ℝ (e ∘ f) p w = 0 ↔ mfderiv 𝓘(ℝ, F) I f p w = 0 := by
  have hed : MDifferentiableAt I 𝓘(ℝ, V) e (f p) :=
    (he.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt 𝓘(ℝ, F) I f p := hf.mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, V) (e ∘ f) p := hed.comp p hfd
  have hsd : MDifferentiableAt 𝓘(ℝ, V) I e.symm ((e ∘ f) p) := hes.mdifferentiableAt (by simp)
  constructor
  · intro hw
    have heq : f =ᶠ[𝓝 p] e.symm ∘ (e ∘ f) := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)] with q hq
      exact (e.left_inv hq).symm
    have h := mfderiv_comp p hsd hgd
    rw [mfderiv_eq_fderiv] at h
    have h2 : mfderiv 𝓘(ℝ, F) I f p = mfderiv 𝓘(ℝ, F) I (e.symm ∘ (e ∘ f)) p := heq.mfderiv_eq
    refine (DFunLike.congr_fun (h2.trans h) w).trans ?_
    exact (congrArg (mfderiv 𝓘(ℝ, V) I e.symm ((e ∘ f) p)) hw).trans (map_zero _)
  · intro hw
    have h := mfderiv_comp p hed hfd
    rw [mfderiv_eq_fderiv] at h
    refine (DFunLike.congr_fun h w).trans ?_
    exact (congrArg (mfderiv I 𝓘(ℝ, V) e (f p)) hw).trans (map_zero _)

omit [IsManifold I ∞ M] in
/-- The differential of a map smooth at `p` is injective exactly if the derivative of the map
read in a smooth chart with smooth inverse is. -/
theorem injective_fderiv_chart_comp_iff (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hes : ContMDiff 𝓘(ℝ, V) I ∞ e.symm) (hf : ContMDiffAt 𝓘(ℝ, F) I ∞ f p)
    (hp : f p ∈ e.source) :
    Function.Injective (fderiv ℝ (e ∘ f) p) ↔ Function.Injective (mfderiv 𝓘(ℝ, F) I f p) := by
  rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  exact forall_congr' fun w => imp_congr_left (fderiv_chart_comp_eq_zero_iff he hes hf hp)

end Chart

end FurtherProofs.DInvariant.Skein.CoreFraming
