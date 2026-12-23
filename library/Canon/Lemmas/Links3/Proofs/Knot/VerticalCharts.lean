/-
Vertical coordinates of an oriented interval bundle over a surface.
-/
import Canon.Export.Skein.ShadowDiagram
import Canon.Lemmas.Links3.Proofs.Knot.FibreAtlas
import Canon.Lemmas.Skein.Fibred.SmoothlyFibred

/-!
# Vertical coordinates of interval bundles

In vertical coordinates (`Export.IsVerticalChart`) a map from an oriented three-manifold to a
surface is the vertical projection of space to the plane.  This file compares them with two other
descriptions of an oriented interval bundle: the product coordinates of `Published3.IntervalBundle`,
in which the heights lie between `-1` and `1`, and the coordinates of `Canon.FibreAtlas`.

## Main results

* `Published3.Links.VerticalChart.exists_isProductChart`: vertical coordinates are product
  coordinates, with other heights.
* `Published3.Links.VerticalChart.isPositiveCrossing_iff`: the sign of a crossing.
* `Published3.Links.VerticalChart.isVerticallyFibred`: an interval bundle with a fibre atlas has
  vertical coordinates.
-/

noncomputable section

namespace Published3.Links.VerticalChart

open Filter Set Topology
open Published3.SpaceCharts (slab contDiff_slab preserves_slab)
open Skein.Fibred
open scoped Manifold ContDiff

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation J M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- Vertical coordinates are fibre charts. -/
theorem iff_isFibreChart : Export.IsVerticalChart o p e ψ ↔ IsFibreChart o p e ψ :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun h => ⟨h.target_eq, h.contMDiff, h.preserves, h.injective, h.isInteriorPoint, h.proj,
      h.mem_range⟩⟩

variable [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **Vertical coordinates are product coordinates** when the heights are moved to the interval
from `-1` to `1`. -/
theorem exists_isProductChart (h : IsFibreChart o p e ψ)
    (he : Skein.SurfaceDiagram.IsSmoothChart (𝓡 2) e) :
    ∃ φ, IsProductChart o (𝓡∂ 2) p φ e ∧ φ.source = range ψ ∧ ∀ q, φ (ψ q) = slab q := by
  have hψ : IsOpenEmbedding ψ := .of_continuous_injective_isOpenMap h.contMDiff.continuous
    h.injective h.isLocalDiffeomorph.isOpenMap
  set φ := (hψ.toOpenPartialHomeomorph ψ).symm ≫ₕ slab with hφ
  have hs : φ.source = range ψ := by
    rw [hφ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      hψ.toOpenPartialHomeomorph_target]
    exact inter_eq_left.2 fun _ _ => mem_univ _
  have hv : ∀ q, φ (ψ q) = slab q := fun q => congrArg slab hψ.toOpenPartialHomeomorph_left_inv
  have hsm : ∀ q, ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ (ψ q) := fun q => by
    refine (contDiff_slab.contMDiff.contMDiffAt.comp (ψ q)
      (h.contMDiffAt_fibreInv ⟨q, rfl⟩)).congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen_range.mem_nhds ⟨q, rfl⟩]
    rintro _ ⟨r, rfl⟩
    rw [hv, Function.comp_apply, h.fibreInv_apply]
  refine ⟨φ, ⟨?_, ?_, he, ⟨?_, ?_⟩, ?_⟩, hs, hv⟩
  · rw [hs]
    rintro _ ⟨q, rfl⟩
    exact (hsm q).contMDiffWithinAt
  · rw [hs]
    rintro _ ⟨q, rfl⟩
    refine (h.preserves q).of_comp_right ?_ ((hsm q).mdifferentiableAt (by simp))
      ((h.contMDiff q).mdifferentiableAt (by simp))
    rw [show φ ∘ ψ = slab from funext hv]
    exact preserves_slab q
  · rw [hs]
    refine Subset.antisymm ?_ fun x hx => h.mem_range x hx.1 hx.2
    rintro _ ⟨q, rfl⟩
    exact ⟨h.isInteriorPoint q, h.proj_mem_source q⟩
  · rw [h.target_eq, hφ, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      hψ.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    ext q
    exact ⟨fun hq => ⟨mem_univ _, hq⟩, fun hq => hq.2⟩
  · rw [hs]
    rintro _ ⟨q, rfl⟩
    rw [hv, h.chart_proj]
    ext i
    fin_cases i <;> rfl

/-- **The sign of a crossing in vertical coordinates**: a crossing is positive when the determinant
of the velocities of the shadows has the sign of the difference of the heights. -/
theorem isPositiveCrossing_iff (h : IsFibreChart o p e ψ)
    (he : Skein.SurfaceDiagram.IsSmoothChart (𝓡 2) e) {c d : ℝ → M} {s t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ) J c s) (hd : MDifferentiableAt 𝓘(ℝ) J d t)
    (hcd : p (c s) = p (d t)) (hs : c s ∈ range ψ) (ht : d t ∈ range ψ) :
    IsPositiveCrossing o (𝓡∂ 2) p c d s t ↔
      0 < Diagram.planeDet (deriv (fun u => e (p (c u))) s) (deriv (fun u => e (p (d u))) t) *
        (chartHeight ψ (c s) - chartHeight ψ (d t)) := by
  obtain ⟨φ, hφ, hφs, hv⟩ := exists_isProductChart h he
  rw [Published3.isPositiveCrossing_iff hφ hc hd hcd (hφs ▸ hs) (hφs ▸ ht)]
  obtain ⟨q, hq⟩ := hs
  obtain ⟨r, hr⟩ := ht
  have hh : ∀ q, chartHeight ψ (ψ q) = q 2 := fun q =>
    congrArg (· 2) (Function.leftInverse_invFun h.injective q)
  rw [← hq, ← hr, hv, hv, hh, hh]
  change 0 < _ * (2 / Real.pi * Real.arctan (q 2) - 2 / Real.pi * Real.arctan (r 2)) ↔ _
  rw [← mul_sub, mul_left_comm, mul_pos_iff_of_pos_left (by positivity), mul_pos_iff, mul_pos_iff,
    sub_pos, sub_neg, sub_pos, sub_neg, Real.arctan_strictMono.lt_iff_lt,
    Real.arctan_strictMono.lt_iff_lt]
  rfl

end Chart

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] {hM : Module.finrank ℝ E = 3}
  {o : Canon.ManifoldOrientation J M} {p : M → F} (A : Canon.FibreAtlas (𝓡∂ 2) J hM o p)

/-- The points at height zero form a smooth section of an interval bundle. -/
theorem isSectioned : IsSectioned J (𝓡∂ 2) p fun x => A.point x x 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hp : ∀ x, p (A.point x x 0) = x := fun x => A.proj_point x x (A.mem_base x) 0 h0
  refine ⟨hp, A.contMDiff_proj, fun x => ?_, fun {y} hy => ?_, fun {y} hy =>
    FibreAtlas.isInteriorPoint_of_proj A ((hp y).symm ▸ A.mem_base y) ((hp y).symm ▸ hy)⟩
  · refine (A.contMDiffAt_section (A.mem_base x) h0).congr_of_eventuallyEq ?_
    filter_upwards [(A.isOpen_base x).mem_nhds (A.mem_base x)] with z hz
    have h1 := A.proj_point x z hz 0 h0
    have h2 : A.height z (A.point x z 0) = 0 := by
      rcases A.height_compat x z (A.point x z 0) (by rwa [h1]) (by rw [h1]; exact A.mem_base z)
        with h2 | h2 <;> simp [h2, A.height_point x z hz 0 h0]
    have h3 := A.point_height z (A.point x z 0) (by rw [h1]; exact A.mem_base z)
    rwa [h1, h2] at h3
  · have h1 := A.height_mem (p y) y (A.mem_base _)
    have h2 := A.proj_lift (A.mem_base (p y)) h1
    rw [A.point_height _ _ (A.mem_base _)] at h2
    exact (A.contMDiff_proj.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (fun v => ⟨_, h2 v⟩) hy

include A

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- An interval bundle has fibre charts at its interior points. -/
theorem isFibred : IsFibred (Manifold.Orientation.ofOther o) p := by
  intro y hy
  set b := p y
  obtain ⟨e, hye, -, heU, het, hes, hesymm, heint⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
      ((isSectioned A).isInteriorPoint_proj hy) ((A.isOpen_base b).mem_nhds (A.mem_base b))
  have hsrc : ∀ v, e.symm v ∈ e.source := fun v => e.map_target (by rw [het]; exact mem_univ v)
  -- the heights are moved from the interval to the line
  let g := OpenPartialHomeomorph.univUnitBall (E := ℝ)
  have hg : g.target = Ioo (-1) 1 := by
    rw [OpenPartialHomeomorph.univUnitBall_target, Real.ball_eq_Ioo, zero_sub, zero_add]
  have hgm : ∀ z, g z ∈ Ioo (-1 : ℝ) 1 := fun z => hg ▸ g.map_source (mem_univ z)
  let ψ : EuclideanSpace ℝ (Fin 3) → M := fun q => A.point b (e.symm !₂[q 0, q 1]) (g (q 2))
  have hp : ∀ q, p (ψ q) = e.symm !₂[q 0, q 1] := fun q =>
    A.proj_point b _ (heU (hsrc _)) _ (hgm _)
  have hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ ψ := fun q => by
    have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 2) ∞
        fun q : EuclideanSpace ℝ (Fin 3) => e.symm !₂[q 0, q 1] :=
      hesymm.comp Skein.planeCoordinates.contDiff.contMDiff
    have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin 3) => g (q 2) :=
      OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff
    exact (A.contMDiffAt_point (heU (hsrc _)) (hgm _)).comp q (h1.prodMk h2).contMDiffAt
  -- the coordinates of a point
  let f : M → EuclideanSpace ℝ (Fin 3) := fun z =>
    planeLift (e (p z)) + heightLift (g.symm (A.height b z))
  have hf : ∀ q, f (ψ q) = q := fun q => by
    simp only [f]
    rw [hp, e.right_inv (by rw [het]; exact mem_univ _),
      A.height_point b _ (heU (hsrc _)) _ (hgm _), g.left_inv (mem_univ _),
      planeLift_add_heightLift]
  have hfs : ∀ q, ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f (ψ q) := fun q => by
    have hb : p (ψ q) ∈ e.source := hp q ▸ hsrc _
    refine ContMDiffAt.add ?_ ?_
    · exact planeLift.contDiff.contMDiff.contMDiffAt.comp _
        ((hes.contMDiffAt (e.open_source.mem_nhds hb)).comp _ A.contMDiff_proj.contMDiffAt)
    · refine heightLift.contDiff.contMDiff.contMDiffAt.comp _
        (ContMDiffAt.comp _ (I' := 𝓘(ℝ)) ?_ (A.contMDiffAt_height (heU hb)))
      exact (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
        (g.open_target.mem_nhds (hg ▸ A.height_mem b _ (heU hb)))).contMDiffAt
  have hfr : ∀ z, p z ∈ e.source → ψ (f z) = z := fun z hz => by
    have h1 : !₂[f z 0, f z 1] = e (p z) := by
      ext i
      fin_cases i <;> simp [f, planeLift, heightLift]
    have h2 : f z 2 = g.symm (A.height b z) := by simp [f, planeLift, heightLift]
    simp only [ψ]
    rw [h1, h2, e.left_inv hz, g.right_inv (hg ▸ A.height_mem b z (heU hz)),
      A.point_height b z (heU hz)]
  obtain ⟨e', ψ', h, he'⟩ := exists_isFibreChart (Manifold.Orientation.ofOther o) hM het hψ
    (fun q => bijective_mfderiv_of_leftInverse (by simp [hM]) (hψ.mdifferentiableAt (by simp))
      ((hfs q).mdifferentiableAt (by simp)) hf)
    (Function.LeftInverse.injective hf) (fun q => FibreAtlas.isInteriorPoint_of_proj A (b := b)
      (hp q ▸ heU (hsrc _)) (hp q ▸ heint _ (hsrc _))) hp fun z _ hz => ⟨f z, hfr z hz⟩
  exact ⟨e', ψ', h, he' ▸ hye⟩

/-- The base charts of an interval bundle are smooth. -/
theorem isSmoothlyFibred : IsSmoothlyFibred (Manifold.Orientation.ofOther o) p :=
  isSmoothlyFibred_of_isSectioned (isFibred A) (isSectioned A)

/-- **An interval bundle is a vertical projection** near every interior point. -/
theorem isVerticallyFibred : Export.IsVerticallyFibred (Manifold.Orientation.ofOther o) p := by
  simp only [Export.IsVerticallyFibred, iff_isFibreChart]
  exact isSmoothlyFibred A

end Atlas

end Published3.Links.VerticalChart
