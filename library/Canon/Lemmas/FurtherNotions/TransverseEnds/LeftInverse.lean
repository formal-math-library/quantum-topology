/-
A local left inverse of an immersed rectangle which is smooth on an open set.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.BandTransition
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.Wall.StripSlice
import Canon.Skein.Relative
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A local left inverse of an immersed rectangle

Near a point where its differential is injective, a map of the rectangle `[0, 1] × [-1, 1]` into a
manifold that is smooth up to the edges has a left inverse which is defined and smooth on an open
set of the manifold.  Its two coordinates are smooth functions of the manifold that give back the
two parameters of the rectangle.

## Main results

* `FurtherNotions.TransverseEnds.exists_contMDiffOn_leftInverse`: the left inverse.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A map which is smooth on the rectangle near the point `q₀` of it agrees there with a smooth map
of the plane. -/
theorem exists_contDiff_eventuallyEq_rect {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : ℝ × ℝ → F} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g (bandRect ∩ O)) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ O) :
    ∃ G : ℝ × ℝ → F, ContDiff ℝ ∞ G ∧ ∀ᶠ q in 𝓝[bandRect] q₀, G q = g q := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO q₀ hq₀
  let ρ : ContDiffBump q₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hcut : ContDiffOn ℝ ∞ (fun q => ρ q • g q) bandRect := by
    refine contDiffOn_of_locally_contDiffOn fun q _ => ?_
    by_cases hqb : q ∈ Metric.ball q₀ δ
    · exact ⟨Metric.ball q₀ δ, Metric.isOpen_ball, hqb, ρ.contDiff.contDiffOn.smul
        (hg.mono fun x hx => ⟨hx.1, hball hx.2⟩)⟩
    · refine ⟨(tsupport ρ)ᶜ, (isClosed_tsupport ρ).isOpen_compl, fun hq' => hqb ?_, ?_⟩
      · rw [ρ.tsupport_eq] at hq'
        exact Metric.closedBall_subset_ball (by show δ / 2 < δ; linarith) hq'
      · refine (contDiffOn_const (c := (0 : F))).congr fun x hx => ?_
        rw [image_eq_zero_of_notMem_tsupport hx.2, zero_smul]
  obtain ⟨G, hG, hGg⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn _ hcut
  refine ⟨G, hG, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ρ.eventuallyEq_one] with q hq h1
  rw [hGg q hq, h1]
  exact one_smul ℝ (g q)

/-- **A local left inverse.**  A map of the rectangle `[0, 1] × [-1, 1]` into a manifold which is
smooth on the rectangle and whose differential within the rectangle is injective at the point `q₀`
has a left inverse near `q₀` which is smooth on an open set around the image of `q₀`. -/
theorem exists_contMDiffOn_leftInverse {f : ℝ × ℝ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f bandRect) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ bandRect)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect q₀)) :
    ∃ (h : M → ℝ × ℝ) (O : Set M), IsOpen O ∧ f q₀ ∈ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ h O ∧
      ∀ᶠ q in 𝓝[bandRect] q₀, h (f q) = q := by
  set χ := extChartAt I (f q₀) with hχ
  have hsrc : f q₀ ∈ χ.source := mem_extChartAt_source (I := I) (f q₀)
  obtain ⟨O, hO, hOeq, hg⟩ := KRel.exists_isOpen_contDiffOn_extChartAt_comp hf (f q₀)
  have hq₀O : q₀ ∈ bandRect ∩ O := hOeq ▸ ⟨hq₀, hsrc⟩
  have hud := HalfPlaneBand.uniqueDiffOn_bandRect q₀ hq₀
  -- a linear left inverse of the derivative in the chart
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_leftInverse _
    ((KRel.injective_mfderivWithin_iff_fderivWithin_extChartAt_comp
      HalfPlaneBand.uniqueDiffOn_bandRect hf (f q₀) hq₀ hsrc).1 hinj)
  -- the projected map, extended to the plane
  obtain ⟨G, hG, hnear⟩ := exists_contDiff_eventuallyEq_rect hO
    (g := fun q => L (χ (f q))) (L.contDiff.comp_contDiffOn hg) hq₀O.2
  have hG0 : G q₀ = L (χ (f q₀)) := hnear.self_of_nhdsWithin hq₀
  have hGd : HasFDerivAt G (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q₀ := by
    have hGdiff : DifferentiableAt ℝ G q₀ := hG.contDiffAt.differentiableAt (by simp)
    have hcd : DifferentiableWithinAt ℝ (χ ∘ f) bandRect q₀ :=
      ((hg q₀ hq₀O).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (hO.mem_nhds hq₀O.2))
    have h1 : HasFDerivWithinAt G (L.comp (fderivWithin ℝ (χ ∘ f) bandRect q₀)) bandRect q₀ :=
      (L.hasFDerivAt.comp_hasFDerivWithinAt q₀ hcd.hasFDerivWithinAt).congr_of_eventuallyEq
        hnear hG0
    have h2 : L.comp (fderivWithin ℝ (χ ∘ f) bandRect q₀) = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      ContinuousLinearMap.ext hL
    rw [← h2, hud.eq h1 hGdiff.hasFDerivAt.hasFDerivWithinAt]
    exact hGdiff.hasFDerivAt
  obtain ⟨Φ, hΦ0, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℝ))
    (J := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) (by simp) (f := G) (x := q₀)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun _ => hG.contMDiff.contMDiffAt)
    (by rw [mfderiv_eq_fderiv, hGd.fderiv]; exact Function.bijective_id)
  have hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target := Φ.contMDiffOn_invFun.contDiffOn
  have hχs : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    rw [hχ, extChartAt_source]
    exact contMDiffOn_extChartAt
  refine ⟨fun x => Φ.symm (L (χ x)), χ.source ∩ (fun x => L (χ x)) ⁻¹' Φ.target, ?_, ⟨hsrc, ?_⟩,
    ?_, ?_⟩
  · exact (L.continuous.comp_continuousOn hχs.continuousOn).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I) (f q₀)) Φ.open_target
  · show L (χ (f q₀)) ∈ Φ.target
    rw [← hG0, hΦ hΦ0]
    exact Φ.map_source hΦ0
  · exact hΦs.contMDiffOn.comp (L.contDiff.contMDiff.comp_contMDiffOn
      (hχs.mono inter_subset_left)) fun x hx => hx.2
  · filter_upwards [hnear, nhdsWithin_le_nhds (Φ.open_source.mem_nhds hΦ0)] with q h1 h2
    show Φ.symm (L (χ (f q))) = q
    rw [← h1, hΦ h2]
    exact Φ.left_inv h2

end FurtherNotions.TransverseEnds
