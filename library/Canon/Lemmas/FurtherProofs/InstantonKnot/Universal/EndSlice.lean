/-
Connections on a manifold with a cylinder read on the slices of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.IdentifiedFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Sweep
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.CarriedFamilies

/-!
# The slices of a cylinder in a manifold

A part of a manifold `M` is identified with a part of a cylinder `ℝ × N`, an end of `M` for example.
The one-forms on `M` with values in a bundle then have slices, one-forms on `N`, and the slices of a
smooth family depend smoothly on the time and on the parameters.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.isSliced`: the slices of a cylinder
  in a manifold are a family of slices.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}

/-- **The slices of a product** in a manifold. -/
theorem IsIdentification.isSliced [BoundarylessManifold I' N] {T : MetricFrame I M (n + 1)}
    {S : MetricFrame I' N n} {G : MetricBundle S V} {F : MetricBundle T V}
    {j : OpenPartialHomeomorph (ℝ × N) M} (h : G.cylinder.IsIdentification F j) {J : Set ℝ}
    (hJ : IsOpen J) (hJ' : Convex ℝ J) (hj : J ×ˢ univ ⊆ j.source)
    (𝒟 : Set (N → PiLp 2 fun _ : Fin n => V)) : F.forms.IsSliceFamily G.forms
      {A | ∀ t ∈ J, restriction (fun y => j (t, y)) (tailForm n V) A ∈ 𝒟} 𝒟 J j (tailForm n V) where
  isOpen := hJ
  convex := hJ'
  mem hA ht := hA _ ht
  isSmoothFamily {P _ _ _ U B} hU hB l := by
    have h1 := h.forms.contMDiffOn_read hB l
    have h2 : ContMDiff (𝓘(ℝ, ℝ × P).prod I') (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod I')) ∞
        fun z : (ℝ × P) × N => (z.1.2, (z.1.1, z.2)) :=
      ((ContinuousLinearMap.snd ℝ ℝ P).contMDiff.comp contMDiff_fst).prodMk
        (((ContinuousLinearMap.fst ℝ ℝ P).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    have h3 := h1.comp (s := (J ×ˢ U) ×ˢ S.source l) h2.contMDiffOn fun z hz =>
      ⟨hz.1.2, hj ⟨hz.1.1, mem_univ _⟩, hz.2⟩
    have h4 : ContMDiff 𝓘(ℝ, PiLp 2 fun _ : Fin (n + 1) => V) 𝓘(ℝ, PiLp 2 fun _ : Fin n => V) ∞
      (tailForm n V) := (tailForm n V).toContinuousLinearMap.contMDiff
    refine (h4.comp_contMDiffOn h3).congr fun z hz => ?_
    exact G.isParallel_tailForm.turn (k := l) (x := (z.1.1, z.2)) hz.2 _

end FurtherProofs.InstantonKnot.MetricBundle
