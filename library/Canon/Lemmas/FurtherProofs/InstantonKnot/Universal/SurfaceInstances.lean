/-
The official forms of surfaces on closed manifolds and on ends belong to their surfaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfaceClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfaceTransfer

/-!
# Forms which belong to surfaces

The two-form of a surface which comes from the horizontal vectors for a metric belongs to the
surface.  On an end of a four-manifold the form of a surface in one slice belongs to the mean of the
surfaces in the slices, and so does the mean of these forms over the times.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isSurfacePrimitive_gaugePrimitive`: the form on
  the irreducible connections of a closed manifold.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isSurfacePrimitive_endPrimitive`: the form on one
  slice of an end.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isSurfacePrimitive_average`: the mean over the
  times.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The form of a surface** on the irreducible connections of a closed manifold belongs to the
surface. -/
theorem isSurfacePrimitive_gaugePrimitive [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {n : ℕ}
    {T : MetricFrame I M n} [T.HasGreen] {F : QuaternionBundle T}
    {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ} (hβ : IsClosedBivector T β) :
    F.IsSurfacePrimitive F.irreducibles (fun c => ∫ x, ∑ i, ∑ j, β x i j * c x i j ∂T.volume)
      (F.surfaceForm β) (F.gaugePrimitive β) where
  exists_isExtDeriv :=
    ⟨pairForm T β, isExtDeriv_gaugePrimitive hβ, fun A _ _ hb hc => pairForm_apply hβ hb hc A⟩
  apply_gaugeTransform hA _ hu ha := gaugePrimitive_gaugeTransform hβ hA hu (ha 0)
  apply_covForm hA _ hξ hξ' ha := gaugePrimitive_covForm hβ hA hξ hξ' ha

section End

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {S : MetricFrame I' N 3} {F : QuaternionBundle T} {G : QuaternionBundle S}
  {j : OpenPartialHomeomorph (ℝ × N) M} {J : Set ℝ} {ρ : ℝ → ℝ}
  {β : N → PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin 3 => ℝ}
  (h : G.cylinder.IsIdentification F.toMetricBundle j) (hj : J ×ˢ univ ⊆ j.source) (hJ : IsOpen J)
  (hJ' : Convex ℝ J) (hρ : ContDiff ℝ ∞ ρ) (hρ' : HasCompactSupport ρ) (hρJ : tsupport ρ ⊆ J)
  (hβ : IsClosedBivector S β)
include h hj hJ hJ' hρ hρ' hρJ hβ

/-- **The mean of the forms of a surface** over the times belongs to the mean of the surfaces in the
slices. -/
theorem isSurfacePrimitive_average :
    F.IsSurfacePrimitive {A | ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles}
      (fun c => ∫ t, ρ t * ∫ y, ∑ i, ∑ k, β y i k * c (j (t, y)) i.succ k.succ ∂S.volume)
      ((G.surfaceForm β).average j (tailForm 3 ℍ[ℝ]) ρ)
      ((G.gaugePrimitive β).average j (tailForm 3 ℍ[ℝ]) ρ) where
  exists_isExtDeriv := by
    have h1 := (isExtDeriv_gaugePrimitive (F := G) hβ).average
      (h.isSliced hJ hJ' hj G.irreducibles) hρ hρ' hρJ
    rw [SectionForm.average_add_smul] at h1
    exact ⟨_, h1, fun A _ _ hb hc =>
      average_pairForm (A := A) h hj hJ hJ' hρ.continuous hρ' hρJ hβ hb hc⟩
  apply_gaugeTransform hA _ hu ha :=
    average_gaugePrimitive_gaugeTransform h hj hρJ hβ hA hu ha
  apply_covForm hA hA' hξ hξ' ha :=
    average_gaugePrimitive_covForm h hj hJ hJ' hρ.continuous hρ' hρJ hβ hA hA' hξ hξ' ha

variable [T2Space M]

/-- **The form of a surface in one slice** of an end belongs to the mean of the surfaces in the
slices. -/
theorem isSurfacePrimitive_endPrimitive (hρ1 : ∫ t, ρ t = 1) {s : ℝ} (hs : s ∈ J) :
    F.IsSurfacePrimitive {A | ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles}
      (fun c => ∫ t, ρ t * ∫ y, ∑ i, ∑ k, β y i k * c (j (t, y)) i.succ k.succ ∂S.volume)
      ((G.surfaceForm β).comap (sliceForm j s)) (endPrimitive j ρ β G s) where
  exists_isExtDeriv := ⟨_, isExtDeriv_endPrimitive h hj hJ hJ' hρ' hρJ hβ hρ hρ1 hs,
    fun _ _ _ hb hc => average_pairForm h hj hJ hJ' hρ.continuous hρ' hρJ hβ hb hc⟩
  apply_gaugeTransform hA hA' hu ha := endPrimitive_gaugeTransform h hj hJ' hρJ hβ hs hA hA' hu ha
  apply_covForm hA hA' hξ hξ' ha :=
    endPrimitive_covForm h hj hJ hJ' hρ.continuous hρ' hρJ hβ hs hA hA' hξ hξ' ha

end End

end FurtherProofs.InstantonKnot.QuaternionBundle
