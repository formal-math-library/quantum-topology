/-
The orbifolds of the families of cobordisms between the vertices of a cube of resolutions.
-/
import Canon.Lemmas.InstantonFloer.SheetEquation
import Canon.Lemmas.FurtherProofs.SingularCobordism.Geometry
import Canon.Lemmas.FurtherProofs.SingularCobordism.OfficialReference
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyBetween

/-!
# The orbifolds of a pair of vertices

Between two vertices of a cube of resolutions the pieces of the cobordism are moved in time.  For
each translation of the pieces the metric is that of an orbifold with a bundle of quaternion
algebras.

## Main results

* `FurtherProofs.SingularCube.exists_isCobordism_pair`: the orbifold and its bundle.
* `FurtherProofs.SingularCube.isCollar_pair`: its ends.
* `FurtherProofs.SingularCube.isOrbifoldForm_reference_pair`: a connection between two connections
  of the links is smooth on it.
-/

open Set SingularInstanton TranslationFamily
open scoped Quaternion Manifold ContDiff
open Metric (sphere)
open FurtherProofs.SingularCobordism

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {v u : Fin P.numCrossings → Fin 2}

/-- Off the surface the sheet of a pair of vertices has an equation. -/
theorem exists_isSurfaceFunctionOn_sheet (h : u < v) (τ : Fin P.numCrossings → ℝ) {p : ℝ × ℍ[ℝ]}
    (hp : p ∈ (X.cobordism v u h.le).sheet \
      movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ) :
    ∃ V ζ, p ∈ V ∧ IsSurfaceFunctionOn (X.cobordism v u h.le).sheet V ζ :=
  (isSheet_moved X h τ).exists_isSurfaceFunctionOn hp

/-- **The orbifold of a pair of vertices** at the times `τ` of the pieces, with its bundle. -/
theorem exists_isCobordism_pair (h : u < v) {ψ : Fin P.numCrossings → ℍ[ℝ] → ℝ}
    (hψ : IsPartition (pieceBall X) (differing v u) ψ) (τ : Fin P.numCrossings → ℝ) :
    ∃ (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T),
      IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
        (pairMetrics X h τ) ∧
      IsCobordism (pairSlices X h τ) (pairMetrics X h τ) (movedModel X h ψ τ)
        (fun t x => orthonormalMatrix (pairMetrics X h τ t x)) F
        fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2) := by
  have hG := isOrbifoldMetricAlong_pair X h τ
  obtain ⟨D, hD⟩ := hG.exists_isStructureOf
  obtain ⟨T, F, hF⟩ := hD.exists_quaternionBundle (isSheet_moved X h τ)
    (isSingularModelAlong_movedModel X h hψ τ) hG.isCobordismFrame
  exact ⟨D, T, F, hD, hF⟩

section Ends

variable (h : u < v) {ψ : Fin P.numCrossings → ℍ[ℝ] → ℝ}
  (hψ : IsPartition (pieceBall X) (differing v u) ψ) (τ : Fin P.numCrossings → ℝ)
include hψ

/-- **The ends of the orbifold of a pair of vertices**: before and after the times of all pieces it
is the product of the line with the orbifold of a link. -/
theorem isCollar_pair {ζ₁ ζ₀ : SimpleFunction}
    (hζ₁ : IsDefiningFunction (X.ball v).arcLink ζ₁.toFun)
    (hζ₀ : IsDefiningFunction (X.ball u).arcLink ζ₀.toFun) {g₁ : ConeMetric ζ₁} {g₀ : ConeMetric ζ₀}
    (hg₁ : g₁.gram = (X.aux v).metric) (hg₀ : g₀.gram = (X.aux u).metric) {a b : ℝ}
    (ha : a ≤ lower (differing v u) (differing_nonempty h) τ)
    (hb : upper (differing v u) (differing_nonempty h) τ ≤ b) :
    IsCollar (Iio a) (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
        (pairSlices X h τ) (pairMetrics X h τ) (movedModel X h ψ τ)
        (fun t x => orthonormalMatrix (pairMetrics X h τ t x)) g₁ (X.ball v).arcLink.complement
        (X.model v) g₁.frameMatrix ∧
      IsCollar (Ioi b) (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
        (pairSlices X h τ) (pairMetrics X h τ) (movedModel X h ψ τ)
        (fun t x => orthonormalMatrix (pairMetrics X h τ t x)) g₀ (X.ball u).arcLink.complement
        (X.model u) g₀.frameMatrix := by
  have hd := pairwiseDisjoint_pieceBall X (differing v u)
  -- the moved surface and metric at a point are the old ones at the time `t - displacement ψ τ x`
  have hS (t : ℝ) (x : ℍ[ℝ]) := Set.ext_iff.1 (shearSet_displacement hψ hd
    (X.cobordism v u h.le).isSurface.1 (isStaticOff_pairSurface X h) τ).symm (t, x)
  have hG (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
      (hS : (t - displacement ψ τ x, x) ∉ pairSurface X h) :
      pairMetrics X h τ t x = (X.cobordism v u h.le).metric (t - displacement ψ τ x) x := by
    change (X.cobordism v u h.le).metric (movedTime _ _ τ t x) x = _
    by_cases hb : ∃ i ∈ differing v u, x ∈ pieceBall X i
    · obtain ⟨i, hi, hxi⟩ := hb
      rw [movedTime_of_mem hd hi hxi, displacement, hψ.isolate hi hxi]
    · push Not at hb
      exact (metric_static X h.le hx ((notMem_crossingBalls_iff X).2 hb) hS).symm
  have ht₁ {t : ℝ} (ht : t < a) (x : ℍ[ℝ]) : t - displacement ψ τ x ≤ 0 :=
    sub_nonpos.2 (le_displacement hψ
      (fun i hi => ht.le.trans (ha.trans (Finset.inf'_le τ hi))) x)
  have ht₀ {t : ℝ} (ht : b < t) (x : ℍ[ℝ]) : 1 ≤ t - displacement ψ τ x := by
    linarith [displacement_le hψ (t := t - 1) (fun i hi =>
      (Finset.le_sup' τ hi).trans (lt_sub_iff_add_lt.2 (hb.trans_lt ht)).le) x]
  refine ⟨.of_slices hζ₁ (fun t ht => Set.ext fun x => ?_) (fun t ht => Set.ext fun x => ?_)
      (fun t ht x hx hl => ?_) fun t ht x hx => ?_,
    .of_slices hζ₀ (fun t ht => Set.ext fun x => ?_) (fun t ht => Set.ext fun x => ?_)
      (fun t ht x hx hl => ?_) fun t ht x hx => ?_⟩
  · exact (hS t x).trans ((X.cobordism v u h.le).mem_iff_of_nonpos _ (ht₁ ht x) x)
  · exact (mem_sheet_iff X h.le t 0).trans
      (Set.ext_iff.1 ((X.cobordism v u h.le).sheet_ends.1 0 le_rfl) x)
  · rw [hG t hx fun hS => by
        simpa [hl] using ((X.cobordism v u h.le).mem_iff_of_nonpos _ (ht₁ ht x) x).1 hS,
      (X.cobordism v u h.le).metric_ends.1 _ (ht₁ ht x) x hx hl, hg₁]
  · obtain ⟨h2, h3⟩ := (X.cobordism v u h.le).model_ends.1 _ (ht₁ ht x) x hx
    simp [slide, h2, h3]
  · exact (hS t x).trans ((X.cobordism v u h.le).mem_iff_of_one_le _ (ht₀ ht x) x)
  · exact (mem_sheet_iff X h.le t 1).trans
      (Set.ext_iff.1 ((X.cobordism v u h.le).sheet_ends.2 1 le_rfl) x)
  · rw [hG t hx fun hS => by
        simpa [hl] using ((X.cobordism v u h.le).mem_iff_of_one_le _ (ht₀ ht x) x).1 hS,
      (X.cobordism v u h.le).metric_ends.2 _ (ht₀ ht x) x hx hl, hg₀]
  · obtain ⟨h2, h3⟩ := (X.cobordism v u h.le).model_ends.2 _ (ht₀ ht x) x hx
    simp [slide, h2, h3]

/-- **The connection between two connections of the links** of a pair of vertices is smooth on the
double covers. -/
theorem isOrbifoldForm_reference_pair {β₁ β₀ : Form}
    (hβ₁ : β₁ ∈ configurationSpace (X.ball v).arcLink.complement (X.aux v).metric (X.model v))
    (hβ₀ : β₀ ∈ configurationSpace (X.ball u).arcLink.complement (X.aux u).metric (X.model u)) :
    IsOrbifoldForm (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
      (pairSlices X h τ) (pairMetrics X h τ) (movedModel X h ψ τ)
      (reference (differing v u) (differing_nonempty h) (movedModel X h ψ) τ (X.model v) (X.model u)
        β₁ β₀ - movedModel X h ψ τ) := by
  obtain ⟨D, T, F, hD, hF⟩ := exists_isCobordism_pair X h hψ τ
  obtain ⟨-, -, hG₁, -, -, hM₁, -⟩ := (X.aux v).isAdmissible
  obtain ⟨-, -, hG₀, -, -, hM₀, -⟩ := (X.aux u).isAdmissible
  obtain ⟨ζ₁, hζ₁, g₁, e₁⟩ := hG₁.exists_coneMetric
  obtain ⟨ζ₀, hζ₀, g₀, e₀⟩ := hG₀.exists_coneMetric
  obtain ⟨T₁, F₁, h₁⟩ := DoubleCover.exists_isSphere g₁ (e₁.symm ▸ hG₁) hM₁
  obtain ⟨T₀, F₀, h₀⟩ := DoubleCover.exists_isSphere g₀ (e₀.symm ▸ hG₀) hM₀
  obtain ⟨hc₁, hc₀⟩ := isCollar_pair X h hψ τ hζ₁ hζ₀ e₁ e₀ le_rfl le_rfl
  obtain ⟨i, hi⟩ := differing_nonempty h
  have e : reference (differing v u) (differing_nonempty h) (movedModel X h ψ) τ (X.model v)
      (X.model u) β₁ β₀ - movedModel X h ψ τ = _ := funext fun t => add_sub_cancel_left _ _
  rw [e]
  exact hD.isOrbifoldForm_between hF (fun t x hx => hx.2.1)
    ((Finset.inf'_le τ hi).trans_lt ((Finset.le_sup' τ hi).trans_lt (lt_add_one _))) hζ₁ hζ₀ hM₁ hM₀
    h₁ h₀ hc₁ hc₀ (e₁.symm ▸ hβ₁) (e₀.symm ▸ hβ₀)

end Ends

end FurtherProofs.SingularCube
