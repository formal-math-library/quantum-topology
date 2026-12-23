/-
Evaluations of pairs of forms over a bifold as linear forms in the values over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OrientingPaths

/-!
# Evaluations at points

The borders which frame the operators of a critical connection over a closed bifold evaluate paths
of pairs at a time and a point of a chart.  These evaluations are linear forms in the values of the
pairs as functions over the orbifold.

## Main result

* `FurtherProofs.Orbifold.Official.exists_eq_consForm`
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis
open FarTopology.Excision (PairPaths pointEvaluations)
open FurtherProofs.InstantonKnot (consForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] {K : Set M}
  {A : BifoldAtlas 3 I M K} {P : BifoldBundle A} (g : BifoldMetric A)
  (hA : ∀ i, Convex ℝ (A.domain i))

/-- Linear forms which vanish with a linear map. -/
private theorem exists_eq_comp {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
    [Module ℝ V] {l : U →ₗ[ℝ] ℝ} {e : U →ₗ[ℝ] V} (h : ∀ u, e u = 0 → l u = 0) :
    ∃ L : V →ₗ[ℝ] ℝ, ∀ u, l u = L (e u) := by
  have h1 : l ∈ LinearMap.range e.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun u hu => h u hu
  exact h1.imp fun L hL u => (DFunLike.congr_fun hL u).symm

/-- A pair of forms as a one-form over the cylinder, at a time. -/
private def value (y : Bifold A) : FramePair A →ₗ[ℝ] FormSpace where
  toFun u := consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection u.1 y, toForm g hA u.2 y))
  map_add' u v := by
    rw [← map_add]
    exact congrArg (consForm 3 ℍ[ℝ]) (WithLp.ofLp_injective 2 (Prod.ext
      (congrFun (toSection_add u.1 v.1) y) (congrFun (toForm_add g hA u.2 v.2) y)))
  map_smul' c u := by
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg (consForm 3 ℍ[ℝ]) (WithLp.ofLp_injective 2 (Prod.ext
      (congrFun (toSection_smul c u.1) y) (congrFun (toForm_smul g hA c u.2) y)))

/-- **The evaluations** are linear forms in the values over the orbifold. -/
theorem exists_eq_consForm {q : PairPaths A → ℝ} (hq : q ∈ pointEvaluations A) :
    ∃ (t : ℝ) (y : Bifold A) (L : FormSpace →L[ℝ] ℝ), ∀ u : PairPaths A, u t ∈ pairForms P →
      q u = L (consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (u t).1 y, toForm g hA (u t).2 y))) := by
  obtain ⟨t, i, x, φ, hx, rfl⟩ := mem_pointEvaluations_iff.1 hq
  let e : FramePair A →ₗ[ℝ] End3 × (Fin 3 → End3) :=
    ⟨⟨fun v => (v.1 i x, v.2 i x), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let y : Bifold A := A.chart i x
  have h0 : P.IsZeroForm (0 : FrameZeroForm A) ∧ P.IsOneForm (0 : FrameOneForm A) :=
    (pairForms P).zero_mem
  have h (u : pairForms P) (hu : value g hA y u.1 = 0) : φ (e u.1) = 0 := by
    have h1 := (consForm 3 ℍ[ℝ]).injective (hu.trans (map_zero (value g hA y)).symm)
    have h2 : toSection u.1.1 (A.chart i x) = toSection (0 : FrameZeroForm A) (A.chart i x) :=
      congrArg (·.fst) h1
    have h3 : toForm g hA u.1.2 (A.chart i x) = toForm g hA 0 (A.chart i x) :=
      congrArg (·.snd) h1
    have h4 : ofSection P (toSection u.1.1) i x = ofSection P (toSection 0) i x := by
      simp only [ofSection, h2]
    have h5 : ofForm g hA P (toForm g hA u.1.2) i x = ofForm g hA P (toForm g hA 0) i x := by
      simp only [ofForm, h3]
    rw [ofSection_toSection u.2.1, ofSection_toSection h0.1] at h4
    rw [ofForm_toForm g hA u.2.2, ofForm_toForm g hA h0.2] at h5
    exact (congrArg φ (Prod.ext h4 h5)).trans (map_zero φ)
  obtain ⟨L, hL⟩ := exists_eq_comp (U := pairForms P) (l := φ ∘ₗ e ∘ₗ (pairForms P).subtype)
    (e := value g hA y ∘ₗ (pairForms P).subtype) h
  exact ⟨t, y, L.toContinuousLinearMap, fun u hu => hL ⟨u t, hu⟩⟩

end FurtherProofs.Orbifold.Official
