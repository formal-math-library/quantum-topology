/-
Walls of an orbifold with another model.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Remodel
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Basic

/-!
# Walls of an orbifold with another model

An orbifold of dimension four may have the product of the line with a three-dimensional space as its
model, or another four-dimensional space.  Its walls are the same, and equivalent bundles stay
equivalent.

## Main results

* `FurtherProofs.Orbifold.Wall.exists_remodel`
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.remodel`
-/

open scoped Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {E₃ : Type*}
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃] [MeasurableSpace E₃]
  [BorelSpace E₃] {H₃ : Type*} [TopologicalSpace H₃] {J : ModelWithCorners ℝ E₃ H₃}
  {F : QuaternionBundle T} {N : SliceDatum J} {r : ℝ}

/-- **The same wall** of the orbifold with another model. -/
theorem Wall.exists_remodel (c : ModelChange I I') (w : Wall F N r) :
    ∃ w' : Wall (F.remodel c) N r, w'.core = w.core ∧ w'.place = w.place ∧
      ∀ p, w'.map p = w.map p := by
  have h := F.isIdentification_remodel c
  obtain ⟨G, hG, -⟩ := h.toIsIdentification.exists_stretch w.metric isClosed_univ (subset_univ _)
    fun _ _ h => absurd (mem_univ _) h
  have hG (x : M) : G.toFun x = w.metric.toFun x := hG x trivial
  let i : OpenPartialHomeomorph M (Remodel c M) := .refl M
  have hi : (w.map.trans i).source = w.map.source := inter_univ _
  exact ⟨{
    metric := G
    core := w.core
    isCompact_core := w.isCompact_core
    metric_eq_one hx := (hG _).trans (w.metric_eq_one hx)
    isStraight x := hG x ▸ w.isStraight x
    map := w.map.trans i
    source_eq := hi.trans w.source_eq
    isIdentification := w.isIdentification.trans
      (MetricBundle.IsIdentification.stretch h fun x _ => hG x)
    isStraight_mul ha hx := hG _ ▸ w.isStraight_mul ha hx.2
    place := w.place
    continuous_place := w.continuous_place
    place_map hp := w.place_map hp.1
    mem_target_iff := (and_iff_right trivial).trans w.mem_target_iff
    target_subset := fun x hx => w.target_subset hx.2 }, rfl, rfl, fun _ => rfl⟩

section

variable (c : ModelChange I I') {T' : MetricFrame I M 4} {F' : QuaternionBundle T'}
  {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Isomorphic bundles** stay isomorphic over the other model. -/
theorem QuaternionBundle.isPositive_isCovered_remodel (hT : T.IsPositive T' (.refl M))
    (hV : F.IsCovered F'.toMetricBundle (.refl M) V) :
    (T.remodel c).IsPositive (T'.remodel c) (.refl _) ∧
      (F.remodel c).IsCovered (F'.remodel c).toMetricBundle (.refl _) V := by
  let i : OpenPartialHomeomorph M (Remodel c M) := .refl M
  have h1 := F.isIdentification_remodel c
  have h2 := F'.isIdentification_remodel c
  have h3 : (i.symm.trans (.refl M)).trans i = .refl (Remodel c M) :=
    OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl)
      (eq_univ_of_forall fun _ => ⟨⟨trivial, trivial⟩, trivial⟩)
  have h4 := (h1.toIsIdentification.isPositive.symm.trans hT).trans h2.toIsIdentification.isPositive
  have h5 := (h1.isCovered.symm.trans hV).trans h2.isCovered
  rw [h3] at h4 h5
  exact ⟨h4, h5⟩

/-- **Equivalent bundles** stay equivalent over the other model. -/
theorem QuaternionBundle.IsEquivalence.remodel {K : Set M} (h : F.IsEquivalence F' (.refl M) V K) :
    (F.remodel c).IsEquivalence (F'.remodel c) (.refl _) V K :=
  have h1 := isPositive_isCovered_remodel c h.isPositive h.isCovered
  { source_eq := rfl
    target_eq := rfl
    isPositive := h1.1
    isCovered := h1.2
    map_mul := h.map_mul
    isCompact := h.isCompact
    isIdentification := (((F.isIdentification_remodel c).symm.trans h.isIdentification).trans
      (F'.isIdentification_remodel c)).of_eqOnSource
        ⟨ext fun _ => ⟨fun hx => ⟨⟨trivial, hx⟩, trivial⟩, fun hx => hx.1.2⟩, fun _ _ => rfl⟩
    lift_eq := h.lift_eq }

end

end FurtherProofs.Orbifold
