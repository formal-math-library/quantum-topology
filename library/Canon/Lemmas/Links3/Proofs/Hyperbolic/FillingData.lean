/-
The cusps to be filled, as a family of official cusp charts.
-/
import Canon.Lemmas.Hyperbolic.PinchedFilling.Setup
import Canon.Lemmas.Links3.Hyperbolic.CuspChart

/-!
# Filling data

The proof of the hyperbolic Dehn filling theorem keeps the cusps to be filled as a family of charts
of cusps, parametrised by two points of the unit circle and a height, with disjoint images. These
are families of official charts, which are parametrised by two elements of `ℝ / ℤ` and a height.

## Main results

* `Published3.Links.FillingData.exists_cuspChart_iff`: one chart.
* `Published3.Links.FillingData.exists_fillingData_iff`: the families of charts.
-/

open Hyperbolic Set

namespace Published3.Links.FillingData

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The torus with coordinates in `ℝ / ℤ` is the product of two unit circles, by
`(x, y, t) ↦ (e^{2πix}, e^{2πiy}, t)`. -/
noncomputable def torusRay :
    UnitAddCircle × UnitAddCircle × Ici (1 : ℝ) ≃ₜ Circle × Circle × Ici (1 : ℝ) :=
  (AddCircle.homeomorphCircle one_ne_zero).prodCongr
    ((AddCircle.homeomorphCircle one_ne_zero).prodCongr (Homeomorph.refl _))

/-- The values of the change of parameters. -/
theorem torusRay_apply (x y : ℝ) (t : Ici (1 : ℝ)) : torusRay (x, y, t) =
    (Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y), t) := by
  have h : ∀ x : ℝ, AddCircle.homeomorphCircle one_ne_zero (x : UnitAddCircle) =
      Circle.exp (2 * Real.pi * x) := fun x => by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  exact Prod.ext (h x) (Prod.ext (h y) rfl)

/-- **One chart.** A map is an official chart of a cusp, for the translations by `w` and `v`,
exactly when it is a chart of the proof with these translation vectors. -/
theorem exists_cuspChart_iff {w v : ℂ} {e : UnitAddCircle × UnitAddCircle × Ici (1 : ℝ) → X} :
    (∃ C : S.CuspChart, C.w = w ∧ C.v = v ∧ C.E ∘ torusRay = e) ↔ IsTorusCuspChart S w v e := by
  constructor
  · rintro ⟨C, rfl, rfl, rfl⟩
    exact ⟨C.isClosedEmbedding.injective.comp torusRay.injective, C.g, fun x y t =>
      (congrArg C.E (torusRay_apply x y t)).trans (C.apply_exp x y t)⟩
  · intro h
    obtain ⟨g, hg⟩ := h.2
    refine ⟨⟨g, w, v, e ∘ torusRay.symm, h.linearIndependent,
      h.isClosedEmbedding.comp torusRay.symm.isClosedEmbedding, fun x y t => ?_⟩, rfl, rfl,
      funext fun p => congrArg e (torusRay.symm_apply_apply p)⟩
    rw [← torusRay_apply]
    exact (congrArg e (torusRay.symm_apply_apply _)).trans (hg x y t)

/-- **Filling data** are the families of official charts of cusps with pairwise disjoint images. The
slope of a cusp is the first translation. -/
theorem exists_fillingData_iff {ι : Type} {w v : ι → ℂ}
    {e : ι → UnitAddCircle × UnitAddCircle × Ici (1 : ℝ) → X} :
    (∃ D : S.FillingData ι, ∀ i, (D.chart i).w = w i ∧ (D.chart i).v = v i ∧
      (D.chart i).E ∘ torusRay = e i) ↔
      (∀ i, IsTorusCuspChart S (w i) (v i) (e i)) ∧
        Pairwise (Function.onFun Disjoint fun i => range (e i)) := by
  have hr : ∀ C : S.CuspChart, range (C.E ∘ torusRay) = range C.E := fun C =>
    torusRay.surjective.range_comp C.E
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨fun i => exists_cuspChart_iff.1 ⟨_, hD i⟩, fun i j hij => ?_⟩
    rw [Function.onFun, ← (hD i).2.2, ← (hD j).2.2, hr, hr]
    exact D.disjoint hij
  · rintro ⟨h, hd⟩
    choose C hC using fun i => exists_cuspChart_iff.2 (h i)
    refine ⟨⟨C, fun i j hij => ?_⟩, hC⟩
    rw [Function.onFun, ← hr, ← hr, (hC i).2.2, (hC j).2.2]
    exact hd hij

end Published3.Links.FillingData
