/-
Continuous maps of the torus and the periods of its first cohomology.
-/
import Canon.Lemmas.Manifold.TorusFirstCohomology
import Mathlib.NumberTheory.Real.Irrational

/-!
# Continuous maps of the torus and periods

A continuous map of the torus `ℝ² / ℤ²` which keeps the origin carries the two sides of the unit
square to loops, each of them a combination of the two sides with integer coefficients.  So the
periods of a pulled back class are integer combinations of the periods of the class, and a line of
the first real cohomology with an irrational slope is never the pull-back of a coordinate line.

## Main results

* `FurtherTheory.exists_periods_map`: the periods of a pulled back class.
* `FurtherTheory.map_span_windingClassOne_ne`: lines of irrational slope.
-/

open AlgebraicTopology Manifold Manifold.FlatTorus

noncomputable section

namespace FurtherTheory

/-- The value of a class of the torus on a loop at the origin is an integer combination of its
values on the two sides of the unit square. -/
theorem exists_apply_eq (R : Type*) [CommRing R] {b : TorusCup.Torus} (hb : b = TorusCup.base)
    (p : Additive (FundamentalGroup TorusCup.Torus b)) :
    ∃ m n : ℤ, ∀ w, singularCohomologyOneEquivHom R TorusCup.Torus R b w p =
      m • singularCohomologyOneEquivHom R TorusCup.Torus R TorusCup.base w TorusCup.loopOne +
        n • singularCohomologyOneEquivHom R TorusCup.Torus R TorusCup.base w TorusCup.loopTwo := by
  subst hb
  refine ⟨TorusCup.windOne p, TorusCup.windTwo p, fun w => ?_⟩
  conv_lhs => rw [TorusCup.eq_zsmul_loopOne_add_zsmul_loopTwo p]
  rw [map_add, map_zsmul, map_zsmul]

/-- The periods of the pull-back of a class of the torus along a continuous map that keeps the
origin are combinations of the periods of the class with integer coefficients that depend only on
the map. -/
theorem exists_periods_map (R : Type*) [CommRing R] (f : C(FlatTorus 2, FlatTorus 2))
    (hf : f 0 = 0) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ∀ v : singularCohomologyB R (FlatTorus 2) R 1,
      periodOne R (singularCohomologyB.map R R 1 f v) =
          M 0 0 • periodOne R v + M 1 0 • periodTwo R v ∧
        periodTwo R (singularCohomologyB.map R R 1 f v) =
          M 0 1 • periodOne R v + M 1 1 • periodTwo R v := by
  let g : C(TorusCup.Torus, TorusCup.Torus) := toProd.comp (f.comp ofProd)
  have h0 : ofProd TorusCup.base = (0 : FlatTorus 2) := by
    refine funext fun i => ?_
    fin_cases i <;> rfl
  have hg : g TorusCup.base = TorusCup.base := by
    change toProd (f (ofProd TorusCup.base)) = _
    rw [h0, hf]
    rfl
  have hcomp : ofProd.comp g = f.comp ofProd := by
    change (ofProd.comp toProd).comp (f.comp ofProd) = _
    rw [ofProd_comp_toProd]
    rfl
  have key : ∀ p : Additive (FundamentalGroup TorusCup.Torus TorusCup.base), ∃ m n : ℤ, ∀ v,
      singularCohomologyOneEquivHom R TorusCup.Torus R TorusCup.base
          (singularCohomologyB.map R R 1 ofProd (singularCohomologyB.map R R 1 f v)) p =
        m • periodOne R v + n • periodTwo R v := by
    intro p
    obtain ⟨m, n, h⟩ := exists_apply_eq R hg
      (MonoidHom.toAdditive (FundamentalGroup.map g TorusCup.base) p)
    refine ⟨m, n, fun v => ?_⟩
    have e : singularCohomologyB.map R R 1 ofProd (singularCohomologyB.map R R 1 f v) =
        singularCohomologyB.map R R 1 g (singularCohomologyB.map R R 1 ofProd v) := by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← hcomp,
        singularCohomologyB.map_comp, LinearMap.comp_apply]
    rw [e, singularCohomologyOneEquivHom_map, AddMonoidHom.comp_apply, h]
    rfl
  obtain ⟨m, n, h⟩ := key TorusCup.loopOne
  obtain ⟨m', n', h'⟩ := key TorusCup.loopTwo
  exact ⟨!![m, m'; n, n'], fun v => ⟨h v, h' v⟩⟩

/-- No continuous map of the torus that keeps the origin pulls the line of the first winding class
back to a line of irrational slope. -/
theorem map_span_windingClassOne_ne (f : C(FlatTorus 2, FlatTorus 2)) (hf : f 0 = 0) {s : ℝ}
    (hs : Irrational s) :
    (Submodule.span ℝ {windingClassOne ℝ}).map (singularCohomologyB.map ℝ ℝ 1 f) ≠
      Submodule.span ℝ {windingClassOne ℝ + s • windingClassTwo ℝ} := by
  intro h
  obtain ⟨M, hM⟩ := exists_periods_map ℝ f hf
  obtain ⟨v, hv, he⟩ : windingClassOne ℝ + s • windingClassTwo ℝ ∈
      (Submodule.span ℝ {windingClassOne ℝ}).map (singularCohomologyB.map ℝ ℝ 1 f) := by
    rw [h]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have h1 := (hM (c • windingClassOne ℝ)).1
  have h2 := (hM (c • windingClassOne ℝ)).2
  rw [he] at h1 h2
  simp only [map_add, map_smul, periodOne_windingClassOne, periodOne_windingClassTwo,
    periodTwo_windingClassOne, periodTwo_windingClassTwo, smul_eq_mul, zsmul_eq_mul, mul_one,
    mul_zero, add_zero, zero_add] at h1 h2
  have hc : (M 0 0 : ℝ) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h1
    exact one_ne_zero h1
  refine hs ⟨(M 0 1 : ℚ) / M 0 0, ?_⟩
  push_cast
  rw [div_eq_iff hc, h2, mul_assoc, mul_comm c, ← h1, mul_one]

end FurtherTheory

end
