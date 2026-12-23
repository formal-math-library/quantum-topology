/-
Closed curves parametrised by the additive circle, and loops.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Closed curves and loops

A closed curve is a continuous map of the circle `ℝ/ℤ`.  The loop that goes round it once contracts
exactly when the closed curve is null-homotopic.

* `FundamentalGroup.nullhomotopic_iff_homotopic_refl`
* `FundamentalGroup.exists_closedCurve`: every loop goes once round a closed curve.
* `FundamentalGroup.eq_of_nullhomotopic`: lifts to the line of the image on the circle of a
  null-homotopic closed curve are closed.
* `FundamentalGroup.not_injective_of_piece`: a piece of a simple closed curve does not close up.
-/

open Set

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- A closed curve is null-homotopic exactly when the loop that goes round it once contracts. -/
theorem nullhomotopic_iff_homotopic_refl (β : C(AddCircle (1 : ℝ), X)) {x : X} (P : Path x x)
    (hP : ∀ u : unitInterval, P u = β (u : ℝ)) :
    β.Nullhomotopic ↔ P.Homotopic (Path.refl x) := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  have he : ∀ u : ℝ, e.symm (Circle.exp (2 * Real.pi * u)) = (u : AddCircle (1 : ℝ)) := fun u => by
    rw [e.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  set γ : C(Circle, X) := β.comp ⟨e.symm, e.symm.continuous⟩
  have hx : γ 1 = x := by
    have h1 := (hP 0).symm
    rw [P.source] at h1
    rw [← h1]
    exact congrArg β (by simpa using he 0)
  subst hx
  have hγ : circleLoop γ = P := by
    ext u
    exact (congrArg β (he u)).trans (hP u).symm
  rw [← hγ, circleLoop_homotopic_refl_iff]
  refine ⟨fun h => h.comp_left _, fun h => ?_⟩
  have h1 := h.comp_left ⟨e, e.continuous⟩
  convert h1 using 1
  ext u
  simp [γ]

/-- Every loop goes once round a closed curve. -/
theorem exists_closedCurve {x : X} (P : Path x x) :
    ∃ β : C(AddCircle (1 : ℝ), X), ∀ u : unitInterval, P u = β (u : ℝ) := by
  obtain ⟨γ, hγ⟩ := exists_circleMap P
  refine ⟨γ.comp ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩, fun u => ?_⟩
  rw [← hγ]
  have h : AddCircle.toCircle ((u : ℝ) : AddCircle (1 : ℝ)) = Circle.exp (2 * Real.pi * u) := by
    rw [AddCircle.toCircle_apply_mk, div_one]
  exact congrArg γ h.symm

/-- If a closed curve is null-homotopic, then a lift to the line of an image of it on the circle has
equal ends. -/
theorem eq_of_nullhomotopic {β : C(AddCircle (1 : ℝ), X)} (hβ : β.Nullhomotopic)
    (g : C(X, AddCircle (1 : ℝ))) (f : C(ℝ, ℝ))
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, g (β u) = (f u : AddCircle (1 : ℝ))) : f 0 = f 1 := by
  have h1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    simp [AddCircle.coe_period]
  let P : Path (g (β ((0 : ℝ) : AddCircle (1 : ℝ)))) (g (β ((0 : ℝ) : AddCircle (1 : ℝ)))) :=
    { toFun := fun u => g (β ((u : ℝ) : AddCircle (1 : ℝ)))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp only [Icc.coe_one, h1] }
  have hP := (nullhomotopic_iff_homotopic_refl (g.comp β) P fun _ => rfl).1 (hβ.comp_right g)
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have h0 : P.toContinuousMap 0 = ((f 0 : ℝ) : AddCircle (1 : ℝ)) :=
    P.source.trans (hf 0 ⟨le_rfl, zero_le_one⟩)
  have h0' : (Path.refl (g (β ((0 : ℝ) : AddCircle (1 : ℝ))))).toContinuousMap 0 =
      ((f 0 : ℝ) : AddCircle (1 : ℝ)) := hf 0 ⟨le_rfl, zero_le_one⟩
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hP (f 0) h0 h0'
  have hc : ContinuousMap.const unitInterval (f 0) = cov.liftPath
      (Path.refl (g (β ((0 : ℝ) : AddCircle (1 : ℝ))))).toContinuousMap (f 0) h0' :=
    (cov.eq_liftPath_iff' _).2 ⟨funext fun _ => (hf 0 ⟨le_rfl, zero_le_one⟩).symm, rfl⟩
  have hP' : (⟨fun u : unitInterval => f u, by fun_prop⟩ : C(unitInterval, ℝ)) =
      cov.liftPath P.toContinuousMap (f 0) h0 :=
    (cov.eq_liftPath_iff' _).2 ⟨funext fun u => (hf u u.2).symm, rfl⟩
  rw [← hP', ← hc] at key
  simpa using key.symm

/-- A closed curve of which a piece shorter than one turn closes up is not injective. -/
theorem not_injective_of_piece {α β : C(AddCircle (1 : ℝ), X)} {s t : ℝ} (hst : s < t)
    (hts : t < s + 1) (hβ : ∀ u ∈ Icc (0 : ℝ) 1,
      β u = α ((s + u * (t - s) : ℝ) : AddCircle (1 : ℝ))) : ¬ Function.Injective α := fun hα => by
  have h1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    simp [AddCircle.coe_period]
  have h2 := hβ 0 ⟨le_rfl, zero_le_one⟩
  have h3 := hβ 1 ⟨zero_le_one, le_rfl⟩
  rw [zero_mul, add_zero] at h2
  rw [h1, h2, one_mul, add_sub_cancel] at h3
  have h4 : ((t - s : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, hα h3, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h4
  rw [zsmul_eq_mul, mul_one] at hn
  have h5 : (0 : ℝ) < n := by rw [hn]; linarith
  have h6 : (n : ℝ) < 1 := by rw [hn]; linarith
  have h7 : 0 < n := by exact_mod_cast h5
  have h8 : n < 1 := by exact_mod_cast h6
  omega

end FundamentalGroup
