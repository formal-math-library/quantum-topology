import Canon.Lemmas.Lie.ReductiveDecomposition
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The splitting of a reductive Lie algebra

A reductive Lie algebra is the product of its centre and of its derived algebra. The projection to
the derived algebra keeps brackets and the Killing form, and coordinates on the centre complete the
Killing form to a nondegenerate one.

## Main definition

* `LieAlgebra.IsCentralSplitting`: a quotient that is split off by functionals.

## Main results

* `LieAlgebra.exists_isCentralSplitting`.
-/

open Module LinearMap.BilinForm

namespace LieAlgebra

/-- A quotient `π` of a Lie algebra is a factor with section `ι`, and the functionals `χ` are
coordinates on the other factor, which is central. -/
structure IsCentralSplitting {k g s κ : Type*} [Field k] [LieRing g] [LieAlgebra k g] [LieRing s]
    [LieAlgebra k s] [Fintype κ] (π : g →ₗ⁅k⁆ s) (ι : s →ₗ[k] g) (χ : κ → Dual k g) : Prop where
  /-- The quotient of the section. -/
  apply_section : ∀ x, π (ι x) = x
  /-- The section is equivariant. -/
  section_lie : ∀ x y : g, ι (π ⁅x, y⁆) = ⁅x, ι (π y)⁆
  /-- The functionals vanish on the section. -/
  functional_section : ∀ l x, χ l (ι x) = 0
  /-- The functionals vanish on brackets. -/
  functional_lie : ∀ l (x y : g), χ l ⁅x, y⁆ = 0
  /-- The quotient keeps the Killing form. -/
  killingForm_apply : ∀ x y, killingForm k s (π x) (π y) = killingForm k g x y
  /-- The functionals complete the Killing form. -/
  nondegenerate : (killingForm k g + ∑ l, linMulLin (χ l) (χ l)).Nondegenerate

variable {k g : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g] [FiniteDimensional k g]

/-- **A reductive Lie algebra** splits into its derived algebra and its centre. -/
theorem exists_isCentralSplitting (h : radical k g = center k g) :
    ∃ (π : g →ₗ⁅k⁆ derivedSeries k g 1) (χ : Fin (finrank k (center k g)) → Dual k g),
      IsCentralSplitting π (derivedSeries k g 1).toSubmodule.subtype χ := by
  have hc := LieSubmodule.isCompl_toSubmodule.2
    (isCompl_center_derivedSeries_of_radical_eq_center h).symm
  let p : g →ₗ[k] derivedSeries k g 1 := Submodule.projectionOnto _ _ hc
  let q : g →ₗ[k] center k g := Submodule.projectionOnto _ _ hc.symm
  let e := finBasis k (center k g)
  have hp (s : derivedSeries k g 1) : p s = s := Submodule.projectionOnto_apply_left hc s
  have hq (s : center k g) : q s = s := Submodule.projectionOnto_apply_left hc.symm s
  have hq' (s : derivedSeries k g 1) : q s = 0 := Submodule.projectionOnto_apply_right hc.symm s
  have hpq (x : g) : (p x : g) + q x = x := Submodule.projection_add_projection_eq_self hc x
  have hlie (x y : g) : ⁅x, (p y : g)⁆ = ⁅x, y⁆ := by
    conv_rhs =>
      rw [← hpq y, lie_add, (LieModule.mem_maxTrivSubmodule k g g _).1 (q y).2 x, add_zero]
  have hlie' (x y : g) : ⁅(p x : g), y⁆ = ⁅x, y⁆ := by
    rw [← lie_skew, hlie, lie_skew]
  have had (x : g) : ad k g (p x) = ad k g x := LinearMap.ext (hlie' x)
  have hmem (x y : g) : p ⁅x, y⁆ = ⁅p x, p y⁆ := by
    rw [← hlie, ← hlie']
    exact hp ⁅p x, p y⁆
  have hκ (x y : g) : killingForm k (derivedSeries k g 1) (p x) (p y) = killingForm k g x y := by
    rw [LieIdeal.killingForm_eq]
    change killingForm k g (p x) (p y) = _
    rw [killingForm_apply_apply, had, had, killingForm_apply_apply]
  have := hasTrivialRadical_derivedSeries_of_radical_eq_center h
  exact
    ⟨{ toLinearMap := p, map_lie' := fun {x y} ↦ hmem x y }, fun l ↦ e.coord l ∘ₗ q,
      { apply_section := hp
        section_lie := fun x y ↦ (congrArg Subtype.val (hmem x y)).trans (hlie' x (p y))
        functional_section := fun l x ↦ (congrArg (e.coord l) (hq' x)).trans (map_zero _)
        functional_lie := fun l x y ↦ by
          have h1 : q ⁅x, y⁆ = 0 := by
            rw [← hlie, ← hlie']
            exact hq' ⁅p x, p y⁆
          rw [LinearMap.comp_apply, h1, map_zero]
        killingForm_apply := hκ
        nondegenerate := nondegenerate_iff_ker_eq_bot.2 (LinearMap.ker_eq_bot'.2 fun x hx ↦ by
          have hB (y) : killingForm k g x y + ∑ l, e.coord l (q x) * e.coord l (q y) = 0 := by
            simpa only [LinearMap.add_apply, LinearMap.sum_apply, linMulLin_apply,
              LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun hx y
          have h1 : p x = 0 :=
            (IsKilling.killingForm_nondegenerate k (derivedSeries k g 1)).1 _ fun s ↦ by
              have h2 := hB s
              simp only [hq', map_zero, mul_zero, Finset.sum_const_zero, add_zero] at h2
              rw [← hp s, hκ, h2]
          have h2 : q x = 0 := e.repr.injective (Finsupp.ext fun l ↦ by
            have h3 := hB (e l)
            rw [← hκ, h1, hq] at h3
            simpa [Finsupp.single_apply] using h3)
          rw [← hpq x, h1, h2, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, add_zero]) }⟩

end LieAlgebra
