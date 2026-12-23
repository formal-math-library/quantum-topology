/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SingularCohomology.One

/-!
# Values of one-cocycles on loops

A singular one-cocycle has equal values on loops that are freely homotopic, and on a loop of a
product the sum of its values on the two coordinates.

## Main results

* `Supplements.map_arc_eq_of_loops`: free homotopies of loops.
* `Supplements.map_arc_prod_eq_zero`: a cocycle of a product that vanishes on loops in the axes.
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial SingularCochain SingularSimplex

noncomputable section

namespace Supplements

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {A : Type*} [AddCommGroup A]

/-- The singular simplex of a map of the interval. -/
def arc (f : C(unitInterval, X)) : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  ofPath ⟨f, rfl, rfl⟩

/-- The simplex of the image of a map of the interval. -/
theorem map_arc (g : C(X, Y)) (f : C(unitInterval, X)) :
    (TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋1⦌) (arc f) = arc (g.comp f) :=
  toSSet_map_ofPath g _

/-- The simplex of a path. -/
theorem arc_toContinuousMap {a b : X} (γ : Path a b) : arc γ.toContinuousMap = ofPath γ :=
  ext_toMap fun z => by
    rw [arc, toMap_ofPath, toMap_ofPath]
    rfl

variable {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A} (hφ : φ ∈ oneCocycles X A)
include hφ

/-- A cocycle vanishes on constant maps. -/
theorem map_arc_const (a : X) : φ (arc (ContinuousMap.const _ a)) = 0 :=
  map_ofPath_refl hφ a

/-- The value on the diagonal of a square is the sum of those on two successive sides. -/
theorem map_arc_diagonal (F : C(unitInterval × unitInterval, X)) :
    φ (arc ⟨fun t => F (t, t), by fun_prop⟩) =
      φ (arc ⟨fun t => F (t, 0), by fun_prop⟩) + φ (arc ⟨fun t => F (1, t), by fun_prop⟩) := by
  let g : C(ℝ × ℝ, X) := F.comp (clampI.prodMap clampI)
  have hg : ∀ a b : ℝ, g (a, b) = F (clampI a, clampI b) := fun _ _ => rfl
  have h := map_seg_add hφ g (0, 0) (1, 0) (1, 1)
  rwa [seg_eq_ofPath g _ _ (⟨⟨fun t => F (t, t), by fun_prop⟩, rfl, rfl⟩ : Path _ _) fun t => by
      simp [hg, clampI_coe],
    seg_eq_ofPath g _ _ (⟨⟨fun t => F (t, 0), by fun_prop⟩, rfl, rfl⟩ : Path _ _) fun t => by
      simp [hg, clampI_coe, clampI_zero],
    seg_eq_ofPath g _ _ (⟨⟨fun t => F (1, t), by fun_prop⟩, rfl, rfl⟩ : Path _ _) fun t => by
      simp [hg, clampI_coe, clampI_one]] at h

/-- **A cocycle has equal values on freely homotopic loops.** -/
theorem map_arc_eq_of_loops (F : C(unitInterval × unitInterval, X))
    (hF : ∀ t, F (0, t) = F (1, t)) :
    φ (arc ⟨fun t => F (t, 0), by fun_prop⟩) = φ (arc ⟨fun t => F (t, 1), by fun_prop⟩) := by
  have h₁ := map_arc_diagonal hφ F
  have h₂ := map_arc_diagonal hφ (F.comp ⟨Prod.swap, continuous_swap⟩)
  have h₃ : (⟨fun t => F (0, t), by fun_prop⟩ : C(unitInterval, X)) =
      ⟨fun t => F (1, t), by fun_prop⟩ := ContinuousMap.ext hF
  have h₄ := h₁.symm.trans h₂
  change _ + _ = φ (arc ⟨fun t => F (0, t), by fun_prop⟩) + φ (arc ⟨fun t => F (t, 1), by fun_prop⟩)
    at h₄
  rw [h₃, add_comm] at h₄
  exact add_left_cancel h₄

omit hφ

/-- **A cocycle of a product that vanishes on the loops in two axes** vanishes on all loops. -/
theorem map_arc_prod_eq_zero [PathConnectedSpace X] [PathConnectedSpace Y]
    {φ : (TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋1⦌ → A} (hφ : φ ∈ oneCocycles (X × Y) A)
    {x₀ : X} {y₀ : Y} (h₁ : ∀ f : C(unitInterval, X), φ (arc (f.prodMk (.const _ y₀))) = 0)
    (h₂ : ∀ g : C(unitInterval, Y), φ (arc ((ContinuousMap.const _ x₀).prodMk g)) = 0)
    (f : C(unitInterval, X)) (g : C(unitInterval, Y)) (hf : f 0 = f 1) (hg : g 0 = g 1) :
    φ (arc (f.prodMk g)) = 0 := by
  let γ := PathConnectedSpace.somePath (g 0) y₀
  let δ := PathConnectedSpace.somePath (f 1) x₀
  have e := map_arc_diagonal hφ (⟨fun z => (f z.1, g z.2), by fun_prop⟩ :
    C(unitInterval × unitInterval, X × Y))
  have e₁ := map_arc_eq_of_loops hφ (⟨fun z => (f z.1, γ z.2), by fun_prop⟩ :
    C(unitInterval × unitInterval, X × Y)) fun t => Prod.ext hf rfl
  have e₂ := map_arc_eq_of_loops hφ (⟨fun z => (δ z.2, g z.1), by fun_prop⟩ :
    C(unitInterval × unitInterval, X × Y)) fun t => Prod.ext rfl hg
  refine e.trans ?_
  have e₃ : (⟨fun t => (f t, g 0), by fun_prop⟩ : C(unitInterval, X × Y)) =
      ⟨fun t => (f t, γ 0), by fun_prop⟩ := ContinuousMap.ext fun t => by simp [γ.source]
  have e₄ : (⟨fun t => (f 1, g t), by fun_prop⟩ : C(unitInterval, X × Y)) =
      ⟨fun t => (δ 0, g t), by fun_prop⟩ := ContinuousMap.ext fun t => by simp [δ.source]
  have e₅ : (⟨fun t => (f t, γ 1), by fun_prop⟩ : C(unitInterval, X × Y)) =
      f.prodMk (.const _ y₀) := ContinuousMap.ext fun t => by simp [γ.target]
  have e₆ : (⟨fun t => (δ 1, g t), by fun_prop⟩ : C(unitInterval, X × Y)) =
      (ContinuousMap.const _ x₀).prodMk g := ContinuousMap.ext fun t => by simp [δ.target]
  have h₃ := h₁ f
  have h₄ := h₂ g
  rw [← e₅] at h₃
  rw [← e₆] at h₄
  refine (congrArg₂ (fun a b => φ (arc a) + φ (arc b)) e₃ e₄).trans ?_
  exact (congrArg₂ (· + ·) (e₁.trans h₃) (e₂.trans h₄)).trans (add_zero 0)

end Supplements
