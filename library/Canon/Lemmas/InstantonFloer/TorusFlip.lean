/-
The flip of the flat three-torus is not homotopic to the identity.
-/
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.InstantonFloer.TorusAxis

/-!
# The flip of the flat three-torus

* `InstantonFloer.TorusAxis.flip`: the map `(θ₀, θ₁, θ₂) ↦ (-θ₀, -θ₁, θ₂)` of the flat
  three-torus.
* `InstantonFloer.TorusAxis.flip_flip`, `InstantonFloer.TorusAxis.continuous_flip`: it is a
  continuous involution.
* `InstantonFloer.TorusAxis.not_exists_periodic_homotopy_coe_neg`: no homotopy of loops of the
  circle `ℝ / ℤ` joins the identity to the inversion.
* `InstantonFloer.TorusAxis.firstCircle`: the first coordinate circle `s ↦ (s, 0, 0)`.
* `InstantonFloer.TorusAxis.not_exists_homotopy_flip`: the flip is not homotopic to the identity.
-/

open Set
open Manifold (FlatTorus)

noncomputable section

namespace InstantonFloer.TorusAxis

/-- The flip `(θ₀, θ₁, θ₂) ↦ (-θ₀, -θ₁, θ₂)` of the flat three-torus. -/
def flip (q : FlatTorus 3) : FlatTorus 3 :=
  fun i => if i = 2 then q i else -q i

/-- The flip keeps the third coordinate. -/
theorem flip_apply_two (q : FlatTorus 3) : flip q 2 = q 2 :=
  if_pos rfl

/-- The flip negates the first two coordinates. -/
theorem flip_apply_of_ne (q : FlatTorus 3) {i : Fin 3} (hi : i ≠ 2) : flip q i = -q i :=
  if_neg hi

/-- The flip is an involution. -/
theorem flip_flip (q : FlatTorus 3) : flip (flip q) = q := by
  funext i
  by_cases hi : i = 2
  · subst hi
    rw [flip_apply_two, flip_apply_two]
  · rw [flip_apply_of_ne _ hi, flip_apply_of_ne _ hi, neg_neg]

/-- The flip is continuous. -/
theorem continuous_flip : Continuous flip := by
  have h : Continuous fun q : Fin 3 → AddCircle (1 : ℝ) =>
      fun i : Fin 3 => if i = 2 then q i else -q i :=
    continuous_pi fun i =>
      continuous_if_const _ (fun _ => continuous_apply i) fun _ => (continuous_apply i).neg
  exact h

/-- A real number whose class in the circle `ℝ / ℤ` is zero is an integer. -/
theorem mem_zmultiples_one_of_coe_eq_zero {x : ℝ} (hx : (x : AddCircle (1 : ℝ)) = 0) :
    x ∈ (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) :=
  AddSubgroup.mem_zmultiples_iff.2 ((AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hx)

/-- **The identity and the inversion of the circle `ℝ / ℤ` are not homotopic.**  There is no
continuous family `G (·, t)`, `0 ≤ t ≤ 1`, of loops `ℝ → ℝ / ℤ` of period `1` from `s ↦ s` to
`s ↦ -s`: the lift of the family to `ℝ` which starts at the identity changes by the same
integer over a period for all `t`, and this integer is the degree `1` at `t = 0` and the degree
`-1` at `t = 1`. -/
theorem not_exists_periodic_homotopy_coe_neg :
    ¬ ∃ G : ℝ × Icc (0 : ℝ) 1 → AddCircle (1 : ℝ), Continuous G ∧
      (∀ s t, G (s + 1, t) = G (s, t)) ∧ (∀ s, G (s, ⊥) = (s : AddCircle (1 : ℝ))) ∧
        ∀ s, G (s, ⊤) = -(s : AddCircle (1 : ℝ)) := by
  rintro ⟨G, hG, hper, h0, h1⟩
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  let H' : C(unitInterval × ℝ, AddCircle (1 : ℝ)) :=
    ⟨fun z => G (z.2, z.1), hG.comp (continuous_snd.prodMk continuous_fst)⟩
  have H_0 : ∀ a, H' (0, a) = ((ContinuousMap.id ℝ a : ℝ) : AddCircle (1 : ℝ)) := fun a => h0 a
  have hL : ∀ t s, ((cov.liftHomotopy H' (ContinuousMap.id ℝ) H_0 (t, s) : ℝ) :
      AddCircle (1 : ℝ)) = G (s, t) := fun t s =>
    congrFun (cov.liftHomotopy_lifts H' (ContinuousMap.id ℝ) H_0) (t, s)
  have hL0 : ∀ s, cov.liftHomotopy H' (ContinuousMap.id ℝ) H_0 (0, s) = s := fun s =>
    cov.liftHomotopy_zero H' (ContinuousMap.id ℝ) H_0 s
  set L := cov.liftHomotopy H' (ContinuousMap.id ℝ) H_0 with hLdef
  have hT : IsDiscrete (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) :=
    isDiscrete_iff_discreteTopology.2
      (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (1 : ℝ))))
  -- the change of the lift over a period does not depend on `t`
  have hD : L (0, 1) - L (0, 0) = L (1, 1) - L (1, 0) := by
    refine isPreconnected_univ.constant_of_mapsTo hT
      (f := fun t : unitInterval => L (t, 1) - L (t, 0)) ?_ ?_ (mem_univ 0) (mem_univ 1)
    · exact ((L.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (L.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
    · intro t _
      refine mem_zmultiples_one_of_coe_eq_zero ?_
      rw [AddCircle.coe_sub, hL, hL, ← hper 0 t, zero_add, sub_self]
  -- at `t = 1` the lift is `s ↦ -s` up to a constant
  have hE : L (1, 0) + 0 = L (1, 1) + 1 := by
    refine isPreconnected_univ.constant_of_mapsTo hT (f := fun s : ℝ => L (1, s) + s) ?_ ?_
      (mem_univ 0) (mem_univ 1)
    · exact ((L.continuous.comp (continuous_const.prodMk continuous_id)).add
        continuous_id).continuousOn
    · intro s _
      refine mem_zmultiples_one_of_coe_eq_zero ?_
      rw [AddCircle.coe_add, hL]
      exact (congrArg (· + (s : AddCircle (1 : ℝ))) (h1 s)).trans (neg_add_cancel _)
  rw [hL0, hL0] at hD
  linarith

/-- The first coordinate circle `s ↦ (s, 0, 0)` of the flat three-torus, as a loop of period
`1`. -/
def firstCircle (s : ℝ) : FlatTorus 3 :=
  fun i => if i = 0 then (s : AddCircle (1 : ℝ)) else 0

/-- The first coordinate of the point `s` of the first coordinate circle is the class of `s`. -/
theorem firstCircle_apply_zero (s : ℝ) : firstCircle s 0 = (s : AddCircle (1 : ℝ)) :=
  if_pos rfl

/-- The first coordinate circle has period `1`. -/
theorem firstCircle_add_one (s : ℝ) : firstCircle (s + 1) = firstCircle s := by
  funext i
  by_cases hi : i = 0
  · simp only [firstCircle, if_pos hi, AddCircle.coe_add_period]
  · simp only [firstCircle, if_neg hi]

/-- The first coordinate circle is continuous. -/
theorem continuous_firstCircle : Continuous firstCircle := by
  have h : Continuous fun s : ℝ =>
      fun i : Fin 3 => if i = 0 then (s : AddCircle (1 : ℝ)) else 0 :=
    continuous_pi fun i =>
      continuous_if_const _ (fun _ => AddCircle.continuous_mk' 1) fun _ => continuous_const
  exact h

/-- **The flip of the flat three-torus is not homotopic to the identity.**  Along the first
coordinate circle, followed by the first coordinate, a homotopy would join the identity of the
circle to its inversion, which have the degrees `1` and `-1`. -/
theorem not_exists_homotopy_flip :
    ¬ ∃ H : FlatTorus 3 × Icc (0 : ℝ) 1 → FlatTorus 3, Continuous H ∧ (∀ q, H (q, ⊥) = q) ∧
      ∀ q, H (q, ⊤) = flip q := by
  rintro ⟨H, hH, h0, h1⟩
  refine not_exists_periodic_homotopy_coe_neg
    ⟨fun z => H (firstCircle z.1, z.2) 0, ?_, fun s t => ?_, fun s => ?_, fun s => ?_⟩
  · have h : Continuous fun q : Fin 3 → AddCircle (1 : ℝ) => q 0 := continuous_apply 0
    exact Continuous.comp (Y := FlatTorus 3) h
      (hH.comp ((continuous_firstCircle.comp continuous_fst).prodMk continuous_snd))
  · show H (firstCircle (s + 1), t) 0 = H (firstCircle s, t) 0
    rw [firstCircle_add_one]
  · show H (firstCircle s, ⊥) 0 = (s : AddCircle (1 : ℝ))
    rw [h0, firstCircle_apply_zero]
  · show H (firstCircle s, ⊤) 0 = -(s : AddCircle (1 : ℝ))
    rw [h1, flip_apply_of_ne (firstCircle s) (i := 0) (by decide), firstCircle_apply_zero]

end InstantonFloer.TorusAxis
