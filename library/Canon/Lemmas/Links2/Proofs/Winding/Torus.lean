import Canon.Lemmas.Links2.Winding.Square
import Canon.Lemmas.Topology.TorusWinding

/-!
# Winding numbers of squares in the torus: the notions of the proofs and the official ones

`TorusWinding.dAng` is the change of angle along a path in the circle, given as a function on the
unit interval, and `TorusWinding.W` adds up the changes of angle of the direction of a plane vector
field along the four sides of the unit square. The official notions are
`Published2.Winding.angleChange` and `Published2.Winding.squareIndex`.

## Main results

* `Published2.Links.TorusWinding.dAng_eq_angleChange`: the two changes of angle agree for every
  continuous path in the circle.
* `Published2.Links.TorusWinding.w_eq_squareIndex`: for every vector field that is continuous and
  has no zeros on the boundary of the square, the number of the proofs is `2π` times the official
  one.
-/

open scoped Real unitInterval

namespace Published2.Links.TorusWinding

open _root_.TorusWinding

/-- For every continuous path in the circle, the change of angle of the proofs is the official one.
(For a function that is not continuous the first is `0` and the second is not defined.) -/
theorem dAng_eq_angleChange (γ : C(I, Circle)) : dAng γ = Winding.angleChange γ := by
  obtain ⟨θ, hθ⟩ := Winding.exists_angle γ
  rw [Winding.angleChange_eq_sub θ.continuous hθ, dAng_eq γ.continuous θ hθ]

/-- For every path in the plane that misses the origin, the change of angle of its direction in the
sense of the proofs is `2π` times the official winding number about the origin. -/
theorem dAng_nrm (γ : C(I, {z : ℂ // z ≠ 0})) :
    dAng (fun s => nrm (γ s)) = 2 * π * Winding.windingNumber 0 γ := by
  obtain ⟨θ, hθ⟩ := Winding.exists_polar γ
  have hγ : Continuous fun s => nrm (γ s) := continuous_nrm_comp (by fun_prop) fun s => (γ s).2
  rw [Winding.windingNumber_eq_of_polar θ.continuous hθ, dAng_eq hγ θ fun s => Subtype.ext ?_,
    mul_div_cancel₀ _ (by positivity)]
  rw [coe_nrm (γ s).2, Circle.coe_exp, eq_div_iff (by simpa using (γ s).2), mul_comm]
  simpa using (hθ s).symm

/-- Let `V` be a plane vector field on the unit square that is continuous and has no zeros on the
boundary, where it is written as `v`. Then the winding number of the proofs is `2π` times the
official index of `v`. -/
theorem w_eq_squareIndex (v : C(Cube.boundary (Fin 2), {z : ℂ // z ≠ 0})) (V : I × I → ℂ)
    (h : ∀ p : Cube.boundary (Fin 2), V (p.1 0, p.1 1) = v p) :
    W V = 2 * π * Winding.squareIndex v := by
  let γ₀ : C(I, {z : ℂ // z ≠ 0}) := v.comp ⟨fun t => ⟨![t, 0], 1, Or.inl rfl⟩, by fun_prop⟩
  let γ₁ : C(I, {z : ℂ // z ≠ 0}) := v.comp ⟨fun t => ⟨![1, t], 0, Or.inr rfl⟩, by fun_prop⟩
  let γ₂ : C(I, {z : ℂ // z ≠ 0}) := v.comp ⟨fun t => ⟨![t, 1], 1, Or.inr rfl⟩, by fun_prop⟩
  let γ₃ : C(I, {z : ℂ // z ≠ 0}) := v.comp ⟨fun t => ⟨![0, t], 0, Or.inl rfl⟩, by fun_prop⟩
  have key : ∀ γ : C(I, {z : ℂ // z ≠ 0}), Continuous fun s => nrm (γ s) := fun γ =>
    continuous_nrm_comp (by fun_prop) fun s => (γ s).2
  have e₀ : (fun s => nrm (V (sideB s))) = fun s => nrm (γ₀ s) := funext fun s =>
    congrArg nrm (h ⟨![s, 0], 1, Or.inl rfl⟩)
  have e₁ : (fun s => nrm (V (sideR s))) = fun s => nrm (γ₁ s) := funext fun s =>
    congrArg nrm (h ⟨![1, s], 0, Or.inr rfl⟩)
  have e₂ : (fun s => nrm (V (sideT s))) = fun s => nrm (γ₂ (σ s)) := funext fun s =>
    congrArg nrm (h ⟨![σ s, 1], 1, Or.inr rfl⟩)
  have e₃ : (fun s => nrm (V (sideL s))) = fun s => nrm (γ₃ (σ s)) := funext fun s =>
    congrArg nrm (h ⟨![0, σ s], 0, Or.inl rfl⟩)
  rw [W, e₀, e₁, e₂, e₃, dAng_symm (key γ₂), dAng_symm (key γ₃), dAng_nrm, dAng_nrm, dAng_nrm,
    dAng_nrm, Winding.squareIndex_eq_of_paths (γ₀ := γ₀) (γ₁ := γ₁) (γ₂ := γ₂) (γ₃ := γ₃)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl]
  ring

end Published2.Links.TorusWinding
