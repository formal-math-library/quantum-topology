/-
The diagonal loop of a map from the torus.
-/
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopValue

/-!
# The diagonal loop of a map from the torus

A continuous map `T` from the torus `Circle × Circle` to a space `X` gives three free loops of
`X`: the two coordinate circles `z ↦ T (z, 1)` and `z ↦ T (1, z)`, and the diagonal
`z ↦ T (z, z)`.  In the fundamental group of the torus the class of the diagonal is the product
of the classes of the coordinate circles, so a homomorphism from the fundamental group of `X` to
a commutative group takes on the diagonal the product of its values on the two circles.

* `FundamentalGroup.RepresentsLoop.map_torus_diagonal`: the value of a homomorphism to a
  commutative group on the diagonal loop of a map from the torus.
* `FundamentalGroup.RepresentsLoop.map_comp_sq`: its value on a loop run twice is the square of
  its value on the loop.
-/

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- **The diagonal of a torus.**  Let `T` be a continuous map from the torus to `X` and `ξ` a
homomorphism from the fundamental group of `X` to a commutative group.  The value of `ξ` on an
element representing the diagonal loop `z ↦ T (z, z)` is the product of its values on elements
representing the coordinate loops `z ↦ T (z, 1)` and `z ↦ T (1, z)`. -/
theorem RepresentsLoop.map_torus_diagonal {A : Type*} [CommGroup A] {x₀ : X}
    (ξ : FundamentalGroup X x₀ →* A) (T : C(Circle × Circle, X))
    {g₁ g₂ g₃ : FundamentalGroup X x₀}
    (h₁ : RepresentsLoop g₁ (T.comp ⟨fun z : Circle => (z, (1 : Circle)), by fun_prop⟩))
    (h₂ : RepresentsLoop g₂ (T.comp ⟨fun z : Circle => ((1 : Circle), z), by fun_prop⟩))
    (h₃ : RepresentsLoop g₃ (T.comp ⟨fun z : Circle => (z, z), by fun_prop⟩)) :
    ξ g₃ = ξ g₁ * ξ g₂ := by
  obtain ⟨a, ha1, ha2⟩ := Torus.exists_winding_eq ((1 : Circle), (1 : Circle)) 1 0
  obtain ⟨b, hb1, hb2⟩ := Torus.exists_winding_eq ((1 : Circle), (1 : Circle)) 0 1
  have hA : RepresentsLoop a
      ⟨fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)), Torus.continuous_slopeMap 1 0⟩ := by
    rw [Torus.representsLoop_iff, Torus.loopClass_slopeMap]
    exact ⟨ha1, ha2⟩
  have hB : RepresentsLoop b
      ⟨fun z : Circle => (z ^ (0 : ℤ), z ^ (1 : ℤ)), Torus.continuous_slopeMap 0 1⟩ := by
    rw [Torus.representsLoop_iff, Torus.loopClass_slopeMap]
    exact ⟨hb1, hb2⟩
  have hAB : RepresentsLoop (a * b)
      ⟨fun z : Circle => (z ^ (1 : ℤ), z ^ (1 : ℤ)), Torus.continuous_slopeMap 1 1⟩ := by
    rw [Torus.representsLoop_iff, Torus.loopClass_slopeMap, map_mul, map_mul]
    refine ⟨?_, ?_⟩
    · refine (map_mul (Circle.fundamentalGroupEquiv (1 : Circle)) _ _).trans ?_
      exact (congrArg₂ (· * ·) ha1 hb1).trans rfl
    · refine (map_mul (Circle.fundamentalGroupEquiv (1 : Circle)) _ _).trans ?_
      exact (congrArg₂ (· * ·) ha2 hb2).trans rfl
  obtain ⟨q⟩ := h₁.joined
  let ξ' : FundamentalGroup X (T ((1 : Circle), (1 : Circle))) →* A :=
    ξ.comp (fundamentalGroupMulEquivOfPath q).symm.toMonoidHom
  have key : ∀ {g : FundamentalGroup X x₀}
      {c : FundamentalGroup (Circle × Circle) ((1 : Circle), (1 : Circle))}
      {γ γ' : C(Circle, Circle × Circle)}, RepresentsLoop g (T.comp γ) → RepresentsLoop c γ' →
      γ' = γ → ξ g = ξ' (FundamentalGroup.map T ((1 : Circle), (1 : Circle)) c) := by
    intro g c γ γ' hg hc hγ
    subst hγ
    have h1 : RepresentsLoop (fundamentalGroupMulEquivOfPath q g) (T.comp γ') :=
      (representsLoop_mulEquivOfPath_iff q).2 hg
    have h2 := RepresentsLoop.map_eq ξ' h1 (hc.map T)
    rw [← h2]
    change ξ g = ξ ((fundamentalGroupMulEquivOfPath q).symm (fundamentalGroupMulEquivOfPath q g))
    rw [MulEquiv.symm_apply_apply]
  rw [key h₃ hAB (by ext z <;> simp), key h₁ hA (by ext z <;> simp),
    key h₂ hB (by ext z <;> simp), map_mul, map_mul]

/-- **A loop run twice.**  Let `ξ` be a homomorphism from the fundamental group of `X` to a
commutative group.  Its value on an element representing the loop `z ↦ γ (z * z)`, the loop `γ`
run twice, is the square of its value on an element representing `γ`. -/
theorem RepresentsLoop.map_comp_sq {A : Type*} [CommGroup A] {x₀ : X}
    (ξ : FundamentalGroup X x₀ →* A) (γ : C(Circle, X)) {g g₂ : FundamentalGroup X x₀}
    (h : RepresentsLoop g γ)
    (h₂ : RepresentsLoop g₂ (γ.comp ⟨fun z : Circle => z * z, by fun_prop⟩)) :
    ξ g₂ = ξ g * ξ g := by
  let T : C(Circle × Circle, X) := γ.comp ⟨fun x : Circle × Circle => x.1 * x.2, by fun_prop⟩
  have e1 : T.comp ⟨fun z : Circle => (z, (1 : Circle)), by fun_prop⟩ = γ := by
    ext1 z
    change γ (z * 1) = γ z
    rw [mul_one]
  have e2 : T.comp ⟨fun z : Circle => ((1 : Circle), z), by fun_prop⟩ = γ := by
    ext1 z
    change γ (1 * z) = γ z
    rw [one_mul]
  have h1 : RepresentsLoop g (T.comp ⟨fun z : Circle => (z, (1 : Circle)), by fun_prop⟩) := by
    rw [e1]
    exact h
  have h2 : RepresentsLoop g (T.comp ⟨fun z : Circle => ((1 : Circle), z), by fun_prop⟩) := by
    rw [e2]
    exact h
  exact RepresentsLoop.map_torus_diagonal ξ T h1 h2 h₂

end FundamentalGroup
