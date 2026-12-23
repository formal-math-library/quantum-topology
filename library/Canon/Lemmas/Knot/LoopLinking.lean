/-
The linking number of a closed curve with a continuous loop in its complement.
-/
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Linking with a continuous loop

Let `K` be a closed continuously differentiable curve of period `2π` in Euclidean 3-space.  The
solid angle under which `K` is seen is a map from the complement of `K` to a circle, so that a
continuous loop in the complement, a map of the circle, has a linking number with `K`: the
degree of the solid angle along the loop.

* `Knot.loopLinking`: the linking number of `K` with a continuous loop in its complement.
* `Knot.loopLinking_eq_of_homotopic`: it only depends on the free homotopy class of the loop.
* `Knot.loopLinking_comp`: running a loop along a self-map of the circle multiplies the linking
  number by the degree of the map.
* `Knot.loopLinking_eq_mul_of_lift`: the same for a loop which runs along another loop by a
  continuous function `θ` with `θ (s + 1) = θ s + d`.
* `Knot.loopLinking_mul_eq_linkingIntegral`: on a continuously differentiable loop the linking
  number is the Gauss linking integral divided by `4π`.
-/

open scoped unitInterval

noncomputable section

namespace Knot

variable {K : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The solid angle under which a closed curve `K` of period `2π` is seen from the points of its
complement, as a map to the unit circle: the solid angle `Ω`, which is defined modulo `4π`, is
sent to `exp (i Ω / 2)`. -/
def solidAngleCircle (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi)) :
    C(↥(Set.range K)ᶜ, Circle) where
  toFun x := AddCircle.toCircle (solidAngleMap hK hp x)
  continuous_toFun := AddCircle.continuous_toCircle.comp (solidAngleMap hK hp).continuous

/-- The linking number of a closed curve `K` of period `2π` with a continuous loop `ℓ` in the
complement of `K`: the degree of the solid angle of `K` along the loop. -/
def loopLinking (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi))
    (ℓ : C(Circle, ↥(Set.range K)ᶜ)) : ℤ :=
  Circle.degree ((solidAngleCircle hK hp).comp ℓ)

variable (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi))

/-- Freely homotopic loops in the complement of `K` have the same linking number with `K`. -/
theorem loopLinking_eq_of_homotopic {ℓ ℓ' : C(Circle, ↥(Set.range K)ᶜ)} (h : ℓ.Homotopic ℓ') :
    loopLinking hK hp ℓ = loopLinking hK hp ℓ' :=
  Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl (solidAngleCircle hK hp)).comp h)

/-- Running a loop along a self-map `u` of the circle multiplies its linking number with `K`
by the degree of `u`. -/
theorem loopLinking_comp (ℓ : C(Circle, ↥(Set.range K)ᶜ)) (u : C(Circle, Circle)) :
    loopLinking hK hp (ℓ.comp u) = loopLinking hK hp ℓ * Circle.degree u := by
  unfold loopLinking
  rw [← ContinuousMap.comp_assoc, Circle.degree_comp]

/-- Let the loop `ℓ` run along the loop `E` by a continuous function `θ` with
`θ (s + 1) = θ s + d`: `ℓ (exp (2πis)) = E (exp (2πi θ s))`.  Then the linking number of `ℓ` with
`K` is `d` times that of `E`. -/
theorem loopLinking_eq_mul_of_lift (ℓ E : C(Circle, ↥(Set.range K)ᶜ)) {θ : ℝ → ℝ}
    (hθ : Continuous θ) {d : ℤ} (hd : ∀ s, θ (s + 1) = θ s + d)
    (h : ∀ s : ℝ, ℓ (Circle.exp (2 * Real.pi * s)) = E (Circle.exp (2 * Real.pi * θ s))) :
    loopLinking hK hp ℓ = d * loopLinking hK hp E := by
  obtain ⟨G, hG⟩ := Circle.exists_lift ((solidAngleCircle hK hp).comp E)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine Circle.degree_eq_of_lift
    (F := fun t => G (2 * Real.pi * θ ((2 * Real.pi)⁻¹ * t))) (by fun_prop) (fun t => ?_)
    (t := 0) ?_
  · rw [hG]
    simp only [ContinuousMap.comp_apply]
    rw [← h, mul_inv_cancel_left₀ hpi]
  · have e1 : (2 * Real.pi)⁻¹ * (0 + 2 * Real.pi) = (2 * Real.pi)⁻¹ * 0 + 1 := by
      field_simp
    rw [e1, hd, mul_add, mul_comm (2 * Real.pi) (d : ℝ),
      Circle.lift_add_int_mul G.continuous hG]
    unfold loopLinking
    push_cast
    ring

/-- The linking homomorphism on the class of a loop is the linking number of the loop. -/
theorem linkingHom_fromPath_circleLoop (ℓ : C(Circle, ↥(Set.range K)ᶜ)) :
    linkingHom hK hp (ℓ 1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop ℓ))) =
      Multiplicative.ofAdd (loopLinking hK hp ℓ) := by
  have : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩
  set α : FundamentalGroup ↥(Set.range K)ᶜ (ℓ 1) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop ℓ)) with hα
  let τ : C(AddCircle (4 * Real.pi), Circle) := ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩
  have h1 := (AddCircle.isAddQuotientCoveringMap_coe (4 * Real.pi)).windingEquiv_map
    (by positivity : (4 * Real.pi) ≠ 0) Circle.isAddQuotientCoveringMap_exp
    (by positivity : (2 * Real.pi) ≠ 0) τ ⟨fun t => 2 * Real.pi / (4 * Real.pi) * t, by fun_prop⟩
    (fun t => (AddCircle.toCircle_apply_mk t).symm) 1
    (fun t => by
      show 2 * Real.pi / (4 * Real.pi) * (t + 4 * Real.pi) = 2 * Real.pi / (4 * Real.pi) * t + _
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      push_cast
      ring)
    (solidAngleMap hK hp (ℓ 1)) (FundamentalGroup.map (solidAngleMap hK hp) (ℓ 1) α)
  rw [zpow_one] at h1
  have h2 : FundamentalGroup.map τ (solidAngleMap hK hp (ℓ 1))
      (FundamentalGroup.map (solidAngleMap hK hp) (ℓ 1) α) =
      FundamentalGroup.circleClass ((solidAngleCircle hK hp).comp ℓ) := rfl
  rw [h2] at h1
  have h3 := Circle.fundamentalGroupEquiv_circleClass ((solidAngleCircle hK hp).comp ℓ)
  have h4 : Multiplicative.ofAdd (Circle.degree ((solidAngleCircle hK hp).comp ℓ)) =
      linkingHom hK hp (ℓ 1) α := h3.symm.trans h1
  exact h4.symm

/-- **The linking number of a differentiable loop.**  If the loop `ℓ` in the complement of `K`
is the curve `s ↦ γ (2πs)` for a continuously differentiable curve `γ`, then its linking number
with `K`, times `4π`, is the Gauss linking integral of `K` and `γ`. -/
theorem loopLinking_mul_eq_linkingIntegral {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 1 γ) (hne : ∀ u t, K u ≠ γ t) (ℓ : C(Circle, ↥(Set.range K)ᶜ))
    (hℓ : ∀ s : I, (ℓ (Circle.exp (2 * Real.pi * s)) : EuclideanSpace ℝ (Fin 3)) =
      γ (2 * Real.pi * s)) :
    (loopLinking hK hp ℓ : ℝ) * (4 * Real.pi) = linkingIntegral K γ := by
  have : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩
  rw [← toAdd_linkingHom_mul hK hp hγ hne (FundamentalGroup.circleLoop ℓ) hℓ]
  congr 2
  exact congrArg Multiplicative.toAdd (linkingHom_fromPath_circleLoop hK hp ℓ).symm

end Knot
