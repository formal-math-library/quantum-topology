/-
Scalars of framed Heegaard diagrams with another base point on a lower circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CurveChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.Rotate

/-!
# Local moves of a base point

A diagram presents a homotopic framing with the same scalar when the base point of one lower circle
moves a little. Here this is stated for the images and the base points of the circles alone, so that
such moves can be composed.

## Main definitions

* `HasScalarAt`: the scalar of a diagram with another base point on one lower circle.

## Main results

* `HasScalarAt.exists_scalar`: it does not depend on the parameters of the circles.
* `HasScalarAt.pass`: the base point passes a crossing.
* `HasScalarAt.move`: the base point moves along an arc without crossings.
-/

open CategoryTheory MonoidalCategory Set Filter Metric Kuperberg Manifold
open scoped Manifold ContDiff Topology Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β α' β' : Fin g → Circle → M} {χ ψ : EuclideanSpace ℝ (Fin 3) → M} {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C} [HopfObj H]
  {P : TypedIntegrals H L} {z : End (𝟙_ C)} {i₀ j₀ : Fin g} {a c : ℝ → ℝ}
  {b b' : ℝ} {p : M}

/-- Some framing homotopic to `F` is presented with the scalar `z` by circles with the images and
the base points of `α` and `β`, except that the base point of the lower circle `i₀` is `p`. -/
def HasScalarAt {L : C} (P : TypedIntegrals H L) (o : Manifold.Orientation (𝓡 3) M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : M → ℝ)
    (α β : Fin g → Circle → M) (χ : EuclideanSpace ℝ (Fin 3) → M) (z : End (𝟙_ C)) (i₀ : Fin g)
    (p : M) : Prop :=
  ∃ F' α' β', FramingHomotopic o F F' ∧ IsLooseElement P o F' h α' β' χ z ∧
    (∀ i, range (α' i) = range (α i) ∧ (i ≠ i₀ → α' i 1 = α i 1)) ∧ α' i₀ 1 = p ∧
      ∀ j, range (β' j) = range (β j) ∧ β' j 1 = β j 1

/-- The scalar for all circles with these images and base points. -/
theorem HasScalarAt.exists_scalar (hp : HasScalarAt P o F h α β χ z i₀ p)
    (hα' : ∀ i, IsBasedCircle (𝓡 3) (α' i)) (hβ' : ∀ j, IsBasedCircle (𝓡 3) (β' j))
    (hα : ∀ i, range (α' i) = range (α i) ∧ (i ≠ i₀ → α' i 1 = α i 1)) (h₀ : α' i₀ 1 = p)
    (hβ : ∀ j, range (β' j) = range (β j) ∧ β' j 1 = β j 1) :
    ∃ F', FramingHomotopic o F F' ∧ IsLooseElement P o F' h α' β' χ z := by
  obtain ⟨F₁, α₁, β₁, hF₁, hz, h1, h2, h3⟩ := hp
  have h4 : ∀ i, α' i 1 = α₁ i 1 := fun i => by
    by_cases hi : i = i₀
    · rw [hi, h₀, h2]
    · rw [(hα i).2 hi, (h1 i).2 hi]
  obtain ⟨F₂, hF₂, hz₂⟩ := hz.exists_of_range_eq (Equiv.refl _) (Equiv.refl _) hα' hβ'
    (fun i => (hα i).1.trans (h1 i).1.symm) (fun j => (hβ j).1.trans (h3 j).1.symm) h4
    fun j => (hβ j).2.trans (h3 j).2.symm
  exact ⟨F₂, hF₁.trans hF₂, hz₂⟩

/-- **The base point passes a crossing.** The chart `ψ` shows a crossing of the circles `i₀` and
`j₀`, whose images are those of `γ` and `δ`. -/
theorem HasScalarAt.pass (hp : HasScalarAt P o F h α β χ z i₀ (ψ (planePoint b)))
    {γ δ : Circle → M}
    (hγ : ∀ u : Circle, IsBasedCircle (𝓡 3) fun w => γ (u * w)) (hδ : IsBasedCircle (𝓡 3) δ)
    (hrγ : range γ = range (α i₀)) (hrδ : range δ = range (β j₀)) (hδ1 : δ 1 = β j₀ 1)
    (hψ : IsSurfaceChart o h ψ) (hχ : ∀ v, ‖v‖ ≤ 1 → χ v ∉ range ψ)
    (hax : ∀ x : ℝ, ψ (planePoint x) = γ (Circle.exp (a x)))
    (hay : ∀ y : ℝ, ψ (planePoint ⟨0, y⟩) = δ (Circle.exp (c y)))
    (hαψ : ∀ i w v, α i w = ψ v → i = i₀ ∧ ∃ x : ℝ, v = planePoint x)
    (hβψ : ∀ j w v, β j w = ψ v → j = j₀ ∧ ∃ y : ℝ, v = planePoint ⟨0, y⟩) (ha : ContDiff ℝ ∞ a)
    (ha' : ∀ x, 0 < deriv a x) (haπ : ∀ x, |a x| < π) (hc : Differentiable ℝ c)
    (hc' : ∀ y, 0 < deriv c y) (hcI : ∀ y, c y ∈ Ioo 0 (2 * π)) (hb : b < 0) (hb' : 0 < b') :
    HasScalarAt P o F h α β χ z i₀ (ψ (planePoint b')) := by
  classical
  obtain ⟨F₁, α₁, β₁, hF₁, hz, h1, h2, h3⟩ := id hp
  obtain ⟨hα₁, hβ₁⟩ := hz.isBasedCircle
  set α₂ := Function.update α₁ i₀ fun w => γ (Circle.exp (a b) * w) with hα₂
  set β₂ := Function.update β₁ j₀ δ with hβ₂
  have hmul : ∀ u : Circle, range (fun w => γ (u * w)) = range γ := fun u =>
    (Equiv.mulLeft u).surjective.range_comp γ
  have e1 : ∀ i, range (α₂ i) = range (α i) ∧ (i ≠ i₀ → α₂ i 1 = α i 1) := fun i => by
    by_cases hi : i = i₀
    · subst hi
      simp only [hα₂, Function.update_self]
      exact ⟨(hmul _).trans hrγ, fun h => (h rfl).elim⟩
    · simp only [hα₂, Function.update_of_ne hi]
      exact h1 i
  have e3 : ∀ j, range (β₂ j) = range (β j) ∧ β₂ j 1 = β j 1 := fun j => by
    by_cases hj : j = j₀
    · subst hj
      simp only [hβ₂, Function.update_self]
      exact ⟨hrδ, hδ1⟩
    · simp only [hβ₂, Function.update_of_ne hj]
      exact h3 j
  have hα₂i : α₂ i₀ = fun w => γ (Circle.exp (a b) * w) := Function.update_self ..
  have hβ₂j : β₂ j₀ = δ := Function.update_self ..
  obtain ⟨F₂, hF₂, hz₂⟩ := hp.exists_scalar (α' := α₂) (β' := β₂) (fun i => by
    by_cases hi : i = i₀
    · rw [hi, hα₂i]
      exact hγ _
    · rw [hα₂, Function.update_of_ne hi]
      exact hα₁ i) (fun j => by
    by_cases hj : j = j₀
    · rw [hj, hβ₂j]
      exact hδ
    · rw [hβ₂, Function.update_of_ne hj]
      exact hβ₁ j) e1 (by
    rw [hα₂i, hax]
    exact congrArg γ (mul_one _)) e3
  have hturn : ∀ x w, α₂ i₀ (Circle.exp (a x - a b) * w) = γ (Circle.exp (a x) * w) := fun x w => by
    simp only [hα₂i]
    rw [← mul_assoc, ← Circle.exp_add, add_sub_cancel]
  have hcross : IsCrossingChart o h α₂ β₂ χ i₀ j₀ (fun x => a x - a b) c ψ := by
    refine ⟨hψ, hχ, fun x => ?_, fun y => by rw [hay, hβ₂j], fun i w v e => ?_, fun j w v e => ?_⟩
    · have := hturn x 1
      rw [mul_one, mul_one] at this
      rw [hax, this]
    · obtain ⟨w', hw'⟩ : ψ v ∈ range (α i) := (e1 i).1 ▸ ⟨w, e⟩
      exact hαψ i w' v hw'
    · obtain ⟨w', hw'⟩ : ψ v ∈ range (β j) := (e3 j).1 ▸ ⟨w, e⟩
      exact hβψ j w' v hw'
  obtain ⟨F₃, hF₃, hz₃⟩ := hz₂.exists_pass hcross (ha.sub contDiff_const)
    (fun x => by rw [deriv_sub_const]; exact ha' x) (fun x => by
      have h4 := abs_sub (a x) (a b)
      linarith [haπ x, haπ b]) (sub_self _) hb hc hc' hcI hb' (by simp only [hturn]; exact hγ _)
  simp only [hturn] at hz₃
  refine ⟨F₃, _, _, hF₂.trans hF₃, hz₃, fun i => ?_, ?_, e3⟩
  · by_cases hi : i = i₀
    · subst hi
      simp only [Function.update_self]
      exact ⟨(hmul _).trans hrγ, fun h => (h rfl).elim⟩
    · simp only [Function.update_of_ne hi]
      exact e1 i
  · simp only [Function.update_self]
    rw [hax, mul_one]

/-- **The base point moves along an arc without crossings.** -/
theorem HasScalarAt.move (hp : HasScalarAt P o F h α β χ z i₀ (ψ (planePoint b)))
    {γ : Circle → M}
    (hγ : ∀ u : Circle, IsBasedCircle (𝓡 3) fun w => γ (u * w)) (hrγ : range γ = range (α i₀))
    (hψ : IsSurfaceChart o h ψ) (hχ : ∀ v, ‖v‖ ≤ 1 → χ v ∉ range ψ)
    (hax : ∀ x : ℝ, ψ (planePoint x) ∈ range γ)
    (hαψ : ∀ i w v, α i w = ψ v → i = i₀ ∧ ∃ x : ℝ, v = planePoint x)
    (hβψ : ∀ j w, β j w ∉ range ψ) (b' : ℝ) :
    HasScalarAt P o F h α β χ z i₀ (ψ (planePoint b')) := by
  classical
  obtain ⟨F₁, α₁, β₁, hF₁, hz, h1, h2, h3⟩ := id hp
  obtain ⟨hα₁, hβ₁⟩ := hz.isBasedCircle
  obtain ⟨u, hu⟩ := hax b
  obtain ⟨u', hu'⟩ := hax b'
  set α₂ := Function.update α₁ i₀ fun w => γ (u * w) with hα₂
  have hmul : ∀ u : Circle, range (fun w => γ (u * w)) = range γ := fun u =>
    (Equiv.mulLeft u).surjective.range_comp γ
  have hα₂i : α₂ i₀ = fun w => γ (u * w) := Function.update_self ..
  have e1 : ∀ i, range (α₂ i) = range (α i) ∧ (i ≠ i₀ → α₂ i 1 = α i 1) := fun i => by
    by_cases hi : i = i₀
    · subst hi
      rw [hα₂i]
      exact ⟨(hmul _).trans hrγ, fun h => (h rfl).elim⟩
    · simp only [hα₂, Function.update_of_ne hi]
      exact h1 i
  obtain ⟨F₂, hF₂, hz₂⟩ := hp.exists_scalar (α' := α₂) (β' := β₁) (fun i => by
    by_cases hi : i = i₀
    · rw [hi, hα₂i]
      exact hγ _
    · rw [hα₂, Function.update_of_ne hi]
      exact hα₁ i) hβ₁ e1 (by
    rw [hα₂i, ← hu]
    exact congrArg γ (mul_one _)) h3
  have hturn : ∀ w, α₂ i₀ (u⁻¹ * u' * w) = γ (u' * w) := fun w => by
    simp only [hα₂i]
    rw [mul_assoc, mul_inv_cancel_left]
  obtain ⟨F₃, hF₃, hz₃⟩ := hz₂.exists_move (b := b) (b' := b') (u := u⁻¹ * u') hψ hχ
    (fun j w ⟨v, e⟩ => by
      obtain ⟨w', hw'⟩ : ψ v ∈ range (β j) := (h3 j).1 ▸ ⟨w, e.symm⟩
      exact hβψ j w' ⟨v, hw'.symm⟩) (fun i w v e => by
      obtain ⟨w', hw'⟩ : ψ v ∈ range (α i) := (e1 i).1 ▸ ⟨w, e⟩
      exact hαψ i w' v hw') (fun x => by
      rw [hα₂i, hmul]
      exact hax x) (by
      rw [hα₂i, ← hu]
      exact congrArg γ (mul_one _)) (by
      rw [← hu', ← mul_one (u⁻¹ * u'), hturn, mul_one]) (by
      simp only [hturn]
      exact hγ _)
  simp only [hturn] at hz₃
  refine ⟨F₃, _, _, hF₂.trans hF₃, hz₃, fun i => ?_, ?_, h3⟩
  · by_cases hi : i = i₀
    · subst hi
      simp only [Function.update_self]
      exact ⟨(hmul _).trans hrγ, fun h => (h rfl).elim⟩
    · simp only [Function.update_of_ne hi]
      exact e1 i
  · simp only [Function.update_self]
    rw [mul_one, hu']

end FurtherProofs.KuperbergFramed
