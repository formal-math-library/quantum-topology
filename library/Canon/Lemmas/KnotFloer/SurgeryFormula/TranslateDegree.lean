/-
The degrees of classes of triangles spliced with classes of discs.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex
import Canon.Lemmas.KnotFloer.SurgeryFormula.TriangleDegrees

/-!
# Degrees under splicing

Let a class of triangles leave `x`, and let a class from `x'`, spliced with a class of discs from
`x` to `x'` and one at the second vertex, have its jumps across the middle family.  Then their
degrees differ by the indices less twice the multiplicities of the two classes of discs.  When
the second has index and multiplicity zero, the copies of two generators joined by a class with
the jumps of the small triangles differ in degree as the generators do.

## Main results

* `KnotFloer.SurgeryFormula.degree_eq_of_spliced`: the degrees of spliced classes.
* `KnotFloer.SurgeryFormula.translate_degree_eq`: the copies of two generators.
-/

noncomputable section

open Set HeegaardFloer FloerAnalysis
open scoped Manifold

namespace KnotFloer.SurgeryFormula

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x x' θ θ' y y' : SymmetricProductSpace S d}
  (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
  (hc : CurveFamily.IsCurveFamily c) (hab : CurveFamily.Crosses a b)
  (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
  (hxa : x ∈ torus (range ∘ a)) (hxb : x ∈ torus (range ∘ b))
  (hθb : θ ∈ torus (range ∘ b)) (hθc : θ ∈ torus (range ∘ c))
  (hya : y ∈ torus (range ∘ a)) (hyc : y ∈ torus (range ∘ c))
  (hya' : y' ∈ torus (range ∘ a)) (hyc' : y' ∈ torus (range ∘ c))
  {w : S} (hwa : ∀ k, w ∉ range (a k)) (hwb : ∀ k, w ∉ range (b k)) (hwc : ∀ k, w ∉ range (c k))
  {m m' : ℤ} (hgr : ∀ (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y') (μ n : ℤ),
    IsMaslovIndex (range ∘ a) (range ∘ c) χ μ →
      IsClassMultiplicity (range ∘ a) (range ∘ c) w χ n → m - m' = μ - 2 * n)
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y}
  {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' θ' y'}
  {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x'}
  {π : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ'}
  {μ μ' α β : ℤ} (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ)
  (hμ' : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ' μ')
  (hα : IsMaslovIndex (range ∘ a) (range ∘ b) φ α)
  (hβ : IsMaslovIndex (range ∘ b) (range ∘ c) π β) {f f' g p : S → ℤ}
  (hf : HS.IsTriangleMultiplicities a b c ψ f) (hf' : HS.IsTriangleMultiplicities a b c ψ' f')
  (hg : ∀ v, (∀ k, v ∉ range (a k)) → (∀ k, v ∉ range (b k)) →
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) v φ (g v))
  (hp : ∀ v, (∀ k, v ∉ range (b k)) → (∀ k, v ∉ range (c k)) →
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ c) v π (p v))
  (hjump : ∀ k, ∃ t j, (∀ i, b k (Circle.exp t) ∉ range (a i)) ∧
    (∀ i, b k (Circle.exp t) ∉ range (c i)) ∧
    HasJump (fun v => g v + (p v + f' v)) (b k) t j ∧ HasJump f (b k) t j)

include ha hb hc hab hbc hac hxa hxb hθb hθc hya hyc hya' hyc' hwa hwb hwc hgr hμ hμ' hα hβ hf
  hf' hg hp hjump

/-- **Degrees of spliced classes.** -/
theorem degree_eq_of_spliced :
    m + μ - 2 * f w = m' + μ' - 2 * f' w + (α - 2 * g w) + (β - 2 * p w) := by
  have hμ₂ := Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hα
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hβ hμ')
  have hf₂ : HS.IsTriangleMultiplicities a b c (spliceFirst φ (spliceSecond π ψ'))
      fun v => g v + (p v + f' v) := fun v h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceFirst h₁ h₂ h₃ (hg v h₁ h₂)
      (isTriangleMultiplicity_spliceSecond h₁ h₂ h₃ (hp v h₂ h₃) (hf' v h₁ h₂ h₃))
  have := degree_eq_of_hasJump ha hb hc hab hbc hac hxa hxb hθb hθc hya hyc hya' hyc' hwa hwb hwc
    hgr hμ hμ₂ hf hf₂ hjump
  omega

/-- **Copies of two generators.**  If both triangles and the class at the second vertex have
index and multiplicity zero, the degrees of the copies differ as the index of the class of discs
less twice its multiplicity. -/
theorem translate_degree_eq (h₀ : μ = 0) (h₀' : μ' = 0) (hβ₀ : β = 0) (hfw : f w = 0)
    (hfw' : f' w = 0) (hpw : p w = 0) : m - m' = α - 2 * g w := by
  have := degree_eq_of_spliced ha hb hc hab hbc hac hxa hxb hθb hθc hya hyc hya' hyc' hwa hwb hwc
    hgr hμ hμ' hα hβ hf hf' hg hp hjump
  omega

end KnotFloer.SurgeryFormula

end
