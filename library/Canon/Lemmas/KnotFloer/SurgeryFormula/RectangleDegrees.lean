/-
The degrees of two pairs of triangles around a rectangle.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.HS.RectangleDifference
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex

/-!
# Degrees around a rectangle

Two composites of triangle maps lead from one generator to the last diagram of a quadruple: a
class of `(a, b, c)` followed by one of `(a, c, e)`, and one of `(b, c, e)` followed by one of
`(a, b, e)`.  When the windings of the two pairs jump equally across each curve of the two middle
families at one point, both compute one degree, for any grading of the last diagram.  So the
degree of a triangle from a copy of a generator is read from that of a triangle from the
generator.

## Main results

* `KnotFloer.SurgeryFormula.degree_eq_of_rectangle`: the two pairs have one degree.
* `KnotFloer.SurgeryFormula.degree_eq_of_spliced_rectangle`: the same after a class of discs, so
  the triangles at two generators of one class differ in degree as the generators do.
-/

noncomputable section

open Set HeegaardFloer FloerAnalysis
open scoped Manifold

namespace KnotFloer.SurgeryFormula

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {x q θ θ' θ'' y y' : SymmetricProductSpace S d}

/-- **Two pairs of triangles around a rectangle have one degree.** -/
theorem degree_eq_of_rectangle (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    (he : CurveFamily.IsCurveFamily e) (hab : CurveFamily.Crosses a b)
    (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
    (hce : CurveFamily.Crosses c e) (hbe : CurveFamily.Crosses b e)
    (hae : CurveFamily.Crosses a e) {w : S} (hwa : ∀ k, w ∉ range (a k))
    (hwb : ∀ k, w ∉ range (b k)) (hwc : ∀ k, w ∉ range (c k)) (hwe : ∀ k, w ∉ range (e k))
    {m m' : ℤ} (hgr : ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ e)) y y') (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ e) φ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ e) w φ n → m - m' = μ - 2 * n)
    {ψ₁ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ q}
    {ψ₂ : TriangleClass (torus (range ∘ a)) (torus (range ∘ c)) (torus (range ∘ e)) q θ' y}
    {ψ₃ : TriangleClass (torus (range ∘ b)) (torus (range ∘ c)) (torus (range ∘ e)) θ θ' θ''}
    {ψ₄ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ e)) x θ'' y'}
    {μ₁ μ₂ μ₃ μ₄ : ℤ} (h₁ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₁ μ₁)
    (h₂ : IsTriangleIndex (range ∘ a) (range ∘ c) (range ∘ e) ψ₂ μ₂)
    (h₃ : IsTriangleIndex (range ∘ b) (range ∘ c) (range ∘ e) ψ₃ μ₃)
    (h₄ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ e) ψ₄ μ₄) {f₁ f₂ f₃ f₄ : S → ℤ}
    (hf₁ : HS.IsTriangleMultiplicities a b c ψ₁ f₁) (hf₂ : HS.IsTriangleMultiplicities a c e ψ₂ f₂)
    (hf₃ : HS.IsTriangleMultiplicities b c e ψ₃ f₃) (hf₄ : HS.IsTriangleMultiplicities a b e ψ₄ f₄)
    (hjb : ∀ k, ∃ t j, (∀ i, b k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, b k (Circle.exp t) ∉ range (c i)) ∧ (∀ i, b k (Circle.exp t) ∉ range (e i)) ∧
      HasJump (fun v => f₁ v + f₂ v) (b k) t j ∧ HasJump (fun v => f₃ v + f₄ v) (b k) t j)
    (hjc : ∀ k, ∃ t j, (∀ i, c k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, c k (Circle.exp t) ∉ range (b i)) ∧ (∀ i, c k (Circle.exp t) ∉ range (e i)) ∧
      HasJump (fun v => f₁ v + f₂ v) (c k) t j ∧ HasJump (fun v => f₃ v + f₄ v) (c k) t j) :
    m + (μ₁ + μ₂) - 2 * (f₁ w + f₂ w) = m' + (μ₃ + μ₄) - 2 * (f₃ w + f₄ w) := by
  obtain ⟨φ, hφ, hn⟩ := HS.exists_rectangle_difference ha hb hc he hab hbc hce hae
    (Polygon.isRectangleClassIndex_spliceFirstPair ha hb hc he hab hbc hac hce hae h₁ h₂)
    (Polygon.isRectangleClassIndex_spliceSecondPair ha hb hc he hab hbc hbe hce hae h₃ h₄)
    (f₀ := fun v => f₁ v + f₂ v) (f := fun v => f₃ v + f₄ v)
    (fun v k₁ k₂ k₃ k₄ => hasRectangleWinding_spliceFirstPair k₁ k₂ k₃ k₄
      (hf₁ v k₁ k₂ k₃) (hf₂ v k₁ k₃ k₄))
    (fun v k₁ k₂ k₃ k₄ => hasRectangleWinding_spliceSecondPair k₁ k₂ k₃ k₄
      (hf₃ v k₂ k₃ k₄) (hf₄ v k₁ k₂ k₄))
    (fun k => by
      obtain ⟨t, j, e₁, e₂, e₃, hj, hj'⟩ := hjb k
      exact ⟨t, j, e₁, e₂, e₃, hj', hj⟩)
    fun k => by
      obtain ⟨t, j, e₁, e₂, e₃, hj, hj'⟩ := hjc k
      exact ⟨t, j, e₁, e₂, e₃, hj', hj⟩
  have := hgr φ _ _ hφ (hn w hwa hwb hwc hwe)
  omega

/-- **Pairs of triangles at two generators.**  Let the class at the rectangle's second pair start
at another generator, joined to the first by a class of discs, and the classes at the middle
vertices have index and multiplicity zero.  Then the degrees at the end differ by the index of the
class of discs less twice its multiplicity. -/
theorem degree_eq_of_spliced_rectangle (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    (he : CurveFamily.IsCurveFamily e) (hab : CurveFamily.Crosses a b)
    (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
    (hce : CurveFamily.Crosses c e) (hbe : CurveFamily.Crosses b e)
    (hae : CurveFamily.Crosses a e) {w : S} (hwa : ∀ k, w ∉ range (a k))
    (hwb : ∀ k, w ∉ range (b k)) (hwc : ∀ k, w ∉ range (c k)) (hwe : ∀ k, w ∉ range (e k))
    {m m' : ℤ} (hgr : ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ e)) y y') (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ e) φ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ e) w φ n → m - m' = μ - 2 * n)
    {x' : SymmetricProductSpace S d}
    {ψ₁ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ q}
    {ψ₂ : TriangleClass (torus (range ∘ a)) (torus (range ∘ c)) (torus (range ∘ e)) q θ' y}
    {ψ₃ : TriangleClass (torus (range ∘ b)) (torus (range ∘ c)) (torus (range ∘ e)) θ θ' θ''}
    {ψ₄ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ e)) x' θ'' y'}
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x'} {μ₂ μ₄ α : ℤ}
    (h₁ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₁ 0)
    (h₂ : IsTriangleIndex (range ∘ a) (range ∘ c) (range ∘ e) ψ₂ μ₂)
    (h₃ : IsTriangleIndex (range ∘ b) (range ∘ c) (range ∘ e) ψ₃ 0)
    (h₄ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ e) ψ₄ μ₄)
    (hα : IsMaslovIndex (range ∘ a) (range ∘ b) φ α) {f₁ f₂ f₃ f₄ g : S → ℤ}
    (hf₁ : HS.IsTriangleMultiplicities a b c ψ₁ f₁) (hf₂ : HS.IsTriangleMultiplicities a c e ψ₂ f₂)
    (hf₃ : HS.IsTriangleMultiplicities b c e ψ₃ f₃) (hf₄ : HS.IsTriangleMultiplicities a b e ψ₄ f₄)
    (hg : ∀ v, (∀ k, v ∉ range (a k)) → (∀ k, v ∉ range (b k)) →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) v φ (g v))
    (hjb : ∀ k, ∃ t j, (∀ i, b k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, b k (Circle.exp t) ∉ range (c i)) ∧ (∀ i, b k (Circle.exp t) ∉ range (e i)) ∧
      HasJump (fun v => f₁ v + f₂ v) (b k) t j ∧
        HasJump (fun v => f₃ v + (g v + f₄ v)) (b k) t j)
    (hjc : ∀ k, ∃ t j, (∀ i, c k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, c k (Circle.exp t) ∉ range (b i)) ∧ (∀ i, c k (Circle.exp t) ∉ range (e i)) ∧
      HasJump (fun v => f₁ v + f₂ v) (c k) t j ∧
        HasJump (fun v => f₃ v + (g v + f₄ v)) (c k) t j)
    (hw₁ : f₁ w = 0) (hw₃ : f₃ w = 0) :
    m + μ₂ - 2 * f₂ w = m' + μ₄ - 2 * f₄ w + (α - 2 * g w) := by
  have := degree_eq_of_rectangle ha hb hc he hab hbc hac hce hbe hae hwa hwb hwc hwe hgr h₁ h₂ h₃
    (Polygon.isTriangleIndex_spliceFirst ha hb he hab hbe hae hα h₄) hf₁ hf₂ hf₃
    (fun v k₁ k₂ k₃ => isTriangleMultiplicity_spliceFirst k₁ k₂ k₃ (hg v k₁ k₂) (hf₄ v k₁ k₂ k₃))
    hjb hjc
  omega

end KnotFloer.SurgeryFormula

end
