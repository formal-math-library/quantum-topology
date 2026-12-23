import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference

/-!
# Degrees of classes of triangles

A class of triangles of index `μ` and multiplicity `n` at the basepoint from a generator to `y`
has, after the degree of the generator, the degree `gr y + μ - 2 n`.  Classes from one generator
with equal jumps across the middle family have one degree.  As two graded isomorphisms of modules
bounded below shift by the same amount, the degree as a function of the copy falls by twice the
label from one copy to the next, and so cancels the shift of the mapping cone: the leading parts
of the comparison with the cone then have one degree.

## Main results

* `FurtherProofs.DInvariant.KnotFloer.SurgeryFormula.degree_eq_of_hasJump`: the degree depends
  only on the jumps. -/

noncomputable section

open Set HeegaardFloer FloerAnalysis

open scoped Polynomial Manifold

namespace FurtherProofs.DInvariant.KnotFloer.SurgeryFormula

section Classes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x x' y' θ : SymmetricProductSpace S d}

/-- **The degree of a class of triangles depends only on its jumps.**  For a grading of the third
diagram relative at `w`, two classes from one generator with equal jumps across the middle family
have one degree. -/
theorem degree_eq_of_hasJump (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hc : CurveFamily.IsCurveFamily c) (hab : CurveFamily.Crosses a b)
    (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
    (hxa : x ∈ torus (range ∘ a)) (hxb : x ∈ torus (range ∘ b))
    (hθb : θ ∈ torus (range ∘ b)) (hθc : θ ∈ torus (range ∘ c))
    (hxa' : x' ∈ torus (range ∘ a)) (hxc' : x' ∈ torus (range ∘ c))
    (hya' : y' ∈ torus (range ∘ a)) (hyc' : y' ∈ torus (range ∘ c))
    {w : S} (hwa : ∀ k, w ∉ range (a k)) (hwb : ∀ k, w ∉ range (b k)) (hwc : ∀ k, w ∉ range (c k))
    {g₀ g : ℤ} (hgr : ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x' y') (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) φ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ c) w φ n → g₀ - g = μ - 2 * n)
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ x'}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y'}
    {μ₀ μ : ℤ} (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ μ₀)
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) {f₀ f : S → ℤ}
    (hf₀ : HS.IsTriangleMultiplicities a b c ψ₀ f₀) (hf : HS.IsTriangleMultiplicities a b c ψ f)
    (hjump : ∀ k, ∃ t j, (∀ i, b k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, b k (Circle.exp t) ∉ range (c i)) ∧ HasJump f (b k) t j ∧
      HasJump f₀ (b k) t j) :
    g + μ - 2 * f w = g₀ + μ₀ - 2 * f₀ w := by
  obtain ⟨φ, hφ, hn⟩ := HS.exists_class_difference_second ha hb hc hab hbc hac hxa hxb hθb hθc
    hxa' hxc' hya' hyc' hμ₀ hμ hf₀ hf hjump
  have := hgr φ _ _ hφ (hn w hwa hwb hwc)
  omega

end Classes

end FurtherProofs.DInvariant.KnotFloer.SurgeryFormula

end
