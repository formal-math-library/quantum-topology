/-
Products of vertex operators and their cumulants.
-/
import Canon.Lemmas.Homfly.TorusKnot.VertexOperator

/-!
# Framed products and cumulants

`framedProduct f [m₁, …, m_h]` is `E_(m₁)(f m₁) ⋯ E_(m_h)(f m_h) 1`, where `E_m(a)` is the vertex
operator divided by `ς(a)`.  Its cumulants are defined over the splittings of a list.

## Main definitions

* `Homfly.TorusKnot.splits`: the ways to distribute the members of a list over two lists.
* `Homfly.TorusKnot.connectedPart`: the part of one function of lists connected relative to
  another.
* `Homfly.TorusKnot.cumulant`: the connected part of a function of lists.
* `Homfly.TorusKnot.framedProduct`: the product of vertex operators applied to `1`.
* `Homfly.TorusKnot.evalStar`: the evaluation `p_k ↦ (l^k - l^(-k)) / ς(k)`.
* `Homfly.TorusKnot.evalScaled`: the evaluation `p_k ↦ l^(-k) (λ^k - 1) / ς(k)`.
-/

noncomputable section

namespace Homfly.TorusKnot

/-- The ways to distribute the members of a list over two lists, keeping their order. -/
def splits {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: L => (splits L).flatMap fun S => [(x :: S.1, S.2), (S.1, x :: S.2)]

/-- The two lists of a splitting have the total length of the list. -/
theorem length_of_mem_splits {α : Type*} :
    ∀ {L : List α} {S : List α × List α}, S ∈ splits L → S.1.length + S.2.length = L.length
  | [], S, h => by simp [splits] at h; simp [h]
  | x :: L, S, h => by
    simp only [splits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨T, hT, rfl | rfl⟩ := h <;>
    · simp only [List.length_cons, ← length_of_mem_splits hT]
      omega

/-- The part of `D` connected relative to `M`: what remains of `D K` without the products of
smaller connected parts with values of `M`. -/
def connectedPart {α A : Type*} [CommRing A] (D M : List α → A) (K : List α) : A :=
  D K -
    ((splits K).attach.map fun S =>
      if _h : S.1.2 = [] then 0 else connectedPart D M S.1.1 * M S.1.2).sum
termination_by K.length
decreasing_by
  have := length_of_mem_splits S.2
  have := List.length_pos_iff.2 _h
  omega

/-- The connected part of `G` on `m :: K`: what remains of `G (m :: K)` without the products of
smaller connected parts containing `m` with values of `G`. -/
def cumulant {α A : Type*} [CommRing A] (G : List α → A) (m : α) (K : List α) : A :=
  connectedPart (fun S => G (m :: S)) G K

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The product `E_(m₁)(f m₁) ⋯ E_(m_h)(f m_h) 1`. -/
def framedProduct (f : F) : List ℤ → MvPolynomial ℕ (LaurentSeries F)
  | [] => 1
  | m :: L =>
    MvPolynomial.C (varsigma (f * (m : F)))⁻¹ * vertexOp (f * (m : F)) m (framedProduct f L)

/-- The evaluation `p_k ↦ (l^k - l^(-k)) / ς(k)` of the symmetric functions. -/
def evalStar (l : ℂˣ) : MvPolynomial ℕ (LaurentSeries ℂ) →+* LaurentSeries ℂ :=
  MvPolynomial.eval fun j =>
    HahnSeries.C ((l : ℂ) ^ (j + 1) - ((l⁻¹ : ℂˣ) : ℂ) ^ (j + 1)) /
      varsigma ((j + 1 : ℕ) : ℂ)

/-- The evaluation `p_k ↦ l^(-k) (λ^k - 1) / ς(k)`, with `λ` independent of `l`: at `λ = l²` it is
`evalStar l`, and at `λ = 0`, `l = 1` the evaluation `p_k ↦ - 1 / ς(k)`. -/
def evalScaled (l : ℂˣ) (lam : ℂ) : MvPolynomial ℕ (LaurentSeries ℂ) →+* LaurentSeries ℂ :=
  MvPolynomial.eval fun j =>
    HahnSeries.C (((l⁻¹ : ℂˣ) : ℂ) ^ (j + 1) * (lam ^ (j + 1) - 1)) /
      varsigma ((j + 1 : ℕ) : ℂ)

/-- At `λ = l²` the scaled evaluation is `evalStar l`. -/
theorem evalStar_eq_evalScaled (l : ℂˣ) : evalStar l = evalScaled l ((l : ℂ) ^ 2) := by
  refine congrArg MvPolynomial.eval (funext fun j => congrArg (HahnSeries.C · / _) ?_)
  have h : ((l⁻¹ : ℂˣ) : ℂ) ^ (j + 1) * (l : ℂ) ^ (j + 1) = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  linear_combination (-((l : ℂ) ^ (j + 1))) * h

end Homfly.TorusKnot
