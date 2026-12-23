import Canon.Lemmas.Links2.Proofs.Penner.Quadrilateral
import Canon.Lemmas.Teichmuller.Penner.LambdaVectors

/-!
# Shear parameters from lambda lengths

## Main statements

* `Published2.Links.Teichmuller.pennerShear_eq`: the shear parameter of an edge computed from lambda
  lengths is the official cross-ratio of the quadrilateral around the edge.
-/

open FareySet Matrix Published2.Links.Penner

namespace Published2.Links.Teichmuller

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- **Shear parameters from lambda lengths.** Let two triangles `v₁ v₂ v₄` and `v₂ v₃ v₄` lie on
both sides of a lift of the edge `i`. Then the shear parameter of `i` is the official one of every
ideal quadrilateral with horocycles whose sides have the lambda lengths of the sides of the two
triangles. There is such a quadrilateral exactly when these numbers are positive
(`Published2.Links.Penner.exists_isCounterclockwise_iff`). -/
theorem pennerShear_eq (T : IdealTriangulation G p cusp ι) (lam : ι → ℝ) {v₁ v₂ v₃ v₄ : C}
    (h : T.IsLiftedSquare v₁ v₂ v₃ v₄) {i i₁ i₂ i₃ i₄ : ι} (hi : T.label s(v₂, v₄) = some i)
    (h₁ : T.label s(v₁, v₂) = some i₁) (h₂ : T.label s(v₂, v₃) = some i₂)
    (h₃ : T.label s(v₃, v₄) = some i₃) (h₄ : T.label s(v₁, v₄) = some i₄)
    {q : Fin 4 → Fin 2 → ℝ} (hq : IsCounterclockwise q) (q₄ : |det (of ![q 0, q 1])| = lam i₄)
    (q₁ : |det (of ![q 1, q 2])| = lam i₁) (q₂ : |det (of ![q 2, q 3])| = lam i₂)
    (q₃ : |det (of ![q 3, q 0])| = lam i₃) :
    (_root_.Teichmuller.pennerShear T lam i : ℂ) = shearParameter q := by
  have e {a b : C} {j : ι} (h : T.label s(a, b) = some j) :
      _root_.Teichmuller.edgeLength T lam a b = lam j :=
    _root_.Teichmuller.edgeLength_of_label T lam h
  rw [_root_.Teichmuller.pennerShear_eq T h hi, e h₁, e h₂, e h₃, e h₄, shearParameter_eq hq, q₁,
    q₂, q₃, q₄]

end Published2.Links.Teichmuller
