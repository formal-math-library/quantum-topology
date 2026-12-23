/-
Lemmas of `RectangleEnds`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativityFamily

/-!
# The rectangles of bounded multiplicity at the basepoint

The lemmas of `FloerAnalysis.SURG.Plus.Proofs.RectangleEnds`
that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.finite_and_natCast_card_subtype_sum'`
* `FloerAnalysis.MultiAnalyticData.winding_nonneg_of_rectangle_member'`
* `FloerAnalysis.MultiDiagram.indexSelection'`
-/

open scoped Manifold ContDiff Real

open Function Set Metric Topology HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- The points of a sum with a property are those of the two sides. -/
theorem finite_and_natCast_card_subtype_sum' {α β : Type*} {p : α ⊕ β → Prop}
    (hα : Finite {a // p (Sum.inl a)}) (hβ : Finite {b // p (Sum.inr b)}) :
    Finite {c // p c} ∧ (Nat.card {c // p c} : ZMod 2) =
      (Nat.card {a // p (Sum.inl a)} : ZMod 2) + Nat.card {b // p (Sum.inr b)} :=
  ⟨Finite.of_equiv _ Equiv.subtypeSum.symm, by
    rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum, Nat.cast_add]⟩

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n)

/-- The selection of all discs of index one, rectangles of index minus one and triangles of index
zero. -/
abbrev indexSelection' (i j l o : Fin n) : D.EndSelection i j l o where
  disc₁ _ _ φ := IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1
  disc₂ _ _ φ := IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1
  disc₃ _ _ φ := IsMaslovIndex (range ∘ D.curve l) (range ∘ D.curve o) φ 1
  disc₄ _ _ φ := IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ 1
  rect _ _ _ _ R := Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
    R (-1)
  upper₁ _ _ _ ψ := IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0
  upper₂ _ _ _ ψ := IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) ψ 0
  lower₁ _ _ _ ψ := IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) ψ 0
  lower₂ _ _ _ ψ := IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) ψ 0
  index₁ _ _ _ h := h
  index₂ _ _ _ h := h
  index₃ _ _ _ h := h
  index₄ _ _ _ h := h

end MultiDiagram

namespace MultiAnalyticData

variable {n : ℕ} {M : MultiDiagram n} (Δ : MultiAnalyticData M) {i j l o : Fin n}
  {P : Fin 4 → M.PathOn} {σ : ℝ → ℝ}
  {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace M.Surface M.d,
    TangentSpace 𝓘(ℝ, Fin M.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) q}
  (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ Jr)

include hJr in
/-- **Rectangles are not negative off the circles.** -/
theorem winding_nonneg_of_rectangle_member' (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    {x : M.Generator i j} {y : M.Generator j l} {z : M.Generator l o} {v : M.Generator i o}
    {R : M.RectClass x y z v}
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)}
    (hq : q ∈ rectangleModuli Jr R) {p : M.Surface} (hp : p ∉ ⋃ a, familySet M.curve a) {k : ℤ}
    (hk : HasRectangleWinding p R k) : 0 ≤ k := by
  have h₀ := Δ.winding_nonneg_of_rectangleModuli hJr R ⟨⟨q, hq⟩⟩
  obtain ⟨hh, hb, -, rfl⟩ := hq
  have hwind : ∀ {p}, p ∉ ⋃ a, familySet M.curve a → ∀ {k},
      HasRectangleWinding p (rectangleClassAt (tanh_heights hh) q.2 hb) k ↔
        HasDiscWinding SymmetricProductSpace.mk p (diskExtension q.2) k := fun hp _ =>
    hasRectangleWinding_rectangleClassAt_iff (M.notMem_circle hp i) (M.notMem_circle hp j)
      (M.notMem_circle hp l) (M.notMem_circle hp o) (tanh_heights hh) hb
  exact Δ.winding_nonneg_of_rectangle hij hjl hlo hio (tanh_heights hh) hb
    (fun q' hq' k' hk' => h₀ q' hq' k' ((hwind (Δ.marked_finite_and_off.2 q' hq')).2 hk'))
    hp ((hwind hp).1 hk)

end MultiAnalyticData

end FloerAnalysis

end
