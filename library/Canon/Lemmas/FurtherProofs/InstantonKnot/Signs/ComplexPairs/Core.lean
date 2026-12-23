/-
Operators which are complex linear in pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Together

/-!
# Signs of composites

* `FurtherProofs.PropertyP.complexSign_comp_eq_mul`: the sign is multiplicative for compositions.
-/

noncomputable section

namespace FurtherProofs.PropertyP

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {J'' : G →L[ℝ] G} {S : E →L[ℝ] F}
  {T : F →L[ℝ] G}

/-- **The sign is multiplicative for compositions.** -/
theorem complexSign_comp_eq_mul (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (hJ'' : J'' ∘L J'' = -.id ℝ G) (hS : S.IsInvertible) (h : IsAlmostComplex J J' S)
    (hT : T.IsInvertible) (h' : IsAlmostComplex J' J'' T) :
    complexSign J J'' (T ∘L S) = complexSign J' J'' T * complexSign J J' S := by
  obtain ⟨P, hP, hPS⟩ := h.exists_isComplexIso hJ hJ' hS
  obtain ⟨Q, hQ, hQT⟩ := h'.exists_isComplexIso hJ' hJ'' hT
  have h1 : T ∘L P - Q ∘L P ∈ approximable E G := by
    rw [← ContinuousLinearMap.sub_comp]
    exact mem_approximable_comp hQT P
  have h2 : T ∘L S - T ∘L P ∈ approximable E G := by
    rw [← ContinuousLinearMap.comp_sub]
    exact comp_mem_approximable T hPS
  have h3 : T ∘L S - Q ∘L P ∈ approximable E G := by
    simpa using add_mem h2 h1
  rw [complexSign_eq_relSign hJ hP hS hPS, complexSign_eq_relSign hJ' hQ hT hQT,
    complexSign_eq_relSign hJ (hQ.comp hP) (hT.comp hS) h3,
    ← relSign_mul_relSign (hQ.isInvertible.comp hP.isInvertible) (hT.comp hP.isInvertible)
      (hT.comp hS) h1 h2, relSign_comp_left hT,
    relSign_comp_right hQ.isInvertible hT hQT hP.isInvertible]

end FurtherProofs.PropertyP

namespace FurtherProofs.InstantonKnot

open PropertyP

section Pair

variable {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {J : E₁ × E₂ →L[ℝ] E₁ × E₂} {J' : F₁ × F₂ →L[ℝ] F₁ × F₂} {p q p' q' : ℕ}
  {S T : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)}
  {S' : E₂ × (Fin p' → ℝ) →L[ℝ] F₂ × (Fin q' → ℝ)}

theorem padded_together_apply (x : E₁ × E₂) (a : Fin p → ℝ) (b : Fin p' → ℝ) (y : Tail) :
    padded (E := E₁ × E₂) (F := F₁ × F₂) (together S S')
      (x, Tail.cons p (a, Tail.cons p' (b, y))) = (((S (x.1, a)).1, (S' (x.2, b)).1),
        Tail.cons q ((S (x.1, a)).2, Tail.cons q' ((S' (x.2, b)).2, y))) := by
  rw [← Tail.cons_append, padded_cons, together_apply, Tail.cons_append]

end Pair

end FurtherProofs.InstantonKnot
