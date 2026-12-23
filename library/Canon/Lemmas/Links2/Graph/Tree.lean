import Canon.Lemmas.Links2.Graph.EdgePath
import Canon.Published2.Graph.Tree

/-!
# Reduced edge paths in trees

In a tree exactly one reduced edge path leads from one given vertex to another.
-/

namespace Published2.Graph

variable {V L : Type*} {Γ : LinkGraph V L}

/-- The inverse of a reduced path is reduced. -/
theorem IsReduced.inverse {p : List L} (h : IsReduced Γ p) : IsReduced Γ (inverse Γ p) := by
  rw [IsReduced, Graph.inverse, List.isChain_reverse, List.isChain_map]
  refine List.IsChain.imp (fun a b hab hba => hab ?_) h
  rw [hba, Γ.reverse_reverse]

/-- Where there is an edge path there is a reduced one. -/
theorem IsEdgePath.exists_isReduced {x y : V} {p : List L} (h : IsEdgePath Γ x p y) :
    ∃ q, IsEdgePath Γ x q y ∧ IsReduced Γ q := by
  induction p generalizing x with
  | nil => exact ⟨[], h, .nil⟩
  | cons e p ih =>
    obtain ⟨he, h⟩ := h
    obtain ⟨q, hq, hr⟩ := ih h
    cases q with
    | nil => exact ⟨[e], ⟨he, hq⟩, .singleton e⟩
    | cons f q =>
      by_cases hf : f = Γ.reverse e
      · refine ⟨q, ?_, hr.tail⟩
        have h1 := hq.2
        rwa [hf, target_reverse, he] at h1
      · exact ⟨e :: f :: q, ⟨he, hq⟩, List.isChain_cons_cons.2 ⟨hf, hr⟩⟩

/-- In a graph without circuits two reduced edge paths with the same ends are equal. -/
theorem eq_of_isReduced (hΓ : ∀ (x : V) (p : List L), IsEdgePath Γ x p x → IsReduced Γ p → p = [])
    {x y : V} {p q : List L} (hp : IsEdgePath Γ x p y) (hq : IsEdgePath Γ x q y)
    (hpr : IsReduced Γ p) (hqr : IsReduced Γ q) : p = q := by
  induction p generalizing x q with
  | nil =>
    obtain rfl : x = y := hp
    exact (hΓ x q hq hqr).symm
  | cons e p ih =>
    cases q with
    | nil =>
      obtain rfl : x = y := hq
      exact hΓ x _ hp hpr
    | cons f q =>
      by_cases hef : e = f
      · subst hef
        rw [ih hp.2 hq.2 hpr.tail hqr.tail]
      · have h1 : IsEdgePath Γ y (inverse Γ (e :: p) ++ f :: q) y :=
          (isEdgePath_append Γ).2 ⟨x, hp.inverse, hq⟩
        have h2 : IsReduced Γ (inverse Γ (e :: p) ++ f :: q) := by
          have h3 := hpr.inverse
          rw [inverse_cons] at h3 ⊢
          refine List.IsChain.append_overlap (l₂ := [Γ.reverse e]) h3 ?_ (by simp)
          exact List.isChain_cons_cons.2 ⟨fun h => hef (by rw [h, Γ.reverse_reverse]), hqr⟩
        exact absurd (hΓ y _ h1 h2) (by simp)

/-- In a tree exactly one reduced edge path leads from one given vertex to another. -/
theorem IsTree.existsUnique (h : IsTree Γ) (x y : V) :
    ∃! p, IsEdgePath Γ x p y ∧ IsReduced Γ p := by
  obtain ⟨p, hp⟩ := h.exists_isEdgePath x y
  obtain ⟨q, hq, hr⟩ := hp.exists_isReduced
  exact ⟨q, ⟨hq, hr⟩, fun q' hq' => eq_of_isReduced (fun _ _ => h.eq_nil) hq'.1 hq hq'.2 hr⟩

end Published2.Graph
