import Canon.Published2.GraphRealization.EdgePath

/-!
# The motion along the inverse of an edge path
-/

namespace Published2.Graph

open Realization unitInterval

variable {V L : Type*} {Γ : LinkGraph V L} {x y : V} {p : List L}

/-- The motion along the inverse of an edge path is the motion along the path, run backwards. -/
theorem motion_inverse (h : IsEdgePath Γ x p y) {t : ℝ} (h1 : t ≤ p.length) :
    motion Γ y (inverse Γ p) t = motion Γ x p (p.length - t) := by
  induction p generalizing x with
  | nil =>
    obtain rfl : x = y := h
    rfl
  | cons e p ih =>
    have hl : (inverse Γ p).length = p.length := by simp [inverse]
    have he : IsEdgePath Γ (Γ.target e) [Γ.reverse e] x := ⟨source_reverse Γ e, h.1⟩
    rw [List.length_cons, Nat.cast_succ] at h1 ⊢
    rw [inverse_cons]
    rcases le_or_gt t p.length with ht | ht
    · rw [motion_append_left h.2.inverse he (by rwa [hl]), ih h.2 ht, motion_cons h (by linarith)]
      congr 1
      ring
    · rw [motion_append_right h.2.inverse he (by rw [hl]; exact ht.le), hl]
      have h2 : (p.length : ℝ) + 1 - t ∈ I := ⟨by linarith, by linarith⟩
      have h3 : t - p.length ∈ I := ⟨by linarith, by linarith⟩
      rw [motion, if_pos h3.2, motion, if_pos h2.2, Set.projIcc_of_mem _ h3, Set.projIcc_of_mem _ h2,
        ← edgePoint_reverse e]
      congr 1
      ext
      simp
      ring

/-- The path along the inverse of an edge path is the path run backwards. -/
theorem IsEdgePath.toPath_symm_apply {x' y' : V} {q : List L} (h : IsEdgePath Γ x p y)
    (h' : IsEdgePath Γ y' q x') (hy : y' = y) (hq : q = Graph.inverse Γ p) (t : I) :
    h'.toPath (σ t) = h.toPath t := by
  subst hy hq
  have hl : (Graph.inverse Γ p).length = p.length := by simp [Graph.inverse]
  have ht : (p.length * (σ t) : ℝ) ≤ p.length :=
    mul_le_of_le_one_right p.length.cast_nonneg (σ t).2.2
  change motion Γ y' (Graph.inverse Γ p) ((Graph.inverse Γ p).length * (σ t)) = motion Γ x p (p.length * t)
  rw [hl, motion_inverse h ht, coe_symm_eq]
  congr 1
  ring

end Published2.Graph
