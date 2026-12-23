import Canon.Lemmas.JacobiDiagram.SoThree

/-!
# The class of the theta graph in the algebra of open diagrams

The theta graph: two trivalent vertices joined by three edges, and no leg. It is not boundary
connected, and its `so(3)` weight is `6`. Hence its class in `JacobiAlgebra R Unit` is not zero
as soon as `6` is not zero in `R`: the graded `so(3)` weight system sends it to `6 X ^ d`.
-/

noncomputable section

namespace JacobiDiagram

/-- The theta graph: the trivalent vertices `0` and `1`, the slot `k` of the one joined to the
slot `k` of the other, and no leg. -/
def thetaGraph : JacobiDiagram (.twist 0) Unit where
  ends := (Finset.univ : Finset (Fin 2 × Fin 3)).image fun p => .inner p.1 p.2
  pair
    | .inner 0 k => .inner 1 k
    | .inner 1 k => .inner 0 k
    | e => e
  pair_pair := by rintro (⟨_ | _ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> rfl
  pair_eq_self := by
    rintro (⟨_ | _ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
      exact iff_of_false (by simp) fun h => h ⟨0, k, rfl⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
      exact iff_of_false (by simp) fun h => h ⟨1, k, rfl⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, true_iff]
      rintro ⟨a, b, h⟩
      have := (HalfEdge.inner.inj h).1
      omega
    · simp
    · exact j.elim Fin.elim0 Fin.elim0
  inner_mem v k k' h := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at h ⊢
    obtain ⟨a, b, h⟩ := h
    exact ⟨a, k', by rw [← (HalfEdge.inner.inj h).1]⟩

/-- The ends of the theta graph are the three slots of its two trivalent vertices `0` and `1`. -/
theorem mem_ends_thetaGraph (e : HalfEdge (.twist 0) Unit) :
    e ∈ thetaGraph.ends ↔ ∃ k, e = .inner 0 k ∨ e = .inner 1 k := by
  simp only [thetaGraph, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, rfl⟩
    fin_cases a
    · exact ⟨b, Or.inl rfl⟩
    · exact ⟨b, Or.inr rfl⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨0, k, rfl⟩
    · exact ⟨1, k, rfl⟩

/-- The theta graph has no leg, so it is not boundary connected. -/
theorem not_isBoundaryConnected_thetaGraph : ¬ thetaGraph.IsBoundaryConnected := by
  intro h
  have hp : ∀ a : HalfEdge (.twist 0) Unit, a.isInner = true →
      (thetaGraph.pair a).isInner = true := by
    rintro (⟨_ | _ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) ha
    · rfl
    · rfl
    · rfl
    · exact absurd ha Bool.false_ne_true
    · exact j.elim Fin.elim0 Fin.elim0
  obtain ⟨e', he', hr⟩ := h (.inner 0 0) ((mem_ends_thetaGraph _).2 ⟨0, Or.inl rfl⟩)
  have key : e'.isInner = true := by
    clear he'
    induction hr with
    | refl => rfl
    | tail _ hab ih =>
      rcases hab with rfl | ⟨v, k, k', rfl, rfl⟩
      · exact hp _ ih
      · rfl
  rw [key] at he'
  exact absurd he' (by decide)

/-- The `so(3)` weight of the theta graph is `6`. -/
theorem soThreeWeight_thetaGraph : thetaGraph.soThreeWeight = 6 :=
  soThreeWeight_theta (u := 0) (w := 1) (by decide) mem_ends_thetaGraph fun _ => rfl

/-- Over a ring in which `6` is not zero the class of the theta graph in the algebra of open
diagrams is not zero. -/
theorem mkAlgHom_thetaGraph_ne_zero (R : Type*) [CommRing R] (h6 : (6 : R) ≠ 0) :
    RingQuot.mkAlgHom R (AlgRel R Unit) (FreeAlgebra.ι R thetaGraph) ≠ 0 := by
  intro h0
  have h1 := JacobiAlgebra.soThreeCharacter_diagram R Unit thetaGraph
  rw [h0, map_zero, soThreeWeight_thetaGraph] at h1
  have h2 := congrArg (fun p : Polynomial R => p.coeff thetaGraph.degree) h1
  simp only [Polynomial.coeff_zero, Polynomial.coeff_C_mul_X_pow, if_true] at h2
  exact h6 (by simpa using h2.symm)

end JacobiDiagram
