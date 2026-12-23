/-
The edges of the sides of the square of a diagonal.
-/
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.ArcTrace

/-!
# The sides of a square

The two faces at a diagonal form a square.  Its sides are counted counterclockwise from the side
after the diagonal in the first face, as in `FurtherTheorems.SLnNaturality.squareMatrix`.

## Main results

* `FurtherTheorems.QuantumTraceNaturality.isBoundaryEdge_squareEdge`,
  `FurtherTheorems.QuantumTraceNaturality.squareEdge_injective`: if only the two sides of the diagonal
  are glued, the sides of the square are four different edges of the boundary.
-/

open Surface

namespace FurtherTheorems.QuantumTraceNaturality

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The edges of the four sides of the square of the side `k₁` of `f₁` and the side `k₂` of `f₂`. -/
def squareEdge (lam : IdealTriangulation S F E) (f₁ f₂ : F) (k₁ k₂ : Fin 3) : Fin 4 → E :=
  ![lam.side f₁ (k₁ + 1), lam.side f₁ (k₁ + 2), lam.side f₂ (k₂ + 1), lam.side f₂ (k₂ + 2)]

variable {lam : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- A side of the square is a side of one of the two faces other than the diagonal. -/
theorem exists_squareEdge_eq (hf : f₁ ≠ f₂) (i : Fin 4) : ∃ (f : F) (k : Fin 3),
    squareEdge lam f₁ f₂ k₁ k₂ i = lam.side f k ∧ (f, k) ≠ (f₁, k₁) ∧ (f, k) ≠ (f₂, k₂) ∧
      (f = if i < 2 then f₁ else f₂) ∧
      k = (![k₁ + 1, k₁ + 2, k₂ + 1, k₂ + 2] : Fin 4 → Fin 3) i := by
  have h1 : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k := by decide
  fin_cases i
  · exact ⟨f₁, _, rfl, fun h => (h1 k₁).1 (congrArg Prod.snd h), fun h => hf (congrArg Prod.fst h),
      rfl, rfl⟩
  · exact ⟨f₁, _, rfl, fun h => (h1 k₁).2 (congrArg Prod.snd h), fun h => hf (congrArg Prod.fst h),
      rfl, rfl⟩
  · exact ⟨f₂, _, rfl, fun h => hf (congrArg Prod.fst h).symm,
      fun h => (h1 k₂).1 (congrArg Prod.snd h), rfl, rfl⟩
  · exact ⟨f₂, _, rfl, fun h => hf (congrArg Prod.fst h).symm,
      fun h => (h1 k₂).2 (congrArg Prod.snd h), rfl, rfl⟩

/-- The sides of the square are edges of the boundary. -/
theorem isBoundaryEdge_squareEdge (hf : f₁ ≠ f₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) (i : Fin 4) :
    lam.IsBoundaryEdge (squareEdge lam f₁ f₂ k₁ k₂ i) := by
  obtain ⟨f, k, h, h₁, h₂, -⟩ := exists_squareEdge_eq (lam := lam) (k₁ := k₁) (k₂ := k₂) hf i
  exact h ▸ isBoundaryEdge_side hbase h₁ h₂

/-- The sides of the square are different edges. -/
theorem squareEdge_injective (hf : f₁ ≠ f₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) :
    Function.Injective (squareEdge lam f₁ f₂ k₁ k₂) := by
  intro i j hij
  obtain ⟨f, k, h, h₁, h₂, e, e'⟩ := exists_squareEdge_eq (lam := lam) (k₁ := k₁) (k₂ := k₂) hf i
  obtain ⟨g, l, h', -, -, e₁, e₁'⟩ := exists_squareEdge_eq (lam := lam) (k₁ := k₁) (k₂ := k₂) hf j
  obtain he | ⟨he, -⟩ | ⟨he, -⟩ := hbase (f, k) (g, l) (h.symm.trans (hij.trans h'))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have h3 : i < 2 ↔ j < 2 := by
      have e₂ := e.symm.trans e₁
      split_ifs at e₂ with hi hj hj
      exacts [iff_of_true hi hj, absurd e₂ hf, absurd e₂.symm hf, iff_of_false hi hj]
    exact (by decide : ∀ (k₁ k₂ : Fin 3) (i j : Fin 4), (i < 2 ↔ j < 2) →
      (![k₁ + 1, k₁ + 2, k₂ + 1, k₂ + 2] : Fin 4 → Fin 3) i =
        (![k₁ + 1, k₁ + 2, k₂ + 1, k₂ + 2] : Fin 4 → Fin 3) j → i = j) k₁ k₂ i j h3
      (e'.symm.trans e₁')
  · exact absurd he h₁
  · exact absurd he h₂

end FurtherTheorems.QuantumTraceNaturality
