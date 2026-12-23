/-
The invariant curve of the resolved conifold and the classes of its multiples.
-/
import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold
import Canon.Lemmas.TopologicalVertex.Gluing.Effective

/-!
# The invariant curve of the resolved conifold

## Main results

* `GopakumarVafa.interiorSide_eq_or`: the zero section is the only compact invariant curve.
* `GopakumarVafa.exists_eq_conifoldClass`: the effective classes are its multiples.
* `GopakumarVafa.conifoldClass_injective`: different multiples are different classes.
-/

namespace GopakumarVafa

open GromovWitten ToricTriangulation

/-- The zero section, in its two orientations, is the only compact invariant curve. -/
theorem interiorSide_eq_or (e : resolvedConifold.InteriorSide) :
    e = conifoldCurve ∨ e = conifoldCurve.swap := by
  obtain ⟨⟨⟨σ, i⟩, ⟨τ, j⟩⟩, h⟩ := e
  have key : ∀ (σ τ : Fin 2) (i j : Fin 3), conifoldVertex σ i = conifoldVertex τ (j + 1) →
      conifoldVertex σ (i + 1) = conifoldVertex τ j →
      (σ = 0 ∧ i = 1 ∧ τ = 1 ∧ j = 1) ∨ (σ = 1 ∧ i = 1 ∧ τ = 0 ∧ j = 1) := by decide
  rcases key σ τ i j h.1 h.2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The two orientations of the zero section are different sides. -/
theorem conifoldCurve_swap_ne : conifoldCurve.swap ≠ conifoldCurve := fun h =>
  absurd (congrArg (fun e => e.source.1.val) h) Nat.one_ne_zero

/-- The classes of the two orientations agree. -/
theorem curveClass_conifold (e : resolvedConifold.InteriorSide) :
    curveClass e = curveClass conifoldCurve := by
  rcases interiorSide_eq_or e with rfl | rfl
  · rfl
  · simp [curveClass, conifoldCurve, resolvedConifold, conifoldVertex, InteriorSide.swap,
      InteriorSide.source, InteriorSide.target, InteriorSide.start, InteriorSide.finish,
      InteriorSide.normalDegree, InteriorSide.framing, apex, planeDet]
    abel

/-- The effective classes are the multiples of the zero section. -/
theorem exists_eq_conifoldClass {β : ℤ × ℤ →₀ ℤ} (h : β ∈ resolvedConifold.invariantCurveMonoid) :
    ∃ k, β = conifoldClass k := by
  induction h using AddSubmonoid.closure_induction with
  | mem c hc =>
    obtain ⟨e, rfl⟩ := hc
    exact ⟨1, by rw [curveClass_conifold, conifoldClass, one_smul]⟩
  | zero => exact ⟨0, (zero_smul ℕ _).symm⟩
  | add a b _ _ ha hb =>
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact ⟨i + j, (add_smul i j _).symm⟩

/-- Different degrees are different classes. -/
theorem conifoldClass_injective : Function.Injective conifoldClass := fun a b h => by
  have h' := congrArg resolvedConifold.curveDegree h
  simp only [conifoldClass, map_nsmul, nsmul_eq_mul] at h'
  exact_mod_cast mul_right_cancel₀ (resolvedConifold.curveDegree_pos _).ne' h'

end GopakumarVafa
