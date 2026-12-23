import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.Lemmas.QuantumGroup.SixJ.HyperbolicGrowth

/-!
# Hyperideal triads and 6-tuples of hyperbolic type

Three parameters `a`, `b`, `c` with `|a - 1 / 2| + |b - 1 / 2| + |c - 1 / 2| < 1 / 2` belong to a
vertex outside the ball.  These are the triples of the 6-tuples of hyperbolic type.
-/

namespace Published3.Links.HyperidealTriad

open QuantumGroup UpperHalfSpace

/-- The hyperideal triads are the triples that satisfy the inequalities of the hyperbolic type. -/
theorem isHyperidealTriad_iff_triple (a b c : ℝ) :
    IsHyperidealTriad a b c ↔ IsHyperbolicAngleTriple a b c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := h.bounds
    exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨h1, h2⟩, h4, h6, h8⟩
  · obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, h7, h8⟩ := h
    unfold IsHyperidealTriad
    rcases abs_cases (a - 1 / 2) with ⟨ha, -⟩ | ⟨ha, -⟩ <;>
      rcases abs_cases (b - 1 / 2) with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
        rcases abs_cases (c - 1 / 2) with ⟨hc, -⟩ | ⟨hc, -⟩ <;> rw [ha, hb, hc] <;> linarith

/-- **6-tuples.**  A 6-tuple is of hyperbolic type if and only if its four triples are hyperideal
triads. -/
theorem isHyperbolicAngleTuple_iff (θ : Fin 6 → ℝ) :
    IsHyperbolicAngleTuple θ ↔
      IsHyperidealTriad (θ 0) (θ 1) (θ 2) ∧ IsHyperidealTriad (θ 0) (θ 4) (θ 5) ∧
        IsHyperidealTriad (θ 3) (θ 1) (θ 5) ∧ IsHyperidealTriad (θ 3) (θ 4) (θ 2) := by
  simp only [isHyperidealTriad_iff_triple]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  obtain ⟨⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6, a7, a8⟩, ⟨⟨b1, b2, b3⟩, ⟨b4, b5⟩, b6, b7, b8⟩,
    ⟨⟨c1, c2, c3⟩, ⟨c4, c5⟩, c6, c7, c8⟩, -⟩ := h
  fin_cases i <;> constructor <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;> linarith

/-- **Triads.**  Three parameters are a hyperideal triad if and only if the 6-tuple in which they
belong to all four vertices is of hyperbolic type. -/
theorem isHyperidealTriad_iff (a b c : ℝ) :
    IsHyperidealTriad a b c ↔ IsHyperbolicAngleTuple ![a, b, c, a, b, c] := by
  rw [isHyperbolicAngleTuple_iff]
  exact ⟨fun h => ⟨h, h, h, h⟩, fun h => h.1⟩

end Published3.Links.HyperidealTriad
