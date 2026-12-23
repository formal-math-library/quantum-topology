import Canon.Lemmas.FurtherNotions.SingularManifold.Basic
import Canon.Lemmas.FurtherNotions.SingularManifold.Cones

/-!
# One width for all collars and corners

The collars and corners of a member of a tuple have widths, positive continuous functions of the
time and the parameter; as there are finitely many, one width serves them all.

## Main results

* `CobordismSingularities.StructuredShape.Tuple.exists_width`: such a width exists.
-/

open Bundle HigherBord

namespace CobordismSingularities.StructuredShape.Tuple

variable {n k l m : ℕ} {K : Fin n → ℕ} {X : StructuredShape n k}

/-- There is a positive continuous function of the time and the parameter below which the radial
coordinates of a member are free, its strata are the products of the walls with radial half-lines,
and at the corners the identifications of the walls agree with those inside the links. -/
theorem exists_width (p : X.Tuple m K l) (β : Fin m) :
    ∃ w : (Fin n → ℝ) × ExtSimplex l → ℝ,
      ContinuousOn w (boxFamily p.intervals) ∧ (∀ q ∈ boxFamily p.intervals, 0 < w q) ∧
      (∀ i, ConeSpace.IsCollarHeight (P := p.pointSets β) (B := boxFamily p.intervals) i w) ∧
      (∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)), X.IsCollared i j w (p.strata i.succ β)
        (p.strata (linkCodim j) β) (p.walls i j β)) ∧
      ∀ (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)),
        X.IsNested i i' j w (p.strata i.succ β)
          (p.walls i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β) (p.walls i i'.succ β)
          (p.walls (i'.castLE i.isLt.le) j β) := by
  choose ε₀ h₀ using ConeSpace.exists_isCollarHeight (p.isConfiguration_pointSets β)
  choose ε₁ hc₁ hp₁ h₁ using fun q : Σ i : Fin k, Fin ((i : ℕ) + 1) => p.2.2.2.2.1 q.1 q.2 β
  choose ε₂ hc₂ hp₂ h₂ using fun q : Σ (i : Fin k) (i' : Fin (i : ℕ)), Fin ((i' : ℕ) + 1) =>
    p.2.2.2.2.2.1 q.1 q.2.1 q.2.2 β
  obtain ⟨w, hc, hpos, hw⟩ := ConeSpace.exists_forall_le (B := boxFamily p.intervals)
    (Sum.elim ε₀ (Sum.elim ε₁ ε₂))
    (Sum.rec (fun i => (h₀ i).continuousOn) (Sum.rec hc₁ hc₂))
    (Sum.rec (fun i => (h₀ i).pos) (Sum.rec hp₁ hp₂))
  refine ⟨w, hc, hpos, fun i => (h₀ i).mono hc hpos (hw (.inl i)),
    fun i j z hz => h₁ ⟨i, j⟩ z (hz.trans_le (hw (.inr (.inl ⟨i, j⟩)) _)), ?_⟩
  intro i i' j zS hS eS heS y e' q q' a a' b b' h1 h2 h3 h4
  exact h₂ ⟨i, i', j⟩ zS hS eS heS y e' q q' a a' b b' h1
    (h2.trans_le (hw (.inr (.inr ⟨i, i', j⟩)) _)) h3
    (h4.trans_le (hw (.inr (.inr ⟨i, i', j⟩)) _))

end CobordismSingularities.StructuredShape.Tuple
