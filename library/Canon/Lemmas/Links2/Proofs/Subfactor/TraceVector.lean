import Canon.Lemmas.LambdaLattice.PrincipalGraph
import Canon.Other.Proofs.Lemmas.Subfactor.IndexGap.RowLevelGraph
import Canon.Other.Proofs.Lemmas.Subfactor.MinimalProjection
import Canon.Published2.Bratteli.TraceVector

/-!
# Traces at the vertices of a principal graph

The vertices of one level of a principal graph are the classes of minimal projections of a
finite-dimensional algebra outside an ideal.  The values of a trace at these vertices are the
entries of its official trace vector at these classes.

## Main results

* `exists_vertexTrace_eq_traceVector`.
-/

open scoped ComplexOrder

namespace Published2.Links.Subfactor

open Canon.Subfactor (equivalenceSetoid)

variable {A : ℕ → Type*} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  [∀ k, StarModule ℂ (A k)]

/-- Let the `k`-th algebra of a sequence be finite-dimensional with a faithful positive functional
`φ`.  Then the vertices of level `k` of the principal graph are different classes of minimal
projections of this algebra, and the value at a vertex of any trace, as the proofs define it, is the
entry of the official trace vector at its class. -/
theorem exists_vertexTrace_eq_traceVector (e : ∀ k, A (k + 2)) (k : ℕ) [FiniteDimensional ℂ (A k)]
    {φ : A k →ₗ[ℂ] ℂ} (hφ : ∀ x, x ≠ 0 → 0 < φ (star x * x)) :
    ∃ f : Quotient (equivalenceSetoid e k) → Bratteli.MinimalClass (⊤ : StarSubalgebra ℂ (A k)),
      Function.Injective f ∧ (∀ p h, f (Quotient.mk _ p) = Quot.mk _ ⟨p.1, h⟩) ∧
      ∀ (ψ : ∀ k, A k →ₗ[ℂ] ℂ) (h : ∀ k x y, ψ k (x * y) = ψ k (y * x)) (x),
        Canon.Subfactor.IsRowData.vertexTrace ψ h k x =
          Bratteli.traceVector ⊤ (ψ k) (fun x _ y _ => h k x y) (f x) := by
  have hmin (p : Canon.Subfactor.NewProjection e k) :
      LambdaLattice.IsMinimalProjection (⊤ : StarSubalgebra ℂ (A k)) p.1 :=
    ⟨StarSubalgebra.mem_top, p.2.1.1, p.2.1.2.1, fun x _ => p.2.1.exists_mul_mul_eq_smul hφ x⟩
  refine ⟨Quotient.lift (fun p => Quot.mk _ ⟨p.1, hmin p⟩) fun p q ⟨v, hv⟩ =>
    Quot.sound ⟨v, StarSubalgebra.mem_top, hv⟩, ?_, fun p h => rfl, fun ψ h x => ?_⟩
  · intro x y hxy
    induction x using Quotient.ind with | _ p
    induction y using Quotient.ind with | _ q
    have he : Equivalence fun p q : {p : A k // LambdaLattice.IsMinimalProjection ⊤ p} =>
        LambdaLattice.ProjectionEquiv (⊤ : StarSubalgebra ℂ (A k)) p.1 q.1 :=
      ⟨fun p => .refl _ p.2.1 p.2.2.1, .symm, fun {p _ r} => .trans p.2.2.1.1 r.2.2.1.1⟩
    obtain ⟨v, -, hv⟩ := (he.quot_mk_eq_iff _ _).1 hxy
    exact Quotient.sound ⟨v, hv⟩
  · induction x using Quotient.ind with
    | _ p => rfl

end Published2.Links.Subfactor
