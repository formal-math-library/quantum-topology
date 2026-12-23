/-
Numbers which are traces on the homology of a twisted product.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Products
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TraceLimits

/-!
# Traces on the homology of twisted products

The numbers of some closed four-manifolds are traces on the homology of a twisted product.
Isomorphic operators have the same traces.

## Main definition

* `FurtherProofs.InstantonKnot.AreTwistedTraces g p q`: the numbers `p` and `q` are traces on the
  homology of a twisted product of genus `g`.

## Main result

* `FurtherProofs.InstantonKnot.HasTraces.of_equiv`: isomorphic operators.
-/

open Module InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The numbers `p` and `q` are traces on the homology of a twisted product of genus `g`. -/
def AreTwistedTraces (g : ℕ) (p q : ℝ) : Prop :=
  ∃ (A : Marked) (a : FloerData A.orientation A.curve) (d : OrientationData a),
    A.IsTwistedProduct g ∧ HasTraces (d.muOfMap A.surface) d.muPoint p q

section Algebra

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {R P : End ℂ V} {p q : ℝ}

/-- Isomorphic operators have the same traces. -/
theorem HasTraces.of_equiv (h : HasTraces R P p q) {R' P' : End ℂ W} (e : V ≃ₗ[ℂ] W)
    (hR : ∀ x, e (R x) = R' (e x)) (hP : ∀ x, e (P x) = P' (e x)) : HasTraces R' P' p q := by
  obtain ⟨U, c, hU, hc, hPU, hp, hq⟩ := h
  let φ := e.conjAlgEquiv ℂ
  have h1 {X : End ℂ V} {X' : End ℂ W} (h : ∀ x, e (X x) = X' (e x)) : φ X = X' :=
    LinearMap.ext fun y => (h _).trans (congrArg X' (e.apply_symm_apply y))
  have h2 (X : End ℂ V) : LinearMap.trace ℂ W (φ X) = LinearMap.trace ℂ V X :=
    LinearMap.trace_conj' X e
  rw [← h1 hR, ← h1 hP]
  refine ⟨φ U, c, by rw [← map_pow, hU, map_one], hc, hPU.map φ, ?_, ?_⟩
  · rw [← map_mul, h2, hp]
  · rw [← map_mul, ← map_mul, h2, hq]

/-- The second number is zero if the operator of the surface is. -/
theorem HasTraces.eq_zero (h : HasTraces (0 : End ℂ V) P p q) : q = 0 := by
  obtain ⟨U, c, -, hc, -, -, h⟩ := h
  rw [mul_zero, zero_mul, map_zero, mul_zero, eq_comm, mul_eq_zero] at h
  refine Complex.ofReal_eq_zero.1 (h.resolve_left ?_)
  rintro rfl
  norm_num at hc

end Algebra

end FurtherProofs.InstantonKnot
