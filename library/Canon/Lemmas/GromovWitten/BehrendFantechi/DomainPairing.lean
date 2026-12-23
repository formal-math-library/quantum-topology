/-
The obstructions to extend a fixed map to the deformations of its domain, at the vertices.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.DomainSmoothings
import Canon.Lemmas.GromovWitten.FixedMaps.DomainObstruction

/-!
# Obstructions of smoothings of the nodes at the vertices

The infinitesimal deformations of the domain of a fixed stable map that the torus moves smooth the
nodes at the vertices.  The obstruction to extend the map to such a deformation is a sum over the
vertices.  The covers of degree one contribute the pairings of the smoothings, which are tangent
vectors at the marked points of the curve of the vertex, with differentials on this curve.

## Main result

* `GromovWitten.FixedMaps.domainObstruction_eq_sum`
-/

open RiemannSurface StableMappingClass.Moduli StableMappingClass.Recon
open GromovWitten.TorusKnotBrane
open scoped Nat

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e}

/-- A sum over the ends of covers at the curves of the vertices. -/
theorem sum_curveEnd {M : Type*} [AddCommMonoid M]
    (F : ∀ v : CurveVertex Γ ![], Fin (numPoints Γ ![] v.1) → M) :
    ∑ s : CurveEnd Γ ![], F ⟨_, s.2⟩ (endMark s) = ∑ v, ∑ i, F v i :=
  ((Equiv.ofBijective _ (bijective_endMark Γ)).sum_comp fun p => F p.1 p.2).trans
    (Fintype.sum_sigma _)

/-- The derivative of a cover at its end is `0` if it is ramified, and otherwise `1` over `0` and
`-1` over `∞`. -/
theorem endDerivative_eq (s : CurveEnd Γ ![]) : endDerivative Γ s.1 =
    if placeDegree Γ (slotVertex Γ ![] (.inl s.1)) (endMark s) = 1 then
      (if (slotVertex Γ ![] (.inl s.1)).isRight then -1 else 1) else 0 := by
  rw [placeDegree, getElem?_endMark, isRight_slotVertex]
  rfl

/-- **The obstruction to extend a fixed map to a deformation of its domain**, as a sum over the
vertices: `u v i` is the smoothing of the node at the marked point `i` of the curve of `v`. -/
theorem domainObstruction_eq_sum {A : AssembledMap Γ ![]} {x}
    {u : ∀ v : CurveVertex Γ ![], Fin (numPoints Γ ![] v.1) → ℂ}
    (hu : ∀ v i, smoothingEquiv A x v.1 (.inl ⟨i, v.2⟩) = u v i)
    (θ : lineForms A.map.curve.node A.map.toFun (-2)) : domainObstruction (d ! : ℕ) A x θ =
      ∑ v : CurveVertex Γ ![], (if v.1.isRight then -1 else 1) *
        ∑ i with placeDegree Γ v.1 (i : Fin _) = 1, u v i *
          coefficient (chartAt ℂ ((A.part v.1).mark i)) ((A.part v.1).mark i)
            (A.isAssembly.regularEquiv θ v).1 := by
  refine (domainObstruction_apply _ A x θ).trans ?_
  simp only [Finset.mul_sum, Finset.sum_filter, ← sum_curveEnd]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [endDerivative_eq, ite_mul, zero_mul, mul_ite, mul_zero, ← hu, ← smoothingEquiv_endMark]

end GromovWitten.FixedMaps
