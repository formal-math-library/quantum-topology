import Canon.Lemmas.FloerLinks.Webster.ClassEuler
import Canon.Lemmas.FloerLinks.Webster.ClassIndex
import Canon.Lemmas.FloerLinks.Webster.DerivedClass

/-!
# Classes in exact triangles

The Euler characteristics add up on an exact triangle, so classes of the outer terms add up to a
class of the middle term.

## Main results

* `FurtherTheory.Webster.isClass_add_of_isExactTriangle`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace FurtherTheory.Webster

open FoamCat.Webster FloerLinks.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w} {n : ℕ} {r : Fin n → (I → ℕ) × Bool}

/-- **Classes add up on exact triangles.** -/
theorem isClass_add_of_isExactTriangle {X Y Z : Cat C Q D (labels C w r)} {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : Z ⟶ (shiftAll C Q D (labels C w r) 0 1).obj X} (h : IsExactTriangle C Q D a b c)
    {x z : Completion col r} (hx : IsClass Q D col X x) (hz : IsClass Q D col Z z) :
    IsClass Q D col Y (x + z) := by
  classical
  obtain ⟨p, hpfin, hp, rfl⟩ := hx
  obtain ⟨q, hqfin, hq, rfl⟩ := hz
  have hzero : ∀ (f : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν → QSeries),
      (Function.support fun ν => ∑ᶠ t, (f ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t :
        Completion col r)) ⊆ {ν | ∃ t, f ν t ≠ 0} := fun f ν hν => by_contra fun hne =>
    hν (finsum_eq_zero_of_forall_eq_zero fun t => by
      rw [not_not.1 fun ht => hne ⟨t, ht⟩]
      exact TensorProduct.zero_tmul _ _)
  refine ⟨p + q, (hpfin.union hqfin).subset fun ν ⟨t, ht⟩ => ?_, fun ν s => ?_, ?_⟩
  · by_contra hne
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hne
    exact ht (by rw [Pi.add_apply, Pi.add_apply, hne.1 t, hne.2 t, add_zero])
  · refine Supplements.Webster.isSameSeries_add (hp ν s) (hq ν s) (fun j => ?_)
      (eulerCoeff_of_isExactTriangle h s)
    simp only [finsum_eq_sum_of_fintype, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    exact map_add (coeffHom j) _ _
  · refine (finsum_add_distrib (hpfin.subset (hzero p)) (hqfin.subset (hzero q))).symm.trans
      (finsum_congr fun ν => ?_)
    simp only [finsum_eq_sum_of_fintype, Pi.add_apply]
    exact Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun t _ => (TensorProduct.add_tmul _ _ _).symm)

end FurtherTheory.Webster
