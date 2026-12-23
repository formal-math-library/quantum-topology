import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch

/-!
# Units on a curve without a point

A function without zeros and poles outside one point of a smooth projective curve has order zero
at that point as well, because its orders add up to zero: it is a constant.

## Main results

* `ClassicalLanglands.CurveBridge.exists_eq_constants_of_isUnit`
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CurveField AlgebraicSet

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsSmoothProjectiveCurve f]

include f in
/-- A closed point is not the generic point. -/
theorem genericPoint_ne_of_isClosed [AlgebraicGeometry.IsIntegral X] {y : X}
    (hy : IsClosed ({y} : Set X)) : genericPoint X ≠ y := fun h => by
  subst h
  have := isDiscreteValuationRing_stalk f hy
  exact IsDiscreteValuationRing.not_isField _ (Field.toIsField X.functionField)

/-- **A unit outside one point of a smooth projective curve is constant.** -/
theorem exists_eq_constants_of_isUnit {y : X} (hy : IsClosed ({y} : Set X)) {U : X.Opens}
    (hU : ∀ x, x ≠ y → x ∈ U) {s : Γ(X, U)} (hs : IsUnit s) : ∃ c : k, s = constants f U c := by
  have := isIntegral f
  have := isCurveField f
  let := functionFieldAlgebra f
  have : Nonempty U := ⟨⟨_, hU _ (genericPoint_ne_of_isClosed f hy)⟩⟩
  let z := X.germToFunctionField U s
  have hz : z ≠ 0 := (hs.map _).ne_zero
  have hord : ∀ x : closedPoints X, x.1 ≠ y → ord (toPlace f x) z = 0 := fun x hx =>
    ((mem_basicOpen_iff_ord f s x (hU _ hx)).1 (by
      rw [Scheme.basicOpen_of_isUnit X hs]
      exact hU _ hx)).2
  have hy0 : ord (toPlace f ⟨y, hy⟩) z = 0 := by
    rw [← finsum_eq_single (fun P => ord P z) _ fun P hP => ?_, finsum_ord_eq_zero k z]
    obtain ⟨x, rfl⟩ := toPlace_surjective f P
    exact hord x fun h => hP (congrArg _ (Subtype.ext h))
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_forall_mem (k := k) (f := z) fun P => by
    obtain ⟨x, rfl⟩ := toPlace_surjective f P
    refine (mem_ring_iff _ hz).2 (le_of_eq ?_)
    by_cases h : x.1 = y
    · obtain rfl : x = ⟨y, hy⟩ := Subtype.ext h
      exact hy0.symm
    · exact (hord x h).symm
  exact ⟨c, X.germToFunctionField_injective U (hc.trans (germToFunctionField_constants f U c).symm)⟩

end ClassicalLanglands.CurveBridge
